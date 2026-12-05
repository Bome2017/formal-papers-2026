module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Bounded $C^2$ Norm and Completeness on Symmetric Open Intervals

This module defines the $C^2$-boundedness predicate `Papers.arxiv_2604_09872.IsC2Bounded` and
the canonical supremum $C^2$ norm `Papers.arxiv_2604_09872.c2Norm` on a symmetric open interval
$I_{\rho_0} = (-\rho_0, \rho_0) \subset \mathbb{R}$, together with algebraic and norm properties,
mean-value and second-order Taylor bounds under vanishing tangency data at $0$, and completeness
of $C^2_b(I_{\rho_0})$ under summable consecutive $C^2$ variation.

## Main declarations

* `Papers.arxiv_2604_09872.IsC2Bounded`: uniform boundedness of $g$, $g'$, and $g''$ on
  `Set.Ioo (-ρ₀) ρ₀`, with `isC2Bounded_iff` and closure lemmas (`isC2Bounded_zero`,
  `isC2Bounded_neg`, `isC2Bounded_smul`, `isC2Bounded_add`, `isC2Bounded_sub`,
  `isC2Bounded_quadratic`, `isC2Bounded_mono`).
* `Papers.arxiv_2604_09872.c2Norm`: the canonical norm
  $\|g\|_{C^2(I_{\rho_0})} = \max(\sup |g|, \sup |g'|, \sup |g''|)$ on `Set.Ioo (-ρ₀) ρ₀`, with
  `c2Norm_def`, nonnegativity, pointwise bounds (`abs_le_c2Norm`, `abs_deriv_le_c2Norm`,
  `abs_deriv_deriv_le_c2Norm`), `c2Norm_le_iff`, `c2Norm_zero`, `c2Norm_neg`, `c2Norm_sub_comm`,
  `c2Norm_add_le`, `c2Norm_sub_le`, `c2Norm_sub_le_add`, `c2Norm_const_mul`,
  `c2Norm_quadratic_le`, `c2Norm_quadratic_le_of_le_one`, `c2Norm_mono`, and
  `eq_on_of_c2Norm_sub_eq_zero`.
* `Papers.arxiv_2604_09872.abs_deriv_le_c2Norm_mul_abs` and
  `Papers.arxiv_2604_09872.abs_le_half_c2Norm_mul_sq`: first- and second-order Taylor bounds on
  `Set.Ioo (-ρ₀) ρ₀` for $C^2$-bounded functions with vanishing tangency data at $0$.
* `Papers.arxiv_2604_09872.exists_c2_limit_of_summable_variation`: existence of a $C^2$-bounded
  limit function $f_\infty$ with $C^2$ convergence and tail bound under summable consecutive $C^2$
  variation.

## Source correspondence

Formalizes the $C^2(I_{\rho_0})$ norm framework, uniform bounds, Taylor estimates, and limiting
boundary existence from `cubic_Dynamics_v3.tex`
(`arXiv:2604.09872v2`):
* `\label{eq:uniform-C2-bound}` — uniform $C^2(I_{\rho_0})$ norm bound via `IsC2Bounded` and
  `c2Norm`.
* `\label{eq:geometric-variation}` — consecutive variation $\|f_{k+1} - f_k\|_{C^2(I_{\rho_0})}$.
* `\label{prop:limiting-boundary}` —
  `exists_c2_limit_of_summable_variation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Topology

/-! ### Private calculus helpers on open intervals -/

private lemma differentiableAt_of_contDiffOn_two {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  ((hf.differentiableOn (by norm_num)) x hx).differentiableAt (hs.mem_nhds hx)

private lemma differentiableAt_deriv_of_contDiffOn_two {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) : DifferentiableAt ℝ (deriv f) x := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen hs (by norm_num)
  exact ((hf1.differentiableOn (by norm_num)) x hx).differentiableAt (hs.mem_nhds hx)

private lemma deriv_add_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y ↦ f y + g y) x = deriv f x + deriv g x :=
  deriv_fun_add (differentiableAt_of_contDiffOn_two hs hf hx)
    (differentiableAt_of_contDiffOn_two hs hg hx)

private lemma deriv_deriv_add_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (fun y ↦ f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have heq : deriv (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv_add_on_open hs hf hg hy
  rw [heq.deriv_eq]
  exact deriv_fun_add (differentiableAt_deriv_of_contDiffOn_two hs hf hx)
    (differentiableAt_deriv_of_contDiffOn_two hs hg hx)

private lemma deriv_sub_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y ↦ f y - g y) x = deriv f x - deriv g x :=
  deriv_fun_sub (differentiableAt_of_contDiffOn_two hs hf hx)
    (differentiableAt_of_contDiffOn_two hs hg hx)

private lemma deriv_deriv_sub_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (fun y ↦ f y - g y)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have heq : deriv (fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ deriv f y - deriv g y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv_sub_on_open hs hf hg hy
  rw [heq.deriv_eq]
  exact deriv_fun_sub (differentiableAt_deriv_of_contDiffOn_two hs hf hx)
    (differentiableAt_deriv_of_contDiffOn_two hs hg hx)

private lemma deriv_quadratic (a : ℝ) :
    deriv (fun x : ℝ ↦ -(a / 2) * x ^ 2) = fun x ↦ -(a * x) := by
  funext x
  have h : HasDerivAt (fun t : ℝ ↦ -(a / 2) * t ^ 2) (-(a / 2) * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (-(a / 2))
  convert h.deriv using 1
  ring

private lemma deriv_deriv_quadratic (a : ℝ) :
    deriv (deriv (fun x : ℝ ↦ -(a / 2) * x ^ 2)) = fun _ ↦ -a := by
  rw [deriv_quadratic]
  funext x
  have h : HasDerivAt (fun t : ℝ ↦ -(a * t)) (-(a * 1)) x :=
    ((hasDerivAt_id x).const_mul a).neg
  convert h.deriv using 1
  ring

/-! ### Boundedness in $C^2(I_{\rho_0})$ -/

/-- A function `g : ℝ → ℝ` is $C^2$-bounded on `Set.Ioo (-ρ₀) ρ₀` if `g`, `deriv g`, and
`deriv (deriv g)` are uniformly bounded on `Set.Ioo (-ρ₀) ρ₀`. -/
def IsC2Bounded (ρ₀ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ Set.Ioo (-ρ₀) ρ₀,
    |g x| ≤ M ∧ |deriv g x| ≤ M ∧ |deriv (deriv g) x| ≤ M

theorem isC2Bounded_iff {ρ₀ : ℝ} {g : ℝ → ℝ} :
    IsC2Bounded ρ₀ g ↔
      ∃ M : ℝ, ∀ x ∈ Set.Ioo (-ρ₀) ρ₀,
        |g x| ≤ M ∧ |deriv g x| ≤ M ∧ |deriv (deriv g) x| ≤ M :=
  Iff.rfl

@[simp]
theorem isC2Bounded_zero (ρ₀ : ℝ) : IsC2Bounded ρ₀ 0 :=
  ⟨0, fun _ _ ↦ by simp⟩

@[simp]
theorem isC2Bounded_fun_zero (ρ₀ : ℝ) : IsC2Bounded ρ₀ (fun _ ↦ 0) :=
  isC2Bounded_zero ρ₀

/-- Negation preserves $C^2$-boundedness on `Set.Ioo (-ρ₀) ρ₀`. -/
theorem isC2Bounded_neg {ρ₀ : ℝ} {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g) :
    IsC2Bounded ρ₀ (fun x ↦ -g x) := by
  rcases hg with ⟨M, hM⟩
  refine ⟨M, fun x hx ↦ ?_⟩
  have h := hM x hx
  simpa only [deriv.fun_neg', abs_neg] using h

/-- Scalar multiplication preserves $C^2$-boundedness on `Set.Ioo (-ρ₀) ρ₀`. -/
theorem isC2Bounded_smul {ρ₀ : ℝ} {g : ℝ → ℝ} (c : ℝ) (hg : IsC2Bounded ρ₀ g) :
    IsC2Bounded ρ₀ (fun x ↦ c * g x) := by
  rcases hg with ⟨M, hM⟩
  refine ⟨|c| * M, fun x hx ↦ ?_⟩
  rcases hM x hx with ⟨h0, h1, h2⟩
  rw [deriv_const_mul_field' c, deriv_const_mul_field' c]
  refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg c),
    by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c),
    by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)⟩

/-- Addition preserves $C^2$-boundedness for `ContDiffOn ℝ 2` functions on `Set.Ioo (-ρ₀) ρ₀`. -/
theorem isC2Bounded_add {ρ₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo (-ρ₀) ρ₀))
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀))
    (hfb : IsC2Bounded ρ₀ f) (hgb : IsC2Bounded ρ₀ g) :
    IsC2Bounded ρ₀ (fun x ↦ f x + g x) := by
  rcases hfb with ⟨Mf, hMf⟩
  rcases hgb with ⟨Mg, hMg⟩
  refine ⟨Mf + Mg, fun x hx ↦ ?_⟩
  rcases hMf x hx with ⟨hf0, hf1, hf2⟩
  rcases hMg x hx with ⟨hg0, hg1, hg2⟩
  rw [deriv_add_on_open isOpen_Ioo hf hg hx, deriv_deriv_add_on_open isOpen_Ioo hf hg hx]
  exact ⟨(abs_add_le _ _).trans (add_le_add hf0 hg0),
    (abs_add_le _ _).trans (add_le_add hf1 hg1),
    (abs_add_le _ _).trans (add_le_add hf2 hg2)⟩

/-- Subtraction preserves $C^2$-boundedness for `ContDiffOn ℝ 2` functions on
`Set.Ioo (-ρ₀) ρ₀`. -/
theorem isC2Bounded_sub {ρ₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo (-ρ₀) ρ₀))
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀))
    (hfb : IsC2Bounded ρ₀ f) (hgb : IsC2Bounded ρ₀ g) :
    IsC2Bounded ρ₀ (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using isC2Bounded_add hf hg.neg hfb (isC2Bounded_neg hgb)

/-- Shrinking the symmetric interval radius preserves $C^2$-boundedness. -/
theorem isC2Bounded_mono {ρ₁ ρ₀ : ℝ} {g : ℝ → ℝ} (hρ : ρ₁ ≤ ρ₀) (hg : IsC2Bounded ρ₀ g) :
    IsC2Bounded ρ₁ g := by
  rcases hg with ⟨M, hM⟩
  exact ⟨M, fun x hx ↦ hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private lemma quadratic_pointwise_bounds {ρ₀ : ℝ} (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    |-(a / 2) * x ^ 2| ≤ |a| * max 1 (max ρ₀ (ρ₀ ^ 2 / 2)) ∧
      |deriv (fun t ↦ -(a / 2) * t ^ 2) x| ≤ |a| * max 1 (max ρ₀ (ρ₀ ^ 2 / 2)) ∧
      |deriv (deriv (fun t ↦ -(a / 2) * t ^ 2)) x| ≤ |a| * max 1 (max ρ₀ (ρ₀ ^ 2 / 2)) := by
  have hxabs : |x| ≤ ρ₀ := le_of_lt (abs_lt.2 hx)
  rw [deriv_deriv_quadratic, deriv_quadratic]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : |x| ^ 2 ≤ ρ₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hxabs 2
    have h0 : |-(a / 2) * x ^ 2| = |a| * (|x| ^ 2 / 2) := by
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      ring
    rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    exact le_trans (by linarith) (le_trans (le_max_right ρ₀ _) (le_max_right 1 _))
  · rw [abs_neg, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    exact le_trans hxabs (le_trans (le_max_left ρ₀ _) (le_max_right 1 _))
  · rw [abs_neg]
    simpa [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 (max ρ₀ (ρ₀ ^ 2 / 2)))
      (abs_nonneg a)

/-- Every centered quadratic $x \mapsto -(a / 2) x^2$ is $C^2$-bounded on `Set.Ioo (-ρ₀) ρ₀`. -/
theorem isC2Bounded_quadratic (ρ₀ a : ℝ) :
    IsC2Bounded ρ₀ (fun x ↦ -(a / 2) * x ^ 2) :=
  ⟨|a| * max 1 (max ρ₀ (ρ₀ ^ 2 / 2)), fun _ hx ↦ quadratic_pointwise_bounds a hx⟩

/-! ### Canonical $C^2$ norm on `Set.Ioo (-ρ₀) ρ₀` -/

/-- The canonical $C^2$ norm of `g : ℝ → ℝ` on `Set.Ioo (-ρ₀) ρ₀`, defined as the maximum of the
suprema of `|g|`, `|deriv g|`, and `|deriv (deriv g)|` over `Set.Ioo (-ρ₀) ρ₀`. -/
noncomputable def c2Norm (ρ₀ : ℝ) (g : ℝ → ℝ) : ℝ :=
  max (sSup ((fun x ↦ |g x|) '' Set.Ioo (-ρ₀) ρ₀))
    (max (sSup ((fun x ↦ |deriv g x|) '' Set.Ioo (-ρ₀) ρ₀))
      (sSup ((fun x ↦ |deriv (deriv g) x|) '' Set.Ioo (-ρ₀) ρ₀)))

theorem c2Norm_def (ρ₀ : ℝ) (g : ℝ → ℝ) :
    c2Norm ρ₀ g =
      max (sSup ((fun x ↦ |g x|) '' Set.Ioo (-ρ₀) ρ₀))
        (max (sSup ((fun x ↦ |deriv g x|) '' Set.Ioo (-ρ₀) ρ₀))
          (sSup ((fun x ↦ |deriv (deriv g) x|) '' Set.Ioo (-ρ₀) ρ₀))) := by
  rw [c2Norm]

private lemma bddAbove_abs_image {ρ₀ : ℝ} {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g) :
    BddAbove ((fun x ↦ |g x|) '' Set.Ioo (-ρ₀) ρ₀) :=
  let ⟨M, hM⟩ := hg; ⟨M, by rintro y ⟨x, hx, rfl⟩; exact (hM x hx).1⟩

private lemma bddAbove_abs_deriv_image {ρ₀ : ℝ} {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g) :
    BddAbove ((fun x ↦ |deriv g x|) '' Set.Ioo (-ρ₀) ρ₀) :=
  let ⟨M, hM⟩ := hg; ⟨M, by rintro y ⟨x, hx, rfl⟩; exact (hM x hx).2.1⟩

private lemma bddAbove_abs_deriv_deriv_image {ρ₀ : ℝ} {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g) :
    BddAbove ((fun x ↦ |deriv (deriv g) x|) '' Set.Ioo (-ρ₀) ρ₀) :=
  let ⟨M, hM⟩ := hg; ⟨M, by rintro y ⟨x, hx, rfl⟩; exact (hM x hx).2.2⟩

private lemma zero_mem_Ioo_neg_self {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    (0 : ℝ) ∈ Set.Ioo (-ρ₀) ρ₀ :=
  ⟨neg_lt_zero.mpr hρ₀, hρ₀⟩

/-- Pointwise bound on `|g x|` by `c2Norm ρ₀ g` for `x ∈ Set.Ioo (-ρ₀) ρ₀`. -/
theorem abs_le_c2Norm {ρ₀ : ℝ} {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g)
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    |g x| ≤ c2Norm ρ₀ g :=
  le_trans (le_csSup (bddAbove_abs_image hg) ⟨x, hx, rfl⟩) (le_max_left _ _)

/-- Pointwise bound on `|deriv g x|` by `c2Norm ρ₀ g` for `x ∈ Set.Ioo (-ρ₀) ρ₀`. -/
theorem abs_deriv_le_c2Norm {ρ₀ : ℝ} {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g)
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    |deriv g x| ≤ c2Norm ρ₀ g :=
  le_trans (le_csSup (bddAbove_abs_deriv_image hg) ⟨x, hx, rfl⟩)
    (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Pointwise bound on `|deriv (deriv g) x|` by `c2Norm ρ₀ g` for `x ∈ Set.Ioo (-ρ₀) ρ₀`. -/
theorem abs_deriv_deriv_le_c2Norm {ρ₀ : ℝ} {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g)
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    |deriv (deriv g) x| ≤ c2Norm ρ₀ g :=
  le_trans (le_csSup (bddAbove_abs_deriv_deriv_image hg) ⟨x, hx, rfl⟩)
    (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Nonnegativity of `c2Norm ρ₀ g` for `0 < ρ₀` and $C^2$-bounded `g`. -/
theorem c2Norm_nonneg {ρ₀ : ℝ} {g : ℝ → ℝ} (hρ₀ : 0 < ρ₀) (hg : IsC2Bounded ρ₀ g) :
    0 ≤ c2Norm ρ₀ g :=
  le_trans (abs_nonneg (g 0)) (abs_le_c2Norm hg (zero_mem_Ioo_neg_self hρ₀))

/-- Characterization of upper bounds on `c2Norm ρ₀ g` via uniform pointwise bounds on `g`,
`deriv g`, and `deriv (deriv g)`. -/
theorem c2Norm_le_iff {ρ₀ : ℝ} {g : ℝ → ℝ} (hρ₀ : 0 < ρ₀) (hg : IsC2Bounded ρ₀ g) {M : ℝ} :
    c2Norm ρ₀ g ≤ M ↔
      ∀ x ∈ Set.Ioo (-ρ₀) ρ₀, |g x| ≤ M ∧ |deriv g x| ≤ M ∧ |deriv (deriv g) x| ≤ M := by
  constructor
  · intro h x hx
    exact ⟨(abs_le_c2Norm hg hx).trans h,
      (abs_deriv_le_c2Norm hg hx).trans h,
      (abs_deriv_deriv_le_c2Norm hg hx).trans h⟩
  · intro h
    have hne : (Set.Ioo (-ρ₀) ρ₀).Nonempty := ⟨0, zero_mem_Ioo_neg_self hρ₀⟩
    rw [c2Norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · exact csSup_le (hne.image _) (by rintro y ⟨x, hx, rfl⟩; exact (h x hx).1)
    · exact csSup_le (hne.image _) (by rintro y ⟨x, hx, rfl⟩; exact (h x hx).2.1)
    · exact csSup_le (hne.image _) (by rintro y ⟨x, hx, rfl⟩; exact (h x hx).2.2)

/-- Upper bound on `c2Norm ρ₀ g` from uniform pointwise bounds on `g`, `deriv g`, and
`deriv (deriv g)`. -/
theorem c2Norm_le {ρ₀ : ℝ} {g : ℝ → ℝ} {M : ℝ} (hρ₀ : 0 < ρ₀)
    (h : ∀ x ∈ Set.Ioo (-ρ₀) ρ₀, |g x| ≤ M ∧ |deriv g x| ≤ M ∧ |deriv (deriv g) x| ≤ M) :
    c2Norm ρ₀ g ≤ M :=
  (c2Norm_le_iff hρ₀ ⟨M, h⟩).2 h

@[simp]
theorem c2Norm_zero {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : c2Norm ρ₀ 0 = 0 :=
  le_antisymm (c2Norm_le hρ₀ (fun _ _ ↦ by simp)) (c2Norm_nonneg hρ₀ (isC2Bounded_zero ρ₀))

@[simp]
theorem c2Norm_fun_zero {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : c2Norm ρ₀ (fun _ ↦ 0) = 0 :=
  c2Norm_zero hρ₀

@[simp]
theorem c2Norm_neg (ρ₀ : ℝ) (g : ℝ → ℝ) : c2Norm ρ₀ (fun x ↦ -g x) = c2Norm ρ₀ g := by
  simp only [c2Norm_def, deriv.fun_neg', abs_neg]

/-- Symmetry of the $C^2$ norm of a difference. -/
theorem c2Norm_sub_comm (ρ₀ : ℝ) (f g : ℝ → ℝ) :
    c2Norm ρ₀ (fun x ↦ f x - g x) = c2Norm ρ₀ (fun x ↦ g x - f x) := by
  have h : (fun x ↦ f x - g x) = fun x ↦ -(g x - f x) := by funext x; ring
  rw [h, c2Norm_neg]

/-- Subadditivity of `c2Norm` on $C^2$-bounded `ContDiffOn ℝ 2` functions. -/
theorem c2Norm_add_le {ρ₀ : ℝ} {f g : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContDiffOn ℝ 2 f (Set.Ioo (-ρ₀) ρ₀))
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀))
    (hfb : IsC2Bounded ρ₀ f) (hgb : IsC2Bounded ρ₀ g) :
    c2Norm ρ₀ (fun x ↦ f x + g x) ≤ c2Norm ρ₀ f + c2Norm ρ₀ g := by
  refine c2Norm_le hρ₀ fun x hx ↦ ?_
  rw [deriv_add_on_open isOpen_Ioo hf hg hx, deriv_deriv_add_on_open isOpen_Ioo hf hg hx]
  exact ⟨(abs_add_le _ _).trans (add_le_add (abs_le_c2Norm hfb hx) (abs_le_c2Norm hgb hx)),
    (abs_add_le _ _).trans (add_le_add (abs_deriv_le_c2Norm hfb hx) (abs_deriv_le_c2Norm hgb hx)),
    (abs_add_le _ _).trans
      (add_le_add (abs_deriv_deriv_le_c2Norm hfb hx) (abs_deriv_deriv_le_c2Norm hgb hx))⟩

/-- Norm of a difference bounded by the sum of the $C^2$ norms. -/
theorem c2Norm_sub_le {ρ₀ : ℝ} {f g : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContDiffOn ℝ 2 f (Set.Ioo (-ρ₀) ρ₀))
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀))
    (hfb : IsC2Bounded ρ₀ f) (hgb : IsC2Bounded ρ₀ g) :
    c2Norm ρ₀ (fun x ↦ f x - g x) ≤ c2Norm ρ₀ f + c2Norm ρ₀ g := by
  simpa only [sub_eq_add_neg, c2Norm_neg] using
    c2Norm_add_le hρ₀ hf hg.neg hfb (isC2Bounded_neg hgb)

/-- Triangle inequality for the $C^2$ norm distance on `Set.Ioo (-ρ₀) ρ₀`. -/
theorem c2Norm_sub_le_add {ρ₀ : ℝ} {f g h : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContDiffOn ℝ 2 f (Set.Ioo (-ρ₀) ρ₀))
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀))
    (hh : ContDiffOn ℝ 2 h (Set.Ioo (-ρ₀) ρ₀))
    (hfb : IsC2Bounded ρ₀ f) (hgb : IsC2Bounded ρ₀ g) (hhb : IsC2Bounded ρ₀ h) :
    c2Norm ρ₀ (fun x ↦ f x - h x) ≤
      c2Norm ρ₀ (fun x ↦ f x - g x) + c2Norm ρ₀ (fun x ↦ g x - h x) := by
  have hsplit : (fun x ↦ f x - h x) = fun x ↦ (f x - g x) + (g x - h x) := by funext x; ring
  rw [hsplit]
  exact c2Norm_add_le hρ₀ (hf.sub hg) (hg.sub hh)
    (isC2Bounded_sub hf hg hfb hgb) (isC2Bounded_sub hg hh hgb hhb)

/-- Positive homogeneity of `c2Norm` under scalar multiplication. -/
theorem c2Norm_const_mul {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (c : ℝ) {g : ℝ → ℝ} (hg : IsC2Bounded ρ₀ g) :
    c2Norm ρ₀ (fun x ↦ c * g x) = |c| * c2Norm ρ₀ g := by
  have hle : ∀ (a : ℝ) {u : ℝ → ℝ}, IsC2Bounded ρ₀ u →
      c2Norm ρ₀ (fun x ↦ a * u x) ≤ |a| * c2Norm ρ₀ u := by
    intro a u hu
    refine c2Norm_le hρ₀ fun x hx ↦ ?_
    rw [deriv_const_mul_field' a, deriv_const_mul_field' a]
    refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_c2Norm hu hx) (abs_nonneg a),
      by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_deriv_le_c2Norm hu hx) (abs_nonneg a),
      by rw [abs_mul]
         exact mul_le_mul_of_nonneg_left (abs_deriv_deriv_le_c2Norm hu hx) (abs_nonneg a)⟩
  apply le_antisymm (hle c hg)
  by_cases hc : c = 0
  · subst hc
    simp [hρ₀]
  · have hinv := hle c⁻¹ (isC2Bounded_smul c hg)
    have heq : (fun x ↦ c⁻¹ * (c * g x)) = g := by
      funext x
      field_simp [hc]
    rw [heq, abs_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (abs_nonneg c)
    have hca : |c| ≠ 0 := abs_ne_zero.mpr hc
    simpa [mul_assoc, mul_inv_cancel_left₀ hca] using hmul

/-- Monotonicity of `c2Norm` under shrinking the radius of the symmetric interval. -/
theorem c2Norm_mono {ρ₁ ρ₀ : ℝ} {g : ℝ → ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₀)
    (hg : IsC2Bounded ρ₀ g) :
    c2Norm ρ₁ g ≤ c2Norm ρ₀ g := by
  refine c2Norm_le hρ₁ fun x hx ↦ ?_
  have hx' : x ∈ Set.Ioo (-ρ₀) ρ₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨abs_le_c2Norm hg hx', abs_deriv_le_c2Norm hg hx', abs_deriv_deriv_le_c2Norm hg hx'⟩

/-- Upper bound on the $C^2$ norm of a centered quadratic $x \mapsto -(a/2) x^2$ on
`Set.Ioo (-ρ₀) ρ₀`. -/
theorem c2Norm_quadratic_le {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (a : ℝ) :
    c2Norm ρ₀ (fun x ↦ -(a / 2) * x ^ 2) ≤ |a| * max 1 (max ρ₀ (ρ₀ ^ 2 / 2)) :=
  c2Norm_le hρ₀ fun _ hx ↦ quadratic_pointwise_bounds a hx

/-- On an interval of radius `ρ₀ ≤ 1`, the $C^2$ norm of $x \mapsto -(a/2) x^2$ is at most `|a|`. -/
theorem c2Norm_quadratic_le_of_le_one {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) (a : ℝ) :
    c2Norm ρ₀ (fun x ↦ -(a / 2) * x ^ 2) ≤ |a| := by
  have hsq : ρ₀ ^ 2 / 2 ≤ 1 := by nlinarith
  have hmax : max 1 (max ρ₀ (ρ₀ ^ 2 / 2)) = 1 :=
    max_eq_left (max_le hρ₁ hsq)
  simpa [hmax] using c2Norm_quadratic_le hρ₀ a

/-- Two functions whose difference is $C^2$-bounded and has zero $C^2$ norm agree on
`Set.Ioo (-ρ₀) ρ₀`. -/
theorem eq_on_of_c2Norm_sub_eq_zero {ρ₀ : ℝ} {f g : ℝ → ℝ}
    (hfg : IsC2Bounded ρ₀ (fun x ↦ f x - g x))
    (hzero : c2Norm ρ₀ (fun x ↦ f x - g x) = 0) :
    ∀ x ∈ Set.Ioo (-ρ₀) ρ₀, f x = g x := by
  intro x hx
  have hle : |f x - g x| ≤ 0 := hzero ▸ abs_le_c2Norm hfg hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-! ### Mean-value and second-order Taylor bounds on `Set.Ioo (-ρ₀) ρ₀` -/

/-- First-order mean-value bound for the derivative: if `g` is $C^2$-bounded on `Set.Ioo (-ρ₀) ρ₀`
with `deriv g 0 = 0`, then `|deriv g x| ≤ c2Norm ρ₀ g * |x|`. -/
theorem abs_deriv_le_c2Norm_mul_abs {ρ₀ : ℝ} {g : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀)) (hgb : IsC2Bounded ρ₀ g)
    (hg'0 : deriv g 0 = 0) {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    |deriv g x| ≤ c2Norm ρ₀ g * |x| := by
  have hdiff : ∀ y ∈ Set.Ioo (-ρ₀) ρ₀, DifferentiableAt ℝ (deriv g) y :=
    fun y hy ↦ differentiableAt_deriv_of_contDiffOn_two isOpen_Ioo hg hy
  have hbd : ∀ y ∈ Set.Ioo (-ρ₀) ρ₀, ‖deriv (deriv g) y‖ ≤ c2Norm ρ₀ g :=
    fun y hy ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_deriv_le_c2Norm hgb hy
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (convex_Ioo (-ρ₀) ρ₀) (zero_mem_Ioo_neg_self hρ₀) hx
  simpa only [hg'0, sub_zero, Real.norm_eq_abs] using hmvt

private lemma le_half_c2Norm_mul_sq {ρ₀ : ℝ} {g : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀)) (hgb : IsC2Bounded ρ₀ g)
    (hg0 : g 0 = 0) (hg'0 : deriv g 0 = 0) {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    g x ≤ (1 / 2) * c2Norm ρ₀ g * x ^ 2 := by
  set M := c2Norm ρ₀ g
  let φ : ℝ → ℝ := fun t ↦ (1 / 2) * M * t ^ 2 - g t
  have hφ0 : φ 0 = 0 := by simp [φ, hg0]
  have hφ_cont : ContinuousOn φ (Set.Ioo (-ρ₀) ρ₀) :=
    (continuousOn_const.mul (continuousOn_pow 2)).sub hg.continuousOn
  have hφ_deriv : ∀ t ∈ Set.Ioo (-ρ₀) ρ₀, HasDerivAt φ (M * t - deriv g t) t := by
    intro t ht
    have hq : HasDerivAt (fun u : ℝ ↦ (1 / 2) * M * u ^ 2) ((1 / 2) * M * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul ((1 / 2) * M)
    have hq' : HasDerivAt (fun u : ℝ ↦ (1 / 2) * M * u ^ 2) (M * t) t := by
      convert hq using 1
      ring
    exact hq'.sub (differentiableAt_of_contDiffOn_two isOpen_Ioo hg ht).hasDerivAt
  rcases le_total 0 x with hx0 | hx0
  · have hsub : Set.Ico 0 ρ₀ ⊆ Set.Ioo (-ρ₀) ρ₀ :=
      fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    have hmono : MonotoneOn φ (Set.Ico 0 ρ₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 ρ₀) (hφ_cont.mono hsub) ?_ ?_
      · rw [interior_Ico]
        intro t ht
        exact (hφ_deriv t (hsub ⟨le_of_lt ht.1, ht.2⟩)).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro t ht
        have ht' : t ∈ Set.Ioo (-ρ₀) ρ₀ := hsub ⟨le_of_lt ht.1, ht.2⟩
        rw [(hφ_deriv t ht').deriv]
        have hbd := abs_deriv_le_c2Norm_mul_abs hρ₀ hg hgb hg'0 ht'
        rw [abs_of_pos ht.1] at hbd
        linarith [(abs_le.1 hbd).2]
    have hle := hmono ⟨le_rfl, hρ₀⟩ ⟨hx0, hx.2⟩ hx0
    rw [hφ0] at hle; dsimp only [φ] at hle; linarith
  · have hsub : Set.Ioc (-ρ₀) 0 ⊆ Set.Ioo (-ρ₀) ρ₀ :=
      fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    have hanti : AntitoneOn φ (Set.Ioc (-ρ₀) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc (-ρ₀) 0) (hφ_cont.mono hsub) ?_ ?_
      · rw [interior_Ioc]
        intro t ht
        exact (hφ_deriv t (hsub ⟨ht.1, le_of_lt ht.2⟩)).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro t ht
        have ht' : t ∈ Set.Ioo (-ρ₀) ρ₀ := hsub ⟨ht.1, le_of_lt ht.2⟩
        rw [(hφ_deriv t ht').deriv]
        have hbd := abs_deriv_le_c2Norm_mul_abs hρ₀ hg hgb hg'0 ht'
        rw [abs_of_neg ht.2] at hbd
        linarith [(abs_le.1 hbd).1]
    have hle := hanti ⟨hx.1, hx0⟩ ⟨neg_lt_zero.mpr hρ₀, le_rfl⟩ hx0
    rw [hφ0] at hle; dsimp only [φ] at hle; linarith

/-- Second-order Taylor bound on `Set.Ioo (-ρ₀) ρ₀`: if `g` is $C^2$-bounded on
`Set.Ioo (-ρ₀) ρ₀` with `g 0 = 0` and `deriv g 0 = 0`, then
`|g x| ≤ (1 / 2) * c2Norm ρ₀ g * |x| ^ 2`. -/
theorem abs_le_half_c2Norm_mul_sq {ρ₀ : ℝ} {g : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ρ₀) ρ₀)) (hgb : IsC2Bounded ρ₀ g)
    (hg0 : g 0 = 0) (hg'0 : deriv g 0 = 0) {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    |g x| ≤ (1 / 2) * c2Norm ρ₀ g * |x| ^ 2 := by
  rw [sq_abs]
  refine abs_le.2 ⟨?_, le_half_c2Norm_mul_sq hρ₀ hg hgb hg0 hg'0 hx⟩
  have hneg'0 : deriv (fun t ↦ -g t) 0 = 0 := by simp [deriv.fun_neg', hg'0]
  have hneg := le_half_c2Norm_mul_sq hρ₀ hg.neg (isC2Bounded_neg hgb) (by simp [hg0]) hneg'0 hx
  rw [c2Norm_neg] at hneg
  linarith

/-! ### Completeness under summable $C^2$ variation -/

private lemma c2Norm_sub_le_sum_range {ρ₀ : ℝ} {f : ℕ → ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ∀ k, ContDiffOn ℝ 2 (f k) (Set.Ioo (-ρ₀) ρ₀))
    (hfb : ∀ k, IsC2Bounded ρ₀ (f k)) (k n : ℕ) :
    c2Norm ρ₀ (fun x ↦ f (k + n) x - f k x) ≤
      ∑ j ∈ Finset.range n, c2Norm ρ₀ (fun x ↦ f (k + j + 1) x - f (k + j) x) := by
  induction n with
  | zero =>
    simp [hρ₀]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have htri := c2Norm_sub_le_add hρ₀ (hf (k + (n + 1))) (hf (k + n)) (hf k)
      (hfb (k + (n + 1))) (hfb (k + n)) (hfb k)
    have hidx : k + (n + 1) = k + n + 1 := by omega
    rw [hidx] at htri ⊢
    linarith

private lemma exists_uniform_limit_of_tail_bound {s : Set ℝ} {u : ℕ → ℝ → ℝ} {T : ℕ → ℝ}
    (hT_nonneg : ∀ k, 0 ≤ T k) (hT_zero : Tendsto T atTop (nhds 0))
    (hdiff : ∀ k m, k ≤ m → ∀ x ∈ s, |u m x - u k x| ≤ T k) :
    ∃ u_lim : ℝ → ℝ,
      (∀ x ∈ s, Tendsto (fun k ↦ u k x) atTop (nhds (u_lim x))) ∧
      TendstoUniformlyOn u u_lim atTop s ∧
      (∀ k, ∀ x ∈ s, |u_lim x - u k x| ≤ T k) := by
  have hcauchy : ∀ x ∈ s, CauchySeq (fun k ↦ u k x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    rcases Metric.tendsto_atTop.1 hT_zero δ hδ with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      have hTm : T m < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (hT_nonneg m)] using hN m hm
      exact (hdiff m n hmn x hx).trans_lt hTm
    · have hTn : T n < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (hT_nonneg n)] using hN n hn
      exact (hdiff n m hnm x hx).trans_lt hTn
  classical
  let u_lim : ℝ → ℝ := fun x ↦
    if hx : x ∈ s then (cauchySeq_tendsto_of_complete (hcauchy x hx)).choose else 0
  have hpt : ∀ x ∈ s, Tendsto (fun k ↦ u k x) atTop (nhds (u_lim x)) := by
    intro x hx
    simp only [u_lim, hx, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hcauchy x hx)).choose_spec
  have htail : ∀ k, ∀ x ∈ s, |u_lim x - u k x| ≤ T k := by
    intro k x hx
    have hlim : Tendsto (fun m ↦ |u m x - u k x|) atTop (nhds |u_lim x - u k x|) :=
      ((hpt x hx).sub_const (u k x)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    exact hdiff k m hm x hx
  have hunif : TendstoUniformlyOn u u_lim atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    rcases Metric.tendsto_atTop.1 hT_zero δ hδ with ⟨N, hN⟩
    filter_upwards [Filter.eventually_ge_atTop N] with k hk x hx
    have hTk : T k < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (hT_nonneg k)] using hN k hk
    rw [Real.dist_eq]
    exact (htail k x hx).trans_lt hTk
  exact ⟨u_lim, hpt, hunif, htail⟩

/-- Completeness of $C^2_b(I_{\rho_0})$ under summable consecutive $C^2$ variation: a sequence of
$C^2$-bounded `ContDiffOn ℝ 2` functions on `Set.Ioo (-ρ₀) ρ₀` whose consecutive differences have
summable $C^2$ norms converges in `c2Norm` (and pointwise together with its first two derivatives)
to a $C^2$-bounded `ContDiffOn ℝ 2` limit function satisfying the tail bound. -/
theorem exists_c2_limit_of_summable_variation {ρ₀ : ℝ} {f : ℕ → ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ∀ k, ContDiffOn ℝ 2 (f k) (Set.Ioo (-ρ₀) ρ₀))
    (hfb : ∀ k, IsC2Bounded ρ₀ (f k))
    (hsum : Summable (fun k ↦ c2Norm ρ₀ (fun x ↦ f (k + 1) x - f k x))) :
    ∃ f_inf : ℝ → ℝ,
      ContDiffOn ℝ 2 f_inf (Set.Ioo (-ρ₀) ρ₀) ∧
      IsC2Bounded ρ₀ f_inf ∧
      Tendsto (fun k ↦ c2Norm ρ₀ (fun x ↦ f k x - f_inf x)) atTop (nhds 0) ∧
      (∀ k, c2Norm ρ₀ (fun x ↦ f_inf x - f k x) ≤
        ∑' j, c2Norm ρ₀ (fun x ↦ f (k + j + 1) x - f (k + j) x)) ∧
      (∀ x ∈ Set.Ioo (-ρ₀) ρ₀, Tendsto (fun k ↦ f k x) atTop (nhds (f_inf x))) ∧
      (∀ x ∈ Set.Ioo (-ρ₀) ρ₀,
        Tendsto (fun k ↦ deriv (f k) x) atTop (nhds (deriv f_inf x))) ∧
      (∀ x ∈ Set.Ioo (-ρ₀) ρ₀,
        Tendsto (fun k ↦ deriv (deriv (f k)) x) atTop (nhds (deriv (deriv f_inf) x))) := by
  set s : Set ℝ := Set.Ioo (-ρ₀) ρ₀
  have hs : IsOpen s := isOpen_Ioo
  let ε : ℕ → ℝ := fun k ↦ c2Norm ρ₀ (fun x ↦ f (k + 1) x - f k x)
  have hε_nonneg : ∀ k, 0 ≤ ε k := fun k ↦
    c2Norm_nonneg hρ₀ (isC2Bounded_sub (hf (k + 1)) (hf k) (hfb (k + 1)) (hfb k))
  let T : ℕ → ℝ := fun k ↦ ∑' j, ε (k + j)
  have hT_nonneg : ∀ k, 0 ≤ T k := fun k ↦ tsum_nonneg (fun j ↦ hε_nonneg (k + j))
  have hT_zero : Tendsto T atTop (nhds 0) := by
    have hT_eq : T = fun k ↦ (∑' j, ε j) - ∑ j ∈ Finset.range k, ε j := by
      funext k
      have hsplit := hsum.sum_add_tsum_nat_add k
      have hcomm : (∑' j, ε (j + k)) = ∑' j, ε (k + j) :=
        tsum_congr fun j ↦ by rw [add_comm]
      linarith
    rw [hT_eq]
    have hsub : Tendsto (fun k ↦ (∑' j, ε j) - ∑ j ∈ Finset.range k, ε j) atTop
        (nhds ((∑' j, ε j) - ∑' j, ε j)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    simpa [sub_self] using hsub
  have hnorm_diff : ∀ k m, k ≤ m → c2Norm ρ₀ (fun x ↦ f m x - f k x) ≤ T k := by
    intro k m hkm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hshift : Summable (fun j ↦ ε (k + j)) := by
      have h := (summable_nat_add_iff k).2 hsum
      exact h.congr fun j ↦ by simp only [ε, add_comm j k]
    exact (c2Norm_sub_le_sum_range hρ₀ hf hfb k n).trans
      (hshift.sum_le_tsum (Finset.range n) fun j _ ↦ hε_nonneg (k + j))
  have hdiff₀ : ∀ k m, k ≤ m → ∀ x ∈ s, |f m x - f k x| ≤ T k := by
    intro k m hkm x hx
    exact (abs_le_c2Norm (isC2Bounded_sub (hf m) (hf k) (hfb m) (hfb k)) hx).trans
      (hnorm_diff k m hkm)
  have hdiff₁ : ∀ k m, k ≤ m → ∀ x ∈ s, |deriv (f m) x - deriv (f k) x| ≤ T k := by
    intro k m hkm x hx
    rw [← deriv_sub_on_open hs (hf m) (hf k) hx]
    exact (abs_deriv_le_c2Norm (isC2Bounded_sub (hf m) (hf k) (hfb m) (hfb k)) hx).trans
      (hnorm_diff k m hkm)
  have hdiff₂ : ∀ k m, k ≤ m → ∀ x ∈ s,
      |deriv (deriv (f m)) x - deriv (deriv (f k)) x| ≤ T k := by
    intro k m hkm x hx
    rw [← deriv_deriv_sub_on_open hs (hf m) (hf k) hx]
    exact (abs_deriv_deriv_le_c2Norm (isC2Bounded_sub (hf m) (hf k) (hfb m) (hfb k)) hx).trans
      (hnorm_diff k m hkm)
  obtain ⟨f_inf, hf₀_pt, _, hf₀_tail⟩ :=
    exists_uniform_limit_of_tail_bound hT_nonneg hT_zero hdiff₀
  obtain ⟨f₁, hf₁_pt, hf₁_unif, hf₁_tail⟩ :=
    exists_uniform_limit_of_tail_bound hT_nonneg hT_zero hdiff₁
  obtain ⟨f₂, hf₂_pt, hf₂_unif, hf₂_tail⟩ :=
    exists_uniform_limit_of_tail_bound hT_nonneg hT_zero hdiff₂
  have hderiv₁ : ∀ x ∈ s, HasDerivAt f_inf (f₁ x) x := fun x hx ↦
    hasDerivAt_of_tendstoUniformlyOn hs hf₁_unif
      (Eventually.of_forall fun k y hy ↦
        (differentiableAt_of_contDiffOn_two hs (hf k) hy).hasDerivAt)
      hf₀_pt hx
  have hderiv₁_eq : ∀ x ∈ s, deriv f_inf x = f₁ x := fun x hx ↦ (hderiv₁ x hx).deriv
  have hderiv₂_f₁ : ∀ x ∈ s, HasDerivAt f₁ (f₂ x) x := fun x hx ↦
    hasDerivAt_of_tendstoUniformlyOn hs hf₂_unif
      (Eventually.of_forall fun k y hy ↦
        (differentiableAt_deriv_of_contDiffOn_two hs (hf k) hy).hasDerivAt)
      hf₁_pt hx
  have hderiv₂ : ∀ x ∈ s, HasDerivAt (deriv f_inf) (f₂ x) x := by
    intro x hx
    refine (hderiv₂_f₁ x hx).congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hderiv₁_eq y hy
  have hderiv₂_eq : ∀ x ∈ s, deriv (deriv f_inf) x = f₂ x := fun x hx ↦ (hderiv₂ x hx).deriv
  have hf₂_cont : ContinuousOn f₂ s := by
    refine hf₂_unif.continuousOn (Eventually.of_forall fun k ↦ ?_).frequently
    have hk1 : ContDiffOn ℝ 1 (deriv (f k)) s := (hf k).deriv_of_isOpen hs (by norm_num)
    exact hk1.continuousOn_deriv_of_isOpen hs le_rfl
  have hf_inf_c2 : ContDiffOn ℝ 2 f_inf s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx ↦ (hderiv₁ x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx ↦ (hderiv₂ x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact hf₂_cont.congr hderiv₂_eq
  have htail_pointwise : ∀ k, ∀ x ∈ s,
      |f_inf x - f k x| ≤ T k ∧
      |deriv (fun y ↦ f_inf y - f k y) x| ≤ T k ∧
      |deriv (deriv (fun y ↦ f_inf y - f k y)) x| ≤ T k := by
    intro k x hx
    rw [deriv_sub_on_open hs hf_inf_c2 (hf k) hx,
      deriv_deriv_sub_on_open hs hf_inf_c2 (hf k) hx,
      hderiv₁_eq x hx, hderiv₂_eq x hx]
    exact ⟨hf₀_tail k x hx, hf₁_tail k x hx, hf₂_tail k x hx⟩
  have htail_norm : ∀ k, c2Norm ρ₀ (fun x ↦ f_inf x - f k x) ≤ T k :=
    fun k ↦ c2Norm_le hρ₀ (htail_pointwise k)
  have hf_inf_bdd : IsC2Bounded ρ₀ f_inf := by
    have heq : f_inf = fun x ↦ (f_inf x - f 0 x) + f 0 x := by funext x; ring
    rw [heq]
    exact isC2Bounded_add (hf_inf_c2.sub (hf 0)) (hf 0) ⟨T 0, htail_pointwise 0⟩ (hfb 0)
  have hc2_tendsto : Tendsto (fun k ↦ c2Norm ρ₀ (fun x ↦ f k x - f_inf x)) atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hT_zero
    · exact c2Norm_nonneg hρ₀ (isC2Bounded_sub (hf k) hf_inf_c2 (hfb k) hf_inf_bdd)
    · rw [c2Norm_sub_comm]
      exact htail_norm k
  refine ⟨f_inf, hf_inf_c2, hf_inf_bdd, hc2_tendsto, htail_norm, hf₀_pt,
    fun x hx ↦ by rw [hderiv₁_eq x hx]; exact hf₁_pt x hx,
    fun x hx ↦ by rw [hderiv₂_eq x hx]; exact hf₂_pt x hx⟩

end Papers.arxiv_2604_09872

end
