module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13033.Definitions
public import Papers.arxiv_2605_13033.SpecialSurfaces

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Counterexamples to the Literal Statements of Proposition 1.2, Theorem 1.4, and Corollary 1.5

Five explicit regular separable surfaces satisfying `Δ φ = Λ / 2` that refute the literal
classification statements of Rafael López, *"Separable surfaces that are critical points of the
Dirichlet energy"* (`arXiv:2605.13033`) on every nonempty open subrectangle:

1. `exists_counterexample_oblique_parabolic_cylinder`: `Λ = 1 ≠ 0`, `x + y - 2 √(2 z) = 0`
   (`φ(x, y) = (x + y)² / 8`), refuting literal Corollary 1.5 and Theorem 1.4 for `Λ ≠ 0`.
2. `exists_counterexample_m_eq_zero_quad`: `Λ = 0`, `cosh x + sin y - exp(-z) = 0`
   (`φ(x, y) = -log(cosh x + sin y)`), realizing the `m = 0` quadratic branch missed in Sec. 4.1.
3. `exists_counterexample_m_gt_zero_exp_opp`: `Λ = 0`, `-log x + log y + arsinh(tan z) = 0`
   (`φ(x, y) = arctan((x² - y²) / (2xy))`), realizing the `m > 0` opposite-exponential branch
   missed in Sec. 4.3.
4. `exists_counterexample_shifted_homothetical`: `Λ = 0`, `x + log(cos y) - log(z - 1) = 0`
   (`φ(x, y) = 1 + exp x * cos y`), a vertically shifted homothetical solution not of literal
   form `p(x) q(y)`.
5. `exists_counterexample_shifted_rotational_axis`: `Λ = 0`, `(x - 1)² + y² - exp z = 0`
   (`φ(x, y) = log((x - 1)² + y²)`), showing literal `\eqref{sol4}` centered at `(0, 0)` misses
   shifted rotational axes `(x₀, y₀) = (1, 0)`.

## Main declarations
- `Papers.arxiv_2605_13033.IsTranslationGraphOn`,
  `Papers.arxiv_2605_13033.IsHomotheticalGraphOn`,
  `Papers.arxiv_2605_13033.IsRotationalGraphOn`,
  `Papers.arxiv_2605_13033.IsCenteredRotationalGraphOn`,
  `Papers.arxiv_2605_13033.IsFirstIntegralTrigOn`,
  `Papers.arxiv_2605_13033.IsFirstIntegralHypOn`: transparent predicates for the literal
  surface families of Proposition 1.2 and first-integral systems `\eqref{ss1}` and `\eqref{ss2}`
  of Theorem 1.4.
- `Papers.arxiv_2605_13033.exists_counterexample_oblique_parabolic_cylinder`,
  `Papers.arxiv_2605_13033.exists_counterexample_m_eq_zero_quad`,
  `Papers.arxiv_2605_13033.exists_counterexample_m_gt_zero_exp_opp`,
  `Papers.arxiv_2605_13033.exists_counterexample_shifted_homothetical`,
  `Papers.arxiv_2605_13033.exists_counterexample_shifted_rotational_axis`: the five concrete
  counterexamples.

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Sections 1, 3, and 4:
  Proposition 1.2 (`\eqref{sol2}`, `\eqref{sol31}`, `\eqref{sol32}`, `\eqref{sol4}`),
  Theorem 1.4 (`\eqref{ss1}`, `\eqref{ss2}`), Corollary 1.5, and the gaps in Sections 3, 4.1,
  and 4.3.

## Formalization Notes
- Literal Corollary 1.5 and Theorem 1.4 miss non-horizontal-plane oblique parabolic cylinders
  for `Λ ≠ 0`, `m = 0` opposite-sign quadratic branches, `m > 0` exponential/trigonometric
  branches (`exp`-opp and vertically shifted homothetical), and general rotational axes
  `(x₀, y₀)`.
-/

public section

namespace Papers.arxiv_2605_13033

open Set Filter Topology
open scoped ContDiff

/-! ### Part 1: Predicates for literal Proposition 1.2 and Theorem 1.4 classes -/

section LiteralPredicates

/-- A graph `φ` has the additive translation form `F(x) + G(y)` of `\eqref{sol2}` on
`rect I₀ J₀`. -/
def IsTranslationGraphOn (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (I₀ J₀ : Set ℝ) : Prop :=
  ∃ F G : ℝ → ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) = F x + G y

/-- Unfolding identity for `IsTranslationGraphOn`. -/
theorem isTranslationGraphOn_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (I₀ J₀ : Set ℝ) :
    IsTranslationGraphOn φ I₀ J₀ ↔
      ∃ F G : ℝ → ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) = F x + G y := Iff.rfl

/-- Characterization of `IsTranslationGraphOn`. -/
@[simp, grind =] theorem isTranslationGraphOn_iff (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I₀ J₀ : Set ℝ) :
    IsTranslationGraphOn φ I₀ J₀ ↔
      ∃ F G : ℝ → ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) = F x + G y := Iff.rfl

/-- A graph `φ` has the multiplicative homothetical form `p(x) * q(y)` of `\eqref{sol31}` /
`\eqref{sol32}` on `rect I₀ J₀`. -/
def IsHomotheticalGraphOn (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (I₀ J₀ : Set ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) = p x * q y

/-- Unfolding identity for `IsHomotheticalGraphOn`. -/
theorem isHomotheticalGraphOn_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (I₀ J₀ : Set ℝ) :
    IsHomotheticalGraphOn φ I₀ J₀ ↔
      ∃ p q : ℝ → ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) = p x * q y := Iff.rfl

/-- Characterization of `IsHomotheticalGraphOn`. -/
@[simp, grind =] theorem isHomotheticalGraphOn_iff (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I₀ J₀ : Set ℝ) :
    IsHomotheticalGraphOn φ I₀ J₀ ↔
      ∃ p q : ℝ → ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) = p x * q y := Iff.rfl

/-- A graph `φ` has the general-axis rotational form `\eqref{sol4}` about some vertical axis
`(x₀, y₀)` on `rect I₀ J₀`. -/
def IsRotationalGraphOn (Λ : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (I₀ J₀ : Set ℝ) : Prop :=
  ∃ x₀ y₀ c₁ c₂ : ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀,
    φ (pt x y) = c₁ * Real.log ((x - x₀) ^ 2 + (y - y₀) ^ 2) +
      (Λ / 8) * ((x - x₀) ^ 2 + (y - y₀) ^ 2) + c₂

/-- Unfolding identity for `IsRotationalGraphOn`. -/
theorem isRotationalGraphOn_def (Λ : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (I₀ J₀ : Set ℝ) :
    IsRotationalGraphOn Λ φ I₀ J₀ ↔
      ∃ x₀ y₀ c₁ c₂ : ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀,
        φ (pt x y) = c₁ * Real.log ((x - x₀) ^ 2 + (y - y₀) ^ 2) +
          (Λ / 8) * ((x - x₀) ^ 2 + (y - y₀) ^ 2) + c₂ := Iff.rfl

/-- Characterization of `IsRotationalGraphOn`. -/
@[simp, grind =] theorem isRotationalGraphOn_iff (Λ : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I₀ J₀ : Set ℝ) :
    IsRotationalGraphOn Λ φ I₀ J₀ ↔
      ∃ x₀ y₀ c₁ c₂ : ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀,
        φ (pt x y) = c₁ * Real.log ((x - x₀) ^ 2 + (y - y₀) ^ 2) +
          (Λ / 8) * ((x - x₀) ^ 2 + (y - y₀) ^ 2) + c₂ := Iff.rfl

/-- A graph `φ` has the literal `z`-axis rotational form `\eqref{sol4}` centered at `(0, 0)` on
`rect I₀ J₀`. -/
def IsCenteredRotationalGraphOn (Λ : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I₀ J₀ : Set ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀,
    φ (pt x y) = c₁ * Real.log (x ^ 2 + y ^ 2) + (Λ / 8) * (x ^ 2 + y ^ 2) + c₂

/-- Unfolding identity for `IsCenteredRotationalGraphOn`. -/
theorem isCenteredRotationalGraphOn_def (Λ : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I₀ J₀ : Set ℝ) :
    IsCenteredRotationalGraphOn Λ φ I₀ J₀ ↔
      ∃ c₁ c₂ : ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀,
        φ (pt x y) = c₁ * Real.log (x ^ 2 + y ^ 2) + (Λ / 8) * (x ^ 2 + y ^ 2) + c₂ := Iff.rfl

/-- Characterization of `IsCenteredRotationalGraphOn`. -/
@[simp, grind =] theorem isCenteredRotationalGraphOn_iff (Λ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (I₀ J₀ : Set ℝ) :
    IsCenteredRotationalGraphOn Λ φ I₀ J₀ ↔
      ∃ c₁ c₂ : ℝ, ∀ x ∈ I₀, ∀ y ∈ J₀,
        φ (pt x y) = c₁ * Real.log (x ^ 2 + y ^ 2) + (Λ / 8) * (x ^ 2 + y ^ 2) + c₂ := Iff.rfl

/-- Centered rotational graphs are a special case (`(x₀, y₀) = (0, 0)`) of general-axis
rotational graphs. -/
theorem IsCenteredRotationalGraphOn.isRotationalGraphOn {Λ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {I₀ J₀ : Set ℝ}
    (h : IsCenteredRotationalGraphOn Λ φ I₀ J₀) : IsRotationalGraphOn Λ φ I₀ J₀ :=
  let ⟨c₁, c₂, hc⟩ := h
  ⟨0, 0, c₁, c₂, fun x hx y hy ↦ by simpa only [sub_zero] using hc x hx y hy⟩

/-- Literal trigonometric first-integral system `\eqref{ss1}` of Theorem 1.4 on `(I₀, J₀, K₀)`. -/
def IsFirstIntegralTrigOn (f g h : ℝ → ℝ) (I₀ J₀ K₀ : Set ℝ) : Prop :=
  ∃ r k c a d₁ d₂ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ c ≠ 0 ∧
    (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cos (k * f x - d₁) + a) ∧
    (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cos (k * g y - d₂) - a) ∧
    (∀ z ∈ K₀, deriv h z ^ 2 = c * (1 + Real.cos (k * h z + d₁ + d₂)))

/-- Unfolding identity for `IsFirstIntegralTrigOn`. -/
theorem isFirstIntegralTrigOn_def (f g h : ℝ → ℝ) (I₀ J₀ K₀ : Set ℝ) :
    IsFirstIntegralTrigOn f g h I₀ J₀ K₀ ↔
      ∃ r k c a d₁ d₂ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ c ≠ 0 ∧
        (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cos (k * f x - d₁) + a) ∧
        (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cos (k * g y - d₂) - a) ∧
        (∀ z ∈ K₀, deriv h z ^ 2 = c * (1 + Real.cos (k * h z + d₁ + d₂))) := Iff.rfl

/-- Characterization of `IsFirstIntegralTrigOn`. -/
@[simp, grind =] theorem isFirstIntegralTrigOn_iff (f g h : ℝ → ℝ) (I₀ J₀ K₀ : Set ℝ) :
    IsFirstIntegralTrigOn f g h I₀ J₀ K₀ ↔
      ∃ r k c a d₁ d₂ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ c ≠ 0 ∧
        (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cos (k * f x - d₁) + a) ∧
        (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cos (k * g y - d₂) - a) ∧
        (∀ z ∈ K₀, deriv h z ^ 2 = c * (1 + Real.cos (k * h z + d₁ + d₂))) := Iff.rfl

/-- Literal hyperbolic first-integral system `\eqref{ss2}` of Theorem 1.4 on `(I₀, J₀, K₀)`. -/
def IsFirstIntegralHypOn (f g h : ℝ → ℝ) (I₀ J₀ K₀ : Set ℝ) : Prop :=
  ∃ r k c a d₁ d₂ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ c ≠ 0 ∧
    (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cosh (k * f x - d₁) + a) ∧
    (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cosh (k * g y - d₂) - a) ∧
    (∀ z ∈ K₀, deriv h z ^ 2 = c * (1 + Real.cosh (k * h z + d₁ + d₂)))

/-- Unfolding identity for `IsFirstIntegralHypOn`. -/
theorem isFirstIntegralHypOn_def (f g h : ℝ → ℝ) (I₀ J₀ K₀ : Set ℝ) :
    IsFirstIntegralHypOn f g h I₀ J₀ K₀ ↔
      ∃ r k c a d₁ d₂ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ c ≠ 0 ∧
        (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cosh (k * f x - d₁) + a) ∧
        (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cosh (k * g y - d₂) - a) ∧
        (∀ z ∈ K₀, deriv h z ^ 2 = c * (1 + Real.cosh (k * h z + d₁ + d₂))) := Iff.rfl

/-- Characterization of `IsFirstIntegralHypOn`. -/
@[simp, grind =] theorem isFirstIntegralHypOn_iff (f g h : ℝ → ℝ) (I₀ J₀ K₀ : Set ℝ) :
    IsFirstIntegralHypOn f g h I₀ J₀ K₀ ↔
      ∃ r k c a d₁ d₂ : ℝ, r ≠ 0 ∧ k ≠ 0 ∧ c ≠ 0 ∧
        (∀ x ∈ I₀, deriv f x ^ 2 = r * Real.cosh (k * f x - d₁) + a) ∧
        (∀ y ∈ J₀, deriv g y ^ 2 = r * Real.cosh (k * g y - d₂) - a) ∧
        (∀ z ∈ K₀, deriv h z ^ 2 = c * (1 + Real.cosh (k * h z + d₁ + d₂))) := Iff.rfl

end LiteralPredicates

/-! ### Part 2: Private open-interval, graph-class, and ODE refutation helpers -/

section PrivateHelpers

private lemma exists_Icc_subset_of_isOpen {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ s := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨x - δ / 2, x + δ / 2, by linarith, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma exists_two_lt_of_isOpen {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ < x₂ := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hs hne
  exact ⟨a, hsub ⟨le_rfl, hab.le⟩, b, hsub ⟨hab.le, le_rfl⟩, hab⟩

private lemma exists_Ioo_subset_disjoint_pt {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty)
    (c : ℝ) : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ s ∧ c ∉ Set.Ioo a b := by
  obtain ⟨a₀, b₀, hab, hsub⟩ := exists_Icc_subset_of_isOpen hs hne
  let m := (a₀ + b₀) / 2
  rcases le_or_gt c m with hc | hc
  · refine ⟨m, b₀, by dsimp only [m]; linarith,
      fun y hy ↦ hsub ⟨by dsimp only [m] at hy; linarith [hy.1], hy.2.le⟩,
      fun hc' ↦ by linarith [hc'.1]⟩
  · refine ⟨a₀, m, by dsimp only [m]; linarith,
      fun y hy ↦ hsub ⟨hy.1.le, by dsimp only [m] at hy; linarith [hy.2]⟩,
      fun hc' ↦ by linarith [hc'.2]⟩

private lemma exists_mem_ne_two_of_isOpen {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty)
    (c₁ c₂ : ℝ) : ∃ y ∈ s, y ≠ c₁ ∧ y ≠ c₂ := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hs hne
  let m := (a + b) / 2
  have ha : a ∈ s := hsub ⟨le_rfl, hab.le⟩
  have hm : m ∈ s := hsub ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hb : b ∈ s := hsub ⟨hab.le, le_rfl⟩
  by_contra hnone; push Not at hnone
  have h1 : a = c₁ ∨ a = c₂ := if h : a = c₁ then Or.inl h else Or.inr (hnone a ha h)
  have h2 : m = c₁ ∨ m = c₂ := if h : m = c₁ then Or.inl h else Or.inr (hnone m hm h)
  have h3 : b = c₁ ∨ b = c₂ := if h : b = c₁ then Or.inl h else Or.inr (hnone b hb h)
  rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2' <;> rcases h3 with h3' | h3' <;>
    linarith [show m = (a + b) / 2 from rfl]

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
  (((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ sq t)).congr_deriv (by simp; ring)

private lemma hasDerivAt_sq_sub (x c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (x - c)) x := by
  have hc := (hasDerivAt_sq (x - c)).comp x ((hasDerivAt_id x).sub_const c)
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_const_mul_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma hasDerivAt_neg_mul_sub (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -t * (t - x₀)) (-2 * x + x₀) x :=
  ((((hasDerivAt_sq x).fun_neg.fun_add
    (hasDerivAt_const_mul_id x₀ x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring))

private lemma hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t) ((f' * g x - f x * g') / g x ^ 2) x :=
  hf.div hg hg0

private lemma hasDerivAt_arctan_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ Real.arctan (g t)) ((1 + g x ^ 2)⁻¹ * g') x :=
  ((Real.hasDerivAt_arctan (g x)).comp x hg).congr_deriv (by simp [one_div])

private lemma not_isTranslationGraphOn_of_four_points {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I₀ J₀ : Set ℝ} {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ I₀) (hx₂ : x₂ ∈ I₀)
    (hy₁ : y₁ ∈ J₀) (hy₂ : y₂ ∈ J₀)
    (hne : φ (pt x₁ y₁) + φ (pt x₂ y₂) ≠ φ (pt x₁ y₂) + φ (pt x₂ y₁)) :
    ¬ IsTranslationGraphOn φ I₀ J₀ := by
  rintro ⟨F, G, hFG⟩; apply hne
  rw [hFG x₁ hx₁ y₁ hy₁, hFG x₂ hx₂ y₂ hy₂, hFG x₁ hx₁ y₂ hy₂, hFG x₂ hx₂ y₁ hy₁]; ring

private lemma deriv_pdY_eq_zero_of_isTranslationGraphOn {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀)
    (hcdY : ∀ x ∈ I₀, ∀ y ∈ J₀, HasDerivAt (fun s ↦ φ (pt x s)) (pdY φ x y) y)
    (ht : IsTranslationGraphOn φ I₀ J₀) {x y : ℝ} (hx : x ∈ I₀) (hy : y ∈ J₀) :
    deriv (fun t ↦ pdY φ t y) x = 0 := by
  obtain ⟨F, G, hFG⟩ := ht
  have hconst : ∀ t ∈ I₀, pdY φ t y = pdY φ x y := fun t ht' ↦ by
    have hloc : (fun s ↦ φ (pt t s) - φ (pt x s)) =ᶠ[𝓝 y] fun _ ↦ F t - F x := by
      filter_upwards [hJ₀.mem_nhds hy] with s hs; simp [hFG t ht' s hs, hFG x hx s hs]
    have hd := (hcdY t ht' y hy).fun_sub (hcdY x hx y hy)
    have h0 : pdY φ t y - pdY φ x y = 0 := by rw [← hd.deriv, hloc.deriv_eq, deriv_const']
    linarith
  have hev : (fun t ↦ pdY φ t y) =ᶠ[𝓝 x] fun _ ↦ pdY φ x y :=
    eventually_of_mem (hI₀.mem_nhds hx) hconst
  rw [hev.deriv_eq, deriv_const']

private lemma deriv_pdX_eq_zero_of_isTranslationGraphOn {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀)
    (hcdX : ∀ x ∈ I₀, ∀ y ∈ J₀, HasDerivAt (fun t ↦ φ (pt t y)) (pdX φ x y) x)
    (ht : IsTranslationGraphOn φ I₀ J₀) {x y : ℝ} (hx : x ∈ I₀) (hy : y ∈ J₀) :
    deriv (fun s ↦ pdX φ x s) y = 0 := by
  obtain ⟨F, G, hFG⟩ := ht
  have hconst : ∀ s ∈ J₀, pdX φ x s = pdX φ x y := fun s hs' ↦ by
    have hloc : (fun t ↦ φ (pt t s) - φ (pt t y)) =ᶠ[𝓝 x] fun _ ↦ G s - G y := by
      filter_upwards [hI₀.mem_nhds hx] with t ht'; simp [hFG t ht' s hs', hFG t ht' y hy]
    have hd := (hcdX x hx s hs').fun_sub (hcdX x hx y hy)
    have h0 : pdX φ x s - pdX φ x y = 0 := by rw [← hd.deriv, hloc.deriv_eq, deriv_const']
    linarith
  have hev : (fun s ↦ pdX φ x s) =ᶠ[𝓝 y] fun _ ↦ pdX φ x y :=
    eventually_of_mem (hJ₀.mem_nhds hy) hconst
  rw [hev.deriv_eq, deriv_const']

private lemma not_isHomotheticalGraphOn_of_four_points {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I₀ J₀ : Set ℝ} {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ I₀) (hx₂ : x₂ ∈ I₀)
    (hy₁ : y₁ ∈ J₀) (hy₂ : y₂ ∈ J₀)
    (hne : φ (pt x₁ y₁) * φ (pt x₂ y₂) ≠ φ (pt x₁ y₂) * φ (pt x₂ y₁)) :
    ¬ IsHomotheticalGraphOn φ I₀ J₀ := by
  rintro ⟨p, q, hpq⟩; apply hne
  rw [hpq x₁ hx₁ y₁ hy₁, hpq x₂ hx₂ y₂ hy₂, hpq x₁ hx₁ y₂ hy₂, hpq x₂ hx₂ y₁ hy₁]; ring

private lemma homothetical_pdX_relations {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {I₀ J₀ : Set ℝ}
    (hI₀ : IsOpen I₀)
    (hcdX : ∀ x ∈ I₀, ∀ y ∈ J₀, HasDerivAt (fun t ↦ φ (pt t y)) (pdX φ x y) x)
    (hcdXX : ∀ x ∈ I₀, ∀ y ∈ J₀, HasDerivAt (fun t ↦ pdX φ t y) (pdXX φ x y) x)
    (hne : ∀ x ∈ I₀, ∀ y ∈ J₀, pdX φ x y ≠ 0)
    (hh : IsHomotheticalGraphOn φ I₀ J₀)
    {x : ℝ} (hx : x ∈ I₀) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ J₀) (hy₂ : y₂ ∈ J₀) :
    φ (pt x y₁) * pdX φ x y₂ = φ (pt x y₂) * pdX φ x y₁ ∧
      pdXX φ x y₁ * pdX φ x y₂ = pdXX φ x y₂ * pdX φ x y₁ := by
  obtain ⟨p, q, hpq⟩ := hh
  have hq₂ : q y₂ ≠ 0 := fun h0 ↦ by
    have hloc : (fun t ↦ φ (pt t y₂)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hI₀.mem_nhds hx] with t ht; rw [hpq t ht y₂ hy₂, h0, mul_zero]
    exact hne x hx y₂ hy₂ (by rw [← (hcdX x hx y₂ hy₂).deriv, hloc.deriv_eq, deriv_const'])
  let c : ℝ := q y₁ / q y₂
  have hscale_φ : ∀ t ∈ I₀, φ (pt t y₁) = c * φ (pt t y₂) := fun t ht ↦ by
    rw [hpq t ht y₁ hy₁, hpq t ht y₂ hy₂]; dsimp only [c]; field_simp [hq₂]
  have hscale_X : ∀ t ∈ I₀, pdX φ t y₁ = c * pdX φ t y₂ := fun t ht ↦ by
    have hev : (fun s ↦ φ (pt s y₁)) =ᶠ[𝓝 t] fun s ↦ c * φ (pt s y₂) :=
      eventually_of_mem (hI₀.mem_nhds ht) hscale_φ
    rw [← (hcdX t ht y₁ hy₁).deriv, hev.deriv_eq, ((hcdX t ht y₂ hy₂).const_mul c).deriv]
  have hscale_XX : pdXX φ x y₁ = c * pdXX φ x y₂ := by
    have hev : (fun t ↦ pdX φ t y₁) =ᶠ[𝓝 x] fun t ↦ c * pdX φ t y₂ :=
      eventually_of_mem (hI₀.mem_nhds hx) hscale_X
    rw [← (hcdXX x hx y₁ hy₁).deriv, hev.deriv_eq, ((hcdXX x hx y₂ hy₂).const_mul c).deriv]
  exact ⟨by rw [hscale_φ x hx, hscale_X x hx]; ring, by rw [hscale_XX, hscale_X x hx]; ring⟩

private lemma rotational_angular_eq {Λ : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {I₀ J₀ : Set ℝ}
    (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀) {x₀ y₀ c₁ c₂ : ℝ}
    (hrot : ∀ x ∈ I₀, ∀ y ∈ J₀,
      φ (pt x y) = c₁ * Real.log ((x - x₀) ^ 2 + (y - y₀) ^ 2) +
        (Λ / 8) * ((x - x₀) ^ 2 + (y - y₀) ^ 2) + c₂)
    {x y : ℝ} (hx : x ∈ I₀) (hy : y ∈ J₀) (hxne : x ≠ x₀) (hyne : y ≠ y₀) :
    (y - y₀) * pdX φ x y = (x - x₀) * pdY φ x y := by
  have hposX : 0 < (x - x₀) ^ 2 + (y - y₀) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hyne))
  have hposY : 0 < (x - x₀) ^ 2 + (y - y₀) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)) (sq_nonneg _)
  have hqx : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ 2 + (y - y₀) ^ 2) (2 * (x - x₀)) x :=
    (hasDerivAt_sq_sub x x₀).add_const ((y - y₀) ^ 2)
  have hqy : HasDerivAt (fun s : ℝ ↦ (x - x₀) ^ 2 + (s - y₀) ^ 2) (2 * (y - y₀)) y :=
    (hasDerivAt_sq_sub y y₀).const_add ((x - x₀) ^ 2)
  have hdx := ((((hqx.log hposX.ne').const_mul c₁).fun_add (hqx.const_mul (Λ / 8))).add_const c₂)
  have hdy := ((((hqy.log hposY.ne').const_mul c₁).fun_add (hqy.const_mul (Λ / 8))).add_const c₂)
  have hevX : (fun t ↦ φ (pt t y)) =ᶠ[𝓝 x] _ :=
    eventually_of_mem (hI₀.mem_nhds hx) fun t ht ↦ hrot t ht y hy
  have hevY : (fun s ↦ φ (pt x s)) =ᶠ[𝓝 y] _ :=
    eventually_of_mem (hJ₀.mem_nhds hy) fun s hs ↦ hrot x hx s hs
  rw [pdX_def, hevX.deriv_eq, hdx.deriv, pdY_def, hevY.deriv_eq, hdy.deriv]
  ring

private lemma eq_deriv_on_Ioo {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (heq : ∀ u ∈ Set.Ioo a b, f u = g u)
    (hf : ∀ u ∈ Set.Ioo a b, HasDerivAt f (f' u) u)
    (hg : ∀ u ∈ Set.Ioo a b, HasDerivAt g (g' u) u) :
    ∀ u ∈ Set.Ioo a b, f' u = g' u := fun u hu ↦ by
  have hev : f =ᶠ[𝓝 u] g := eventually_of_mem (isOpen_Ioo.mem_nhds hu) heq
  rw [← (hf u hu).deriv, hev.deriv_eq, (hg u hu).deriv]

private lemma hasDerivAt_cos_affine (k d u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (k * t - d)) (-Real.sin (k * u - d) * k) u :=
  ((((hasDerivAt_id u).const_mul k).sub_const d).cos).congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_sin_affine (k d u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (k * t - d)) (Real.cos (k * u - d) * k) u :=
  ((((hasDerivAt_id u).const_mul k).sub_const d).sin).congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_cosh_affine (k d u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (k * t - d)) (Real.sinh (k * u - d) * k) u :=
  ((((hasDerivAt_id u).const_mul k).sub_const d).cosh).congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_sinh_affine (k d u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (k * t - d)) (Real.cosh (k * u - d) * k) u :=
  ((((hasDerivAt_id u).const_mul k).sub_const d).sinh).congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_exp_two_mul (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * u)) u :=
  (((hasDerivAt_id u).const_mul 2).exp).congr_deriv (by simp only [id_eq]; ring)

private lemma false_of_sin_eq_zero_on_Ioo {a b k d : ℝ} (hab : a < b) (hk : k ≠ 0)
    (hsin : ∀ u ∈ Set.Ioo a b, Real.sin (k * u - d) = 0) : False := by
  let u := (a + b) / 2
  have hu : u ∈ Set.Ioo a b := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hcos : Real.cos (k * u - d) = 0 := by
    have h0 := eq_deriv_on_Ioo hsin (fun t _ ↦ hasDerivAt_sin_affine k d t)
      (fun _ _ ↦ hasDerivAt_const _ (0 : ℝ)) u hu
    exact (mul_eq_zero.mp h0).resolve_right hk
  have hid := Real.sin_sq_add_cos_sq (k * u - d)
  rw [hsin u hu, hcos] at hid; norm_num at hid

private lemma false_of_sinh_eq_zero_on_Ioo {a b k d : ℝ} (hab : a < b) (hk : k ≠ 0)
    (hsinh : ∀ u ∈ Set.Ioo a b, Real.sinh (k * u - d) = 0) : False := by
  let u := (a + b) / 2
  have hu : u ∈ Set.Ioo a b := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hcosh : Real.cosh (k * u - d) = 0 := by
    have h0 := eq_deriv_on_Ioo hsinh (fun t _ ↦ hasDerivAt_sinh_affine k d t)
      (fun _ _ ↦ hasDerivAt_const _ (0 : ℝ)) u hu
    exact (mul_eq_zero.mp h0).resolve_right hk
  linarith [Real.cosh_pos (k * u - d)]

private lemma not_quad_eq_trig_on_Ioo {a b p₂ p₁ p₀ r k a₀ d : ℝ} (hab : a < b)
    (hr : r ≠ 0) (hk : k ≠ 0)
    (h : ∀ u ∈ Set.Ioo a b, p₂ * u ^ 2 + p₁ * u + p₀ = r * Real.cos (k * u - d) + a₀) :
    False := by
  have h1 : ∀ u ∈ Set.Ioo a b, 2 * p₂ * u + p₁ = -r * k * Real.sin (k * u - d) := fun u hu ↦ by
    have hd := eq_deriv_on_Ioo h
      (fun t _ ↦ (((hasDerivAt_sq t).const_mul p₂).add ((hasDerivAt_id t).const_mul p₁)).add_const
        p₀)
      (fun t _ ↦ ((hasDerivAt_cos_affine k d t).const_mul r).add_const a₀) u hu
    linarith
  have h2 : ∀ u ∈ Set.Ioo a b, 2 * p₂ = -r * k ^ 2 * Real.cos (k * u - d) := fun u hu ↦ by
    have hd := eq_deriv_on_Ioo h1
      (fun t _ ↦ ((hasDerivAt_id t).const_mul (2 * p₂)).add_const p₁)
      (fun t _ ↦ (hasDerivAt_sin_affine k d t).const_mul (-r * k)) u hu
    linarith
  have h3 : ∀ u ∈ Set.Ioo a b, (0 : ℝ) = r * k ^ 3 * Real.sin (k * u - d) := fun u hu ↦ by
    have hd := eq_deriv_on_Ioo h2 (fun _ _ ↦ hasDerivAt_const _ (2 * p₂))
      (fun t _ ↦ (hasDerivAt_cos_affine k d t).const_mul (-r * k ^ 2)) u hu
    linarith
  exact false_of_sin_eq_zero_on_Ioo hab hk fun u hu ↦
    (mul_eq_zero.mp (show (r * k ^ 3) * Real.sin (k * u - d) = 0 by
      linarith [h3 u hu])).resolve_left (mul_ne_zero hr (pow_ne_zero 3 hk))

private lemma not_quad_eq_hyp_on_Ioo {a b p₂ p₁ p₀ r k a₀ d : ℝ} (hab : a < b)
    (hr : r ≠ 0) (hk : k ≠ 0)
    (h : ∀ u ∈ Set.Ioo a b, p₂ * u ^ 2 + p₁ * u + p₀ = r * Real.cosh (k * u - d) + a₀) :
    False := by
  have h1 : ∀ u ∈ Set.Ioo a b, 2 * p₂ * u + p₁ = r * k * Real.sinh (k * u - d) := fun u hu ↦ by
    have hd := eq_deriv_on_Ioo h
      (fun t _ ↦ (((hasDerivAt_sq t).const_mul p₂).add ((hasDerivAt_id t).const_mul p₁)).add_const
        p₀)
      (fun t _ ↦ ((hasDerivAt_cosh_affine k d t).const_mul r).add_const a₀) u hu
    linarith
  have h2 : ∀ u ∈ Set.Ioo a b, 2 * p₂ = r * k ^ 2 * Real.cosh (k * u - d) := fun u hu ↦ by
    have hd := eq_deriv_on_Ioo h1
      (fun t _ ↦ ((hasDerivAt_id t).const_mul (2 * p₂)).add_const p₁)
      (fun t _ ↦ (hasDerivAt_sinh_affine k d t).const_mul (r * k)) u hu
    linarith
  have h3 : ∀ u ∈ Set.Ioo a b, (0 : ℝ) = r * k ^ 3 * Real.sinh (k * u - d) := fun u hu ↦ by
    have hd := eq_deriv_on_Ioo h2 (fun _ _ ↦ hasDerivAt_const _ (2 * p₂))
      (fun t _ ↦ (hasDerivAt_cosh_affine k d t).const_mul (r * k ^ 2)) u hu
    linarith
  exact false_of_sinh_eq_zero_on_Ioo hab hk fun u hu ↦
    (mul_eq_zero.mp (show (r * k ^ 3) * Real.sinh (k * u - d) = 0 by
      linarith [h3 u hu])).resolve_left (mul_ne_zero hr (pow_ne_zero 3 hk))

private lemma not_exp_two_mul_eq_trig_on_Ioo {a b r k a₀ d : ℝ} (hab : a < b)
    (h : ∀ u ∈ Set.Ioo a b, Real.exp (2 * u) = r * Real.cos (k * u - d) + a₀) : False := by
  have h1 : ∀ u ∈ Set.Ioo a b, 2 * Real.exp (2 * u) = -r * k * Real.sin (k * u - d) :=
    fun u hu ↦ by
      have hd := eq_deriv_on_Ioo h (fun t _ ↦ hasDerivAt_exp_two_mul t)
        (fun t _ ↦ ((hasDerivAt_cos_affine k d t).const_mul r).add_const a₀) u hu
      linarith
  have h2 : ∀ u ∈ Set.Ioo a b, 4 * Real.exp (2 * u) = -r * k ^ 2 * Real.cos (k * u - d) :=
    fun u hu ↦ by
      have hd := eq_deriv_on_Ioo h1 (fun t _ ↦ (hasDerivAt_exp_two_mul t).const_mul 2)
        (fun t _ ↦ (hasDerivAt_sin_affine k d t).const_mul (-r * k)) u hu
      linarith
  let u := (a + b) / 2
  have hu : u ∈ Set.Ioo a b := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have h3 := eq_deriv_on_Ioo h2 (fun t _ ↦ (hasDerivAt_exp_two_mul t).const_mul 4)
    (fun t _ ↦ (hasDerivAt_cos_affine k d t).const_mul (-r * k ^ 2)) u hu
  have h1u := h1 u hu
  have hvanish : (8 + 2 * k ^ 2) * Real.exp (2 * u) = 0 := by nlinarith
  linarith [mul_pos (by positivity : (0 : ℝ) < 8 + 2 * k ^ 2) (Real.exp_pos (2 * u))]

private lemma not_exp_two_mul_eq_hyp_on_Ioo {a b r k a₀ d : ℝ} (hab : a < b) (hr : r ≠ 0)
    (h : ∀ u ∈ Set.Ioo a b, Real.exp (2 * u) = r * Real.cosh (k * u - d) + a₀) : False := by
  have h1 : ∀ u ∈ Set.Ioo a b, 2 * Real.exp (2 * u) = r * k * Real.sinh (k * u - d) :=
    fun u hu ↦ by
      have hd := eq_deriv_on_Ioo h (fun t _ ↦ hasDerivAt_exp_two_mul t)
        (fun t _ ↦ ((hasDerivAt_cosh_affine k d t).const_mul r).add_const a₀) u hu
      linarith
  have h2 : ∀ u ∈ Set.Ioo a b, 4 * Real.exp (2 * u) = r * k ^ 2 * Real.cosh (k * u - d) :=
    fun u hu ↦ by
      have hd := eq_deriv_on_Ioo h1 (fun t _ ↦ (hasDerivAt_exp_two_mul t).const_mul 2)
        (fun t _ ↦ (hasDerivAt_sinh_affine k d t).const_mul (r * k)) u hu
      linarith
  let u := (a + b) / 2
  have hu : u ∈ Set.Ioo a b := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have h3 := eq_deriv_on_Ioo h2 (fun t _ ↦ (hasDerivAt_exp_two_mul t).const_mul 4)
    (fun t _ ↦ (hasDerivAt_cosh_affine k d t).const_mul (r * k ^ 2)) u hu
  have h1u := h1 u hu; have h2u := h2 u hu
  have hk2 : (k ^ 2 - 4) * Real.exp (2 * u) = 0 := by nlinarith
  have hk_sq : k ^ 2 = 4 := by
    have := (mul_eq_zero.mp hk2).resolve_right (Real.exp_pos (2 * u)).ne'; linarith
  have hch : r * Real.cosh (k * u - d) = Real.exp (2 * u) := by
    have : 4 * (r * Real.cosh (k * u - d) - Real.exp (2 * u)) = 0 := by nlinarith [hk_sq]
    linarith
  have hsh : r * (k * Real.sinh (k * u - d)) = 2 * Real.exp (2 * u) := by linarith
  rcases mul_eq_zero.mp (show (k - 2) * (k + 2) = 0 by linarith) with hk2' | hk2'
  · have hk_val : k = 2 := by linarith
    subst hk_val
    have h0 := (mul_eq_zero.mp (by linarith :
      r * (Real.cosh (2 * u - d) - Real.sinh (2 * u - d)) = 0)).resolve_left hr
    rw [Real.cosh_sub_sinh] at h0; exact (Real.exp_pos (-(2 * u - d))).ne' h0
  · have hk_val : k = -2 := by linarith
    subst hk_val
    have h0 := (mul_eq_zero.mp (by linarith :
      r * (Real.cosh ((-2) * u - d) + Real.sinh ((-2) * u - d)) = 0)).resolve_left hr
    rw [Real.cosh_add_sinh] at h0; exact (Real.exp_pos ((-2) * u - d)).ne' h0

private lemma not_id_firstIntegral {g h : ℝ → ℝ} {I₀ J₀ K₀ : Set ℝ}
    (hI₀ : IsOpen I₀) (hI₀ne : I₀.Nonempty) :
    ¬ IsFirstIntegralTrigOn (fun x ↦ x) g h I₀ J₀ K₀ ∧
      ¬ IsFirstIntegralHypOn (fun x ↦ x) g h I₀ J₀ K₀ := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hI₀ hI₀ne
  refine ⟨?_, ?_⟩
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    exact not_quad_eq_trig_on_Ioo (p₂ := 0) (p₁ := 0) (p₀ := 1) hab hr hk fun u hu ↦ by
      have hfu := hf u (hsub ⟨hu.1.le, hu.2.le⟩); simpa using hfu
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    exact not_quad_eq_hyp_on_Ioo (p₂ := 0) (p₁ := 0) (p₀ := 1) hab hr hk fun u hu ↦ by
      have hfu := hf u (hsub ⟨hu.1.le, hu.2.le⟩); simpa using hfu

end PrivateHelpers

/-! ### Part 3: Five concrete counterexamples -/

section Counterexamples

/-- **Counterexample 1 (oblique parabolic cylinder, `Λ = 1 ≠ 0`)**:
`f(x) = x`, `g(y) = y`, `h(z) = -2 √(2 z)` on `(0, ∞) × (0, ∞) × (0, ∞)` defines a regular
separable graph `φ(x, y) = (x + y)² / 8` satisfying `Δ φ = 1 / 2` that refutes literal
Proposition 1.2, Theorem 1.4, and Corollary 1.5 on every nonempty open subrectangle. -/
theorem exists_counterexample_oblique_parabolic_cylinder :
    ∃ (Λ : ℝ) (f g h : ℝ → ℝ) (I J K : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      Λ ≠ 0 ∧
      IsSeparableFunctions f g h I J K ∧
      IsRegularSeparable f g h I J K ∧
      (separableSurface f g h I J K).Nonempty ∧
      Ω = rect I J ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0) ∧
      SatisfiesDirichletPDE Λ Ω φ ∧
      ∀ I₀ J₀ K₀ : Set ℝ,
        IsOpen I₀ → I₀.Nonempty → I₀ ⊆ I →
        IsOpen J₀ → J₀.Nonempty → J₀ ⊆ J →
        IsOpen K₀ → K₀.Nonempty → K₀ ⊆ K →
        ¬ IsTranslationGraphOn φ I₀ J₀ ∧
        ¬ IsHomotheticalGraphOn φ I₀ J₀ ∧
        ¬ IsRotationalGraphOn Λ φ I₀ J₀ ∧
        ¬ IsFirstIntegralTrigOn f g h I₀ J₀ K₀ ∧
        ¬ IsFirstIntegralHypOn f g h I₀ J₀ K₀ := by
  let f : ℝ → ℝ := fun x ↦ x
  let g : ℝ → ℝ := fun y ↦ y
  let h : ℝ → ℝ := fun z ↦ -2 * √(2 * z)
  let I : Set ℝ := Set.Ioi 0
  let J : Set ℝ := Set.Ioi 0
  let K : Set ℝ := Set.Ioi 0
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := rect I J
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0 + p 1) ^ 2 / 8
  have hsep : IsSeparableFunctions f g h I J K := by
    rw [isSeparableFunctions_iff]
    exact ⟨isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      contDiff_id.contDiffOn, contDiff_id.contDiffOn,
      contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).sqrt
        fun z hz ↦ (mul_pos two_pos hz).ne')⟩
  have hreg : IsRegularSeparable f g h I J K := by
    rw [isRegularSeparable_iff]; intro x _ y _ z _ _
    rw [show deriv f x = 1 from (hasDerivAt_id x).deriv]; positivity
  have hsurf : (separableSurface f g h I J K).Nonempty :=
    ⟨(1, 1, (1 : ℝ) / 2), (mem_separableSurface_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨zero_lt_one, zero_lt_one, one_half_pos, by simp only [f, g, h]; norm_num⟩⟩
  have hΩ_open : IsOpen Ω := isOpen_rect isOpen_Ioi isOpen_Ioi
  have hΩ_ne : Ω.Nonempty := ⟨pt 1 1, (mem_rect_iff _ _ _).mpr ⟨by simp [I], by simp [J]⟩⟩
  have hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0 := by
    intro p hp; obtain ⟨hx, hy⟩ := (mem_rect_iff _ _ _).mp hp
    have hx' : 0 < p 0 := hx; have hy' : 0 < p 1 := hy
    have hsum : 0 < p 0 + p 1 := add_pos hx' hy'
    refine ⟨hx', hy', show 0 < φ p by dsimp only [φ]; positivity, ?_⟩
    dsimp only [f, g, h, φ]
    rw [show 2 * ((p 0 + p 1) ^ 2 / 8) = ((p 0 + p 1) / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  have hφ_cd : ContDiffOn ℝ 2 φ Ω :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2).div_const 8).contDiffOn
  have hpdX : ∀ x y : ℝ, pdX φ x y = (x + y) / 4 := fun x y ↦ by
    rw [pdX_def]
    have hfun : (fun t ↦ φ (pt t y)) = fun t ↦ (t + y) ^ 2 / 8 :=
      funext fun t ↦ by simp only [φ, pt_zero, pt_one]
    have hc := ((hasDerivAt_sq (x + y)).comp x ((hasDerivAt_id x).add_const y)).div_const 8
    have hd : HasDerivAt (fun t : ℝ ↦ (t + y) ^ 2 / 8) ((x + y) / 4) x := hc.congr_deriv (by ring)
    rw [hfun]; exact hd.deriv
  have hpdY : ∀ x y : ℝ, pdY φ x y = (x + y) / 4 := fun x y ↦ by
    rw [pdY_def]
    have hfun : (fun s ↦ φ (pt x s)) = fun s ↦ (x + s) ^ 2 / 8 :=
      funext fun s ↦ by simp only [φ, pt_zero, pt_one]
    have hc := ((hasDerivAt_sq (x + y)).comp y ((hasDerivAt_id y).const_add x)).div_const 8
    have hd : HasDerivAt (fun s : ℝ ↦ (x + s) ^ 2 / 8) ((x + y) / 4) y := hc.congr_deriv (by ring)
    rw [hfun]; exact hd.deriv
  have hpdXX : ∀ x y : ℝ, pdXX φ x y = 1 / 4 := fun x y ↦ by
    rw [pdXX_def, show (fun t ↦ pdX φ t y) = fun t ↦ (t + y) / 4 from funext fun t ↦ hpdX t y]
    exact ((((hasDerivAt_id x).add_const y).div_const 4).congr_deriv (by simp)).deriv
  have hpdYY : ∀ x y : ℝ, pdYY φ x y = 1 / 4 := fun x y ↦ by
    rw [pdYY_def, show (fun s ↦ pdY φ x s) = fun s ↦ (x + s) / 4 from funext fun s ↦ hpdY x s]
    exact ((((hasDerivAt_id y).const_add x).div_const 4).congr_deriv (by simp)).deriv
  have hPDE : SatisfiesDirichletPDE 1 Ω φ := by
    rw [satisfiesDirichletPDE_pt_iff hΩ_open]
    exact ⟨hφ_cd, fun x y _ ↦ by rw [hpdXX x y, hpdYY x y]; norm_num⟩
  refine ⟨1, f, g, h, I, J, K, Ω, φ, one_ne_zero, hsep, hreg, hsurf, rfl, hΩ_open, hΩ_ne,
    hgraph, hPDE, fun I₀ J₀ K₀ hI₀ hI₀ne hI₀sub hJ₀ hJ₀ne hJ₀sub _ _ _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, (not_id_firstIntegral hI₀ hI₀ne).1, (not_id_firstIntegral hI₀ hI₀ne).2⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, hxlt⟩ := exists_two_lt_of_isOpen hI₀ hI₀ne
    obtain ⟨y₁, hy₁, y₂, hy₂, hylt⟩ := exists_two_lt_of_isOpen hJ₀ hJ₀ne
    refine not_isTranslationGraphOn_of_four_points hx₁ hx₂ hy₁ hy₂ fun heq ↦ ?_
    have hdiff : φ (pt x₁ y₁) + φ (pt x₂ y₂) - (φ (pt x₁ y₂) + φ (pt x₂ y₁)) =
        (x₁ - x₂) * (y₁ - y₂) / 4 := by simp only [φ, pt_zero, pt_one]; ring
    rcases mul_eq_zero.mp (by linarith : (x₁ - x₂) * (y₁ - y₂) = 0) with h0 | h0 <;> linarith
  · obtain ⟨x₁, hx₁, x₂, hx₂, hxlt⟩ := exists_two_lt_of_isOpen hI₀ hI₀ne
    obtain ⟨y₁, hy₁, y₂, hy₂, hylt⟩ := exists_two_lt_of_isOpen hJ₀ hJ₀ne
    refine not_isHomotheticalGraphOn_of_four_points hx₁ hx₂ hy₁ hy₂ fun heq ↦ ?_
    have hx₁p : 0 < x₁ := hI₀sub hx₁; have hx₂p : 0 < x₂ := hI₀sub hx₂
    have hy₁p : 0 < y₁ := hJ₀sub hy₁; have hy₂p : 0 < y₂ := hJ₀sub hy₂
    have hp1 : 0 < (x₁ + y₁) * (x₂ + y₂) := by positivity
    have hp2 : 0 < (x₁ + y₂) * (x₂ + y₁) := by positivity
    simp only [φ, pt_zero, pt_one] at heq
    have hsq : ((x₁ + y₁) * (x₂ + y₂)) ^ 2 = ((x₁ + y₂) * (x₂ + y₁)) ^ 2 := by linarith
    have hneq : (x₁ + y₁) * (x₂ + y₂) < (x₁ + y₂) * (x₂ + y₁) := by nlinarith
    nlinarith
  · rintro ⟨x₀, y₀, c₁, c₂, hrot⟩
    obtain ⟨a, b, hab, hsub, hx₀not⟩ := exists_Ioo_subset_disjoint_pt hI₀ hI₀ne x₀
    let x₁ := (2 * a + b) / 3; let x₂ := (a + 2 * b) / 3
    have hx₁ab : x₁ ∈ Set.Ioo a b := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
    have hx₂ab : x₂ ∈ Set.Ioo a b := ⟨by dsimp only [x₂]; linarith, by dsimp only [x₂]; linarith⟩
    have hx₁ : x₁ ∈ I₀ := hsub hx₁ab; have hx₂ : x₂ ∈ I₀ := hsub hx₂ab
    obtain ⟨y, hy, hyne, _⟩ := exists_mem_ne_two_of_isOpen hJ₀ hJ₀ne y₀ y₀
    have he1 := rotational_angular_eq hI₀ hJ₀ hrot hx₁ hy (fun h ↦ hx₀not (h ▸ hx₁ab)) hyne
    have he2 := rotational_angular_eq hI₀ hJ₀ hrot hx₂ hy (fun h ↦ hx₀not (h ▸ hx₂ab)) hyne
    rw [hpdX x₁ y, hpdY x₁ y] at he1; rw [hpdX x₂ y, hpdY x₂ y] at he2
    have hy_pos : 0 < y := hJ₀sub hy
    have hs1 : 0 < (x₁ + y) / 4 := by linarith [show 0 < x₁ from hI₀sub hx₁]
    have hs2 : 0 < (x₂ + y) / 4 := by linarith [show 0 < x₂ from hI₀sub hx₂]
    have hq1 : y - y₀ = x₁ - x₀ := by nlinarith
    have hq2 : y - y₀ = x₂ - x₀ := by nlinarith
    dsimp only [x₁, x₂] at hq1 hq2; linarith

/-- **Counterexample 2 (`m = 0` opposite-sign quadratic branch, `Λ = 0`)**:
`f(x) = cosh x`, `g(y) = sin y`, `h(z) = -exp(-z)` on `(0, ∞) × (-π/2, π/2) × ℝ` defines a
regular separable harmonic graph `φ(x, y) = -log(cosh x + sin y)` that refutes literal
Proposition 1.2 and Theorem 1.4 on every nonempty open subrectangle. -/
theorem exists_counterexample_m_eq_zero_quad :
    ∃ (f g h : ℝ → ℝ) (I J K : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsSeparableFunctions f g h I J K ∧
      IsRegularSeparable f g h I J K ∧
      (separableSurface f g h I J K).Nonempty ∧
      Ω = rect I J ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0) ∧
      SatisfiesDirichletPDE 0 Ω φ ∧
      ∀ I₀ J₀ K₀ : Set ℝ,
        IsOpen I₀ → I₀.Nonempty → I₀ ⊆ I →
        IsOpen J₀ → J₀.Nonempty → J₀ ⊆ J →
        IsOpen K₀ → K₀.Nonempty → K₀ ⊆ K →
        ¬ IsTranslationGraphOn φ I₀ J₀ ∧
        ¬ IsHomotheticalGraphOn φ I₀ J₀ ∧
        ¬ IsRotationalGraphOn 0 φ I₀ J₀ ∧
        ¬ IsFirstIntegralTrigOn f g h I₀ J₀ K₀ ∧
        ¬ IsFirstIntegralHypOn f g h I₀ J₀ K₀ := by
  let f : ℝ → ℝ := Real.cosh
  let g : ℝ → ℝ := Real.sin
  let h : ℝ → ℝ := fun z ↦ -Real.exp (-z)
  let I : Set ℝ := Set.Ioi 0
  let J : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let K : Set ℝ := Set.univ
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := rect I J
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -Real.log (Real.cosh (p 0) + Real.sin (p 1))
  have hpos : ∀ {x y : ℝ}, x ∈ I → 0 < Real.cosh x + Real.sin y := fun {x y} hx ↦ by
    linarith [Real.one_lt_cosh.mpr (ne_of_gt hx), Real.neg_one_le_sin y]
  have hsep : IsSeparableFunctions f g h I J K := by
    rw [isSeparableFunctions_iff]
    exact ⟨isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      isOpen_Ioo, ordConnected_Ioo, ⟨0, neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩,
      isOpen_univ, ordConnected_univ, ⟨0, trivial⟩,
      Real.contDiff_cosh.contDiffOn, Real.contDiff_sin.contDiffOn,
      (Real.contDiff_exp.comp contDiff_neg).neg.contDiffOn⟩
  have hreg : IsRegularSeparable f g h I J K := by
    rw [isRegularSeparable_iff]; intro x _ y _ z _ _
    have hh' : deriv h z = Real.exp (-z) :=
      (by simpa [h] using ((hasDerivAt_id z).neg.exp.fun_neg) :
        HasDerivAt h (Real.exp (-z)) z).deriv
    rw [hh']; positivity
  have hsurf : (separableSurface f g h I J K).Nonempty :=
    ⟨(1, 0, -Real.log (Real.cosh 1)), (mem_separableSurface_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨zero_lt_one, ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩, trivial,
        by simp [f, g, h, Real.exp_log (Real.cosh_pos 1)]⟩⟩
  have hΩ_open : IsOpen Ω := isOpen_rect isOpen_Ioi isOpen_Ioo
  have hΩ_ne : Ω.Nonempty := ⟨pt 1 0, (mem_rect_iff _ _ _).mpr
    ⟨by simp [I], by
      simp only [J, pt_one, Set.mem_Ioo]
      exact ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩⟩⟩
  have hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0 := by
    intro p hp; obtain ⟨hx, hy⟩ := (mem_rect_iff _ _ _).mp hp
    exact ⟨hx, hy, trivial, by simp [f, g, h, φ, Real.exp_log (hpos hx)]⟩
  have hφ_cd : ContDiffOn ℝ 2 φ Ω := by
    have hsum_cd : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        Real.cosh (p 0) + Real.sin (p 1)) Ω :=
      ((Real.contDiff_cosh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
        (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).contDiffOn
    exact (Real.contDiffOn_log.comp hsum_cd fun p hp ↦
      (hpos ((mem_rect_iff _ _ _).mp hp).1).ne').neg.of_le (by simp)
  have hasDeriv_pdX : ∀ {x y : ℝ}, x ∈ I →
      HasDerivAt (fun t ↦ φ (pt t y)) (-(Real.sinh x / (Real.cosh x + Real.sin y))) x :=
    fun {x y} hx ↦ by
      have hfun : (fun t ↦ φ (pt t y)) = fun t ↦ -Real.log (Real.cosh t + Real.sin y) :=
        funext fun t ↦ by simp only [φ, pt_zero, pt_one]
      rw [hfun]
      exact ((Real.hasDerivAt_cosh x).add_const (Real.sin y) |>.log (hpos hx).ne').fun_neg
  have hpdX_eq : ∀ {x y : ℝ}, x ∈ I → pdX φ x y = -(Real.sinh x / (Real.cosh x + Real.sin y)) :=
    fun {x y} hx ↦ by rw [pdX_def]; exact (hasDeriv_pdX hx).deriv
  have hasDeriv_pdXX : ∀ {x y : ℝ}, x ∈ I →
      HasDerivAt (fun t ↦ pdX φ t y)
        (-(1 + Real.cosh x * Real.sin y) / (Real.cosh x + Real.sin y) ^ 2) x :=
    fun {x y} hx ↦ by
      have hnum : Real.cosh x * (Real.cosh x + Real.sin y) - Real.sinh x * Real.sinh x =
          1 + Real.cosh x * Real.sin y := by nlinarith [Real.cosh_sq_sub_sinh_sq x]
      have hd : HasDerivAt (fun t ↦ -(Real.sinh t / (Real.cosh t + Real.sin y)))
          (-(1 + Real.cosh x * Real.sin y) / (Real.cosh x + Real.sin y) ^ 2) x :=
        (((Real.hasDerivAt_sinh x).div ((Real.hasDerivAt_cosh x).add_const (Real.sin y))
          (hpos hx).ne').fun_neg).congr_deriv (by rw [hnum, neg_div])
      exact hd.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ hpdX_eq ht)
  have hpdXX_eq : ∀ {x y : ℝ}, x ∈ I →
      pdXX φ x y = -(1 + Real.cosh x * Real.sin y) / (Real.cosh x + Real.sin y) ^ 2 :=
    fun {x y} hx ↦ by rw [pdXX_def]; exact (hasDeriv_pdXX hx).deriv
  have hpdY_eq : ∀ {x s : ℝ}, x ∈ I → pdY φ x s = -(Real.cos s / (Real.cosh x + Real.sin s)) :=
    fun {x s} hx ↦ by
      rw [pdY_def]
      have hfun : (fun r ↦ φ (pt x r)) = fun r ↦ -Real.log (Real.cosh x + Real.sin r) :=
        funext fun r ↦ by simp only [φ, pt_zero, pt_one]
      rw [hfun]
      exact (((Real.hasDerivAt_sin s).const_add (Real.cosh x)).log (hpos hx).ne').fun_neg.deriv
  have hpdYY_eq : ∀ {x y : ℝ}, x ∈ I →
      pdYY φ x y = (1 + Real.cosh x * Real.sin y) / (Real.cosh x + Real.sin y) ^ 2 :=
    fun {x y} hx ↦ by
      have hd := (hasDerivAt_fun_div (Real.hasDerivAt_cos y)
        ((Real.hasDerivAt_sin y).const_add (Real.cosh x)) (hpos hx).ne').fun_neg
      rw [pdYY_def, show (fun s ↦ pdY φ x s) = fun s ↦ -(Real.cos s / (Real.cosh x + Real.sin s))
        from funext fun s ↦ hpdY_eq hx, hd.deriv]
      have hnum : -(-Real.sin y * (Real.cosh x + Real.sin y) - Real.cos y * Real.cos y) =
          1 + Real.cosh x * Real.sin y := by nlinarith [Real.sin_sq_add_cos_sq y]
      rw [← neg_div, hnum]
  have hPDE : SatisfiesDirichletPDE 0 Ω φ := by
    rw [satisfiesDirichletPDE_pt_iff hΩ_open]
    refine ⟨hφ_cd, fun x y hxy ↦ ?_⟩
    have hx : x ∈ I := by simpa only [pt_zero] using ((mem_rect_iff _ _ _).mp hxy).1
    rw [hpdXX_eq hx, hpdYY_eq hx]; ring
  refine ⟨f, g, h, I, J, K, Ω, φ, hsep, hreg, hsurf, rfl, hΩ_open, hΩ_ne, hgraph, hPDE,
    fun I₀ J₀ K₀ hI₀ hI₀ne hI₀sub hJ₀ hJ₀ne hJ₀sub _ _ _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, hxlt⟩ := exists_two_lt_of_isOpen hI₀ hI₀ne
    obtain ⟨y₁, hy₁, y₂, hy₂, hylt⟩ := exists_two_lt_of_isOpen hJ₀ hJ₀ne
    refine not_isTranslationGraphOn_of_four_points hx₁ hx₂ hy₁ hy₂ fun heq ↦ ?_
    have hexp := congrArg (fun t ↦ Real.exp (-t)) heq
    simp only [φ, pt_zero, pt_one, neg_add, neg_neg, Real.exp_add,
      Real.exp_log (hpos (hI₀sub hx₁) (y := y₁)), Real.exp_log (hpos (hI₀sub hx₂) (y := y₂)),
      Real.exp_log (hpos (hI₀sub hx₁) (y := y₂)), Real.exp_log (hpos (hI₀sub hx₂) (y := y₁))]
      at hexp
    rcases mul_eq_zero.mp (by linarith :
        (Real.cosh x₁ - Real.cosh x₂) * (Real.sin y₁ - Real.sin y₂) = 0) with hc | hs
    · linarith [Real.cosh_strictMonoOn (hI₀sub hx₁).le (hI₀sub hx₂).le hxlt]
    · linarith [Real.strictMonoOn_sin (Set.Ioo_subset_Icc_self (hJ₀sub hy₁))
        (Set.Ioo_subset_Icc_self (hJ₀sub hy₂)) hylt]
  · obtain ⟨x, hx⟩ := hI₀ne
    obtain ⟨y₁, hy₁, y₂, hy₂, hylt⟩ := exists_two_lt_of_isOpen hJ₀ hJ₀ne
    intro hh
    have hrel := (homothetical_pdX_relations hI₀
      (fun t ht _ _ ↦ (hasDeriv_pdX (hI₀sub ht)).congr_deriv (hpdX_eq (hI₀sub ht)).symm)
      (fun t ht _ _ ↦ (hasDeriv_pdXX (hI₀sub ht)).congr_deriv (hpdXX_eq (hI₀sub ht)).symm)
      (fun t ht _ _ ↦ by
        rw [hpdX_eq (hI₀sub ht)]
        exact neg_ne_zero.mpr (div_ne_zero (Real.sinh_pos_iff.mpr (hI₀sub ht)).ne'
          (hpos (hI₀sub ht)).ne'))
      hh hx hy₁ hy₂).2
    have hxI := hI₀sub hx
    rw [hpdXX_eq hxI, hpdXX_eq hxI, hpdX_eq hxI, hpdX_eq hxI] at hrel
    set D₁ := Real.cosh x + Real.sin y₁; set D₂ := Real.cosh x + Real.sin y₂
    have hD₁ : D₁ ≠ 0 := (hpos hxI).ne'; have hD₂ : D₂ ≠ 0 := (hpos hxI).ne'
    field_simp [hD₁, hD₂] at hrel
    have hrel' : (1 + Real.cosh x * Real.sin y₁) * (Real.cosh x + Real.sin y₂) =
        (Real.cosh x + Real.sin y₁) * (1 + Real.cosh x * Real.sin y₂) :=
      mul_left_cancel₀ (Real.sinh_pos_iff.mpr hxI).ne' (by linear_combination hrel)
    have hfact : Real.sinh x ^ 2 * (Real.sin y₁ - Real.sin y₂) = 0 := by
      have hch := Real.cosh_sq_sub_sinh_sq x
      linear_combination -(Real.sin y₁ - Real.sin y₂) * hch + hrel'
    have hsh2 : Real.sinh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.sinh_pos_iff.mpr hxI).ne'
    have hsin_eq : Real.sin y₁ = Real.sin y₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hsh2)
    linarith [Real.strictMonoOn_sin (Set.Ioo_subset_Icc_self (hJ₀sub hy₁))
      (Set.Ioo_subset_Icc_self (hJ₀sub hy₂)) hylt]
  · rintro ⟨x₀, y₀, c₁, c₂, hrot⟩
    obtain ⟨a, b, hab, hsub, hx₀not⟩ := exists_Ioo_subset_disjoint_pt hI₀ hI₀ne x₀
    obtain ⟨y, hy, hyne, _⟩ := exists_mem_ne_two_of_isOpen hJ₀ hJ₀ne y₀ y₀
    have heq : ∀ x ∈ Set.Ioo a b, (y - y₀) * Real.sinh x = (x - x₀) * Real.cos y := fun x hx ↦ by
      have hang := rotational_angular_eq hI₀ hJ₀ hrot (hsub hx) hy (fun h ↦ hx₀not (h ▸ hx)) hyne
      rw [hpdX_eq (hI₀sub (hsub hx)), hpdY_eq (hI₀sub (hsub hx))] at hang
      have hD : Real.cosh x + Real.sin y ≠ 0 := (hpos (hI₀sub (hsub hx))).ne'
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp
        (by linear_combination -hang :
          ((y - y₀) * Real.sinh x - (x - x₀) * Real.cos y) / (Real.cosh x + Real.sin y) = 0)
        ).resolve_right hD)
    have h1 : ∀ x ∈ Set.Ioo a b, (y - y₀) * Real.cosh x = Real.cos y := fun x hx ↦ by
      have hd := eq_deriv_on_Ioo heq (fun t _ ↦ (Real.hasDerivAt_sinh t).const_mul (y - y₀))
        (fun t _ ↦ ((hasDerivAt_id t).sub_const x₀).mul_const (Real.cos y)) x hx
      linarith
    let x := (a + b) / 2
    have hx : x ∈ Set.Ioo a b := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
    have h2 := eq_deriv_on_Ioo h1 (fun t _ ↦ (Real.hasDerivAt_cosh t).const_mul (y - y₀))
      (fun _ _ ↦ hasDerivAt_const _ (Real.cos y)) x hx
    exact hyne (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right
      (Real.sinh_pos_iff.mpr (hI₀sub (hsub hx))).ne'))
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hI₀ hI₀ne
    have ha_pos : 0 < a := hI₀sub (hsub ⟨le_rfl, hab.le⟩)
    have hfa_lt : f a < f b := Real.cosh_strictMonoOn ha_pos.le (ha_pos.trans hab).le hab
    refine not_quad_eq_trig_on_Ioo (p₂ := 1) (p₁ := 0) (p₀ := -1) (a₀ := a₀) (d := d₁)
      hfa_lt hr hk fun u hu ↦ ?_
    obtain ⟨x, hxab, hfx⟩ := intermediate_value_Ioo hab.le Real.continuous_cosh.continuousOn hu
    have hderiv : deriv f x = Real.sinh x := (Real.hasDerivAt_cosh x).deriv
    have hsq : 1 * u ^ 2 + 0 * u + (-1) = deriv f x ^ 2 := by
      rw [← hfx, hderiv]; linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hsq, hf x (hsub ⟨hxab.1.le, hxab.2.le⟩)]; dsimp only [f]; rw [hfx]
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hI₀ hI₀ne
    have ha_pos : 0 < a := hI₀sub (hsub ⟨le_rfl, hab.le⟩)
    have hfa_lt : f a < f b := Real.cosh_strictMonoOn ha_pos.le (ha_pos.trans hab).le hab
    refine not_quad_eq_hyp_on_Ioo (p₂ := 1) (p₁ := 0) (p₀ := -1) (a₀ := a₀) (d := d₁)
      hfa_lt hr hk fun u hu ↦ ?_
    obtain ⟨x, hxab, hfx⟩ := intermediate_value_Ioo hab.le Real.continuous_cosh.continuousOn hu
    have hderiv : deriv f x = Real.sinh x := (Real.hasDerivAt_cosh x).deriv
    have hsq : 1 * u ^ 2 + 0 * u + (-1) = deriv f x ^ 2 := by
      rw [← hfx, hderiv]; linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hsq, hf x (hsub ⟨hxab.1.le, hxab.2.le⟩)]; dsimp only [f]; rw [hfx]

/-- **Counterexample 3 (`m > 0` opposite-exponential Branch 5, `Λ = 0`)**:
`f(x) = -log x`, `g(y) = log y`, `h(z) = arsinh(tan z)` on `(0, ∞) × (0, ∞) × (-π/2, π/2)`
defines a regular separable harmonic graph `φ(x, y) = arctan((x² - y²) / (2 x y))` that refutes
literal Proposition 1.2 and Theorem 1.4 on every nonempty open subrectangle. -/
theorem exists_counterexample_m_gt_zero_exp_opp :
    ∃ (f g h : ℝ → ℝ) (I J K : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsSeparableFunctions f g h I J K ∧
      IsRegularSeparable f g h I J K ∧
      (separableSurface f g h I J K).Nonempty ∧
      Ω = rect I J ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0) ∧
      SatisfiesDirichletPDE 0 Ω φ ∧
      ∀ I₀ J₀ K₀ : Set ℝ,
        IsOpen I₀ → I₀.Nonempty → I₀ ⊆ I →
        IsOpen J₀ → J₀.Nonempty → J₀ ⊆ J →
        IsOpen K₀ → K₀.Nonempty → K₀ ⊆ K →
        ¬ IsTranslationGraphOn φ I₀ J₀ ∧
        ¬ IsHomotheticalGraphOn φ I₀ J₀ ∧
        ¬ IsRotationalGraphOn 0 φ I₀ J₀ ∧
        ¬ IsFirstIntegralTrigOn f g h I₀ J₀ K₀ ∧
        ¬ IsFirstIntegralHypOn f g h I₀ J₀ K₀ := by
  let f : ℝ → ℝ := fun x ↦ -Real.log x
  let g : ℝ → ℝ := Real.log
  let h : ℝ → ℝ := fun z ↦ Real.arsinh (Real.tan z)
  let I : Set ℝ := Set.Ioi 0
  let J : Set ℝ := Set.Ioi 0
  let K : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := rect I J
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ Real.arctan ((p 0 ^ 2 - p 1 ^ 2) / (2 * p 0 * p 1))
  have hf_cd : ContDiffOn ℝ ∞ f I :=
    (Real.contDiffOn_log.mono fun (x : ℝ) (hx : x ∈ I) ↦ ne_of_gt hx).neg
  have hg_cd : ContDiffOn ℝ ∞ g J :=
    Real.contDiffOn_log.mono fun (y : ℝ) (hy : y ∈ J) ↦ ne_of_gt hy
  have hh_cd : ContDiffOn ℝ ∞ h K := ContDiffOn.arsinh fun z hz ↦
    (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo hz).ne').contDiffWithinAt
  have hsep : IsSeparableFunctions f g h I J K := by
    rw [isSeparableFunctions_iff]
    exact ⟨isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      isOpen_Ioo, ordConnected_Ioo, ⟨0, neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩,
      hf_cd, hg_cd, hh_cd⟩
  have hreg : IsRegularSeparable f g h I J K := by
    rw [isRegularSeparable_iff]; intro x hx y _ z _ _
    have hxpos : 0 < x := hx
    rw [show deriv f x = -x⁻¹ from ((Real.hasDerivAt_log hxpos.ne').fun_neg).deriv,
      neg_sq, inv_pow]
    positivity
  have hsurf : (separableSurface f g h I J K).Nonempty :=
    ⟨(1, 1, 0), (mem_separableSurface_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨zero_lt_one, zero_lt_one, ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩,
        by simp [f, g, h]⟩⟩
  have hΩ_open : IsOpen Ω := isOpen_rect isOpen_Ioi isOpen_Ioi
  have hΩ_ne : Ω.Nonempty := ⟨pt 1 1, (mem_rect_iff _ _ _).mpr ⟨by simp [I], by simp [J]⟩⟩
  have hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0 := by
    intro p hp; obtain ⟨hx, hy⟩ := (mem_rect_iff _ _ _).mp hp
    have hx' : 0 < p 0 := hx; have hy' : 0 < p 1 := hy
    refine ⟨hx', hy', ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩, ?_⟩
    dsimp only [f, g, h, φ]; rw [Real.tan_arctan]
    have hsinh : (p 0 ^ 2 - p 1 ^ 2) / (2 * p 0 * p 1) = Real.sinh (Real.log (p 0 / p 1)) := by
      rw [Real.sinh_eq, Real.exp_log (div_pos hx' hy'), Real.exp_neg,
        Real.exp_log (div_pos hx' hy')]
      field_simp [hx'.ne', hy'.ne']
    rw [hsinh, Real.arsinh_sinh, Real.log_div hx'.ne' hy'.ne']; ring
  have hφ_cd : ContDiffOn ℝ 2 φ Ω := by
    have hp0 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2 - p 1 ^ 2) Ω :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffOn
    have hp1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ 2 * p 0 * p 1) Ω :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contDiffOn
    exact (hp0.div hp1 fun p hp ↦ by
      obtain ⟨hx, hy⟩ := (mem_rect_iff _ _ _).mp hp
      have hx' : 0 < p 0 := hx; have hy' : 0 < p 1 := hy; positivity).arctan.of_le (by simp)
  have hasDeriv_pdX : ∀ {x y : ℝ}, x ∈ I → y ∈ J →
      HasDerivAt (fun t ↦ φ (pt t y)) (2 * y / (x ^ 2 + y ^ 2)) x := fun {x y} hx hy ↦ by
    have hxpos : 0 < x := hx; have hypos : 0 < y := hy
    have hfun : (fun t ↦ φ (pt t y)) = fun t ↦ Real.arctan ((t ^ 2 - y ^ 2) / (2 * y * t)) :=
      funext fun t ↦ by simp only [φ, pt_zero, pt_one]; congr 1; ring
    have hq := hasDerivAt_fun_div ((hasDerivAt_sq x).sub_const (y ^ 2))
      (hasDerivAt_const_mul_id (2 * y) x) (by positivity)
    rw [hfun]
    refine (hasDerivAt_arctan_comp hq).congr_deriv ?_
    have hrpos : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hxpos.ne', hypos.ne', hrpos]; ring
  have hpdX_eq : ∀ {x y : ℝ}, x ∈ I → y ∈ J → pdX φ x y = 2 * y / (x ^ 2 + y ^ 2) :=
    fun {x y} hx hy ↦ by rw [pdX_def]; exact (hasDeriv_pdX hx hy).deriv
  have hasDeriv_pdXX : ∀ {x y : ℝ}, x ∈ I → y ∈ J →
      HasDerivAt (fun t ↦ pdX φ t y) (-(4 * x * y) / (x ^ 2 + y ^ 2) ^ 2) x :=
    fun {x y} hx hy ↦ by
      have hxpos : 0 < x := hx; have hypos : 0 < y := hy
      have hrpos : x ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hd := hasDerivAt_fun_div (hasDerivAt_const x (2 * y))
        ((hasDerivAt_sq x).add_const (y ^ 2)) hrpos
      exact (hd.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ hpdX_eq ht hy)).congr_deriv
        (by ring)
  have hpdXX_eq : ∀ {x y : ℝ}, x ∈ I → y ∈ J →
      pdXX φ x y = -(4 * x * y) / (x ^ 2 + y ^ 2) ^ 2 :=
    fun {x y} hx hy ↦ by rw [pdXX_def]; exact (hasDeriv_pdXX hx hy).deriv
  have hasDeriv_pdY : ∀ {x y : ℝ}, x ∈ I → y ∈ J →
      HasDerivAt (fun s ↦ φ (pt x s)) (-(2 * x) / (x ^ 2 + y ^ 2)) y := fun {x y} hx hy ↦ by
    have hxpos : 0 < x := hx; have hypos : 0 < y := hy
    have hfun : (fun s ↦ φ (pt x s)) = fun s ↦ Real.arctan ((x ^ 2 - s ^ 2) / (2 * x * s)) :=
      funext fun s ↦ by simp only [φ, pt_zero, pt_one]
    have hq := hasDerivAt_fun_div ((hasDerivAt_sq y).const_sub (x ^ 2))
      (hasDerivAt_const_mul_id (2 * x) y) (by positivity)
    rw [hfun]
    refine (hasDerivAt_arctan_comp hq).congr_deriv ?_
    have hrpos : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hxpos.ne', hypos.ne', hrpos]; ring
  have hpdY_eq : ∀ {x y : ℝ}, x ∈ I → y ∈ J → pdY φ x y = -(2 * x) / (x ^ 2 + y ^ 2) :=
    fun {x y} hx hy ↦ by rw [pdY_def]; exact (hasDeriv_pdY hx hy).deriv
  have hpdYY_eq : ∀ {x y : ℝ}, x ∈ I → y ∈ J →
      pdYY φ x y = 4 * x * y / (x ^ 2 + y ^ 2) ^ 2 := fun {x y} hx hy ↦ by
    have hxpos : 0 < x := hx; have hypos : 0 < y := hy
    have hrpos : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hd := hasDerivAt_fun_div (hasDerivAt_const y (-(2 * x)))
      ((hasDerivAt_sq y).const_add (x ^ 2)) hrpos
    have hev : (fun s ↦ -(2 * x) / (x ^ 2 + s ^ 2)) =ᶠ[𝓝 y] fun s ↦ pdY φ x s :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun s hs ↦ (hpdY_eq hx hs).symm
    rw [pdYY_def, ← hev.deriv_eq, hd.deriv]; ring
  have hPDE : SatisfiesDirichletPDE 0 Ω φ := by
    rw [satisfiesDirichletPDE_pt_iff hΩ_open]
    refine ⟨hφ_cd, fun x y hxy ↦ ?_⟩
    obtain ⟨hx, hy⟩ := (mem_rect_iff _ _ _).mp hxy
    simp only [pt_zero] at hx; simp only [pt_one] at hy
    rw [hpdXX_eq hx hy, hpdYY_eq hx hy]; ring
  refine ⟨f, g, h, I, J, K, Ω, φ, hsep, hreg, hsurf, rfl, hΩ_open, hΩ_ne, hgraph, hPDE,
    fun I₀ J₀ K₀ hI₀ hI₀ne hI₀sub hJ₀ hJ₀ne hJ₀sub _ _ _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ht
    obtain ⟨x, hx⟩ := hI₀ne
    obtain ⟨y, hy, hyx, _⟩ := exists_mem_ne_two_of_isOpen hJ₀ hJ₀ne x (-x)
    have hxpos : 0 < x := hI₀sub hx; have hypos : 0 < y := hJ₀sub hy
    have hd0 := deriv_pdY_eq_zero_of_isTranslationGraphOn hI₀ hJ₀
      (fun t ht s hs ↦ (hasDeriv_pdY (hI₀sub ht) (hJ₀sub hs)).congr_deriv
        (hpdY_eq (hI₀sub ht) (hJ₀sub hs)).symm) ht hx hy
    have hev : (fun t : ℝ ↦ -(2 * t) / (t ^ 2 + y ^ 2)) =ᶠ[𝓝 x] fun t ↦ pdY φ t y :=
      eventually_of_mem (hI₀.mem_nhds hx) fun t ht' ↦ (hpdY_eq (hI₀sub ht') hypos).symm
    have hrpos : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hd1 := hasDerivAt_fun_div (hasDerivAt_const_mul_id 2 x).fun_neg
      ((hasDerivAt_sq x).add_const (y ^ 2)) hrpos
    rw [← hev.deriv_eq, hd1.deriv] at hd0
    have hnum : 2 * (x ^ 2 - y ^ 2) = 0 := by
      have := (div_eq_zero_iff.mp hd0).resolve_right (pow_ne_zero 2 hrpos); linarith
    exact hyx (by nlinarith : x = y).symm
  · obtain ⟨x, hx⟩ := hI₀ne
    obtain ⟨y₁, hy₁, y₂, hy₂, hylt⟩ := exists_two_lt_of_isOpen hJ₀ hJ₀ne
    intro hh
    have hrel := (homothetical_pdX_relations hI₀
      (fun t ht s hs ↦ (hasDeriv_pdX (hI₀sub ht) (hJ₀sub hs)).congr_deriv
        (hpdX_eq (hI₀sub ht) (hJ₀sub hs)).symm)
      (fun t ht s hs ↦ (hasDeriv_pdXX (hI₀sub ht) (hJ₀sub hs)).congr_deriv
        (hpdXX_eq (hI₀sub ht) (hJ₀sub hs)).symm)
      (fun t ht s hs ↦ by
        rw [hpdX_eq (hI₀sub ht) (hJ₀sub hs)]
        have htpos : 0 < t := hI₀sub ht; have hspos : 0 < s := hJ₀sub hs; positivity)
      hh hx hy₁ hy₂).2
    have hxpos : 0 < x := hI₀sub hx
    have hy₁p : 0 < y₁ := hJ₀sub hy₁; have hy₂p : 0 < y₂ := hJ₀sub hy₂
    rw [hpdXX_eq hxpos hy₁p, hpdXX_eq hxpos hy₂p, hpdX_eq hxpos hy₁p, hpdX_eq hxpos hy₂p] at hrel
    have hr₁ : x ^ 2 + y₁ ^ 2 ≠ 0 := by positivity
    have hr₂ : x ^ 2 + y₂ ^ 2 ≠ 0 := by positivity
    field_simp [hr₁, hr₂] at hrel
    have hysq : y₁ ^ 2 = y₂ ^ 2 := by nlinarith
    nlinarith
  · rintro ⟨x₀, y₀, c₁, c₂, hrot⟩
    obtain ⟨a, b, hab, hsub, hx₀not⟩ := exists_Ioo_subset_disjoint_pt hI₀ hI₀ne x₀
    obtain ⟨y, hy, hyne, _⟩ := exists_mem_ne_two_of_isOpen hJ₀ hJ₀ne y₀ y₀
    have heq : ∀ x ∈ Set.Ioo a b, y * (y - y₀) = -x * (x - x₀) := fun x hx ↦ by
      have hang := rotational_angular_eq hI₀ hJ₀ hrot (hsub hx) hy (fun h ↦ hx₀not (h ▸ hx)) hyne
      have hxpos : 0 < x := hI₀sub (hsub hx); have hypos : 0 < y := hJ₀sub hy
      rw [hpdX_eq hxpos hypos, hpdY_eq hxpos hypos] at hang
      have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hr] at hang; linarith
    have h1 : ∀ x ∈ Set.Ioo a b, (0 : ℝ) = -2 * x + x₀ := fun x hx ↦
      eq_deriv_on_Ioo heq (fun _ _ ↦ hasDerivAt_const _ (y * (y - y₀)))
        (fun t _ ↦ hasDerivAt_neg_mul_sub x₀ t) x hx
    let x := (a + b) / 2
    have hx : x ∈ Set.Ioo a b := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
    have h2 := eq_deriv_on_Ioo h1 (fun _ _ ↦ hasDerivAt_const _ (0 : ℝ))
      (fun t _ ↦ ((hasDerivAt_id t).const_mul (-2)).add_const x₀) x hx
    norm_num at h2
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hI₀ hI₀ne
    have ha_pos : 0 < a := hI₀sub (hsub ⟨le_rfl, hab.le⟩)
    have hcont : ContinuousOn f (Set.Icc a b) :=
      (Real.continuousOn_log.mono fun x hx hx0 ↦ by
        rw [Set.mem_singleton_iff] at hx0; linarith [hx.1]).neg
    refine not_exp_two_mul_eq_trig_on_Ioo (r := r) (k := k) (a₀ := a₀) (d := d₁)
      (neg_lt_neg (Real.log_lt_log ha_pos hab)) fun u hu ↦ ?_
    obtain ⟨x, hxab, hfx⟩ := intermediate_value_Ioo' hab.le hcont hu
    have hxpos : 0 < x := hI₀sub (hsub ⟨hxab.1.le, hxab.2.le⟩)
    have hderiv : deriv f x = -x⁻¹ := ((Real.hasDerivAt_log hxpos.ne').fun_neg).deriv
    have hexp : Real.exp (2 * u) = deriv f x ^ 2 := by
      rw [← hfx, show 2 * f x = Real.log (x ^ (-2 : ℤ)) by
        dsimp only [f]; rw [Real.log_zpow]; push_cast; ring,
        Real.exp_log (zpow_pos hxpos _), hderiv, neg_sq, inv_pow, zpow_neg, zpow_two, sq]
    rw [hexp, hf x (hsub ⟨hxab.1.le, hxab.2.le⟩), hfx]
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hI₀ hI₀ne
    have ha_pos : 0 < a := hI₀sub (hsub ⟨le_rfl, hab.le⟩)
    have hcont : ContinuousOn f (Set.Icc a b) :=
      (Real.continuousOn_log.mono fun x hx hx0 ↦ by
        rw [Set.mem_singleton_iff] at hx0; linarith [hx.1]).neg
    refine not_exp_two_mul_eq_hyp_on_Ioo (k := k) (a₀ := a₀) (d := d₁)
      (neg_lt_neg (Real.log_lt_log ha_pos hab)) hr fun u hu ↦ ?_
    obtain ⟨x, hxab, hfx⟩ := intermediate_value_Ioo' hab.le hcont hu
    have hxpos : 0 < x := hI₀sub (hsub ⟨hxab.1.le, hxab.2.le⟩)
    have hderiv : deriv f x = -x⁻¹ := ((Real.hasDerivAt_log hxpos.ne').fun_neg).deriv
    have hexp : Real.exp (2 * u) = deriv f x ^ 2 := by
      rw [← hfx, show 2 * f x = Real.log (x ^ (-2 : ℤ)) by
        dsimp only [f]; rw [Real.log_zpow]; push_cast; ring,
        Real.exp_log (zpow_pos hxpos _), hderiv, neg_sq, inv_pow, zpow_neg, zpow_two, sq]
    rw [hexp, hf x (hsub ⟨hxab.1.le, hxab.2.le⟩), hfx]

/-- **Counterexample 4 (vertically shifted homothetical surface, `Λ = 0`)**:
`f(x) = x`, `g(y) = log(cos y)`, `h(z) = -log(z - 1)` on `ℝ × (-π/2, π/2) × (1, ∞)` defines a
regular separable harmonic graph `φ(x, y) = 1 + exp x * cos y` that refutes literal
Proposition 1.2 and Theorem 1.4 on every nonempty open subrectangle. -/
theorem exists_counterexample_shifted_homothetical :
    ∃ (f g h : ℝ → ℝ) (I J K : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsSeparableFunctions f g h I J K ∧
      IsRegularSeparable f g h I J K ∧
      (separableSurface f g h I J K).Nonempty ∧
      Ω = rect I J ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0) ∧
      SatisfiesDirichletPDE 0 Ω φ ∧
      ∀ I₀ J₀ K₀ : Set ℝ,
        IsOpen I₀ → I₀.Nonempty → I₀ ⊆ I →
        IsOpen J₀ → J₀.Nonempty → J₀ ⊆ J →
        IsOpen K₀ → K₀.Nonempty → K₀ ⊆ K →
        ¬ IsTranslationGraphOn φ I₀ J₀ ∧
        ¬ IsHomotheticalGraphOn φ I₀ J₀ ∧
        ¬ IsRotationalGraphOn 0 φ I₀ J₀ ∧
        ¬ IsFirstIntegralTrigOn f g h I₀ J₀ K₀ ∧
        ¬ IsFirstIntegralHypOn f g h I₀ J₀ K₀ := by
  let f : ℝ → ℝ := fun x ↦ x
  let g : ℝ → ℝ := fun y ↦ Real.log (Real.cos y)
  let h : ℝ → ℝ := fun z ↦ -Real.log (z - 1)
  let I : Set ℝ := Set.univ
  let J : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let K : Set ℝ := Set.Ioi 1
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := rect I J
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + Real.exp (p 0) * Real.cos (p 1)
  have hsep : IsSeparableFunctions f g h I J K := by
    rw [isSeparableFunctions_iff]
    exact ⟨isOpen_univ, ordConnected_univ, ⟨0, trivial⟩,
      isOpen_Ioo, ordConnected_Ioo, ⟨0, neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩,
      isOpen_Ioi, ordConnected_Ioi, ⟨2, one_lt_two⟩,
      contDiff_id.contDiffOn,
      Real.contDiffOn_log.comp Real.contDiff_cos.contDiffOn
        fun y hy ↦ (Real.cos_pos_of_mem_Ioo hy).ne',
      (Real.contDiffOn_log.comp (contDiffOn_id.sub contDiffOn_const)
        fun z hz ↦ (sub_pos.mpr hz).ne').neg⟩
  have hreg : IsRegularSeparable f g h I J K := by
    rw [isRegularSeparable_iff]; intro x _ y _ z _ _
    rw [show deriv f x = 1 from (hasDerivAt_id x).deriv]; positivity
  have hsurf : (separableSurface f g h I J K).Nonempty :=
    ⟨(0, 0, 2), (mem_separableSurface_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨trivial, ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩, one_lt_two,
        by simp [f, g, h, show (2 : ℝ) - 1 = 1 by norm_num]⟩⟩
  have hΩ_open : IsOpen Ω := isOpen_rect isOpen_univ isOpen_Ioo
  have hΩ_ne : Ω.Nonempty := ⟨pt 0 0, (mem_rect_iff _ _ _).mpr
    ⟨trivial, by
      simp only [J, pt_one, Set.mem_Ioo]
      exact ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩⟩⟩
  have hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0 := by
    intro p hp; have hy : p 1 ∈ J := ((mem_rect_iff _ _ _).mp hp).2
    have hcos : 0 < Real.cos (p 1) := Real.cos_pos_of_mem_Ioo hy
    refine ⟨trivial, hy,
      show 1 < φ p by dsimp only [φ]; linarith [mul_pos (Real.exp_pos (p 0)) hcos], ?_⟩
    dsimp only [f, g, h, φ]
    rw [add_sub_cancel_left, Real.log_mul (Real.exp_pos _).ne' hcos.ne', Real.log_exp]; ring
  have hφ_cd : ContDiffOn ℝ 2 φ Ω :=
    (contDiff_const.add ((Real.contDiff_exp.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (Real.contDiff_cos.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).contDiffOn
  have hasDeriv_pdX : ∀ x y : ℝ, HasDerivAt (fun t ↦ φ (pt t y)) (Real.exp x * Real.cos y) x :=
    fun x y ↦ by
      have hfun : (fun t ↦ φ (pt t y)) = fun t ↦ 1 + Real.exp t * Real.cos y :=
        funext fun t ↦ by simp only [φ, pt_zero, pt_one]
      rw [hfun]; exact ((Real.hasDerivAt_exp x).mul_const (Real.cos y)).const_add 1
  have hpdX_eq : ∀ x y : ℝ, pdX φ x y = Real.exp x * Real.cos y := fun x y ↦ by
    rw [pdX_def]; exact (hasDeriv_pdX x y).deriv
  have hasDeriv_pdXX : ∀ x y : ℝ, HasDerivAt (fun t ↦ pdX φ t y) (Real.exp x * Real.cos y) x :=
    fun x y ↦ by
      rw [show (fun t ↦ pdX φ t y) = fun t ↦ Real.exp t * Real.cos y from
        funext fun t ↦ hpdX_eq t y]
      exact (Real.hasDerivAt_exp x).mul_const (Real.cos y)
  have hpdXX_eq : ∀ x y : ℝ, pdXX φ x y = Real.exp x * Real.cos y := fun x y ↦ by
    rw [pdXX_def]; exact (hasDeriv_pdXX x y).deriv
  have hasDeriv_pdY : ∀ x y : ℝ,
      HasDerivAt (fun s ↦ φ (pt x s)) (-(Real.exp x * Real.sin y)) y := fun x y ↦ by
    have hfun : (fun s ↦ φ (pt x s)) = fun s ↦ 1 + Real.exp x * Real.cos s :=
      funext fun s ↦ by simp only [φ, pt_zero, pt_one]
    rw [hfun]
    exact (((Real.hasDerivAt_cos y).const_mul (Real.exp x)).const_add 1).congr_deriv (by ring)
  have hpdY_eq : ∀ x y : ℝ, pdY φ x y = -(Real.exp x * Real.sin y) := fun x y ↦ by
    rw [pdY_def]; exact (hasDeriv_pdY x y).deriv
  have hpdYY_eq : ∀ x y : ℝ, pdYY φ x y = -(Real.exp x * Real.cos y) := fun x y ↦ by
    rw [pdYY_def, show (fun s ↦ pdY φ x s) = fun s ↦ -(Real.exp x * Real.sin s) from
      funext fun s ↦ hpdY_eq x s]
    exact (((Real.hasDerivAt_sin y).const_mul (Real.exp x)).fun_neg).deriv.trans (by ring)
  have hPDE : SatisfiesDirichletPDE 0 Ω φ := by
    rw [satisfiesDirichletPDE_pt_iff hΩ_open]
    exact ⟨hφ_cd, fun x y _ ↦ by rw [hpdXX_eq x y, hpdYY_eq x y]; ring⟩
  refine ⟨f, g, h, I, J, K, Ω, φ, hsep, hreg, hsurf, rfl, hΩ_open, hΩ_ne, hgraph, hPDE,
    fun I₀ J₀ K₀ hI₀ hI₀ne hI₀sub hJ₀ hJ₀ne hJ₀sub _ _ _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, (not_id_firstIntegral hI₀ hI₀ne).1, (not_id_firstIntegral hI₀ hI₀ne).2⟩
  · intro ht
    obtain ⟨x, hx⟩ := hI₀ne
    obtain ⟨y, hy, hy0, _⟩ := exists_mem_ne_two_of_isOpen hJ₀ hJ₀ne 0 0
    have hd0 := deriv_pdX_eq_zero_of_isTranslationGraphOn hI₀ hJ₀
      (fun t _ s _ ↦ (hasDeriv_pdX t s).congr_deriv (hpdX_eq t s).symm) ht hx hy
    rw [show (fun s ↦ pdX φ x s) = fun s ↦ Real.exp x * Real.cos s from
      funext fun s ↦ hpdX_eq x s] at hd0
    have hd1 := ((Real.hasDerivAt_cos y).const_mul (Real.exp x)).deriv
    rw [hd0] at hd1
    have hsin : Real.sin y = 0 :=
      (mul_eq_zero.mp (by linarith : Real.exp x * Real.sin y = 0)).resolve_left
        (Real.exp_pos x).ne'
    exact hy0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(hJ₀sub hy).1, Real.pi_pos])
      (by linarith [(hJ₀sub hy).2, Real.pi_pos])).mp hsin)
  · obtain ⟨x, hx⟩ := hI₀ne
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hJ₀ hJ₀ne
    let m := (a + b) / 2
    have ha_lt_m : a < m := by dsimp only [m]; linarith
    have hm_lt_b : m < b := by dsimp only [m]; linarith
    have ha : a ∈ J₀ := hsub ⟨le_rfl, hab.le⟩
    have hm : m ∈ J₀ := hsub ⟨ha_lt_m.le, hm_lt_b.le⟩
    have hb : b ∈ J₀ := hsub ⟨hab.le, le_rfl⟩
    intro hh
    have hneX : ∀ t ∈ I₀, ∀ s ∈ J₀, pdX φ t s ≠ 0 := fun t _ s hs ↦ by
      rw [hpdX_eq t s]
      exact mul_ne_zero (Real.exp_pos t).ne' (Real.cos_pos_of_mem_Ioo (hJ₀sub hs)).ne'
    have hrel_am := (homothetical_pdX_relations hI₀
      (fun t _ s _ ↦ (hasDeriv_pdX t s).congr_deriv (hpdX_eq t s).symm)
      (fun t _ s _ ↦ (hasDeriv_pdXX t s).congr_deriv (hpdXX_eq t s).symm)
      hneX hh hx ha hm).1
    have hrel_mb := (homothetical_pdX_relations hI₀
      (fun t _ s _ ↦ (hasDeriv_pdX t s).congr_deriv (hpdX_eq t s).symm)
      (fun t _ s _ ↦ (hasDeriv_pdXX t s).congr_deriv (hpdXX_eq t s).symm)
      hneX hh hx hm hb).1
    rw [hpdX_eq x a, hpdX_eq x m] at hrel_am; rw [hpdX_eq x m, hpdX_eq x b] at hrel_mb
    simp only [φ, pt_zero, pt_one] at hrel_am hrel_mb
    have hcos_am : Real.cos a = Real.cos m := by
      linarith [(mul_eq_zero.mp (by linarith : Real.exp x * (Real.cos m - Real.cos a) = 0)
        ).resolve_left (Real.exp_pos x).ne']
    have hcos_mb : Real.cos m = Real.cos b := by
      linarith [(mul_eq_zero.mp (by linarith : Real.exp x * (Real.cos b - Real.cos m) = 0)
        ).resolve_left (Real.exp_pos x).ne']
    have haJ := hJ₀sub ha; have hmJ := hJ₀sub hm; have hbJ := hJ₀sub hb
    rcases le_total 0 m with hm_nn | hm_neg
    · linarith [Real.strictAntiOn_cos
        ⟨hm_nn, hmJ.2.le.trans (by linarith [Real.pi_pos])⟩
        ⟨hm_nn.trans hm_lt_b.le, hbJ.2.le.trans (by linarith [Real.pi_pos])⟩ hm_lt_b]
    · have : Real.cos a < Real.cos m := by
        rw [← Real.cos_neg a, ← Real.cos_neg m]
        exact Real.strictAntiOn_cos ⟨by linarith, by linarith [hmJ.1, Real.pi_pos]⟩
          ⟨by linarith, by linarith [haJ.1, Real.pi_pos]⟩ (by linarith)
      linarith
  · rintro ⟨x₀, y₀, c₁, c₂, hrot⟩
    obtain ⟨y, hy, hy0, hy₀ne⟩ := exists_mem_ne_two_of_isOpen hJ₀ hJ₀ne 0 y₀
    have hpick : ∀ x ∈ I₀, x ≠ x₀ → (y - y₀) * Real.cos y = -(x - x₀) * Real.sin y :=
      fun x hx hxne ↦ by
        have hang := rotational_angular_eq hI₀ hJ₀ hrot hx hy hxne hy₀ne
        rw [hpdX_eq x y, hpdY_eq x y] at hang
        have he : Real.exp x * ((y - y₀) * Real.cos y + (x - x₀) * Real.sin y) = 0 := by linarith
        linarith [(mul_eq_zero.mp he).resolve_left (Real.exp_pos x).ne']
    obtain ⟨x₃, hx₃, hx₃ne, _⟩ := exists_mem_ne_two_of_isOpen hI₀ hI₀ne x₀ x₀
    obtain ⟨x₄, hx₄, hx₄ne, hx₄3⟩ := exists_mem_ne_two_of_isOpen hI₀ hI₀ne x₀ x₃
    have he1 := hpick x₃ hx₃ hx₃ne; have he2 := hpick x₄ hx₄ hx₄ne
    have hsin : Real.sin y = 0 :=
      (mul_eq_zero.mp (by linarith : (x₄ - x₃) * Real.sin y = 0)).resolve_left
        (sub_ne_zero.mpr hx₄3)
    exact hy0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(hJ₀sub hy).1, Real.pi_pos])
      (by linarith [(hJ₀sub hy).2, Real.pi_pos])).mp hsin)

/-- **Counterexample 5 (shifted-axis rotational surface, `Λ = 0`)**:
`f(x) = (x - 1)²`, `g(y) = y²`, `h(z) = -exp z` on `(1, ∞) × (0, ∞) × ℝ` defines a regular
separable harmonic graph `φ(x, y) = log((x - 1)² + y²)` that satisfies general-axis `\eqref{sol4}`
about `(1, 0)` while refuting centered `\eqref{sol4}` about `(0, 0)`, translation, homothetical,
and `\eqref{ss1}` / `\eqref{ss2}` on every nonempty open subrectangle. -/
theorem exists_counterexample_shifted_rotational_axis :
    ∃ (f g h : ℝ → ℝ) (I J K : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsSeparableFunctions f g h I J K ∧
      IsRegularSeparable f g h I J K ∧
      (separableSurface f g h I J K).Nonempty ∧
      Ω = rect I J ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0) ∧
      SatisfiesDirichletPDE 0 Ω φ ∧
      IsRotationalGraphOn 0 φ I J ∧
      ∀ I₀ J₀ K₀ : Set ℝ,
        IsOpen I₀ → I₀.Nonempty → I₀ ⊆ I →
        IsOpen J₀ → J₀.Nonempty → J₀ ⊆ J →
        IsOpen K₀ → K₀.Nonempty → K₀ ⊆ K →
        ¬ IsTranslationGraphOn φ I₀ J₀ ∧
        ¬ IsHomotheticalGraphOn φ I₀ J₀ ∧
        ¬ IsCenteredRotationalGraphOn 0 φ I₀ J₀ ∧
        ¬ IsFirstIntegralTrigOn f g h I₀ J₀ K₀ ∧
        ¬ IsFirstIntegralHypOn f g h I₀ J₀ K₀ := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  let g : ℝ → ℝ := fun y ↦ y ^ 2
  let h : ℝ → ℝ := fun z ↦ -Real.exp z
  let I : Set ℝ := Set.Ioi 1
  let J : Set ℝ := Set.Ioi 0
  let K : Set ℝ := Set.univ
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := rect I J
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Real.log ((p 0 - 1) ^ 2 + p 1 ^ 2)
  have hrad_pos : ∀ {x y : ℝ}, y ∈ J → 0 < (x - 1) ^ 2 + y ^ 2 := fun {x y} hy ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  have hsep : IsSeparableFunctions f g h I J K := by
    rw [isSeparableFunctions_iff]
    exact ⟨isOpen_Ioi, ordConnected_Ioi, ⟨2, one_lt_two⟩,
      isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      isOpen_univ, ordConnected_univ, ⟨0, trivial⟩,
      ((contDiff_id.sub contDiff_const).pow 2).contDiffOn,
      (contDiff_id.pow 2).contDiffOn, Real.contDiff_exp.neg.contDiffOn⟩
  have hreg : IsRegularSeparable f g h I J K := by
    rw [isRegularSeparable_iff]; intro x _ y _ z _ _
    rw [show deriv h z = -Real.exp z from (Real.hasDerivAt_exp z).fun_neg.deriv, neg_sq]
    positivity
  have hsurf : (separableSurface f g h I J K).Nonempty :=
    ⟨(2, 1, Real.log 2), (mem_separableSurface_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨one_lt_two, zero_lt_one, trivial, by simp [f, g, h, Real.exp_log two_pos]; norm_num⟩⟩
  have hΩ_open : IsOpen Ω := isOpen_rect isOpen_Ioi isOpen_Ioi
  have hΩ_ne : Ω.Nonempty := ⟨pt 2 1, (mem_rect_iff _ _ _).mpr ⟨by simp [I], by simp [J]⟩⟩
  have hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0 := by
    intro p hp; obtain ⟨hx, hy⟩ := (mem_rect_iff _ _ _).mp hp
    refine ⟨hx, hy, trivial, ?_⟩
    dsimp only [f, g, h, φ]; rw [Real.exp_log (hrad_pos hy)]; ring
  have hPDE : SatisfiesDirichletPDE 0 Ω φ := by
    have hrot_pde := satisfiesDirichletPDE_rotational_of_eq (Λ := 0) (x₀ := 1) (y₀ := 0)
      (c₁ := 1) (c₂ := 0) isOpen_Ioi subset_rfl (ρ := Real.log) fun r _ ↦ by ring
    have hsub : Ω ⊆ rotDomain 1 0 (Set.Ioi 0) := fun p hp ↦ by
      rw [mem_rotDomain_iff, sub_zero]; exact hrad_pos ((mem_rect_iff _ _ _).mp hp).2
    rw [satisfiesDirichletPDE_iff] at hrot_pde ⊢
    refine ⟨(hrot_pde.1.mono hsub).congr fun p _ ↦ by simp [φ], fun p hp ↦ ?_⟩
    have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log ((q 0 - 1) ^ 2 + (q 1 - 0) ^ 2)) =
        φ := by ext q; simp [φ]
    rw [← heq]; exact hrot_pde.2 p (hsub hp)
  have hrot_10 : IsRotationalGraphOn 0 φ I J := by
    rw [isRotationalGraphOn_iff]
    exact ⟨1, 0, 1, 0, fun x _ y _ ↦ by
      simp only [φ, pt_zero, pt_one, sub_zero, zero_div, zero_mul, add_zero, one_mul]⟩
  have hasDeriv_pdX : ∀ {x y : ℝ}, y ∈ J →
      HasDerivAt (fun t ↦ φ (pt t y)) (2 * (x - 1) / ((x - 1) ^ 2 + y ^ 2)) x :=
    fun {x y} hy ↦ by
      have hfun : (fun t ↦ φ (pt t y)) = fun t ↦ Real.log ((t - 1) ^ 2 + y ^ 2) :=
        funext fun t ↦ by simp only [φ, pt_zero, pt_one]
      rw [hfun]
      exact (((hasDerivAt_sq_sub x 1).add_const (y ^ 2)).log (hrad_pos hy).ne').congr_deriv
        (by ring)
  have hpdX_eq : ∀ {x y : ℝ}, y ∈ J → pdX φ x y = 2 * (x - 1) / ((x - 1) ^ 2 + y ^ 2) :=
    fun {x y} hy ↦ by rw [pdX_def]; exact (hasDeriv_pdX hy).deriv
  have hasDeriv_pdXX : ∀ {x y : ℝ}, y ∈ J →
      HasDerivAt (fun t ↦ pdX φ t y)
        (2 * (y ^ 2 - (x - 1) ^ 2) / ((x - 1) ^ 2 + y ^ 2) ^ 2) x := fun {x y} hy ↦ by
    have hd := hasDerivAt_fun_div (((hasDerivAt_id x).sub_const 1).const_mul 2)
      ((hasDerivAt_sq_sub x 1).add_const (y ^ 2)) (hrad_pos hy).ne'
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hpdX_eq hy)).congr_deriv
      (by simp only [id_eq]; ring)
  have hpdXX_eq : ∀ {x y : ℝ}, y ∈ J →
      pdXX φ x y = 2 * (y ^ 2 - (x - 1) ^ 2) / ((x - 1) ^ 2 + y ^ 2) ^ 2 :=
    fun {x y} hy ↦ by rw [pdXX_def]; exact (hasDeriv_pdXX hy).deriv
  have hasDeriv_pdY : ∀ {x y : ℝ}, y ∈ J →
      HasDerivAt (fun s ↦ φ (pt x s)) (2 * y / ((x - 1) ^ 2 + y ^ 2)) y := fun {x y} hy ↦ by
    have hfun : (fun s ↦ φ (pt x s)) = fun s ↦ Real.log ((x - 1) ^ 2 + s ^ 2) :=
      funext fun s ↦ by simp only [φ, pt_zero, pt_one]
    rw [hfun]
    exact (((hasDerivAt_sq y).const_add ((x - 1) ^ 2)).log (hrad_pos hy).ne').congr_deriv
      (by ring)
  have hpdY_eq : ∀ {x y : ℝ}, y ∈ J → pdY φ x y = 2 * y / ((x - 1) ^ 2 + y ^ 2) :=
    fun {x y} hy ↦ by rw [pdY_def]; exact (hasDeriv_pdY hy).deriv
  refine ⟨f, g, h, I, J, K, Ω, φ, hsep, hreg, hsurf, rfl, hΩ_open, hΩ_ne, hgraph, hPDE,
    hrot_10, fun I₀ J₀ K₀ hI₀ hI₀ne hI₀sub hJ₀ hJ₀ne hJ₀sub _ _ _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ht
    obtain ⟨x, hx⟩ := hI₀ne; obtain ⟨y, hy⟩ := hJ₀ne
    have hxI := hI₀sub hx; have hyJ := hJ₀sub hy
    have hd0 := deriv_pdX_eq_zero_of_isTranslationGraphOn hI₀ hJ₀
      (fun t _ s hs ↦ (hasDeriv_pdX (hJ₀sub hs)).congr_deriv (hpdX_eq (hJ₀sub hs)).symm) ht hx hy
    have hev : (fun s : ℝ ↦ 2 * (x - 1) / ((x - 1) ^ 2 + s ^ 2)) =ᶠ[𝓝 y] fun s ↦ pdX φ x s :=
      eventually_of_mem (hJ₀.mem_nhds hy) fun s hs ↦ (hpdX_eq (hJ₀sub hs)).symm
    have hrpos : (x - 1) ^ 2 + y ^ 2 ≠ 0 := (hrad_pos hyJ).ne'
    have hd1 := hasDerivAt_fun_div (hasDerivAt_const y (2 * (x - 1)))
      ((hasDerivAt_sq y).const_add ((x - 1) ^ 2)) hrpos
    rw [← hev.deriv_eq, hd1.deriv] at hd0
    have hnum := (div_eq_zero_iff.mp hd0).resolve_right (pow_ne_zero 2 hrpos)
    have hx1 : 0 < x - 1 := sub_pos.mpr hxI; have hy0 : 0 < y := hyJ; nlinarith
  · obtain ⟨x, hx⟩ := hI₀ne
    obtain ⟨y₁, hy₁, y₂, hy₂, hylt⟩ := exists_two_lt_of_isOpen hJ₀ hJ₀ne
    intro hh
    have hrel := (homothetical_pdX_relations hI₀
      (fun t _ s hs ↦ (hasDeriv_pdX (hJ₀sub hs)).congr_deriv (hpdX_eq (hJ₀sub hs)).symm)
      (fun t _ s hs ↦ (hasDeriv_pdXX (hJ₀sub hs)).congr_deriv (hpdXX_eq (hJ₀sub hs)).symm)
      (fun t ht s hs ↦ by
        rw [hpdX_eq (hJ₀sub hs)]
        have : 0 < t - 1 := sub_pos.mpr (hI₀sub ht); have : 0 < s := hJ₀sub hs; positivity)
      hh hx hy₁ hy₂).2
    have hxI := hI₀sub hx; have hy₁J := hJ₀sub hy₁; have hy₂J := hJ₀sub hy₂
    rw [hpdXX_eq hy₁J, hpdXX_eq hy₂J, hpdX_eq hy₁J, hpdX_eq hy₂J] at hrel
    have hr₁ : (x - 1) ^ 2 + y₁ ^ 2 ≠ 0 := (hrad_pos hy₁J).ne'
    have hr₂ : (x - 1) ^ 2 + y₂ ^ 2 ≠ 0 := (hrad_pos hy₂J).ne'
    have hcross : (x - 1) ^ 3 * (y₁ ^ 2 - y₂ ^ 2) = 0 := by
      field_simp [hr₁, hr₂] at hrel; linarith
    have hysq : y₁ ^ 2 = y₂ ^ 2 := by
      linarith [(mul_eq_zero.mp hcross).resolve_left (pow_ne_zero 3 (sub_pos.mpr hxI).ne')]
    nlinarith [show 0 < y₁ from hy₁J, show 0 < y₂ from hy₂J]
  · intro hcrot; rw [isCenteredRotationalGraphOn_iff] at hcrot
    obtain ⟨c₁, c₂, hcrot'⟩ := hcrot
    obtain ⟨x, hx⟩ := hI₀ne; obtain ⟨y, hy⟩ := hJ₀ne
    have hxI := hI₀sub hx; have hyJ := hJ₀sub hy
    have hrot : ∀ u ∈ I₀, ∀ v ∈ J₀,
        φ (pt u v) = c₁ * Real.log ((u - 0) ^ 2 + (v - 0) ^ 2) +
          ((0 : ℝ) / 8) * ((u - 0) ^ 2 + (v - 0) ^ 2) + c₂ := fun u hu v hv ↦ by
      simpa only [sub_zero] using hcrot' u hu v hv
    have hang := rotational_angular_eq hI₀ hJ₀ hrot hx hy
      (by linarith [show 1 < x from hxI]) (by linarith [show 0 < y from hyJ])
    rw [sub_zero, sub_zero, hpdX_eq hyJ, hpdY_eq hyJ] at hang
    have hr : (x - 1) ^ 2 + y ^ 2 ≠ 0 := (hrad_pos hyJ).ne'
    have hy0 : y = 0 := by field_simp [hr] at hang; linarith
    linarith [show 0 < y from hyJ]
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hI₀ hI₀ne
    have ha_gt : 1 < a := hI₀sub (hsub ⟨le_rfl, hab.le⟩)
    have hfa_lt : f a < f b := by dsimp only [f]; nlinarith
    have hcont : ContinuousOn f (Set.Icc a b) :=
      ((continuous_id.sub continuous_const).pow 2).continuousOn
    refine not_quad_eq_trig_on_Ioo (p₂ := 0) (p₁ := 4) (p₀ := 0) (a₀ := a₀) (d := d₁)
      hfa_lt hr hk fun u hu ↦ ?_
    obtain ⟨x, hxab, hfx⟩ := intermediate_value_Ioo hab.le hcont hu
    have h4u : 0 * u ^ 2 + 4 * u + 0 = deriv f x ^ 2 := by
      rw [← hfx, (hasDerivAt_sq_sub x 1).deriv]; dsimp only [f]; ring
    rw [h4u, hf x (hsub ⟨hxab.1.le, hxab.2.le⟩), hfx]
  · rintro ⟨r, k, c, a₀, d₁, d₂, hr, hk, _, hf, _, _⟩
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_of_isOpen hI₀ hI₀ne
    have ha_gt : 1 < a := hI₀sub (hsub ⟨le_rfl, hab.le⟩)
    have hfa_lt : f a < f b := by dsimp only [f]; nlinarith
    have hcont : ContinuousOn f (Set.Icc a b) :=
      ((continuous_id.sub continuous_const).pow 2).continuousOn
    refine not_quad_eq_hyp_on_Ioo (p₂ := 0) (p₁ := 4) (p₀ := 0) (a₀ := a₀) (d := d₁)
      hfa_lt hr hk fun u hu ↦ ?_
    obtain ⟨x, hxab, hfx⟩ := intermediate_value_Ioo hab.le hcont hu
    have h4u : 0 * u ^ 2 + 4 * u + 0 = deriv f x ^ 2 := by
      rw [← hfx, (hasDerivAt_sq_sub x 1).deriv]; dsimp only [f]; ring
    rw [h4u, hf x (hsub ⟨hxab.1.le, hxab.2.le⟩), hfx]

end Counterexamples

end Papers.arxiv_2605_13033
