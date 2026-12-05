module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, "A proof of the Szegő
   conjecture on Jacobi extrema", arXiv:2608.01404, https://arxiv.org/abs/2608.01404. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_01404/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Normalized Jacobi Polynomials, Relative Extrema, Angular Equation, and Prüfer Lift

Develops the right-endpoint normalized Jacobi polynomial `Polynomial.normalizedJacobiPoly`, its
Chebyshev first-kind specialization at `(-1 / 2, -1 / 2)`, the characterization and canonical
decreasing enumeration `Polynomial.jacobiExtremum` of the relative maxima of `|P_n^{(α, β)}|` on
`[-1, 1]`, the singular oscillatory angular equation under `x = cos θ`, and the real-analytic
Prüfer amplitude and phase lift `(r_n, φ_n)`.

## Main declarations

* Strict relative maxima on subsets: `IsStrictLocalMaxOn`, `isStrictLocalMaxOn_def`,
  `isStrictLocalMaxOn_iff`, `IsStrictLocalMaxOn.isLocalMaxOn`.
* Normalized Jacobi polynomials and Chebyshev corner: `Polynomial.normalizedJacobiPoly`,
  `Polynomial.eval_one_normalizedJacobiPoly`, `Polynomial.eval_neg_one_normalizedJacobiPoly`,
  `Polynomial.normalizedJacobiPoly_ode`, `Polynomial.eval_one_derivative_normalizedJacobiPoly`,
  `Polynomial.eval_neg_one_derivative_normalizedJacobiPoly`,
  `Polynomial.derivative_normalizedJacobiPoly_succ`, `Polynomial.normalizedJacobiPoly_neg_half`,
  `Polynomial.eval_cos_normalizedJacobiPoly_neg_half`.
* Relative maxima on `[-1, 1]` and decreasing enumeration: `Polynomial.jacobiLocalMaxSet`,
  `Polynomial.isLocalMaxOn_abs_jacobiPoly_iff_normalized`,
  `Polynomial.isStrictLocalMaxOn_abs_jacobiPoly_one`,
  `Polynomial.isStrictLocalMaxOn_abs_jacobiPoly_neg_one`, `Polynomial.mem_jacobiLocalMaxSet_iff`,
  `Polynomial.isStrictLocalMaxOn_of_mem_jacobiLocalMaxSet`, `Polynomial.jacobiExtremum`,
  `Polynomial.strictAntiOn_jacobiExtremum`, `Polynomial.image_jacobiExtremum_Iic`,
  `Polynomial.eq_jacobiExtremum_of_strictAntiOn`,
  `Polynomial.abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum`,
  `Polynomial.normalizedJacobiPoly_extremum_reversed_zero_neg_three_quarters`.
* Angular equation and damping coefficient bijection: `Polynomial.jacobiAngularY`,
  `Polynomial.jacobiFreq`, `Polynomial.jacobiAngularCoeff`, `Polynomial.jacobiCoeffZero`,
  `Polynomial.jacobiAngularY_ode`, `Polynomial.jacobiAngularCoeff_eq_cot_sub_tan`,
  `Polynomial.hasDerivAt_jacobiAngularCoeff`, `Polynomial.strictAntiOn_jacobiAngularCoeff`,
  `Polynomial.bijOn_jacobiAngularCoeff`, `Polynomial.jacobiAngularCoeff_pos_iff`,
  `Polynomial.jacobiAngularCoeff_neg_iff`.
* Prüfer amplitude and phase lift: `Polynomial.jacobiPruferAmp`,
  `Polynomial.jacobiPruferPhaseSpeed`, `Polynomial.jacobiPruferPhase`,
  `Polynomial.contDiff_jacobiPruferAmp`, `Polynomial.contDiff_jacobiPruferPhase`,
  `Polynomial.jacobiAngularY_eq_mul_cos`, `Polynomial.deriv_jacobiAngularY_eq_neg_mul_sin`,
  `Polynomial.eq_jacobiPruferPhase_of_continuousOn`,
  `Polynomial.hasDerivAt_jacobiPruferPhase_on_Ioo`,
  `Polynomial.hasDerivAt_jacobiPruferAmp_on_Ioo`, `Polynomial.deriv_jacobiPruferAmp_div_self`.

## Source correspondence

* `SzegoConj.tex`:
  - Section 1 (normalization, Chebyshev corner, and relative maxima enumeration):
    `Polynomial.normalizedJacobiPoly` through
    `Polynomial.abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum`.
  - `\label{rem:outside-range}`: `Polynomial.abs_eval_normalizedJacobiPoly_one_jacobiExtremum_one`,
    `Polynomial.abs_eval_normalizedJacobiPoly_two_jacobiExtremum_one`,
    `Polynomial.normalizedJacobiPoly_extremum_reversed_zero_neg_three_quarters`.
  - Section 2, *The angular equation*: `Polynomial.jacobiAngularY` through
    `Polynomial.jacobiAngularCoeff_neg_iff`.
  - Section 2, *Prüfer variables*: `Polynomial.jacobiPruferAmp` through
    `Polynomial.deriv_jacobiPruferAmp_div_self`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_01404

open Filter MeasureTheory Topology _root_.Polynomial

/-- `IsStrictLocalMaxOn f s a` means `f x < f a` for all `x ∈ s \ {a}` near `a`. -/
def IsStrictLocalMaxOn {α β : Type*} [TopologicalSpace α] [Preorder β]
    (f : α → β) (s : Set α) (a : α) : Prop := ∀ᶠ x in 𝓝[s \ {a}] a, f x < f a

theorem isStrictLocalMaxOn_def {α β : Type*} [TopologicalSpace α] [Preorder β]
    (f : α → β) (s : Set α) (a : α) :
    IsStrictLocalMaxOn f s a = (∀ᶠ x in 𝓝[s \ {a}] a, f x < f a) := by rfl

@[simp, grind =]
theorem isStrictLocalMaxOn_iff {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f : α → β} {s : Set α} {a : α} :
    IsStrictLocalMaxOn f s a ↔ ∀ᶠ x in 𝓝[s \ {a}] a, f x < f a := by rfl

/-- Every strict local maximum of `f` on `s` at `a` is a local maximum of `f` on `s` at `a`. -/
theorem IsStrictLocalMaxOn.isLocalMaxOn {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f : α → β} {s : Set α} {a : α} (h : IsStrictLocalMaxOn f s a) : IsLocalMaxOn f s a := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  rw [isStrictLocalMaxOn_iff, eventually_nhdsWithin_iff] at h
  filter_upwards [h] with x hx hxs
  by_cases hxa : x = a
  · exact hxa ▸ le_rfl
  · exact (hx ⟨hxs, hxa⟩).le

namespace Polynomial

/-! ### 1. Normalized Jacobi Polynomial and Chebyshev Corner -/

section NormalizedJacobiPoly

private lemma factorial_mul_choose_eq_ascPochhammer {r : ℝ} (n : ℕ) :
    (n.factorial : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n.factorial : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

/-- Jacobi polynomial normalized at `1`: `p_n^{(α, β)}(X) = P_n^{(α, β)}(X) / P_n^{(α, β)}(1)`. -/
noncomputable def normalizedJacobiPoly (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C ((jacobiPoly ℝ α β n).eval 1)⁻¹ * jacobiPoly ℝ α β n

theorem normalizedJacobiPoly_def (α β : ℝ) (n : ℕ) :
    normalizedJacobiPoly α β n = C ((jacobiPoly ℝ α β n).eval 1)⁻¹ * jacobiPoly ℝ α β n := by rfl

@[simp, grind =]
theorem normalizedJacobiPoly_zero (α β : ℝ) : normalizedJacobiPoly α β 0 = 1 := by
  simp [normalizedJacobiPoly_def]

/-- Pointwise evaluation of `normalizedJacobiPoly α β n` as a quotient by `P_n^{(α, β)}(1)`. -/
theorem eval_normalizedJacobiPoly (α β : ℝ) (n : ℕ) (x : ℝ) :
    (normalizedJacobiPoly α β n).eval x =
      (jacobiPoly ℝ α β n).eval x / (jacobiPoly ℝ α β n).eval 1 := by
  rw [normalizedJacobiPoly_def, eval_mul, eval_C, div_eq_inv_mul]

@[simp, grind =]
theorem eval_one_normalizedJacobiPoly {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (normalizedJacobiPoly α β n).eval 1 = 1 := by
  rw [eval_normalizedJacobiPoly, div_self (eval_one_jacobiPoly_pos hα β n).ne']

/-- Left-endpoint value of `normalizedJacobiPoly` via generalized binomials (`-1 < α`). -/
theorem eval_neg_one_normalizedJacobiPoly_eq_choose {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (normalizedJacobiPoly α β n).eval (-1) =
      (-1 : ℝ) ^ n * (Ring.choose (β + n) n / Ring.choose (α + n) n) := by
  have _ := eval_one_jacobiPoly_pos hα β n
  rw [eval_normalizedJacobiPoly, eval_neg_one_jacobiPoly, eval_one_jacobiPoly, mul_div_assoc]

/-- Left-endpoint value `p_n^{(α, β)}(-1) = (-1)^n (β + 1)_n / (α + 1)_n` for `-1 < α`. -/
theorem eval_neg_one_normalizedJacobiPoly {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (normalizedJacobiPoly α β n).eval (-1) =
      (-1 : ℝ) ^ n * ((ascPochhammer ℝ n).eval (β + 1) / (ascPochhammer ℝ n).eval (α + 1)) := by
  rw [eval_neg_one_normalizedJacobiPoly_eq_choose hα β n]
  have h1 := factorial_mul_choose_eq_ascPochhammer (r := β + 1) n
  have h2 := factorial_mul_choose_eq_ascPochhammer (r := α + 1) n
  rw [show β + 1 + (n : ℝ) - 1 = β + n by ring] at h1
  rw [show α + 1 + (n : ℝ) - 1 = α + n by ring] at h2
  rw [← h1, ← h2, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Alternating left-endpoint positivity `0 < (-1)^n p_n^{(α, β)}(-1)` for `-1 < α, β`. -/
theorem eval_neg_one_normalizedJacobiPoly_sign {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (normalizedJacobiPoly α β n).eval (-1) := by
  rw [eval_normalizedJacobiPoly, ← mul_div_assoc]
  exact div_pos (eval_neg_one_jacobiPoly_sign α hβ n) (eval_one_jacobiPoly_pos hα β n)

/-- Nonvanishing at the left endpoint `p_n^{(α, β)}(-1) ≠ 0` for `-1 < α` and `-1 < β`. -/
theorem eval_neg_one_normalizedJacobiPoly_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (normalizedJacobiPoly α β n).eval (-1) ≠ 0 := fun hz ↦ by
  have hpos := eval_neg_one_normalizedJacobiPoly_sign hα hβ n
  rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Nonvanishing of `normalizedJacobiPoly α β n` for `-1 < α`. -/
theorem normalizedJacobiPoly_ne_zero {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    normalizedJacobiPoly α β n ≠ 0 := fun hz ↦ by
  have h1 := eval_one_normalizedJacobiPoly hα β n; rw [hz, eval_zero] at h1; exact zero_ne_one h1

/-- Exact natural degree `natDegree (normalizedJacobiPoly α β n) = n` for `-1 < α` and `-1 < β`. -/
theorem natDegree_normalizedJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (normalizedJacobiPoly α β n).natDegree = n := by
  rw [normalizedJacobiPoly_def,
    natDegree_C_mul (inv_ne_zero (eval_one_jacobiPoly_pos hα β n).ne'),
    natDegree_jacobiPoly_of_gt_neg_one hα hβ n]

/-- Second-order Jacobi differential equation for `normalizedJacobiPoly α β n` (`-1 < α`). -/
theorem normalizedJacobiPoly_ode {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (1 - X ^ 2) * (normalizedJacobiPoly α β n).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (normalizedJacobiPoly α β n).derivative +
      C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * normalizedJacobiPoly α β n = 0 := by
  have _ := eval_one_jacobiPoly_pos hα β n
  have hmul := congrArg (C ((jacobiPoly ℝ α β n).eval 1)⁻¹ * ·) (jacobiPoly_ode ℝ α β n)
  rw [mul_zero] at hmul
  rw [normalizedJacobiPoly_def, derivative_C_mul, derivative_C_mul]; linear_combination hmul

/-- Right-endpoint derivative `(normalizedJacobiPoly α β n).derivative.eval 1` for `-1 < α`. -/
theorem eval_one_derivative_normalizedJacobiPoly {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (normalizedJacobiPoly α β n).derivative.eval 1 =
      (n : ℝ) * ((n : ℝ) + α + β + 1) / (2 * (α + 1)) := by
  have hode := congrArg (eval 1) (normalizedJacobiPoly_ode hα β n)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_zero,
    eval_one_normalizedJacobiPoly hα β n] at hode
  rw [eq_div_iff (by linarith : 2 * (α + 1) ≠ 0)]; linear_combination -hode

/-- Left-endpoint derivative `(normalizedJacobiPoly α β n).derivative.eval (-1)` for `-1 < α, β`. -/
theorem eval_neg_one_derivative_normalizedJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    (normalizedJacobiPoly α β n).derivative.eval (-1) = -((n : ℝ) * ((n : ℝ) + α + β + 1)) /
      (2 * (β + 1)) * (normalizedJacobiPoly α β n).eval (-1) := by
  have hode := congrArg (eval (-1)) (normalizedJacobiPoly_ode hα β n)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_zero] at hode
  rw [div_mul_eq_mul_div, eq_div_iff (by linarith : 2 * (β + 1) ≠ 0)]; linear_combination hode

/-- Derivative-shift identity for `normalizedJacobiPoly` (`-1 < α`). -/
theorem derivative_normalizedJacobiPoly_succ {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (normalizedJacobiPoly α β (n + 1)).derivative =
      C (((n : ℝ) + 1) * ((n : ℝ) + α + β + 2) / (2 * (α + 1))) *
        normalizedJacobiPoly (α + 1) (β + 1) n := by
  have hα1 : -1 < α + 1 := by linarith
  have hpos1 := (eval_one_jacobiPoly_pos hα1 (β + 1) n).ne'
  let κ : ℝ := ((jacobiPoly ℝ α β (n + 1)).eval 1)⁻¹ * (((n : ℝ) + α + β + 2) / 2) *
    (jacobiPoly ℝ (α + 1) (β + 1) n).eval 1
  have hprop : (normalizedJacobiPoly α β (n + 1)).derivative =
      C κ * normalizedJacobiPoly (α + 1) (β + 1) n := by
    rw [normalizedJacobiPoly_def, normalizedJacobiPoly_def, derivative_C_mul,
      derivative_jacobiPoly_succ, ← mul_assoc, ← map_mul, ← mul_assoc (C κ), ← map_mul]
    congr 2; dsimp only [κ]; field_simp [hpos1]
  have hev := congrArg (eval 1) hprop
  rw [eval_mul, eval_C, eval_one_normalizedJacobiPoly hα1 (β + 1) n, mul_one,
    eval_one_derivative_normalizedJacobiPoly hα β (n + 1)] at hev
  rw [hprop, ← hev]; congr 2; push_cast; ring

/-- Chebyshev first-kind specialization `normalizedJacobiPoly (-1 / 2) (-1 / 2) n = T ℝ n`. -/
theorem normalizedJacobiPoly_neg_half (n : ℕ) :
    normalizedJacobiPoly (-1 / 2) (-1 / 2) n = Polynomial.Chebyshev.T ℝ n := by
  rw [normalizedJacobiPoly_def, eval_one_jacobiPoly,
    Polynomial.Chebyshev.T_eq_C_inv_choose_mul_jacobiPoly ℝ n,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]

/-- Trigonometric evaluation of `normalizedJacobiPoly (-1 / 2) (-1 / 2) n` at `cos θ`. -/
theorem eval_cos_normalizedJacobiPoly_neg_half (n : ℕ) (θ : ℝ) :
    (normalizedJacobiPoly (-1 / 2) (-1 / 2) n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  rw [normalizedJacobiPoly_neg_half, Polynomial.Chebyshev.T_real_cos]; simp

end NormalizedJacobiPoly

/-! ### 2. Relative Maxima of `|P_n^{(α, β)}|` on `[-1, 1]` and Decreasing Enumeration -/

section RelativeMaxima

private lemma isLocalMaxOn_abs_iff_sq {α₀ : Type*} [TopologicalSpace α₀]
    (g : α₀ → ℝ) (s : Set α₀) (x : α₀) :
    IsLocalMaxOn (fun t ↦ |g t|) s x ↔ IsLocalMaxOn (fun t ↦ g t ^ 2) s x := by
  simp only [IsLocalMaxOn, IsMaxFilter, sq_le_sq]

private lemma isStrictLocalMaxOn_abs_iff_sq {α₀ : Type*} [TopologicalSpace α₀]
    (g : α₀ → ℝ) (s : Set α₀) (x : α₀) :
    IsStrictLocalMaxOn (fun t ↦ |g t|) s x ↔ IsStrictLocalMaxOn (fun t ↦ g t ^ 2) s x := by
  simp only [isStrictLocalMaxOn_iff, sq_lt_sq]

private lemma hasDerivAt_eval_sq (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t ↦ P.eval t ^ 2) (2 * P.eval x * P.derivative.eval x) x :=
  ((P.hasDerivAt x).fun_pow 2).congr_deriv (by ring)

private lemma eval_derivative_ne_zero_of_separable_of_eval_eq_zero {P : ℝ[X]}
    (hsep : P.Separable) {x : ℝ} (hx : P.eval x = 0) : P.derivative.eval x ≠ 0 := fun hd ↦ by
  rcases hsep with ⟨a, b, hab⟩; have hev := congrArg (eval x) hab; simp [hx, hd] at hev

private lemma eq_of_strictAntiOn_Iic {n : ℕ} {f g : ℕ → ℝ}
    (hf : StrictAntiOn f (Set.Iic n)) (hg : StrictAntiOn g (Set.Iic n))
    (him : f '' Set.Iic n = g '' Set.Iic n) : ∀ k ≤ n, f k = g k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn
    rcases (him ▸ ⟨k, hkn, rfl⟩ : f k ∈ g '' Set.Iic n) with ⟨j, hjn, hgj⟩
    have hkj : k ≤ j := by
      by_contra hlt; push Not at hlt; linarith [ih j hlt (by omega), hf hjn hkn hlt]
    rcases (him.symm ▸ ⟨k, hkn, rfl⟩ : g k ∈ f '' Set.Iic n) with ⟨m, hmn, hfm⟩
    have hkm : k ≤ m := by
      by_contra hlt; push Not at hlt; linarith [ih m hlt (by omega), hg hmn hkn hlt]
    linarith [hf.antitoneOn hkn hmn hkm, hg.antitoneOn hkn hjn hkj]

/-- Set of points in `[-1, 1]` at which `|P_n^{(α, β)}|` has a relative maximum within `[-1, 1]`. -/
def jacobiLocalMaxSet (α β : ℝ) (n : ℕ) : Set ℝ :=
  {x ∈ Set.Icc (-1 : ℝ) 1 |
    IsLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1 : ℝ) 1) x}

theorem jacobiLocalMaxSet_def (α β : ℝ) (n : ℕ) :
    jacobiLocalMaxSet α β n = {x ∈ Set.Icc (-1 : ℝ) 1 |
      IsLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1 : ℝ) 1) x} := by rfl

/-- Equivalence of relative maxima on `[-1, 1]` between `|P_n^{(α, β)}|` and `|p_n^{(α, β)}|`. -/
theorem isLocalMaxOn_abs_jacobiPoly_iff_normalized {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ)
    {x : ℝ} :
    IsLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1) 1) x ↔
      IsLocalMaxOn (fun t ↦ |(normalizedJacobiPoly α β n).eval t|) (Set.Icc (-1) 1) x := by
  have hpos := eval_one_jacobiPoly_pos hα β n
  have hpt : ∀ t : ℝ, |(normalizedJacobiPoly α β n).eval t| =
      ((jacobiPoly ℝ α β n).eval 1)⁻¹ * |(jacobiPoly ℝ α β n).eval t| := fun t ↦ by
    rw [eval_normalizedJacobiPoly, div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  simp only [IsLocalMaxOn, IsMaxFilter, hpt, mul_le_mul_iff_right₀ (inv_pos.mpr hpos)]

/-- Strict one-sided relative maximum of `|P_n^{(α, β)}|` on `[-1, 1]` at `1`. -/
theorem isStrictLocalMaxOn_abs_jacobiPoly_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) :
    IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1) 1) 1 := by
  rw [isStrictLocalMaxOn_abs_iff_sq]; let P := jacobiPoly ℝ α β n
  have hP1 : 0 < P.eval 1 := eval_one_jacobiPoly_pos hα β n
  have hdP1 : P.derivative.eval 1 =
      P.eval 1 * ((n : ℝ) * ((n : ℝ) + α + β + 1) / (2 * (α + 1))) := by
    have h := eval_one_derivative_normalizedJacobiPoly hα β n
    rw [normalizedJacobiPoly_def, derivative_C_mul, eval_mul, eval_C] at h
    change (P.eval 1)⁻¹ * P.derivative.eval 1 = _ at h
    rw [← mul_inv_cancel_left₀ hP1.ne' (P.derivative.eval 1), h]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_pos : 0 < (n : ℝ) + α + β + 1 := by linarith
  have hα_pos : 0 < 2 * (α + 1) := by linarith
  have hg' : 0 < 2 * P.eval 1 * P.derivative.eval 1 := by rw [hdP1]; positivity
  have htend := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_eval_sq P 1)).eventually
    (eventually_gt_nhds hg')
  have hsub : Set.Icc (-1 : ℝ) 1 \ {1} ⊆ ({1}ᶜ : Set ℝ) := fun _ ht ↦ ht.2
  rw [isStrictLocalMaxOn_iff]
  filter_upwards [nhdsWithin_mono 1 hsub htend, self_mem_nhdsWithin] with t hpos ht
  rw [slope_def_field] at hpos
  have htlt : t - 1 < 0 := sub_neg.mpr (lt_of_le_of_ne ht.1.2 ht.2)
  have hmul := mul_neg_of_pos_of_neg hpos htlt; rw [div_mul_cancel₀ _ htlt.ne] at hmul; linarith

/-- Strict one-sided relative maximum of `|P_n^{(α, β)}|` on `[-1, 1]` at `-1`. -/
theorem isStrictLocalMaxOn_abs_jacobiPoly_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) :
    IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1) 1) (-1) := by
  have h1 := isStrictLocalMaxOn_abs_jacobiPoly_one hβ hα hn
  rw [isStrictLocalMaxOn_iff] at h1 ⊢
  have htend : Tendsto Neg.neg (𝓝[Set.Icc (-1 : ℝ) 1 \ {-1}] (-1))
      (𝓝[Set.Icc (-1 : ℝ) 1 \ {1}] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using
      (continuous_neg.continuousAt (x := (-1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩,
      fun h ↦ ht.2 (Set.mem_singleton_iff.mpr (by linarith [Set.mem_singleton_iff.mp h]))⟩
  have hsym : ∀ u : ℝ, |(jacobiPoly ℝ α β n).eval u| = |(jacobiPoly ℝ β α n).eval (-u)| :=
    fun u ↦ by rw [jacobiPoly_eval_neg ℝ β α n u, abs_mul, abs_neg_one_pow, one_mul]
  filter_upwards [htend.eventually h1] with t ht
  have ht' : |(jacobiPoly ℝ β α n).eval (-t)| < |(jacobiPoly ℝ β α n).eval 1| := ht
  simpa [hsym t, hsym (-1)] using ht'

/-- Any interior relative maximum `x ∈ (-1, 1)` of `|P_n^{(α, β)}|` on `[-1, 1]` is a root of
`P_{n - 1}^{(α + 1, β + 1)}`. -/
theorem isRoot_shift_of_isLocalMaxOn_abs_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hmax : IsLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1) 1) x) :
    (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).IsRoot x := by
  let P := jacobiPoly ℝ α β n
  have hloc : IsLocalMax (fun t ↦ |P.eval t|) x :=
    hmax.isLocalMax (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Icc_self)
  have hPx_ne : P.eval x ≠ 0 := fun h0 ↦ by
    have hpos_slope : 0 < |P.derivative.eval x| := abs_pos.mpr
      (eval_derivative_ne_zero_of_separable_of_eval_eq_zero (separable_jacobiPoly hα hβ n) h0)
    have htend : Tendsto (fun t ↦ |slope (fun y ↦ P.eval y) x t|) (𝓝[≠] x)
        (𝓝 |P.derivative.eval x|) :=
      continuous_abs.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp (P.hasDerivAt x))
    have hev1 : ∀ᶠ t in 𝓝[≠] x, 0 < |P.eval t| := by
      filter_upwards [htend.eventually (eventually_gt_nhds (half_lt_self hpos_slope)),
        self_mem_nhdsWithin] with t ht htx
      rw [slope_def_field, h0, sub_zero, abs_div] at ht
      have hd_pos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr htx)
      have hmul := mul_pos (lt_trans (half_pos hpos_slope) ht) hd_pos
      rwa [div_mul_cancel₀ _ hd_pos.ne'] at hmul
    have hev2 : ∀ᶠ t in 𝓝[≠] x, |P.eval t| ≤ 0 := by
      filter_upwards [nhdsWithin_le_nhds (s := {x}ᶜ) hloc] with t ht; simpa [h0] using ht
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists; linarith
  have hloc_sq : IsLocalMax (fun t ↦ P.eval t ^ 2) x := isLocalMaxOn_univ_iff.mp
    ((isLocalMaxOn_abs_iff_sq (fun t ↦ P.eval t) Set.univ x).mp (hloc.isLocalMaxOn Set.univ))
  have hd0 : P.derivative.eval x = 0 :=
    (mul_eq_zero.mp (hloc_sq.hasDerivAt_eq_zero (hasDerivAt_eval_sq P x))).resolve_left
      (mul_ne_zero two_ne_zero hPx_ne)
  have hd_shift : P.derivative =
      C ((((n - 1 : ℕ) : ℝ) + α + β + 2) / 2) * jacobiPoly ℝ (α + 1) (β + 1) (n - 1) := by
    change (jacobiPoly ℝ α β n).derivative = _
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact derivative_jacobiPoly_succ ℝ α β (n - 1)
  rw [hd_shift, eval_mul, eval_C] at hd0
  have hc_ne : (((n - 1 : ℕ) : ℝ) + α + β + 2) / 2 ≠ 0 := by
    have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  exact (mul_eq_zero.mp hd0).resolve_left hc_ne

/-- Every root of `P_{n - 1}^{(α + 1, β + 1)}` is a strict relative maximum of `|P_n^{(α, β)}|`. -/
theorem isStrictLocalMaxOn_abs_jacobiPoly_of_isRoot_shift {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hroot : (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).IsRoot x) :
    IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1) 1) x := by
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := mem_Ioo_of_mem_roots_jacobiPoly (by linarith) (by linarith)
    ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by linarith) (β + 1) (n - 1))).mpr hroot)
  rw [isStrictLocalMaxOn_abs_iff_sq]; let P := jacobiPoly ℝ α β n
  have hd0 : P.derivative.eval x = 0 := by
    change (jacobiPoly ℝ α β n).derivative.eval x = 0
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [derivative_jacobiPoly_succ, eval_mul, hroot.eq_zero, mul_zero]
  have hPx_ne : P.eval x ≠ 0 := fun h0 ↦
    eval_derivative_ne_zero_of_separable_of_eval_eq_zero (separable_jacobiPoly hα hβ n) h0 hd0
  have hode := congrArg (eval x) (jacobiPoly_ode ℝ α β n)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_zero] at hode
  change (1 - x ^ 2) * P.derivative.derivative.eval x +
    (β - α - (α + β + 2) * x) * P.derivative.eval x +
    (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval x = 0 at hode
  rw [hd0, mul_zero, add_zero] at hode
  let f : ℝ → ℝ := fun t ↦ P.eval t ^ 2
  have hdf : deriv f = fun t ↦ 2 * P.eval t * P.derivative.eval t :=
    _root_.funext fun t ↦ (hasDerivAt_eval_sq P t).deriv
  have hdf_x : deriv f x = 0 := by rw [hdf]; dsimp; rw [hd0, mul_zero]
  have hddf_x : deriv (deriv f) x = 2 * P.eval x * P.derivative.derivative.eval x := by
    rw [hdf, (((P.hasDerivAt x).const_mul 2).fun_mul (P.derivative.hasDerivAt x)).deriv, hd0,
      mul_zero, zero_add]
  have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_pos : 0 < (n : ℝ) + α + β + 1 := by linarith
  have hPx2_pos : 0 < P.eval x ^ 2 := sq_pos_of_ne_zero hPx_ne
  have hddf_neg : deriv (deriv f) x < 0 := by
    have hprod : (1 - x ^ 2) * deriv (deriv f) x =
        -(2 * (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval x ^ 2) := by
      rw [hddf_x]; linear_combination 2 * P.eval x * hode
    have hpos : 0 < 2 * (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval x ^ 2 := by positivity
    nlinarith
  have hsub : Set.Icc (-1 : ℝ) 1 \ {x} ⊆ ({x}ᶜ : Set ℝ) := fun _ ht ↦ ht.2
  rw [isStrictLocalMaxOn_iff]
  exact nhdsWithin_mono x hsub
    (TauCeti.eventually_gt_of_deriv_deriv_neg hddf_neg hdf_x (P.continuous.pow 2).continuousAt)

/-- Characterization of `jacobiLocalMaxSet α β n` (`-1 < α, β`, `1 ≤ n`). -/
theorem mem_jacobiLocalMaxSet_iff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} : x ∈ jacobiLocalMaxSet α β n ↔
      x = 1 ∨ x = -1 ∨ (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).IsRoot x := by
  rw [jacobiLocalMaxSet_def, Set.mem_sep_iff]; constructor
  · rintro ⟨hxIcc, hmax⟩
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hgt
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hxIcc.2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (isRoot_shift_of_isLocalMaxOn_abs_jacobiPoly hα hβ hn ⟨hgt, hlt⟩ hmax))
  · rintro (rfl | rfl | hroot)
    · exact ⟨⟨by norm_num, le_rfl⟩, (isStrictLocalMaxOn_abs_jacobiPoly_one hα hβ hn).isLocalMaxOn⟩
    · exact ⟨⟨le_rfl, by norm_num⟩,
        (isStrictLocalMaxOn_abs_jacobiPoly_neg_one hα hβ hn).isLocalMaxOn⟩
    · have hmem := (mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by linarith) (β + 1) (n - 1))).mpr
        hroot
      exact ⟨Set.Ioo_subset_Icc_self (mem_Ioo_of_mem_roots_jacobiPoly (by linarith) (by linarith)
        hmem), (isStrictLocalMaxOn_abs_jacobiPoly_of_isRoot_shift hα hβ hn hroot).isLocalMaxOn⟩

/-- Every `x ∈ jacobiLocalMaxSet α β n` is a strict relative maximum on `[-1, 1]`. -/
theorem isStrictLocalMaxOn_of_mem_jacobiLocalMaxSet {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ jacobiLocalMaxSet α β n) :
    IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ α β n).eval t|) (Set.Icc (-1) 1) x := by
  rcases (mem_jacobiLocalMaxSet_iff hα hβ hn).mp hx with rfl | rfl | hroot
  · exact isStrictLocalMaxOn_abs_jacobiPoly_one hα hβ hn
  · exact isStrictLocalMaxOn_abs_jacobiPoly_neg_one hα hβ hn
  · exact isStrictLocalMaxOn_abs_jacobiPoly_of_isRoot_shift hα hβ hn hroot

/-- Decreasing enumeration `1 = x_{0,n} > x_{1,n} > ⋯ > x_{n,n} = -1` of `jacobiLocalMaxSet`. -/
noncomputable def jacobiExtremum (α β : ℝ) (n k : ℕ) : ℝ :=
  if hk0 : k = 0 then 1
  else if hk : k < n then jacobiZero (α + 1) (β + 1) (n - 1) ⟨n - 1 - k, by omega⟩
  else if k = n then -1 else 0

theorem jacobiExtremum_def (α β : ℝ) (n k : ℕ) :
    jacobiExtremum α β n k = if hk0 : k = 0 then 1
      else if hk : k < n then jacobiZero (α + 1) (β + 1) (n - 1) ⟨n - 1 - k, by omega⟩
      else if k = n then -1 else 0 := by rfl

@[simp, grind =]
theorem jacobiExtremum_zero (α β : ℝ) (n : ℕ) : jacobiExtremum α β n 0 = 1 := by
  simp [jacobiExtremum_def]

/-- Left-endpoint extremum `x_{n,n} = -1` for `1 ≤ n`. -/
theorem jacobiExtremum_self (α β : ℝ) {n : ℕ} (hn : 1 ≤ n) : jacobiExtremum α β n n = -1 := by
  have hn0 : n ≠ 0 := by omega
  simp [jacobiExtremum_def, hn0]

/-- Interior extremum `x_{k,n}` (`1 ≤ k < n`) as an ordered zero of `P_{n - 1}^{(α + 1, β + 1)}`. -/
theorem jacobiExtremum_of_lt (α β : ℝ) {n k : ℕ} (hk0 : 1 ≤ k) (hkn : k < n) :
    jacobiExtremum α β n k = jacobiZero (α + 1) (β + 1) (n - 1) ⟨n - 1 - k, by omega⟩ := by
  have hk_ne : k ≠ 0 := by omega
  simp [jacobiExtremum_def, hk_ne, hkn]

/-- Interior extrema `jacobiExtremum α β n k` (`1 ≤ k < n`) lie in `(-1, 1)` (`-1 < α, β`). -/
theorem jacobiExtremum_mem_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n k : ℕ}
    (hk0 : 1 ≤ k) (hkn : k < n) : jacobiExtremum α β n k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [jacobiExtremum_of_lt α β hk0 hkn]
  exact jacobiZero_mem_Ioo (by linarith) (by linarith) (n - 1) ⟨n - 1 - k, by omega⟩

/-- Every extremum `jacobiExtremum α β n k` (`k ≤ n`) lies in `[-1, 1]` (`-1 < α, β`). -/
theorem jacobiExtremum_mem_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n k : ℕ} (hkn : k ≤ n) :
    jacobiExtremum α β n k ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact Set.Ioo_subset_Icc_self (jacobiExtremum_mem_Ioo hα hβ (by omega) hlt)
    · rw [jacobiExtremum_self α β (by omega)]; exact ⟨le_rfl, by norm_num⟩

/-- Each interior extremum (`1 ≤ k < n`) is a root of `P_{n - 1}^{(α + 1, β + 1)}` and `P_n'`. -/
theorem isRoot_derivative_jacobiExtremum {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n k : ℕ}
    (hk0 : 1 ≤ k) (hkn : k < n) :
    (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).IsRoot (jacobiExtremum α β n k) ∧
      (jacobiPoly ℝ α β n).derivative.eval (jacobiExtremum α β n k) = 0 := by
  set x := jacobiExtremum α β n k
  have hroot : (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).IsRoot x := by
    rw [IsRoot.def, show x = _ from jacobiExtremum_of_lt α β hk0 hkn]
    exact eval_jacobiZero (by linarith) (by linarith) (n - 1) ⟨n - 1 - k, by omega⟩
  refine ⟨hroot, ?_⟩
  have hderiv : (jacobiPoly ℝ α β n).derivative =
      C ((((n - 1 : ℕ) : ℝ) + α + β + 2) / 2) * jacobiPoly ℝ (α + 1) (β + 1) (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact derivative_jacobiPoly_succ ℝ α β (n - 1)
  rw [hderiv, eval_mul, hroot.eq_zero, mul_zero]

/-- Vanishing of `(normalizedJacobiPoly α β n).derivative` at interior extrema (`1 ≤ k < n`). -/
theorem eval_derivative_normalizedJacobiPoly_jacobiExtremum {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n k : ℕ} (hk0 : 1 ≤ k) (hkn : k < n) :
    (normalizedJacobiPoly α β n).derivative.eval (jacobiExtremum α β n k) = 0 := by
  rw [normalizedJacobiPoly_def, derivative_C_mul, eval_mul,
    (isRoot_derivative_jacobiExtremum hα hβ hk0 hkn).2, mul_zero]

/-- For `2 ≤ n`, `jacobiExtremum α β n 1 = jacobiLargestZero (α + 1) (β + 1) (n - 1)`. -/
theorem jacobiExtremum_one_of_two_le (α β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    jacobiExtremum α β n 1 = jacobiLargestZero (α + 1) (β + 1) (n - 1) := by
  have hn1 : 0 < n - 1 := by omega
  rw [jacobiExtremum_of_lt α β le_rfl (by omega), jacobiLargestZero_def]
  simp only [hn1, ↓reduceDIte]

/-- Strictly decreasing order of `jacobiExtremum α β n` on `{k | k ≤ n}` (`-1 < α, β`). -/
theorem strictAntiOn_jacobiExtremum {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    StrictAntiOn (jacobiExtremum α β n) (Set.Iic n) := by
  intro i hi j hj hij; rw [Set.mem_Iic] at hi hj
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [jacobiExtremum_zero]
    rcases lt_or_eq_of_le hj with hjn | rfl
    · exact (jacobiExtremum_mem_Ioo hα hβ (by omega) hjn).2
    · rw [jacobiExtremum_self α β (by omega)]; norm_num
  · rcases lt_or_eq_of_le hj with hjn | rfl
    · rw [jacobiExtremum_of_lt α β (by omega) hjn, jacobiExtremum_of_lt α β (by omega) (by omega)]
      exact strictMono_jacobiZero (by linarith) (by linarith) (n - 1)
        (show (⟨n - 1 - j, by omega⟩ : Fin (n - 1)) < ⟨n - 1 - i, by omega⟩ by
          change n - 1 - j < n - 1 - i; omega)
    · rw [jacobiExtremum_self α β (by omega)]; exact (jacobiExtremum_mem_Ioo hα hβ (by omega) hij).1

/-- Every `jacobiExtremum α β n k` (`k ≤ n`) belongs to `jacobiLocalMaxSet α β n`. -/
theorem jacobiExtremum_mem_jacobiLocalMaxSet {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n k : ℕ}
    (hn : 1 ≤ n) (hkn : k ≤ n) : jacobiExtremum α β n k ∈ jacobiLocalMaxSet α β n := by
  rw [mem_jacobiLocalMaxSet_iff hα hβ hn]
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Or.inl (jacobiExtremum_zero α β n)
  · rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact Or.inr (Or.inr (isRoot_derivative_jacobiExtremum hα hβ (by omega) hlt).1)
    · exact Or.inr (Or.inl (jacobiExtremum_self α β hn))

/-- Surjective enumeration `jacobiExtremum α β n '' Set.Iic n = jacobiLocalMaxSet α β n`. -/
theorem image_jacobiExtremum_Iic {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) :
    jacobiExtremum α β n '' Set.Iic n = jacobiLocalMaxSet α β n := by
  ext y; constructor
  · rintro ⟨k, hk, rfl⟩; exact jacobiExtremum_mem_jacobiLocalMaxSet hα hβ hn hk
  · intro hy
    rcases (mem_jacobiLocalMaxSet_iff hα hβ hn).mp hy with rfl | rfl | hroot
    · exact ⟨0, Set.mem_Iic.mpr (Nat.zero_le n), jacobiExtremum_zero α β n⟩
    · exact ⟨n, Set.mem_Iic.mpr le_rfl, jacobiExtremum_self α β hn⟩
    · have hmem := (mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by linarith) (β + 1) (n - 1))).mpr
        hroot
      obtain ⟨j, rfl⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero (by linarith)
        (by linarith)).mp hmem
      have hj := j.isLt; refine ⟨n - 1 - j.1, Set.mem_Iic.mpr (by omega), ?_⟩
      rw [jacobiExtremum_of_lt α β (by omega) (by omega)]; congr 1; ext; dsimp; omega

/-- Uniqueness of the decreasing enumeration of `jacobiLocalMaxSet α β n` on `{0, …, n}`. -/
theorem eq_jacobiExtremum_of_strictAntiOn {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) {x : ℕ → ℝ} (hanti : StrictAntiOn x (Set.Iic n))
    (him : x '' Set.Iic n = jacobiLocalMaxSet α β n) : ∀ k ≤ n, x k = jacobiExtremum α β n k :=
  eq_of_strictAntiOn_Iic hanti (strictAntiOn_jacobiExtremum hα hβ n)
    (him.trans (image_jacobiExtremum_Iic hα hβ hn).symm)

/-- At `α = β = -1 / 2`, every relative maximum of `|p_n|` on `[-1, 1]` equals `1`. -/
theorem abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum {n k : ℕ} (hn : 1 ≤ n)
    (hkn : k ≤ n) :
    |(normalizedJacobiPoly (-1 / 2) (-1 / 2) n).eval (jacobiExtremum (-1 / 2) (-1 / 2) n k)| =
      1 := by
  have hα : (-1 : ℝ) < -1 / 2 := by norm_num
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [jacobiExtremum_zero, eval_one_normalizedJacobiPoly hα (-1 / 2) n, abs_one]
  · rcases lt_or_eq_of_le hkn with hlt | rfl
    · set x := jacobiExtremum (-1 / 2) (-1 / 2) n k
      have hx := jacobiExtremum_mem_Ioo hα hα (by omega) hlt
      set θ := Real.arccos x
      have hcos : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
      have hd0 := eval_derivative_normalizedJacobiPoly_jacobiExtremum hα hα (by omega) hlt
      let g1 : ℝ → ℝ := (fun u ↦ (normalizedJacobiPoly (-1 / 2) (-1 / 2) n).eval u) ∘ Real.cos
      let g2 : ℝ → ℝ := Real.cos ∘ fun t ↦ (n : ℝ) * t
      have hg_eq : g1 = g2 := _root_.funext fun t ↦ eval_cos_normalizedJacobiPoly_neg_half n t
      have hd1 := ((normalizedJacobiPoly (-1 / 2) (-1 / 2) n).hasDerivAt (Real.cos θ)).comp θ
        (Real.hasDerivAt_cos θ)
      have hd2 : HasDerivAt g2 (-Real.sin ((n : ℝ) * θ) * (n : ℝ)) θ :=
        ((Real.hasDerivAt_cos ((n : ℝ) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul (n : ℝ))).congr_deriv (by ring)
      change HasDerivAt g1 _ θ at hd1
      change (normalizedJacobiPoly (-1 / 2) (-1 / 2) n).derivative.eval x = 0 at hd0
      rw [hg_eq, hcos, hd0, zero_mul] at hd1
      have hsin : Real.sin ((n : ℝ) * θ) = 0 := neg_eq_zero.mp
        ((mul_eq_zero.mp (hd2.unique hd1)).resolve_right (Nat.cast_ne_zero.mpr (by omega)))
      rw [← hcos, eval_cos_normalizedJacobiPoly_neg_half]
      have hcs := Real.cos_sq_add_sin_sq ((n : ℝ) * θ)
      rw [hsin, sq (0 : ℝ), mul_zero, add_zero, ← sq_abs] at hcs
      nlinarith [abs_nonneg (Real.cos ((n : ℝ) * θ))]
    · have hpi : jacobiExtremum (-1 / 2) (-1 / 2) k k = Real.cos Real.pi := by
        rw [jacobiExtremum_self (-1 / 2) (-1 / 2) hn, Real.cos_pi]
      rw [hpi, eval_cos_normalizedJacobiPoly_neg_half, Real.cos_nat_mul_pi, abs_neg_one_pow]

/-- Exact normalized modulus `|p_1^{(α, β)}(x_{1,1})| = (β + 1) / (α + 1)` (`-1 < α, β`). -/
theorem abs_eval_normalizedJacobiPoly_one_jacobiExtremum_one {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    |(normalizedJacobiPoly α β 1).eval (jacobiExtremum α β 1 1)| = (β + 1) / (α + 1) := by
  rw [jacobiExtremum_self α β le_rfl, eval_neg_one_normalizedJacobiPoly hα β 1]
  simp only [pow_one, ascPochhammer_one, eval_X, neg_one_mul, abs_neg]
  exact abs_of_pos (div_pos (by linarith) (by linarith))

/-- Exact normalized modulus `|p_2^{(α, β)}(x_{1,2})| = (β + 2) / ((α + 1)(α + β + 4))`. -/
theorem abs_eval_normalizedJacobiPoly_two_jacobiExtremum_one {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) : |(normalizedJacobiPoly α β 2).eval (jacobiExtremum α β 2 1)| =
      (β + 2) / ((α + 1) * (α + β + 4)) := by
  have hx : jacobiExtremum α β 2 1 = (β - α) / (α + β + 4) := by
    rw [jacobiExtremum_one_of_two_le α β le_rfl, show 2 - 1 = 1 by rfl,
      jacobiLargestZero_one (by linarith) (by linarith)]; congr 1 <;> ring
  rw [hx, eval_normalizedJacobiPoly, eval_one_jacobiPoly, jacobiPoly_eq_sum_sub_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hch2 : ∀ a : ℝ, Ring.choose a 2 = a * (a - 1) / 2 := fun a ↦ by
    have h := Ring.choose_smul_choose a (show 1 ≤ 2 by omega)
    rw [show (2 : ℕ).choose 1 = 2 by decide, nsmul_eq_mul, Ring.choose_one_right,
      show 2 - 1 = 1 by rfl, Ring.choose_one_right] at h; norm_num at h; linarith
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 by rfl, Ring.choose_zero_right, Ring.choose_one_right, hch2, eval_add, eval_mul,
    eval_C, eval_pow, eval_sub, eval_X, eval_one, pow_zero, pow_one, mul_one, one_mul]
  have ha1 : 0 < α + 1 := by linarith
  have ha2 : 0 < α + 2 := by linarith
  have hb2 : 0 < β + 2 := by linarith
  have hab4 : 0 < α + β + 4 := by linarith
  rw [show α + 2 - 1 = α + 1 by ring, show 2 + α + β + 2 - 1 = 2 + α + β + 1 by ring]
  have hval : (((α + 2) * (α + 1) / 2 +
      (α + 2) * (2 + α + β + 1) * (2⁻¹ * ((β - α) / (α + β + 4) - 1)) +
      (2 + α + β + 2) * (2 + α + β + 1) / 2 *
        (2⁻¹ * ((β - α) / (α + β + 4) - 1)) ^ 2) / ((α + 2) * (α + 1) / 2)) =
      -((β + 2) / ((α + 1) * (α + β + 4))) := by field_simp [ha1.ne', ha2.ne', hab4.ne']; ring
  rw [hval, abs_neg, abs_of_pos (div_pos hb2 (mul_pos ha1 hab4))]

/-- Reversal of the Szegő extremum inequality outside `-1 / 2 < α, β` at `(α, β) = (0, -3 / 4)`. -/
theorem normalizedJacobiPoly_extremum_reversed_zero_neg_three_quarters :
    |(normalizedJacobiPoly 0 (-3 / 4) 1).eval (jacobiExtremum 0 (-3 / 4) 1 1)| = 1 / 4 ∧
      |(normalizedJacobiPoly 0 (-3 / 4) 2).eval (jacobiExtremum 0 (-3 / 4) 2 1)| = 5 / 13 ∧
      |(normalizedJacobiPoly 0 (-3 / 4) 1).eval (jacobiExtremum 0 (-3 / 4) 1 1)| <
        |(normalizedJacobiPoly 0 (-3 / 4) 2).eval (jacobiExtremum 0 (-3 / 4) 2 1)| := by
  rw [abs_eval_normalizedJacobiPoly_one_jacobiExtremum_one (α := 0) (β := -3 / 4) (by norm_num)
      (by norm_num),
    abs_eval_normalizedJacobiPoly_two_jacobiExtremum_one (α := 0) (β := -3 / 4) (by norm_num)
      (by norm_num)]; norm_num

end RelativeMaxima

/-! ### 3. The Angular Differential Equation -/

section AngularEquation

/-- Angular normalized Jacobi function `Y_n(θ) = p_n^{(α, β)}(cos θ)`. -/
noncomputable def jacobiAngularY (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (normalizedJacobiPoly α β n).eval (Real.cos θ)

theorem jacobiAngularY_def (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiAngularY α β n θ = (normalizedJacobiPoly α β n).eval (Real.cos θ) := by rfl

/-- Degree-dependent angular frequency `ω_n = √(n (n + α + β + 1))`. -/
noncomputable def jacobiFreq (α β : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * ((n : ℝ) + α + β + 1))

theorem jacobiFreq_def (α β : ℝ) (n : ℕ) :
    jacobiFreq α β n = Real.sqrt ((n : ℝ) * ((n : ℝ) + α + β + 1)) := by rfl

/-- First-order angular coefficient `H(θ) = (α - β + (α + β + 1) cos θ) / sin θ`. -/
noncomputable def jacobiAngularCoeff (α β θ : ℝ) : ℝ :=
  (α - β + (α + β + 1) * Real.cos θ) / Real.sin θ

theorem jacobiAngularCoeff_def (α β θ : ℝ) :
    jacobiAngularCoeff α β θ = (α - β + (α + β + 1) * Real.cos θ) / Real.sin θ := by rfl

/-- Unique interior zero `θ_0 = 2 arctan √((α + 1 / 2) / (β + 1 / 2))` of `jacobiAngularCoeff`. -/
noncomputable def jacobiCoeffZero (α β : ℝ) : ℝ :=
  2 * Real.arctan (Real.sqrt ((α + 1 / 2) / (β + 1 / 2)))

theorem jacobiCoeffZero_def (α β : ℝ) :
    jacobiCoeffZero α β = 2 * Real.arctan (Real.sqrt ((α + 1 / 2) / (β + 1 / 2))) := by rfl

/-- Strict positivity `0 < jacobiFreq α β n` for `-1 / 2 < α`, `-1 / 2 < β`, and `1 ≤ n`. -/
theorem jacobiFreq_pos {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ} (hn : 1 ≤ n) :
    0 < jacobiFreq α β n := by
  rw [jacobiFreq_def]; exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith))

/-- Squared angular frequency `jacobiFreq α β n ^ 2 = n (n + α + β + 1)` for `-1 / 2 < α, β`. -/
theorem jacobiFreq_sq {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ) :
    jacobiFreq α β n ^ 2 = (n : ℝ) * ((n : ℝ) + α + β + 1) := by
  rw [jacobiFreq_def]; exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (by linarith))

/-- Strict frequency growth `jacobiFreq α β n < jacobiFreq α β (n + 1)` (`-1 / 2 < α, β`). -/
theorem jacobiFreq_lt_succ {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ) :
    jacobiFreq α β n < jacobiFreq α β (n + 1) := by
  rw [jacobiFreq_def, jacobiFreq_def]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < α + β + 1 := by linarith
  refine Real.sqrt_lt_sqrt (mul_nonneg hn0 (by linarith)) ?_; push_cast; nlinarith

/-- Real-analytic smoothness `ContDiff ℝ ⊤ (jacobiAngularY α β n)` on all of `ℝ`. -/
theorem contDiff_jacobiAngularY (α β : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (jacobiAngularY α β n) := by
  have heq : jacobiAngularY α β n =
      (fun x : ℝ ↦ (normalizedJacobiPoly α β n).aeval x) ∘ Real.cos := by
    ext θ; simp [jacobiAngularY_def]
  rw [heq]; exact ((normalizedJacobiPoly α β n).contDiff_aeval ⊤).comp Real.contDiff_cos

/-- Evenness `jacobiAngularY α β n (-θ) = jacobiAngularY α β n θ`. -/
theorem jacobiAngularY_neg (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiAngularY α β n (-θ) = jacobiAngularY α β n θ := by simp [jacobiAngularY_def, Real.cos_neg]

@[simp, grind =]
theorem jacobiAngularY_zero {α : ℝ} (hα : -1 / 2 < α) (β : ℝ) (n : ℕ) :
    jacobiAngularY α β n 0 = 1 := by
  rw [jacobiAngularY_def, Real.cos_zero, eval_one_normalizedJacobiPoly (by linarith) β n]

/-- Right-endpoint angular value `jacobiAngularY α β n π = (-1)^n (β + 1)_n / (α + 1)_n`. -/
theorem jacobiAngularY_pi {α : ℝ} (hα : -1 / 2 < α) (β : ℝ) (n : ℕ) :
    jacobiAngularY α β n Real.pi =
      (-1 : ℝ) ^ n * ((ascPochhammer ℝ n).eval (β + 1) / (ascPochhammer ℝ n).eval (α + 1)) := by
  rw [jacobiAngularY_def, Real.cos_pi, eval_neg_one_normalizedJacobiPoly (by linarith) β n]

/-- Nonvanishing `jacobiAngularY α β n π ≠ 0` for `-1 / 2 < α` and `-1 / 2 < β`. -/
theorem jacobiAngularY_pi_ne_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ) :
    jacobiAngularY α β n Real.pi ≠ 0 := by
  rw [jacobiAngularY_def, Real.cos_pi]
  exact eval_neg_one_normalizedJacobiPoly_ne_zero (by linarith) (by linarith) n

/-- Pointwise `HasDerivAt` of `jacobiAngularY α β n` at every `θ : ℝ`. -/
theorem hasDerivAt_jacobiAngularY (α β : ℝ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (jacobiAngularY α β n)
      (-Real.sin θ * (normalizedJacobiPoly α β n).derivative.eval (Real.cos θ)) θ := by
  rw [show jacobiAngularY α β n = (fun x ↦ (normalizedJacobiPoly α β n).eval x) ∘ Real.cos from
    _root_.funext fun t ↦ jacobiAngularY_def α β n t]
  exact (((normalizedJacobiPoly α β n).hasDerivAt (Real.cos θ)).comp θ
    (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

/-- First derivative formula for `jacobiAngularY α β n`. -/
theorem deriv_jacobiAngularY (α β : ℝ) (n : ℕ) (θ : ℝ) :
    deriv (jacobiAngularY α β n) θ =
      -Real.sin θ * (normalizedJacobiPoly α β n).derivative.eval (Real.cos θ) :=
  (hasDerivAt_jacobiAngularY α β n θ).deriv

@[simp, grind =]
theorem deriv_jacobiAngularY_zero (α β : ℝ) (n : ℕ) : deriv (jacobiAngularY α β n) 0 = 0 := by
  rw [deriv_jacobiAngularY, Real.sin_zero, neg_zero, zero_mul]

@[simp, grind =]
theorem deriv_jacobiAngularY_pi (α β : ℝ) (n : ℕ) : deriv (jacobiAngularY α β n) Real.pi = 0 := by
  rw [deriv_jacobiAngularY, Real.sin_pi, neg_zero, zero_mul]

private lemma hasDerivAt_deriv_jacobiAngularY (α β : ℝ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (deriv (jacobiAngularY α β n))
      (-Real.cos θ * (normalizedJacobiPoly α β n).derivative.eval (Real.cos θ) + Real.sin θ ^ 2 *
        (normalizedJacobiPoly α β n).derivative.derivative.eval (Real.cos θ)) θ := by
  rw [show deriv (jacobiAngularY α β n) = fun t ↦ -Real.sin t *
      ((fun x ↦ (normalizedJacobiPoly α β n).derivative.eval x) ∘ Real.cos) t from
    _root_.funext fun t ↦ deriv_jacobiAngularY α β n t]
  exact ((Real.hasDerivAt_sin θ).neg.mul
    (((normalizedJacobiPoly α β n).derivative.hasDerivAt (Real.cos θ)).comp θ
      (Real.hasDerivAt_cos θ))).congr_deriv
    (by dsimp only [Function.comp_apply, Pi.neg_apply]; ring)

private lemma deriv_deriv_jacobiAngularY_eq (α β : ℝ) (n : ℕ) (θ : ℝ) :
    deriv (deriv (jacobiAngularY α β n)) θ =
      -Real.cos θ * (normalizedJacobiPoly α β n).derivative.eval (Real.cos θ) + Real.sin θ ^ 2 *
        (normalizedJacobiPoly α β n).derivative.derivative.eval (Real.cos θ) :=
  (hasDerivAt_deriv_jacobiAngularY α β n θ).deriv

/-- Second derivative `Y_n''(0) = -ω_n^2 / (2 * α + 2)` (`-1 / 2 < α, β`). -/
theorem deriv_deriv_jacobiAngularY_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ) :
    deriv (deriv (jacobiAngularY α β n)) 0 = -jacobiFreq α β n ^ 2 / (2 * α + 2) := by
  rw [deriv_deriv_jacobiAngularY_eq, Real.cos_zero, Real.sin_zero,
    eval_one_derivative_normalizedJacobiPoly (by linarith) β n, jacobiFreq_sq hα hβ n]
  field_simp [(by linarith : α + 1 ≠ 0), (by linarith : 2 * α + 2 ≠ 0)]; ring

/-- Second derivative `Y_n''(π) = -ω_n^2 Y_n(π) / (2 * β + 2)` (`-1 / 2 < α, β`). -/
theorem deriv_deriv_jacobiAngularY_pi {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ) :
    deriv (deriv (jacobiAngularY α β n)) Real.pi =
      -jacobiFreq α β n ^ 2 * jacobiAngularY α β n Real.pi / (2 * β + 2) := by
  rw [deriv_deriv_jacobiAngularY_eq, jacobiAngularY_def, Real.cos_pi, Real.sin_pi,
    eval_neg_one_derivative_normalizedJacobiPoly (by linarith) (by linarith) n,
    jacobiFreq_sq hα hβ n]
  field_simp [(by linarith : β + 1 ≠ 0), (by linarith : 2 * β + 2 ≠ 0)]; ring

/-- Angular Jacobi ODE `Y_n''(θ) + H(θ) Y_n'(θ) + ω_n^2 Y_n(θ) = 0` on `(0, π)`. -/
theorem jacobiAngularY_ode {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (deriv (jacobiAngularY α β n)) θ +
      jacobiAngularCoeff α β θ * deriv (jacobiAngularY α β n) θ +
      jacobiFreq α β n ^ 2 * jacobiAngularY α β n θ = 0 := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hode := congrArg (eval (Real.cos θ)) (normalizedJacobiPoly_ode (α := α) (by linarith) β n)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_zero] at hode
  rw [deriv_deriv_jacobiAngularY_eq, deriv_jacobiAngularY, jacobiAngularCoeff_def,
    jacobiFreq_sq hα hβ n, jacobiAngularY_def]
  have htrig : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hprod : ((α - β + (α + β + 1) * Real.cos θ) / Real.sin θ) *
      (-Real.sin θ * (normalizedJacobiPoly α β n).derivative.eval (Real.cos θ)) =
      -(α - β + (α + β + 1) * Real.cos θ) *
        (normalizedJacobiPoly α β n).derivative.eval (Real.cos θ) := by field_simp [hsin]
  rw [hprod, htrig]; linear_combination hode

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

/-- Half-angle cotangent-tangent formula for `jacobiAngularCoeff` on `(0, π)`. -/
theorem jacobiAngularCoeff_eq_cot_sub_tan (α β : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    jacobiAngularCoeff α β θ =
      (α + 1 / 2) * (Real.cos (θ / 2) / Real.sin (θ / 2)) - (β + 1 / 2) * Real.tan (θ / 2) := by
  have hs := (sin_half_pos_of_mem_Ioo hθ).ne'; have hc := (cos_half_pos_of_mem_Ioo hθ).ne'
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ θ two_ne_zero, mul_assoc] using Real.sin_two_mul (θ / 2)
  have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ θ two_ne_zero] using Real.cos_two_mul' (θ / 2)
  rw [jacobiAngularCoeff_def, hsin2, hcos2, Real.tan_eq_sin_div_cos]; field_simp [hs, hc]
  rw [show Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]]; ring

/-- Derivative of `jacobiAngularCoeff α β` on `(0, π)`. -/
theorem hasDerivAt_jacobiAngularCoeff (α β : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (jacobiAngularCoeff α β) (-(α + 1 / 2) / (2 * Real.sin (θ / 2) ^ 2) -
      (β + 1 / 2) / (2 * Real.cos (θ / 2) ^ 2)) θ := by
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs := (sin_half_pos_of_mem_Ioo hθ).ne'; have hc := (cos_half_pos_of_mem_Ioo hθ).ne'
  refine ((((Real.hasDerivAt_cos θ).const_mul (α + β + 1)).const_add (α - β)).div
    (Real.hasDerivAt_sin θ) hsin).congr_deriv ?_
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ θ two_ne_zero, mul_assoc] using Real.sin_two_mul (θ / 2)
  have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ θ two_ne_zero] using Real.cos_two_mul' (θ / 2)
  rw [hsin2, hcos2]; field_simp [hs, hc]
  rw [show Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]]; ring

/-- Strict negativity `deriv (jacobiAngularCoeff α β) θ < 0` on `(0, π)` (`-1 / 2 < α, β`). -/
theorem deriv_jacobiAngularCoeff_neg {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : deriv (jacobiAngularCoeff α β) θ < 0 := by
  rw [(hasDerivAt_jacobiAngularCoeff α β hθ).deriv, neg_div]
  have hs := sin_half_pos_of_mem_Ioo hθ; have hc := cos_half_pos_of_mem_Ioo hθ
  have hA : 0 < α + 1 / 2 := by linarith
  have hB : 0 < β + 1 / 2 := by linarith
  have h1 : 0 < (α + 1 / 2) / (2 * Real.sin (θ / 2) ^ 2) := by positivity
  have h2 : 0 < (β + 1 / 2) / (2 * Real.cos (θ / 2) ^ 2) := by positivity
  linarith

/-- Strict decrease of `jacobiAngularCoeff α β` on `(0, π)` for `-1 / 2 < α` and `-1 / 2 < β`. -/
theorem strictAntiOn_jacobiAngularCoeff {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    StrictAntiOn (jacobiAngularCoeff α β) (Set.Ioo 0 Real.pi) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
    (fun _ hθ ↦ (hasDerivAt_jacobiAngularCoeff α β hθ).continuousAt.continuousWithinAt)
    fun _ hθ ↦ deriv_jacobiAngularCoeff_neg hα hβ (by rwa [interior_Ioo] at hθ)

/-- Right-hand divergence `lim_{θ ↓ 0} H(θ) = +∞` for `-1 / 2 < α`. -/
theorem tendsto_jacobiAngularCoeff_zero {α : ℝ} (hα : -1 / 2 < α) (β : ℝ) :
    Tendsto (jacobiAngularCoeff α β) (𝓝[>] 0) atTop := by
  have hnum : Tendsto (fun θ : ℝ ↦ α - β + (α + β + 1) * Real.cos θ) (𝓝[>] 0) (𝓝 (2 * α + 1)) := by
    have hc : Continuous (fun θ : ℝ ↦ α - β + (α + β + 1) * Real.cos θ) := by fun_prop
    have h0 : α - β + (α + β + 1) * Real.cos 0 = 2 * α + 1 := by rw [Real.cos_zero]; ring
    exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsin : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [Real.sin_zero] using
      (Real.continuous_sin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  exact (Filter.Tendsto.pos_mul_atTop (by linarith : 0 < 2 * α + 1) hnum
    (tendsto_inv_nhdsGT_zero.comp hsin)).congr fun _ ↦ (div_eq_mul_inv _ _).symm

/-- Left-hand divergence `lim_{θ ↑ π} H(θ) = -∞` for `-1 / 2 < β`. -/
theorem tendsto_jacobiAngularCoeff_pi (α : ℝ) {β : ℝ} (hβ : -1 / 2 < β) :
    Tendsto (jacobiAngularCoeff α β) (𝓝[<] Real.pi) atBot := by
  have hnum : Tendsto (fun θ : ℝ ↦ α - β + (α + β + 1) * Real.cos θ) (𝓝[<] Real.pi)
      (𝓝 (-(2 * β + 1))) := by
    have hc : Continuous (fun θ : ℝ ↦ α - β + (α + β + 1) * Real.cos θ) := by fun_prop
    have hpi : α - β + (α + β + 1) * Real.cos Real.pi = -(2 * β + 1) := by rw [Real.cos_pi]; ring
    exact hpi ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsin : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [Real.sin_pi] using
      (Real.continuous_sin.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  exact (Filter.Tendsto.neg_mul_atTop (by linarith : -(2 * β + 1) < 0) hnum
    (tendsto_inv_nhdsGT_zero.comp hsin)).congr fun _ ↦ (div_eq_mul_inv _ _).symm

/-- `jacobiAngularCoeff α β` maps `(0, π)` bijectively onto `ℝ` for `-1 / 2 < α, β`. -/
theorem bijOn_jacobiAngularCoeff {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    Set.BijOn (jacobiAngularCoeff α β) (Set.Ioo 0 Real.pi) Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, (strictAntiOn_jacobiAngularCoeff hα hβ).injOn, fun y _ ↦ ?_⟩
  obtain ⟨a, ha_gt, haIoo⟩ := (((tendsto_jacobiAngularCoeff_zero hα β).eventually
    (eventually_gt_atTop y)).and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  obtain ⟨b, hb_lt, hbIoo⟩ := (((tendsto_jacobiAngularCoeff_pi α hβ).eventually
    (eventually_lt_atBot y)).and (Ioo_mem_nhdsLT haIoo.2)).exists
  have hcont : ContinuousOn (jacobiAngularCoeff α β) (Set.Icc a b) := fun θ hθ ↦
    (hasDerivAt_jacobiAngularCoeff α β
      ⟨lt_of_lt_of_le haIoo.1 hθ.1, lt_of_le_of_lt hθ.2 hbIoo.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hcIcc, hcy⟩ := intermediate_value_Icc' hbIoo.1.le hcont ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨c, ⟨lt_of_lt_of_le haIoo.1 hcIcc.1, lt_of_le_of_lt hcIcc.2 hbIoo.2⟩, hcy⟩

/-- The zero `jacobiCoeffZero α β` lies strictly in `(0, π)` for `-1 / 2 < α` and `-1 / 2 < β`. -/
theorem jacobiCoeffZero_mem_Ioo {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    jacobiCoeffZero α β ∈ Set.Ioo 0 Real.pi := by
  rw [jacobiCoeffZero_def]
  have hr := Real.sqrt_pos.mpr (div_pos (by linarith : 0 < α + 1 / 2) (by linarith : 0 < β + 1 / 2))
  exact ⟨mul_pos two_pos (Real.arctan_pos.mpr hr),
    by linarith [Real.arctan_lt_pi_div_two (Real.sqrt ((α + 1 / 2) / (β + 1 / 2)))]⟩

@[simp, grind =]
theorem jacobiAngularCoeff_jacobiCoeffZero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    jacobiAngularCoeff α β (jacobiCoeffZero α β) = 0 := by
  rw [jacobiAngularCoeff_eq_cot_sub_tan α β (jacobiCoeffZero_mem_Ioo hα hβ)]
  set r := Real.sqrt ((α + 1 / 2) / (β + 1 / 2))
  have hhalf : jacobiCoeffZero α β / 2 = Real.arctan r := by
    rw [jacobiCoeffZero_def, mul_div_cancel_left₀ _ two_ne_zero]
  have hA : 0 < α + 1 / 2 := by linarith
  have hB : 0 < β + 1 / 2 := by linarith
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hA hB)
  have hA_eq : α + 1 / 2 = (β + 1 / 2) * r ^ 2 := by
    rw [Real.sq_sqrt (div_pos hA hB).le, mul_div_cancel₀ _ hB.ne']
  have hcot : Real.cos (Real.arctan r) / Real.sin (Real.arctan r) = r⁻¹ := by
    rw [← inv_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  rw [hhalf, hcot, Real.tan_arctan, hA_eq]; field_simp [hr.ne']; ring

/-- Sign characterization `0 < H(θ) ↔ θ < θ_0` on `(0, π)` for `-1 / 2 < α, β`. -/
theorem jacobiAngularCoeff_pos_iff {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < jacobiAngularCoeff α β θ ↔ θ < jacobiCoeffZero α β := by
  rw [← jacobiAngularCoeff_jacobiCoeffZero hα hβ]
  exact (strictAntiOn_jacobiAngularCoeff hα hβ).lt_iff_gt (jacobiCoeffZero_mem_Ioo hα hβ) hθ

/-- Sign characterization `H(θ) < 0 ↔ θ_0 < θ` on `(0, π)` for `-1 / 2 < α, β`. -/
theorem jacobiAngularCoeff_neg_iff {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    jacobiAngularCoeff α β θ < 0 ↔ jacobiCoeffZero α β < θ := by
  rw [← jacobiAngularCoeff_jacobiCoeffZero hα hβ]
  exact (strictAntiOn_jacobiAngularCoeff hα hβ).lt_iff_gt hθ (jacobiCoeffZero_mem_Ioo hα hβ)

end AngularEquation

/-! ### 4. Prüfer Amplitude and Phase Lift -/

section PruferVariables

/-- Prüfer amplitude `r_n(θ) = √(Y_n(θ)^2 + Y_n'(θ)^2 / ω_n^2)`. -/
noncomputable def jacobiPruferAmp (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt (jacobiAngularY α β n θ ^ 2 +
    deriv (jacobiAngularY α β n) θ ^ 2 / jacobiFreq α β n ^ 2)

theorem jacobiPruferAmp_def (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiPruferAmp α β n θ = Real.sqrt (jacobiAngularY α β n θ ^ 2 +
      deriv (jacobiAngularY α β n) θ ^ 2 / jacobiFreq α β n ^ 2) := by rfl

/-- Smooth Prüfer phase speed `φ_n'(θ) = (-Y_n(θ) Y_n''(θ) + Y_n'(θ)^2) / (ω_n r_n(θ)^2)`. -/
noncomputable def jacobiPruferPhaseSpeed (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (-jacobiAngularY α β n θ * deriv (deriv (jacobiAngularY α β n)) θ +
    deriv (jacobiAngularY α β n) θ ^ 2) / (jacobiFreq α β n * jacobiPruferAmp α β n θ ^ 2)

theorem jacobiPruferPhaseSpeed_def (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiPruferPhaseSpeed α β n θ =
      (-jacobiAngularY α β n θ * deriv (deriv (jacobiAngularY α β n)) θ +
        deriv (jacobiAngularY α β n) θ ^ 2) /
        (jacobiFreq α β n * jacobiPruferAmp α β n θ ^ 2) := by rfl

/-- Prüfer phase lift `φ_n(θ) = ∫_0^θ jacobiPruferPhaseSpeed α β n t dt` (`φ_n(0) = 0`). -/
noncomputable def jacobiPruferPhase (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..θ, jacobiPruferPhaseSpeed α β n t

theorem jacobiPruferPhase_def (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiPruferPhase α β n θ = ∫ t in (0 : ℝ)..θ, jacobiPruferPhaseSpeed α β n t := by rfl

private lemma jacobiPruferEnergy_pos {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    0 < jacobiAngularY α β n θ ^ 2 +
      deriv (jacobiAngularY α β n) θ ^ 2 / jacobiFreq α β n ^ 2 := by
  have hω := jacobiFreq_pos hα hβ hn
  by_cases hY : jacobiAngularY α β n θ = 0
  · have hP1 := eval_one_jacobiPoly_pos (α := α) (by linarith) β n
    have hroot : (jacobiPoly ℝ α β n).IsRoot (Real.cos θ) := by
      rw [jacobiAngularY_def, eval_normalizedJacobiPoly, div_eq_zero_iff] at hY
      exact hY.resolve_right hP1.ne'
    have hIoo := mem_Ioo_of_mem_roots_jacobiPoly (by linarith) (by linarith)
      ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by linarith) β n)).mpr hroot)
    have hsin_ne : Real.sin θ ≠ 0 := fun hs ↦ by
      have hcs := Real.sin_sq_add_cos_sq θ; rw [hs] at hcs; nlinarith [hIoo.1, hIoo.2]
    have hdP_ne := eval_derivative_ne_zero_of_separable_of_eval_eq_zero
      (separable_jacobiPoly (by linarith) (by linarith) n) hroot.eq_zero
    have hdY_ne : deriv (jacobiAngularY α β n) θ ≠ 0 := by
      rw [deriv_jacobiAngularY, normalizedJacobiPoly_def, derivative_C_mul, eval_mul, eval_C]
      exact mul_ne_zero (neg_ne_zero.mpr hsin_ne) (mul_ne_zero (inv_ne_zero hP1.ne') hdP_ne)
    have hpos := div_pos (sq_pos_of_ne_zero hdY_ne) (sq_pos_of_pos hω)
    nlinarith [sq_nonneg (jacobiAngularY α β n θ)]
  · have hpos : 0 < jacobiAngularY α β n θ ^ 2 := sq_pos_of_ne_zero hY
    have hnn : 0 ≤ deriv (jacobiAngularY α β n) θ ^ 2 / jacobiFreq α β n ^ 2 := by positivity
    linarith

/-- Nonvanishing positivity `0 < jacobiPruferAmp α β n θ` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiPruferAmp_pos {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ} (hn : 1 ≤ n)
    (θ : ℝ) : 0 < jacobiPruferAmp α β n θ :=
  Real.sqrt_pos.mpr (jacobiPruferEnergy_pos hα hβ hn θ)

/-- Squared Prüfer amplitude `r_n(θ)^2 = Y_n(θ)^2 + Y_n'(θ)^2 / ω_n^2`. -/
theorem jacobiPruferAmp_sq (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiPruferAmp α β n θ ^ 2 =
      jacobiAngularY α β n θ ^ 2 + deriv (jacobiAngularY α β n) θ ^ 2 / jacobiFreq α β n ^ 2 := by
  rw [jacobiPruferAmp_def]; exact Real.sq_sqrt (by positivity)

private lemma freq_sq_mul_amp_sq {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    jacobiFreq α β n ^ 2 * jacobiPruferAmp α β n θ ^ 2 =
      jacobiFreq α β n ^ 2 * jacobiAngularY α β n θ ^ 2 + deriv (jacobiAngularY α β n) θ ^ 2 := by
  have h := jacobiPruferAmp_sq α β n θ; field_simp [(jacobiFreq_pos hα hβ hn).ne'] at h; linarith

/-- Real-analytic smoothness `ContDiff ℝ ⊤ (jacobiPruferAmp α β n)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem contDiff_jacobiPruferAmp {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : ContDiff ℝ ⊤ (jacobiPruferAmp α β n) := by
  have hY := contDiff_jacobiAngularY α β n
  have hdY : ContDiff ℝ ⊤ (deriv (jacobiAngularY α β n)) := ContDiff.deriv' (by simpa using hY)
  exact ((hY.pow 2).add ((hdY.pow 2).div_const (jacobiFreq α β n ^ 2))).sqrt
    fun θ ↦ (jacobiPruferEnergy_pos hα hβ hn θ).ne'

/-- Real-analytic smoothness `ContDiff ℝ ⊤ (jacobiPruferPhaseSpeed α β n)`. -/
theorem contDiff_jacobiPruferPhaseSpeed {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : ContDiff ℝ ⊤ (jacobiPruferPhaseSpeed α β n) := by
  have hY := contDiff_jacobiAngularY α β n
  have hdY : ContDiff ℝ ⊤ (deriv (jacobiAngularY α β n)) := ContDiff.deriv' (by simpa using hY)
  have hddY : ContDiff ℝ ⊤ (deriv (deriv (jacobiAngularY α β n))) :=
    ContDiff.deriv' (by simpa using hdY)
  exact ((hY.neg.mul hddY).add (hdY.pow 2)).div
    (contDiff_const.mul ((contDiff_jacobiPruferAmp hα hβ hn).pow 2))
    fun θ ↦ mul_ne_zero (jacobiFreq_pos hα hβ hn).ne'
      (sq_pos_of_pos (jacobiPruferAmp_pos hα hβ hn θ)).ne'

@[simp, grind =]
theorem jacobiPruferAmp_zero {α : ℝ} (hα : -1 / 2 < α) (β : ℝ) (n : ℕ) :
    jacobiPruferAmp α β n 0 = 1 := by
  rw [jacobiPruferAmp_def, jacobiAngularY_zero hα β n, deriv_jacobiAngularY_zero]; simp

/-- Right-endpoint Prüfer amplitude `jacobiPruferAmp α β n π = |jacobiAngularY α β n π|`. -/
theorem jacobiPruferAmp_pi (α β : ℝ) (n : ℕ) :
    jacobiPruferAmp α β n Real.pi = |jacobiAngularY α β n Real.pi| := by
  rw [jacobiPruferAmp_def, deriv_jacobiAngularY_pi, zero_pow two_ne_zero, zero_div, add_zero,
    Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem jacobiPruferPhase_zero (α β : ℝ) (n : ℕ) : jacobiPruferPhase α β n 0 = 0 := by
  simp [jacobiPruferPhase_def]

/-- `HasDerivAt` for `jacobiPruferPhase` everywhere on `ℝ` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem hasDerivAt_jacobiPruferPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    HasDerivAt (jacobiPruferPhase α β n) (jacobiPruferPhaseSpeed α β n θ) θ := by
  have hcont := (contDiff_jacobiPruferPhaseSpeed hα hβ hn).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt

/-- Derivative of `jacobiPruferPhase` everywhere on `ℝ` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem deriv_jacobiPruferPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    deriv (jacobiPruferPhase α β n) θ = jacobiPruferPhaseSpeed α β n θ :=
  (hasDerivAt_jacobiPruferPhase hα hβ hn θ).deriv

private lemma deriv_jacobiAngularY_neg (α β : ℝ) (n : ℕ) (θ : ℝ) :
    deriv (jacobiAngularY α β n) (-θ) = -deriv (jacobiAngularY α β n) θ := by
  rw [deriv_jacobiAngularY, deriv_jacobiAngularY, Real.sin_neg, Real.cos_neg]; ring

private lemma deriv_deriv_jacobiAngularY_neg (α β : ℝ) (n : ℕ) (θ : ℝ) :
    deriv (deriv (jacobiAngularY α β n)) (-θ) = deriv (deriv (jacobiAngularY α β n)) θ := by
  rw [deriv_deriv_jacobiAngularY_eq, deriv_deriv_jacobiAngularY_eq, Real.cos_neg, Real.sin_neg]
  ring

/-- Evenness of `jacobiPruferAmp`: `r_n(-θ) = r_n(θ)`. -/
theorem jacobiPruferAmp_neg (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiPruferAmp α β n (-θ) = jacobiPruferAmp α β n θ := by
  rw [jacobiPruferAmp_def, jacobiPruferAmp_def, jacobiAngularY_neg, deriv_jacobiAngularY_neg,
    neg_sq]

/-- Evenness of `jacobiPruferPhaseSpeed`: `φ_n'(-θ) = φ_n'(θ)`. -/
theorem jacobiPruferPhaseSpeed_neg (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiPruferPhaseSpeed α β n (-θ) = jacobiPruferPhaseSpeed α β n θ := by
  rw [jacobiPruferPhaseSpeed_def, jacobiPruferPhaseSpeed_def, jacobiAngularY_neg,
    deriv_jacobiAngularY_neg, deriv_deriv_jacobiAngularY_neg, jacobiPruferAmp_neg, neg_sq]

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (θ : ℝ) :
    f θ = f 0 := by
  have hmono := monotone_of_deriv_nonneg (fun t ↦ (hf t).differentiableAt)
    fun t ↦ by rw [(hf t).deriv]
  have hanti := antitone_of_deriv_nonpos (fun t ↦ (hf t).differentiableAt)
    fun t ↦ by rw [(hf t).deriv]
  exact (le_total θ 0).elim (fun h ↦ le_antisymm (hmono h) (hanti h))
    fun h ↦ le_antisymm (hanti h) (hmono h)

/-- Oddness of `jacobiPruferPhase`: `φ_n(-θ) = -φ_n(θ)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiPruferPhase_neg {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    jacobiPruferPhase α β n (-θ) = -jacobiPruferPhase α β n θ := by
  let g : ℝ → ℝ := fun t ↦ jacobiPruferPhase α β n (-t) + jacobiPruferPhase α β n t
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have h1 : HasDerivAt ((jacobiPruferPhase α β n) ∘ Neg.neg)
        (jacobiPruferPhaseSpeed α β n (-t) * (-1)) t :=
      (hasDerivAt_jacobiPruferPhase hα hβ hn (-t)).comp t (hasDerivAt_id t).neg
    refine (h1.add (hasDerivAt_jacobiPruferPhase hα hβ hn t)).congr_deriv ?_
    rw [jacobiPruferPhaseSpeed_neg]; ring
  have h0 := eq_const_of_hasDerivAt_zero hg θ
  dsimp only [g] at h0; rw [neg_zero, jacobiPruferPhase_zero, add_zero] at h0; linarith

/-- Left-endpoint Prüfer phase speed `φ_n'(0) = ω_n / (2 * α + 2)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiPruferPhaseSpeed_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : jacobiPruferPhaseSpeed α β n 0 = jacobiFreq α β n / (2 * α + 2) := by
  rw [jacobiPruferPhaseSpeed_def, jacobiAngularY_zero hα β n, deriv_jacobiAngularY_zero,
    deriv_deriv_jacobiAngularY_zero hα hβ n, jacobiPruferAmp_zero hα β n]
  field_simp [(jacobiFreq_pos hα hβ hn).ne', (by linarith : 2 * α + 2 ≠ 0)]; ring

/-- Right-endpoint Prüfer phase speed `φ_n'(π) = ω_n / (2 * β + 2)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiPruferPhaseSpeed_pi {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : jacobiPruferPhaseSpeed α β n Real.pi = jacobiFreq α β n / (2 * β + 2) := by
  rw [jacobiPruferPhaseSpeed_def, deriv_jacobiAngularY_pi,
    deriv_deriv_jacobiAngularY_pi hα hβ n, jacobiPruferAmp_pi, sq_abs]
  field_simp [(jacobiFreq_pos hα hβ hn).ne', jacobiAngularY_pi_ne_zero hα hβ n,
    (by linarith : 2 * β + 2 ≠ 0)]; ring

private lemma hasDerivAt_jacobiPruferAmp_all {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    HasDerivAt (jacobiPruferAmp α β n) (deriv (jacobiAngularY α β n) θ *
      (jacobiFreq α β n ^ 2 * jacobiAngularY α β n θ + deriv (deriv (jacobiAngularY α β n)) θ) /
      (jacobiFreq α β n ^ 2 * jacobiPruferAmp α β n θ)) θ := by
  have hY := (hasDerivAt_jacobiAngularY α β n θ).congr_deriv (deriv_jacobiAngularY α β n θ).symm
  have hdY := (hasDerivAt_deriv_jacobiAngularY α β n θ).congr_deriv
    (deriv_deriv_jacobiAngularY_eq α β n θ).symm
  have hE : HasDerivAt (fun t ↦ jacobiAngularY α β n t ^ 2 +
      deriv (jacobiAngularY α β n) t ^ 2 / jacobiFreq α β n ^ 2) _ θ :=
    (hY.fun_pow 2).add ((hdY.fun_pow 2).div_const (jacobiFreq α β n ^ 2))
  refine (hE.sqrt (jacobiPruferEnergy_pos hα hβ hn θ).ne').congr_deriv ?_
  rw [← jacobiPruferAmp_def]
  field_simp [(jacobiFreq_pos hα hβ hn).ne', (jacobiPruferAmp_pos hα hβ hn θ).ne']; ring

private lemma prufer_unit_cos_sin {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    jacobiAngularY α β n θ / jacobiPruferAmp α β n θ = Real.cos (jacobiPruferPhase α β n θ) ∧
      -deriv (jacobiAngularY α β n) θ / (jacobiFreq α β n * jacobiPruferAmp α β n θ) =
        Real.sin (jacobiPruferPhase α β n θ) := by
  let X : ℝ → ℝ := fun t ↦ jacobiAngularY α β n t / jacobiPruferAmp α β n t
  let Z : ℝ → ℝ := fun t ↦
    -deriv (jacobiAngularY α β n) t / (jacobiFreq α β n * jacobiPruferAmp α β n t)
  let spd : ℝ → ℝ := jacobiPruferPhaseSpeed α β n
  let φ : ℝ → ℝ := jacobiPruferPhase α β n
  have hω := jacobiFreq_pos hα hβ hn
  have hX : ∀ t : ℝ, HasDerivAt X (-spd t * Z t) t := fun t ↦ by
    have hr := jacobiPruferAmp_pos hα hβ hn t
    have hY := (hasDerivAt_jacobiAngularY α β n t).congr_deriv (deriv_jacobiAngularY α β n t).symm
    refine (hY.div (hasDerivAt_jacobiPruferAmp_all hα hβ hn t) hr.ne').congr_deriv ?_
    dsimp only [spd, Z]; rw [jacobiPruferPhaseSpeed_def]
    have hrsq := freq_sq_mul_amp_sq hα hβ hn t
    field_simp [hω.ne', hr.ne']; linear_combination deriv (jacobiAngularY α β n) t * hrsq
  have hZ : ∀ t : ℝ, HasDerivAt Z (spd t * X t) t := fun t ↦ by
    have hr := jacobiPruferAmp_pos hα hβ hn t
    have hdY := ((hasDerivAt_deriv_jacobiAngularY α β n t).congr_deriv
      (deriv_deriv_jacobiAngularY_eq α β n t).symm).neg
    have hden := (hasDerivAt_jacobiPruferAmp_all hα hβ hn t).const_mul (jacobiFreq α β n)
    refine (hdY.div hden (mul_ne_zero hω.ne' hr.ne')).congr_deriv ?_
    dsimp only [spd, X, Pi.neg_apply]; rw [jacobiPruferPhaseSpeed_def]
    have hrsq := freq_sq_mul_amp_sq hα hβ hn t
    field_simp [hω.ne', hr.ne']; linear_combination -deriv (deriv (jacobiAngularY α β n)) t * hrsq
  let Cfn : ℝ → ℝ := fun t ↦ X t * Real.cos (φ t) + Z t * Real.sin (φ t)
  have hC : ∀ t : ℝ, HasDerivAt Cfn 0 t := fun t ↦
    (((hX t).mul (hasDerivAt_jacobiPruferPhase hα hβ hn t).cos).add
      ((hZ t).mul (hasDerivAt_jacobiPruferPhase hα hβ hn t).sin)).congr_deriv (by ring)
  have hC0 : Cfn 0 = 1 := by
    dsimp only [Cfn, X, Z, φ]
    rw [jacobiAngularY_zero hα β n, jacobiPruferAmp_zero hα β n, deriv_jacobiAngularY_zero,
      jacobiPruferPhase_zero]; simp
  have hCt : Cfn θ = 1 := (eq_const_of_hasDerivAt_zero hC θ).trans hC0
  have hunit : X θ ^ 2 + Z θ ^ 2 = 1 := by
    have hrsq := freq_sq_mul_amp_sq hα hβ hn θ
    dsimp only [X, Z]; field_simp [hω.ne', (jacobiPruferAmp_pos hα hβ hn θ).ne']; linarith
  dsimp only [Cfn] at hCt
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [hunit, Real.cos_sq_add_sin_sq (φ θ), hCt, sq_nonneg (Z θ - Real.sin (φ θ))])),
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [hunit, Real.cos_sq_add_sin_sq (φ θ), hCt, sq_nonneg (X θ - Real.cos (φ θ))]))⟩

/-- Polar Prüfer representation `Y_n(θ) = r_n(θ) cos φ_n(θ)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiAngularY_eq_mul_cos {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    jacobiAngularY α β n θ = jacobiPruferAmp α β n θ * Real.cos (jacobiPruferPhase α β n θ) := by
  have hcos := (prufer_unit_cos_sin hα hβ hn θ).1
  field_simp [(jacobiPruferAmp_pos hα hβ hn θ).ne'] at hcos; linarith

/-- Polar Prüfer derivative `Y_n'(θ) = -ω_n r_n(θ) sin φ_n(θ)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem deriv_jacobiAngularY_eq_neg_mul_sin {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) : deriv (jacobiAngularY α β n) θ =
      -jacobiFreq α β n * jacobiPruferAmp α β n θ * Real.sin (jacobiPruferPhase α β n θ) := by
  have hsin := (prufer_unit_cos_sin hα hβ hn θ).2
  field_simp [(jacobiFreq_pos hα hβ hn).ne', (jacobiPruferAmp_pos hα hβ hn θ).ne'] at hsin; linarith

/-- Real-analytic smoothness `ContDiff ℝ ⊤ (jacobiPruferPhase α β n)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem contDiff_jacobiPruferPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : ContDiff ℝ ⊤ (jacobiPruferPhase α β n) := by
  rw [contDiff_iff_contDiffAt]; intro θ₀
  have hY := contDiff_jacobiAngularY α β n
  have hdY : ContDiff ℝ ⊤ (deriv (jacobiAngularY α β n)) := ContDiff.deriv' (by simpa using hY)
  have hr := contDiff_jacobiPruferAmp hα hβ hn
  let X : ℝ → ℝ := fun t ↦ jacobiAngularY α β n t / jacobiPruferAmp α β n t
  let Z : ℝ → ℝ := fun t ↦
    -deriv (jacobiAngularY α β n) t / (jacobiFreq α β n * jacobiPruferAmp α β n t)
  have hXcd : ContDiff ℝ ⊤ X := hY.div hr fun t ↦ (jacobiPruferAmp_pos hα hβ hn t).ne'
  have hZcd : ContDiff ℝ ⊤ Z := hdY.neg.div (contDiff_const.mul hr) fun t ↦
    mul_ne_zero (jacobiFreq_pos hα hβ hn).ne' (jacobiPruferAmp_pos hα hβ hn t).ne'
  set ψ₀ := jacobiPruferPhase α β n θ₀
  let U : ℝ → ℝ := fun t ↦ -X t * Real.sin ψ₀ + Z t * Real.cos ψ₀
  let V : ℝ → ℝ := fun t ↦ X t * Real.cos ψ₀ + Z t * Real.sin ψ₀
  have hUcd : ContDiff ℝ ⊤ U := (hXcd.neg.mul contDiff_const).add (hZcd.mul contDiff_const)
  have hVcd : ContDiff ℝ ⊤ V := (hXcd.mul contDiff_const).add (hZcd.mul contDiff_const)
  have hV0 : V θ₀ = 1 := by
    dsimp only [V, X, Z]
    rw [(prufer_unit_cos_sin hα hβ hn θ₀).1, (prufer_unit_cos_sin hα hβ hn θ₀).2]
    change Real.cos ψ₀ * Real.cos ψ₀ + Real.sin ψ₀ * Real.sin ψ₀ = 1
    rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq ψ₀
  let chart : ℝ → ℝ := fun t ↦ ψ₀ + Real.arctan (U t / V t)
  have hchart : ContDiffAt ℝ ⊤ chart θ₀ := contDiffAt_const.add
    (Real.contDiff_arctan.contDiffAt.comp θ₀
      (hUcd.contDiffAt.div hVcd.contDiffAt (by rw [hV0]; exact one_ne_zero)))
  have htend : Tendsto (fun t ↦ jacobiPruferPhase α β n t - ψ₀) (𝓝 θ₀) (𝓝 0) := by
    simpa [ψ₀] using (hasDerivAt_jacobiPruferPhase hα hβ hn θ₀).continuousAt.tendsto.sub_const ψ₀
  have hnear := htend.eventually (Ioo_mem_nhds
    (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0)
    (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2))
  refine hchart.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with t ht; dsimp only [chart, U, V, X, Z]
  rw [(prufer_unit_cos_sin hα hβ hn t).1, (prufer_unit_cos_sin hα hβ hn t).2,
    show -Real.cos (jacobiPruferPhase α β n t) * Real.sin ψ₀ +
        Real.sin (jacobiPruferPhase α β n t) * Real.cos ψ₀ =
      Real.sin (jacobiPruferPhase α β n t - ψ₀) by rw [Real.sin_sub]; ring,
    show Real.cos (jacobiPruferPhase α β n t) * Real.cos ψ₀ +
        Real.sin (jacobiPruferPhase α β n t) * Real.sin ψ₀ =
      Real.cos (jacobiPruferPhase α β n t - ψ₀) by rw [Real.cos_sub],
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan ht.1 ht.2]; ring

/-- `Y_n(θ) = 0 ↔ cos φ_n(θ) = 0` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiAngularY_eq_zero_iff {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    jacobiAngularY α β n θ = 0 ↔ Real.cos (jacobiPruferPhase α β n θ) = 0 := by
  rw [jacobiAngularY_eq_mul_cos hα hβ hn θ,
    mul_eq_zero_iff_left (jacobiPruferAmp_pos hα hβ hn θ).ne']

/-- `Y_n'(θ) = 0 ↔ sin φ_n(θ) = 0` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem deriv_jacobiAngularY_eq_zero_iff {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    deriv (jacobiAngularY α β n) θ = 0 ↔ Real.sin (jacobiPruferPhase α β n θ) = 0 := by
  rw [deriv_jacobiAngularY_eq_neg_mul_sin hα hβ hn θ,
    mul_eq_zero_iff_left (mul_ne_zero (neg_ne_zero.mpr (jacobiFreq_pos hα hβ hn).ne')
      (jacobiPruferAmp_pos hα hβ hn θ).ne')]

/-- When `sin φ_n(θ) = 0`, `|Y_n(θ)| = r_n(θ)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem abs_jacobiAngularY_of_sin_phase_eq_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hsin : Real.sin (jacobiPruferPhase α β n θ) = 0) :
    |jacobiAngularY α β n θ| = jacobiPruferAmp α β n θ := by
  rw [jacobiAngularY_eq_mul_cos hα hβ hn θ, abs_mul, abs_of_pos (jacobiPruferAmp_pos hα hβ hn θ)]
  have hcs := Real.cos_sq_add_sin_sq (jacobiPruferPhase α β n θ)
  rw [hsin, zero_pow two_ne_zero, add_zero, ← sq_abs] at hcs
  have hc1 : |Real.cos (jacobiPruferPhase α β n θ)| = 1 := by
    nlinarith [abs_nonneg (Real.cos (jacobiPruferPhase α β n θ))]
  rw [hc1, mul_one]

/-- Product identity `sin φ_n(θ) cos φ_n(θ) = -(Y_n(θ) Y_n'(θ)) / (ω_n r_n(θ)^2)`. -/
theorem sin_mul_cos_jacobiPruferPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) (θ : ℝ) :
    Real.sin (jacobiPruferPhase α β n θ) * Real.cos (jacobiPruferPhase α β n θ) =
      -(jacobiAngularY α β n θ * deriv (jacobiAngularY α β n) θ) /
        (jacobiFreq α β n * jacobiPruferAmp α β n θ ^ 2) := by
  rw [← (prufer_unit_cos_sin hα hβ hn θ).1, ← (prufer_unit_cos_sin hα hβ hn θ).2]
  field_simp [(jacobiFreq_pos hα hβ hn).ne', (jacobiPruferAmp_pos hα hβ hn θ).ne']

/-- Uniqueness of the continuous Prüfer phase lift on `[0, π]` anchored at `φ(0) = 0`. -/
theorem eq_jacobiPruferPhase_of_continuousOn {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 Real.pi)) (h0 : φ 0 = 0)
    (hcos : ∀ θ ∈ Set.Icc 0 Real.pi,
      jacobiAngularY α β n θ = jacobiPruferAmp α β n θ * Real.cos (φ θ))
    (hsin : ∀ θ ∈ Set.Icc 0 Real.pi, deriv (jacobiAngularY α β n) θ =
      -jacobiFreq α β n * jacobiPruferAmp α β n θ * Real.sin (φ θ)) :
    ∀ θ ∈ Set.Icc 0 Real.pi, φ θ = jacobiPruferPhase α β n θ := by
  let δ : ℝ → ℝ := fun t ↦ (φ t - jacobiPruferPhase α β n t) / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hω := (jacobiFreq_pos hα hβ hn).ne'
  have hδ_int : ∀ t ∈ Set.Icc 0 Real.pi, ∃ k : ℤ, δ t = (k : ℝ) := fun t ht ↦ by
    have hr := (jacobiPruferAmp_pos hα hβ hn t).ne'
    have hc_eq := mul_left_cancel₀ hr
      ((hcos t ht).symm.trans (jacobiAngularY_eq_mul_cos hα hβ hn t))
    have hs_eq := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hω) hr)
      ((hsin t ht).symm.trans (deriv_jacobiAngularY_eq_neg_mul_sin hα hβ hn t))
    have hdiff_cos : Real.cos (φ t - jacobiPruferPhase α β n t) = 1 := by
      rw [Real.cos_sub, hc_eq, hs_eq, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hdiff_cos
    exact ⟨k, by dsimp only [δ]; rw [← hk, mul_div_cancel_right₀ _ h2pi]⟩
  have hδ_cont : ContinuousOn δ (Set.Icc 0 Real.pi) :=
    (hcont.sub (contDiff_jacobiPruferPhase hα hβ hn).continuous.continuousOn).div_const _
  have hδ0 : δ 0 = 0 := by dsimp only [δ]; rw [h0, jacobiPruferPhase_zero, sub_self, zero_div]
  intro θ hθ
  suffices hδθ : δ θ = 0 from sub_eq_zero.mp ((div_eq_zero_iff.mp hδθ).resolve_right h2pi)
  obtain ⟨k, hk⟩ := hδ_int θ hθ
  have hcont_sub : ContinuousOn δ (Set.Icc 0 θ) := hδ_cont.mono (Set.Icc_subset_Icc_right hθ.2)
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
    obtain ⟨c, hc, hδc⟩ := intermediate_value_Icc' hθ.1 hcont_sub
      (show -(1 / 2 : ℝ) ∈ Set.Icc (δ θ) (δ 0) from ⟨by linarith [hk], by linarith [hδ0]⟩)
    obtain ⟨m, hm⟩ := hδ_int c ⟨hc.1, hc.2.trans hθ.2⟩
    have hm2 : (2 * m : ℤ) = -1 := by exact_mod_cast (by linarith [hδc, hm] : (2 * (m : ℝ)) = -1)
    omega
  · simp [hk]
  · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    obtain ⟨c, hc, hδc⟩ := intermediate_value_Icc hθ.1 hcont_sub
      (show (1 / 2 : ℝ) ∈ Set.Icc (δ 0) (δ θ) from ⟨by linarith [hδ0], by linarith [hk]⟩)
    obtain ⟨m, hm⟩ := hδ_int c ⟨hc.1, hc.2.trans hθ.2⟩
    have hm2 : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith [hδc, hm] : (2 * (m : ℝ)) = 1)
    omega

/-- Prüfer phase-speed identity `φ_n'(θ) = ω_n - H(θ) sin φ_n(θ) cos φ_n(θ)` on `(0, π)`. -/
theorem jacobiPruferPhaseSpeed_eq_on_Ioo {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    jacobiPruferPhaseSpeed α β n θ = jacobiFreq α β n -
      jacobiAngularCoeff α β θ * Real.sin (jacobiPruferPhase α β n θ) *
        Real.cos (jacobiPruferPhase α β n θ) := by
  have hode := jacobiAngularY_ode hα hβ n hθ; have hrsq := freq_sq_mul_amp_sq hα hβ hn θ
  rw [jacobiPruferPhaseSpeed_def, mul_assoc (jacobiAngularCoeff α β θ),
    sin_mul_cos_jacobiPruferPhase hα hβ hn θ]
  field_simp [(jacobiFreq_pos hα hβ hn).ne', (jacobiPruferAmp_pos hα hβ hn θ).ne']
  linear_combination -jacobiAngularY α β n θ * hode - hrsq

/-- Prüfer phase ODE `φ_n'(θ) = ω_n - H(θ) sin φ_n(θ) cos φ_n(θ)` on `(0, π)`. -/
theorem hasDerivAt_jacobiPruferPhase_on_Ioo {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (jacobiPruferPhase α β n) (jacobiFreq α β n -
      jacobiAngularCoeff α β θ * Real.sin (jacobiPruferPhase α β n θ) *
        Real.cos (jacobiPruferPhase α β n θ)) θ :=
  jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hn hθ ▸ hasDerivAt_jacobiPruferPhase hα hβ hn θ

/-- Prüfer amplitude ODE `r_n'(θ) = -H(θ) r_n(θ) sin² φ_n(θ)` on `(0, π)`. -/
theorem hasDerivAt_jacobiPruferAmp_on_Ioo {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (jacobiPruferAmp α β n) (-jacobiAngularCoeff α β θ * jacobiPruferAmp α β n θ *
      Real.sin (jacobiPruferPhase α β n θ) ^ 2) θ := by
  have hode := jacobiAngularY_ode hα hβ n hθ
  refine (hasDerivAt_jacobiPruferAmp_all hα hβ hn θ).congr_deriv ?_
  have hsub : jacobiFreq α β n ^ 2 * jacobiAngularY α β n θ +
      deriv (deriv (jacobiAngularY α β n)) θ =
      -jacobiAngularCoeff α β θ * deriv (jacobiAngularY α β n) θ := by linarith
  rw [hsub, deriv_jacobiAngularY_eq_neg_mul_sin hα hβ hn θ]
  field_simp [(jacobiFreq_pos hα hβ hn).ne', (jacobiPruferAmp_pos hα hβ hn θ).ne']

/-- Logarithmic Prüfer amplitude derivative `r_n'(θ) / r_n(θ) = -H(θ) sin² φ_n(θ)` on `(0, π)`. -/
theorem deriv_jacobiPruferAmp_div_self {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (jacobiPruferAmp α β n) θ / jacobiPruferAmp α β n θ =
      -jacobiAngularCoeff α β θ * Real.sin (jacobiPruferPhase α β n θ) ^ 2 := by
  rw [(hasDerivAt_jacobiPruferAmp_on_Ioo hα hβ hn hθ).deriv]
  field_simp [(jacobiPruferAmp_pos hα hβ hn θ).ne']

end PruferVariables

end Polynomial

end Papers.arxiv_2608_01404
