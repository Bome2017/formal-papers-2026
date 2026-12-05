module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A necessary condition for
   cylindrical curves in terms of curvature and torsion", arXiv:2605.13022v1,
   https://arxiv.org/abs/2605.13022v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13022.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exact Torsion ODE, Elliptic Integral Equation, and Explicit Solution for $\kappa_0 = 1/\rho$

This module formalizes the first-order torsion ODE `\eqref{eqs}` for cylindrical curves of
constant nonzero curvature $\kappa(s) = \kappa_0$, the elliptic integral reduction
(`Corollary \ref{eq26}`), and the explicit closed-form solution when $\kappa_0 = 1/\rho$
(`Corollary \ref{cor34}`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.13022».constCurvatureTorsionSqODE`,
  `Papers.«arxiv-2605.13022».constCurvatureTorsionODE`: cleared-denominator and divided forms of
  `\eqref{eqs}`.
- `Papers.«arxiv-2605.13022».ellipticIntegrand`,
  `Papers.«arxiv-2605.13022».constCurvatureVarU`,
  `Papers.«arxiv-2605.13022».elliptic_integral_of_constCurvatureTorsionODE`: elliptic integrand,
  auxiliary variable $u(s) = \sqrt{9 - 4\rho^2\tau(s)^2}$, and `Corollary \ref{eq26}`.
- `Papers.«arxiv-2605.13022».cor34Y`, `Papers.«arxiv-2605.13022».cor34TorsionAbs`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned`,
  `Papers.«arxiv-2605.13022».cor34_torsion_eq_of_sqODE`,
  `Papers.«arxiv-2605.13022».cor34_torsion_eq_of_eqs`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned_contDiff`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned_satisfies_sqODE`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned_satisfies_ode`: explicit exponential solution for
  $\kappa_0 = 1/\rho$, integration derivation, smoothness, and direct ODE verification for
  `Corollary \ref{cor34}`.

## Source correspondence

- `\eqref{eqs}` (`cylindrical-curve-revised.tex:426-428`):
  `Papers.«arxiv-2605.13022».constCurvatureTorsionSqODE`,
  `Papers.«arxiv-2605.13022».constCurvatureTorsionODE`
- `Corollary \ref{eq26}` (`cylindrical-curve-revised.tex:458-480`):
  `Papers.«arxiv-2605.13022».ellipticIntegrand`,
  `Papers.«arxiv-2605.13022».constCurvatureVarU`,
  `Papers.«arxiv-2605.13022».elliptic_integral_of_constCurvatureTorsionODE`
- `Corollary \ref{cor34}` (`cylindrical-curve-revised.tex:484-523`):
  `Papers.«arxiv-2605.13022».cor34Y`, `Papers.«arxiv-2605.13022».cor34TorsionAbs`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned`,
  `Papers.«arxiv-2605.13022».cor34_torsion_eq_of_sqODE`,
  `Papers.«arxiv-2605.13022».cor34_torsion_eq_of_eqs`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned_satisfies_sqODE`,
  `Papers.«arxiv-2605.13022».cor34TorsionSigned_satisfies_ode`
-/

public section

open Real Set MeasureTheory intervalIntegral

namespace Papers.arxiv_2605_13022

/-! ### First-Order Torsion ODE `\eqref{eqs}` Predicates -/

/-- Cleared-denominator form of the constant-curvature torsion ODE
(`σ = -1` for `-`, `σ = 1` for `+`). -/
def constCurvatureTorsionSqODE (ρ κ₀ σ τ τ' : ℝ) : Prop :=
  ρ ^ 4 * τ' ^ 2 = (9 - 4 * ρ ^ 2 * τ ^ 2) *
    (ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ρ ^ 2 * τ ^ 2 / 9 + σ * (1 / 6) * √(9 - 4 * ρ ^ 2 * τ ^ 2))

/-- Definitional unfolding of `constCurvatureTorsionSqODE`. -/
lemma constCurvatureTorsionSqODE_def (ρ κ₀ σ τ τ' : ℝ) :
    constCurvatureTorsionSqODE ρ κ₀ σ τ τ' =
      (ρ ^ 4 * τ' ^ 2 = (9 - 4 * ρ ^ 2 * τ ^ 2) *
        (ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ρ ^ 2 * τ ^ 2 / 9 +
          σ * (1 / 6) * √(9 - 4 * ρ ^ 2 * τ ^ 2))) := by rfl

/-- Negating $(\tau, \tau')$ leaves `constCurvatureTorsionSqODE` invariant. -/
@[simp]
lemma constCurvatureTorsionSqODE_neg_torsion (ρ κ₀ σ τ τ' : ℝ) :
    constCurvatureTorsionSqODE ρ κ₀ σ (-τ) (-τ') ↔ constCurvatureTorsionSqODE ρ κ₀ σ τ τ' := by
  simp only [constCurvatureTorsionSqODE_def, neg_sq]

/-- Divided form of the constant-curvature first-order torsion ODE. -/
def constCurvatureTorsionODE (ρ κ₀ σ τ τ' : ℝ) : Prop :=
  ρ ^ 4 * τ' ^ 2 / (9 - 4 * ρ ^ 2 * τ ^ 2) =
    ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ρ ^ 2 * τ ^ 2 / 9 + σ * (1 / 6) * √(9 - 4 * ρ ^ 2 * τ ^ 2)

/-- Definitional unfolding of `constCurvatureTorsionODE`. -/
lemma constCurvatureTorsionODE_def (ρ κ₀ σ τ τ' : ℝ) :
    constCurvatureTorsionODE ρ κ₀ σ τ τ' =
      (ρ ^ 4 * τ' ^ 2 / (9 - 4 * ρ ^ 2 * τ ^ 2) =
        ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ρ ^ 2 * τ ^ 2 / 9 +
          σ * (1 / 6) * √(9 - 4 * ρ ^ 2 * τ ^ 2)) := by rfl

/-- Negating $(\tau, \tau')$ leaves `constCurvatureTorsionODE` invariant. -/
@[simp]
lemma constCurvatureTorsionODE_neg_torsion (ρ κ₀ σ τ τ' : ℝ) :
    constCurvatureTorsionODE ρ κ₀ σ (-τ) (-τ') ↔ constCurvatureTorsionODE ρ κ₀ σ τ τ' := by
  simp only [constCurvatureTorsionODE_def, neg_sq]

private lemma nine_sub_four_mul_sq_pos_of_abs_lt {ρ τ : ℝ}
    (hρ : 0 < ρ) (hτ : |τ| < 3 / (2 * ρ)) : 0 < 9 - 4 * ρ ^ 2 * τ ^ 2 := by
  have h1 : τ ^ 2 < (3 / (2 * ρ)) ^ 2 := by
    rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg τ]) hτ
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 4 * ρ ^ 2)
  have h3 : 4 * ρ ^ 2 * (3 / (2 * ρ)) ^ 2 = 9 := by field_simp [hρ.ne']; ring
  linarith

/-- Equivalence between `constCurvatureTorsionODE` and `constCurvatureTorsionSqODE`. -/
lemma constCurvatureTorsionODE_iff_sqODE {ρ κ₀ σ τ τ' : ℝ} (hne : 9 - 4 * ρ ^ 2 * τ ^ 2 ≠ 0) :
    constCurvatureTorsionODE ρ κ₀ σ τ τ' ↔ constCurvatureTorsionSqODE ρ κ₀ σ τ τ' := by
  rw [constCurvatureTorsionODE_def, constCurvatureTorsionSqODE_def, div_eq_iff hne,
    mul_comm _ (9 - 4 * ρ ^ 2 * τ ^ 2)]

/-- Converts `constCurvatureTorsionSqODE` to `constCurvatureTorsionODE`. -/
lemma constCurvatureTorsionSqODE.toDivided {ρ κ₀ σ τ τ' : ℝ}
    (hne : 9 - 4 * ρ ^ 2 * τ ^ 2 ≠ 0) (h : constCurvatureTorsionSqODE ρ κ₀ σ τ τ') :
    constCurvatureTorsionODE ρ κ₀ σ τ τ' := (constCurvatureTorsionODE_iff_sqODE hne).mpr h

/-- For $|\tau| < 3/(2\rho)$, `constCurvatureTorsionSqODE` implies `constCurvatureTorsionODE`. -/
lemma constCurvatureTorsionSqODE.toDivided_of_abs_lt {ρ κ₀ σ τ τ' : ℝ}
    (hρ : 0 < ρ) (hτ : |τ| < 3 / (2 * ρ)) (h : constCurvatureTorsionSqODE ρ κ₀ σ τ τ') :
    constCurvatureTorsionODE ρ κ₀ σ τ τ' :=
  h.toDivided (nine_sub_four_mul_sq_pos_of_abs_lt hρ hτ).ne'

/-- Converts `constCurvatureTorsionODE` to `constCurvatureTorsionSqODE`. -/
lemma constCurvatureTorsionODE.toSq {ρ κ₀ σ τ τ' : ℝ}
    (hne : 9 - 4 * ρ ^ 2 * τ ^ 2 ≠ 0) (h : constCurvatureTorsionODE ρ κ₀ σ τ τ') :
    constCurvatureTorsionSqODE ρ κ₀ σ τ τ' := (constCurvatureTorsionODE_iff_sqODE hne).mp h

/-- For $|\tau| < 3/(2\rho)$, `constCurvatureTorsionODE` implies `constCurvatureTorsionSqODE`. -/
lemma constCurvatureTorsionODE.toSq_of_abs_lt {ρ κ₀ σ τ τ' : ℝ}
    (hρ : 0 < ρ) (hτ : |τ| < 3 / (2 * ρ)) (h : constCurvatureTorsionODE ρ κ₀ σ τ τ') :
    constCurvatureTorsionSqODE ρ κ₀ σ τ τ' :=
  h.toSq (nine_sub_four_mul_sq_pos_of_abs_lt hρ hτ).ne'

/-! ### Elliptic Integral Equation (`Corollary \ref{eq26}`) -/

/-- Elliptic integrand $x \mapsto ((9 - x^2)(36\rho^2\kappa_0^2 - 9 + 6\sigma x - x^2))^{-1/2}$. -/
noncomputable def ellipticIntegrand (ρ κ₀ σ x : ℝ) : ℝ :=
  1 / √((9 - x ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * x - x ^ 2))

/-- Definitional unfolding of `ellipticIntegrand`. -/
lemma ellipticIntegrand_def (ρ κ₀ σ x : ℝ) :
    ellipticIntegrand ρ κ₀ σ x =
      1 / √((9 - x ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * x - x ^ 2)) := by rfl

/-- Auxiliary variable $u(s) = \sqrt{9 - 4\rho^2\tau(s)^2}$ in the constant-curvature
elliptic integral reduction. -/
noncomputable def constCurvatureVarU (ρ : ℝ) (τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  √(9 - 4 * ρ ^ 2 * τ s ^ 2)

/-- Definitional unfolding of `constCurvatureVarU`. -/
lemma constCurvatureVarU_def (ρ : ℝ) (τ : ℝ → ℝ) (s : ℝ) :
    constCurvatureVarU ρ τ s = √(9 - 4 * ρ ^ 2 * τ s ^ 2) := by rfl

/-- Nonnegativity of `constCurvatureVarU`. -/
lemma constCurvatureVarU_nonneg (ρ : ℝ) (τ : ℝ → ℝ) (s : ℝ) : 0 ≤ constCurvatureVarU ρ τ s :=
  Real.sqrt_nonneg _

/-- Square identity `constCurvatureVarU ρ τ s ^ 2 = 9 - 4 * ρ ^ 2 * τ s ^ 2`. -/
lemma constCurvatureVarU_sq {ρ : ℝ} {τ : ℝ → ℝ} {s : ℝ} (h : 0 ≤ 9 - 4 * ρ ^ 2 * τ s ^ 2) :
    constCurvatureVarU ρ τ s ^ 2 = 9 - 4 * ρ ^ 2 * τ s ^ 2 := by
  rw [constCurvatureVarU_def, Real.sq_sqrt h]

/-- Derivative of `constCurvatureVarU ρ τ` at $s$ when $0 < 9 - 4\rho^2\tau(s)^2$. -/
lemma hasDerivAt_constCurvatureVarU {ρ : ℝ} {τ : ℝ → ℝ} {τ' s : ℝ}
    (hτ : HasDerivAt τ τ' s) (hpos : 0 < 9 - 4 * ρ ^ 2 * τ s ^ 2) :
    HasDerivAt (constCurvatureVarU ρ τ) (-4 * ρ ^ 2 * τ s * τ' / constCurvatureVarU ρ τ s) s := by
  have hsq : HasDerivAt (fun t ↦ 9 - 4 * ρ ^ 2 * τ t ^ 2) (-(4 * ρ ^ 2 * (2 * τ s * τ'))) s := by
    convert ((hτ.pow 2).const_mul (4 * ρ ^ 2)).const_sub 9 using 1; simp [pow_one]
  convert (hsq.sqrt hpos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ constCurvatureVarU_def ρ τ t) using 1
  rw [constCurvatureVarU_def]; ring

/-- Algebraic ODE reduction for the square of the derivative of $u = \sqrt{9 - 4\rho^2\tau^2}$. -/
lemma constCurvatureVarU_deriv_sq {ρ κ₀ σ : ℝ} {τ : ℝ → ℝ} {τ' s : ℝ}
    (hρ : ρ ≠ 0) (hpos : 0 < 9 - 4 * ρ ^ 2 * τ s ^ 2)
    (hode : constCurvatureTorsionSqODE ρ κ₀ σ (τ s) τ') :
    (-4 * ρ ^ 2 * τ s * τ' / constCurvatureVarU ρ τ s) ^ 2 =
      ((9 - constCurvatureVarU ρ τ s ^ 2) / (9 * ρ ^ 2)) *
        (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * constCurvatureVarU ρ τ s -
          constCurvatureVarU ρ τ s ^ 2) := by
  set u := constCurvatureVarU ρ τ s
  have hu2 : u ^ 2 = 9 - 4 * ρ ^ 2 * τ s ^ 2 := constCurvatureVarU_sq hpos.le
  have hune : u ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [constCurvatureTorsionSqODE_def, ← constCurvatureVarU_def] at hode
  have htau4 : 4 * ρ ^ 2 * τ s ^ 2 = 9 - u ^ 2 := by linarith
  have hode' : ρ ^ 4 * τ' ^ 2 =
      u ^ 2 * (ρ ^ 2 * κ₀ ^ 2 - 1 / 2 + ((9 - u ^ 2) / 4) / 9 + σ * (1 / 6) * u) := by
    rw [hode, ← hu2, show ρ ^ 2 * τ s ^ 2 = (9 - u ^ 2) / 4 by linarith]
  calc (-4 * ρ ^ 2 * τ s * τ' / u) ^ 2
      = 4 * (4 * ρ ^ 2 * τ s ^ 2) * (ρ ^ 4 * τ' ^ 2) / (ρ ^ 2 * u ^ 2) := by field_simp [hρ, hune]
    _ = ((9 - u ^ 2) / (9 * ρ ^ 2)) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * u - u ^ 2) := by
        rw [htau4, hode']; field_simp [hρ, hune]; ring

/-- Derivative-squared differential equation for `constCurvatureVarU ρ τ`. -/
lemma hasDerivAt_constCurvatureVarU_sq {ρ κ₀ σ : ℝ} {τ : ℝ → ℝ} {τ' s : ℝ}
    (hρ : ρ ≠ 0) (hτ : HasDerivAt τ τ' s) (hpos : 0 < 9 - 4 * ρ ^ 2 * τ s ^ 2)
    (hode : constCurvatureTorsionSqODE ρ κ₀ σ (τ s) τ') :
    ∃ u' : ℝ, HasDerivAt (constCurvatureVarU ρ τ) u' s ∧
      u' ^ 2 = ((9 - constCurvatureVarU ρ τ s ^ 2) / (9 * ρ ^ 2)) *
        (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * constCurvatureVarU ρ τ s -
          constCurvatureVarU ρ τ s ^ 2) :=
  ⟨_, hasDerivAt_constCurvatureVarU hτ hpos, constCurvatureVarU_deriv_sq hρ hpos hode⟩

private lemma continuousOn_ellipticIntegrand_of_pos {ρ κ₀ σ : ℝ} {S : Set ℝ}
    (hpos : ∀ x ∈ S, 0 < (9 - x ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * x - x ^ 2)) :
    ContinuousOn (ellipticIntegrand ρ κ₀ σ) S := by
  have hpoly : Continuous (fun x : ℝ ↦
      (9 - x ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * x - x ^ 2)) := by fun_prop
  rw [show ellipticIntegrand ρ κ₀ σ = fun x ↦
      1 / √((9 - x ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * x - x ^ 2)) from
    funext (ellipticIntegrand_def ρ κ₀ σ)]
  exact continuousOn_const.div hpoly.sqrt.continuousOn
    fun x hx ↦ (Real.sqrt_pos.mpr (hpos x hx)).ne'

private lemma continuousOn_nonzero_sign_const {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hne : ∀ t ∈ uIcc a b, f t ≠ 0) :
    (∀ t ∈ uIcc a b, 0 < f t) ∨ (∀ t ∈ uIcc a b, f t < 0) := by
  by_contra! h
  rcases h with ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩
  have hsub := uIcc_subset_uIcc hx hy
  rcases intermediate_value_uIcc (hf.mono hsub) (mem_uIcc.mpr (Or.inl ⟨hx0, hy0⟩)) with
    ⟨c, hc, hfc⟩
  exact hne c (hsub hc) hfc

/-- Elliptic integral equation for constant curvature: if $\rho > 0$ and $\tau$ is $C^1$ on
`uIcc s₀ s₁` with $0 < |\tau(t)| < \frac{3}{2\rho}$, positive elliptic radicand, and
satisfying `constCurvatureTorsionSqODE`, then there is a constant sign $\varepsilon \in \{1, -1\}$
such that for all $t \in \mathrm{uIcc}(s_0, s_1)$, $\varepsilon \frac{t - s_0}{3\rho} =
\int_{u(s_0)}^{u(t)} \frac{dx}{\sqrt{(9 - x^2)(36\rho^2\kappa_0^2 - 9 + 6\sigma x - x^2)}}$.
-/
theorem elliptic_integral_of_constCurvatureTorsionODE
    {ρ κ₀ σ s₀ s₁ : ℝ} {τ τ' : ℝ → ℝ} (hρ : 0 < ρ)
    (hτ_diff : ∀ t ∈ uIcc s₀ s₁, HasDerivAt τ (τ' t) t)
    (hτ'_cont : ContinuousOn τ' (uIcc s₀ s₁))
    (hτ_nz : ∀ t ∈ uIcc s₀ s₁, τ t ≠ 0) (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |τ t| < 3 / (2 * ρ))
    (hdisc_pos : ∀ t ∈ uIcc s₀ s₁,
      0 < 36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * constCurvatureVarU ρ τ t -
        constCurvatureVarU ρ τ t ^ 2)
    (hode : ∀ t ∈ uIcc s₀ s₁, constCurvatureTorsionSqODE ρ κ₀ σ (τ t) (τ' t)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ uIcc s₀ s₁,
      ε * (t - s₀) / (3 * ρ) =
        ∫ x in (constCurvatureVarU ρ τ s₀)..(constCurvatureVarU ρ τ t),
          ellipticIntegrand ρ κ₀ σ x := by
  let u := constCurvatureVarU ρ τ
  let u' := fun t ↦ -4 * ρ ^ 2 * τ t * τ' t / u t
  have hpos := fun t ht ↦ nine_sub_four_mul_sq_pos_of_abs_lt hρ (hτ_lt t ht)
  have hu_deriv : ∀ t ∈ uIcc s₀ s₁, HasDerivAt u (u' t) t :=
    fun t ht ↦ hasDerivAt_constCurvatureVarU (hτ_diff t ht) (hpos t ht)
  have hu'_cont : ContinuousOn u' (uIcc s₀ s₁) :=
    ((continuousOn_const.mul fun t ht ↦ (hτ_diff t ht).continuousAt.continuousWithinAt).mul
      hτ'_cont).div (fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ (Real.sqrt_pos.mpr (hpos t ht)).ne'
  have hrad_pos : ∀ t ∈ uIcc s₀ s₁,
      0 < (9 - u t ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * u t - u t ^ 2) := fun t ht ↦ by
    have hu2 := constCurvatureVarU_sq (hpos t ht).le
    have htau2 := sq_pos_of_ne_zero (hτ_nz t ht)
    exact mul_pos (by linarith [show 0 < 4 * ρ ^ 2 * τ t ^ 2 by positivity]) (hdisc_pos t ht)
  have hu'_sq : ∀ t ∈ uIcc s₀ s₁, u' t ^ 2 =
      ((9 - u t ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * u t - u t ^ 2)) / (9 * ρ ^ 2) :=
    fun t ht ↦ by rw [constCurvatureVarU_deriv_sq hρ.ne' (hpos t ht) (hode t ht)]; ring
  have hu'_ne : ∀ t ∈ uIcc s₀ s₁, u' t ≠ 0 := fun t ht h0 ↦ by
    have hsq0 := hu'_sq t ht; rw [h0, zero_pow two_ne_zero] at hsq0
    have hpr := div_pos (hrad_pos t ht) (by positivity : 0 < 9 * ρ ^ 2); linarith
  have hg_cont : ContinuousOn (ellipticIntegrand ρ κ₀ σ) (u '' uIcc s₀ s₁) :=
    continuousOn_ellipticIntegrand_of_pos fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hrad_pos t ht
  have hint_eq : ∀ ε : ℝ,
      (∀ t ∈ uIcc s₀ s₁, ellipticIntegrand ρ κ₀ σ (u t) * u' t = ε / (3 * ρ)) →
      ∀ t ∈ uIcc s₀ s₁,
        ε * (t - s₀) / (3 * ρ) = ∫ x in (u s₀)..(u t), ellipticIntegrand ρ κ₀ σ x := by
    intro ε hprod t ht; have hsub := uIcc_subset_uIcc left_mem_uIcc ht
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (fun x hx ↦ hu_deriv x (hsub hx)) (hu'_cont.mono hsub) (hg_cont.mono (image_mono hsub))
    have hcongr : (∫ x in s₀..t, (ellipticIntegrand ρ κ₀ σ ∘ u) x * u' x) =
        ∫ _ in s₀..t, ε / (3 * ρ) := intervalIntegral.integral_congr fun x hx ↦ hprod x (hsub hx)
    rw [← hcomp, hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  rcases continuousOn_nonzero_sign_const hu'_cont hu'_ne with hpos_u' | hneg_u'
  · refine ⟨1, Or.inl rfl, hint_eq 1 fun t ht ↦ ?_⟩
    have hsqrt_u' : √((9 - u t ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * u t - u t ^ 2)) =
        3 * ρ * u' t := (Real.sqrt_eq_iff_mul_self_eq (hrad_pos t ht).le
      (mul_pos (by positivity) (hpos_u' t ht)).le).mpr (by
        have h1 := hu'_sq t ht; field_simp [hρ.ne'] at h1; linarith)
    rw [ellipticIntegrand_def, hsqrt_u']; field_simp [hρ.ne', (hpos_u' t ht).ne']
  · refine ⟨-1, Or.inr rfl, hint_eq (-1) fun t ht ↦ ?_⟩
    have hsqrt_u' : √((9 - u t ^ 2) * (36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * u t - u t ^ 2)) =
        -(3 * ρ * u' t) := (Real.sqrt_eq_iff_mul_self_eq (hrad_pos t ht).le
      (by nlinarith [hneg_u' t ht])).mpr (by
        have h1 := hu'_sq t ht; field_simp [hρ.ne'] at h1; linarith)
    rw [ellipticIntegrand_def, hsqrt_u']; field_simp [hρ.ne', (hneg_u' t ht).ne]

/-- Endpoint specialization of `elliptic_integral_of_constCurvatureTorsionODE` at $s_1$. -/
theorem elliptic_integral_of_constCurvatureTorsionODE_at
    {ρ κ₀ σ s₀ s₁ : ℝ} {τ τ' : ℝ → ℝ} (hρ : 0 < ρ)
    (hτ_diff : ∀ t ∈ uIcc s₀ s₁, HasDerivAt τ (τ' t) t)
    (hτ'_cont : ContinuousOn τ' (uIcc s₀ s₁))
    (hτ_nz : ∀ t ∈ uIcc s₀ s₁, τ t ≠ 0) (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |τ t| < 3 / (2 * ρ))
    (hdisc_pos : ∀ t ∈ uIcc s₀ s₁,
      0 < 36 * ρ ^ 2 * κ₀ ^ 2 - 9 + 6 * σ * constCurvatureVarU ρ τ t -
        constCurvatureVarU ρ τ t ^ 2)
    (hode : ∀ t ∈ uIcc s₀ s₁, constCurvatureTorsionSqODE ρ κ₀ σ (τ t) (τ' t)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * (s₁ - s₀) / (3 * ρ) =
      ∫ x in (constCurvatureVarU ρ τ s₀)..(constCurvatureVarU ρ τ s₁),
        ellipticIntegrand ρ κ₀ σ x :=
  let ⟨ε, hε, hf⟩ :=
    elliptic_integral_of_constCurvatureTorsionODE hρ hτ_diff hτ'_cont hτ_nz hτ_lt hdisc_pos hode
  ⟨ε, hε, hf s₁ right_mem_uIcc⟩

/-! ### Exact Solution for $\kappa_0 = 1/\rho$ (`Corollary \ref{cor34}`) -/

/-- Exponential parameter $Y(s) = C e^{\sigma \frac{2\sqrt{2}}{\rho} s}$. -/
noncomputable def cor34Y (C ρ σ s : ℝ) : ℝ := C * Real.exp (σ * (2 * √2 / ρ) * s)

/-- Definitional unfolding of `cor34Y`. -/
lemma cor34Y_def (C ρ σ s : ℝ) :
    cor34Y C ρ σ s = C * Real.exp (σ * (2 * √2 / ρ) * s) := by rfl

/-- Positivity of `cor34Y` when $C > 0$. -/
lemma cor34Y_pos {C ρ σ s : ℝ} (hC : 0 < C) : 0 < cor34Y C ρ σ s := mul_pos hC (Real.exp_pos _)

/-- Positivity of $Y(s)^2 + 6Y(s) + 1$ when $C > 0$. -/
lemma cor34Y_den_pos {C ρ σ s : ℝ} (hC : 0 < C) :
    0 < cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1 := by
  have hY := cor34Y_pos (ρ := ρ) (σ := σ) (s := s) hC; positivity

/-- Derivative of `cor34Y C ρ σ`. -/
lemma hasDerivAt_cor34Y (C ρ σ s : ℝ) :
    HasDerivAt (cor34Y C ρ σ) (σ * (2 * √2 / ρ) * cor34Y C ρ σ s) s := by
  have hexp := ((hasDerivAt_id s).const_mul (σ * (2 * √2 / ρ))).exp.const_mul C
  refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [cor34Y_def]
  · simp only [id_eq, cor34Y_def]; ring

/-- Exact torsion formula with absolute value for $\kappa_0 = 1/\rho$. -/
noncomputable def cor34TorsionAbs (C ρ σ ε s : ℝ) : ℝ :=
  ε * (6 * √2 / ρ) *
    (√(cor34Y C ρ σ s) * |cor34Y C ρ σ s - 1| / (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1))

/-- Definitional unfolding of `cor34TorsionAbs`. -/
lemma cor34TorsionAbs_def (C ρ σ ε s : ℝ) :
    cor34TorsionAbs C ρ σ ε s = ε * (6 * √2 / ρ) *
      (√(cor34Y C ρ σ s) * |cor34Y C ρ σ s - 1| /
        (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1)) := by rfl

/-- Smooth signed variant of `cor34TorsionAbs` (omitting $|Y(s) - 1|$), $C^\infty$ on $\mathbb{R}$.
-/
noncomputable def cor34TorsionSigned (C ρ σ ε s : ℝ) : ℝ :=
  ε * (6 * √2 / ρ) *
    (√(cor34Y C ρ σ s) * (cor34Y C ρ σ s - 1) / (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1))

/-- Definitional unfolding of `cor34TorsionSigned`. -/
lemma cor34TorsionSigned_def (C ρ σ ε s : ℝ) :
    cor34TorsionSigned C ρ σ ε s = ε * (6 * √2 / ρ) *
      (√(cor34Y C ρ σ s) * (cor34Y C ρ σ s - 1) /
        (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1)) := by rfl

/-- Agreement of `cor34TorsionAbs` and `cor34TorsionSigned` when $Y(s) \ge 1$. -/
lemma cor34TorsionAbs_eq_signed_of_one_le {C ρ σ ε s : ℝ} (hY : 1 ≤ cor34Y C ρ σ s) :
    cor34TorsionAbs C ρ σ ε s = cor34TorsionSigned C ρ σ ε s := by
  rw [cor34TorsionAbs_def, cor34TorsionSigned_def, abs_of_nonneg (sub_nonneg.mpr hY)]

/-- Agreement of `cor34TorsionAbs` and `cor34TorsionSigned C ρ σ (-ε)` when $Y(s) \le 1$. -/
lemma cor34TorsionAbs_eq_neg_signed_of_le_one {C ρ σ ε s : ℝ} (hY : cor34Y C ρ σ s ≤ 1) :
    cor34TorsionAbs C ρ σ ε s = cor34TorsionSigned C ρ σ (-ε) s := by
  rw [cor34TorsionAbs_def, cor34TorsionSigned_def, abs_of_nonpos (sub_nonpos.mpr hY)]; ring

private lemma cor34TorsionAbs_eventuallyEq_signed {C ρ σ ε s : ℝ} (hY : cor34Y C ρ σ s ≠ 1) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      cor34TorsionAbs C ρ σ ε =ᶠ[nhds s] cor34TorsionSigned C ρ σ (δ * ε) := by
  have hcont : Continuous (cor34Y C ρ σ) := by
    rw [show cor34Y C ρ σ = fun t ↦ C * Real.exp (σ * (2 * √2 / ρ) * t) from
      funext (cor34Y_def C ρ σ)]
    fun_prop
  rcases lt_or_gt_of_ne hY with hlt | hgt
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds hlt] with t ht
    rw [neg_one_mul]; exact cor34TorsionAbs_eq_neg_signed_of_le_one ht.le
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds hgt] with t ht
    rw [one_mul]; exact cor34TorsionAbs_eq_signed_of_one_le ht.le

/-! #### Part A: Antiderivative and Algebraic Inversion (`cylindrical-curve-revised.tex:492-523`) -/

/-- Logarithmic argument $\varphi(x) = \frac{15 + 3x + 2\sqrt{2}\sqrt{x^2 + 12x + 27}}{3 - x}$. -/
noncomputable def cor34LogArg (x : ℝ) : ℝ :=
  (15 + 3 * x + 2 * √2 * √(x ^ 2 + 12 * x + 27)) / (3 - x)

/-- Definitional unfolding of `cor34LogArg`. -/
lemma cor34LogArg_def (x : ℝ) :
    cor34LogArg x = (15 + 3 * x + 2 * √2 * √(x ^ 2 + 12 * x + 27)) / (3 - x) := by rfl

private lemma cor34_radicand_pos {x : ℝ} (hx : -3 < x) : 0 < x ^ 2 + 12 * x + 27 := by
  rw [show x ^ 2 + 12 * x + 27 = (x + 3) * (x + 9) by ring]
  exact mul_pos (by linarith) (by linarith)

/-- Positivity of `cor34LogArg` on $(-3, 3)$. -/
lemma cor34LogArg_pos {x : ℝ} (hx₁ : -3 < x) (hx₂ : x < 3) : 0 < cor34LogArg x := by
  rw [cor34LogArg_def]
  have h1 : 0 < 15 + 3 * x := by linarith
  have h2 : 0 ≤ 2 * √2 * √(x ^ 2 + 12 * x + 27) := by positivity
  exact div_pos (by linarith) (by linarith)

/-- Relation to the $v = 1/(3 - x)$ antiderivative substitution. -/
lemma cor34LogArg_eq_subst_inv {x : ℝ} (hx : x < 3) :
    144 * (1 / (3 - x)) - 18 + 12 * √2 * √(72 * (1 / (3 - x)) ^ 2 - 18 * (1 / (3 - x)) + 1) =
      6 * cor34LogArg x := by
  have hd : 0 < 3 - x := by linarith
  have hrad : 72 * (1 / (3 - x)) ^ 2 - 18 * (1 / (3 - x)) + 1 =
      (x ^ 2 + 12 * x + 27) / (3 - x) ^ 2 := by field_simp [hd.ne']; ring
  rw [hrad, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hd.le, cor34LogArg_def]
  field_simp [hd.ne']; ring

/-- Antiderivative of $\frac{1}{(3 - x)\sqrt{x^2 + 12x + 27}}$ on $(-3, 3)$. -/
lemma hasDerivAt_cor34LogArg_log {x : ℝ} (hx₁ : -3 < x) (hx₂ : x < 3) :
    HasDerivAt (fun t ↦ (1 / (6 * √2)) * Real.log (cor34LogArg t))
      (1 / ((3 - x) * √(x ^ 2 + 12 * x + 27))) x := by
  have hrad_pos := cor34_radicand_pos hx₁
  have hrad_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 12 * t + 27) (2 * x + 12) x := by
    simpa using (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 12)).add_const 27
  have hnum_deriv : HasDerivAt (fun t ↦ 15 + 3 * t + 2 * √2 * √(t ^ 2 + 12 * t + 27))
      (3 + 2 * √2 * ((2 * x + 12) / (2 * √(x ^ 2 + 12 * x + 27)))) x :=
    (by simpa using ((hasDerivAt_id x).const_mul 3).const_add 15 :
      HasDerivAt (fun t ↦ 15 + 3 * t) 3 x).add
      ((hrad_deriv.sqrt hrad_pos.ne').const_mul (2 * √2))
  have hd_ne : (3 - x) ≠ 0 := by linarith
  have hphi_deriv :=
    (hnum_deriv.div (by simpa using (hasDerivAt_id x).const_sub 3) hd_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cor34LogArg_def t)
  refine ((hphi_deriv.log (cor34LogArg_pos hx₁ hx₂).ne').const_mul
    (1 / (6 * √2))).congr_deriv ?_
  obtain ⟨R, hR_eq⟩ : ∃ R, √(x ^ 2 + 12 * x + 27) = R := ⟨_, rfl⟩
  have hR_pos : 0 < R := hR_eq ▸ Real.sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = x ^ 2 + 12 * x + 27 := hR_eq ▸ Real.sq_sqrt hrad_pos.le
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum : (3 + 2 * √2 * ((2 * x + 12) / (2 * R))) * (3 - x) -
      (15 + 3 * x + 2 * √2 * R) * (-1) = (6 * √2 / R) * (15 + 3 * x + 2 * √2 * R) := by
    field_simp [hR_pos.ne']
    ring_nf
    rw [hR_sq, hsqrt2]
    ring
  rw [cor34LogArg_def, hR_eq, hnum]
  have hpos_num : 15 + 3 * x + 2 * √2 * R ≠ 0 := by
    have h1 : 0 < 15 + 3 * x := by linarith
    have h2 : 0 ≤ 2 * √2 * R := by positivity
    linarith
  field_simp [hd_ne, hR_pos.ne', hpos_num, show (√2 : ℝ) ≠ 0 by positivity]
  rw [show 15 + 3 * x + √2 * R * 2 = 15 + 3 * x + 2 * √2 * R by ring]
  exact div_self hpos_num

/-- Reduction of `ellipticIntegrand ρ (1 / ρ) (-1) x` for $x \le 3$. -/
lemma ellipticIntegrand_inv_eq {ρ x : ℝ} (hρ : 0 < ρ) (hx₂ : x ≤ 3) :
    ellipticIntegrand ρ (1 / ρ) (-1) x = 1 / ((3 - x) * √(x ^ 2 + 12 * x + 27)) := by
  have hpoly : (9 - x ^ 2) * (36 * ρ ^ 2 * (1 / ρ) ^ 2 - 9 + 6 * (-1) * x - x ^ 2) =
      (3 - x) ^ 2 * (x ^ 2 + 12 * x + 27) := by field_simp [hρ.ne']; ring
  rw [ellipticIntegrand_def, hpoly, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- Algebraic inversion of `cor34LogArg x = Y` yielding the quadratic root formula for $x$. -/
lemma cor34_algebraic_inversion {x Y : ℝ} (hx₁ : -3 ≤ x) (hx₂ : x < 3)
    (hY : 0 < Y) (hlog : cor34LogArg x = Y) :
    ((Y ^ 2 + 6 * Y + 1) * x ^ 2 - 6 * (Y - 1) ^ 2 * x + 9 * (Y ^ 2 - 10 * Y + 1) = 0) ∧
      x = 3 * (Y ^ 2 - 10 * Y + 1) / (Y ^ 2 + 6 * Y + 1) := by
  have hrad : 0 ≤ x ^ 2 + 12 * x + 27 := by
    rw [show x ^ 2 + 12 * x + 27 = (x + 3) * (x + 9) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  rw [cor34LogArg_def, div_eq_iff (by linarith)] at hlog
  have hsq : (Y * (3 - x) - 3 * (x + 5)) ^ 2 = 8 * (x ^ 2 + 12 * x + 27) := by
    rw [show Y * (3 - x) - 3 * (x + 5) = 2 * √2 * √(x ^ 2 + 12 * x + 27) by linarith,
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad]; ring
  have hquad : (Y ^ 2 + 6 * Y + 1) * x ^ 2 - 6 * (Y - 1) ^ 2 * x +
      9 * (Y ^ 2 - 10 * Y + 1) = 0 := by linarith
  have hfac : (x - 3) * ((Y ^ 2 + 6 * Y + 1) * x - 3 * (Y ^ 2 - 10 * Y + 1)) = 0 := by
    nlinarith [hquad]
  have hlin := (mul_eq_zero.mp hfac).resolve_left (by linarith)
  exact ⟨hquad, (eq_div_iff (by positivity : 0 < Y ^ 2 + 6 * Y + 1).ne').mpr (by linarith)⟩

private lemma integral_ellipticIntegrand_inv {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha₁ : -3 < a) (ha₂ : a < 3) (hb₁ : -3 < b) (hb₂ : b < 3) :
    (∫ x in a..b, ellipticIntegrand ρ (1 / ρ) (-1) x) =
      (1 / (6 * √2)) * Real.log (cor34LogArg b) - (1 / (6 * √2)) * Real.log (cor34LogArg a) := by
  have hsub : ∀ x ∈ uIcc a b, -3 < x ∧ x < 3 := fun x hx ↦ by
    rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have heq : EqOn (ellipticIntegrand ρ (1 / ρ) (-1))
      (fun x ↦ 1 / ((3 - x) * √(x ^ 2 + 12 * x + 27))) (uIcc a b) := fun x hx ↦
    ellipticIntegrand_inv_eq hρ (hsub x hx).2.le
  rw [intervalIntegral.integral_congr heq]
  have hcont : ContinuousOn (fun x ↦ 1 / ((3 - x) * √(x ^ 2 + 12 * x + 27))) (uIcc a b) := by
    refine (continuousOn_ellipticIntegrand_of_pos fun y hy ↦ ?_).congr fun y hy ↦ (heq hy).symm
    rcases hsub y hy with ⟨hy1, hy2⟩
    rw [show (9 - y ^ 2) * (36 * ρ ^ 2 * (1 / ρ) ^ 2 - 9 + 6 * (-1) * y - y ^ 2) =
        (3 - y) ^ 2 * (y ^ 2 + 12 * y + 27) by field_simp [hρ.ne']; ring]
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (cor34_radicand_pos hy1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_cor34LogArg_log (hsub x hx).1 (hsub x hx).2)
    hcont.intervalIntegrable

private lemma cor34_nine_sub_eq {Y ρ : ℝ} (hρ : ρ ≠ 0) (hY : 0 < Y) :
    9 - (3 * (Y ^ 2 - 10 * Y + 1) / (Y ^ 2 + 6 * Y + 1)) ^ 2 =
      4 * ρ ^ 2 * ((6 * √2 / ρ) * (√Y * |Y - 1| / (Y ^ 2 + 6 * Y + 1))) ^ 2 := by
  have hD : 0 < Y ^ 2 + 6 * Y + 1 := by positivity
  field_simp [hρ, hD.ne']
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hY.le, sq_abs]
  ring

/-- Exact torsion integration from either branch of `constCurvatureTorsionSqODE` under
$\kappa_0 = 1/\rho$: any $C^1$ solution $\tau$ of either branch $\alpha \in \{1, -1\}$ on
`uIcc s₀ s₁` with $0 < |\tau(t)| < \frac{3}{2\rho}$ equals `cor34TorsionAbs C ρ σ ε` on
`uIcc s₀ s₁` for some $C > 0$ and $\sigma, \varepsilon \in \{1, -1\}$. -/
theorem cor34_torsion_eq_of_sqODE {ρ α s₀ s₁ : ℝ} {τ τ' : ℝ → ℝ} (hρ : 0 < ρ)
    (hα : α = 1 ∨ α = -1) (hτ_diff : ∀ t ∈ uIcc s₀ s₁, HasDerivAt τ (τ' t) t)
    (hτ'_cont : ContinuousOn τ' (uIcc s₀ s₁))
    (hτ_nz : ∀ t ∈ uIcc s₀ s₁, τ t ≠ 0) (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |τ t| < 3 / (2 * ρ))
    (hode : ∀ t ∈ uIcc s₀ s₁, constCurvatureTorsionSqODE ρ (1 / ρ) α (τ t) (τ' t)) :
    ∃ C σ ε : ℝ, 0 < C ∧ (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ uIcc s₀ s₁, τ t = cor34TorsionAbs C ρ σ ε t := by
  let u := constCurvatureVarU ρ τ
  have hu_bounds : ∀ t ∈ uIcc s₀ s₁, 0 < u t ∧ u t < 3 := fun t ht ↦ by
    have hpos := nine_sub_four_mul_sq_pos_of_abs_lt hρ (hτ_lt t ht)
    have hu_pos := Real.sqrt_pos.mpr hpos
    have hu2 := Real.sq_sqrt hpos.le
    have htau2 := sq_pos_of_ne_zero (hτ_nz t ht)
    exact ⟨hu_pos, (sq_lt_sq₀ hu_pos.le (by norm_num)).mp
      (by nlinarith [show 0 < 4 * ρ ^ 2 * τ t ^ 2 by positivity])⟩
  have hdisc_pos : ∀ t ∈ uIcc s₀ s₁,
      0 < 36 * ρ ^ 2 * (1 / ρ) ^ 2 - 9 + 6 * α * u t - u t ^ 2 := fun t ht ↦ by
    rcases hu_bounds t ht with ⟨hu_pos, hu_lt⟩
    rcases hα with rfl | rfl <;>
      [rw [show 36 * ρ ^ 2 * (1 / ρ) ^ 2 - 9 + 6 * 1 * u t - u t ^ 2 = (3 + u t) * (9 - u t) by
        field_simp [hρ.ne']; ring];
       rw [show 36 * ρ ^ 2 * (1 / ρ) ^ 2 - 9 + 6 * (-1) * u t - u t ^ 2 = (3 - u t) * (9 + u t) by
        field_simp [hρ.ne']; ring]] <;>
      exact mul_pos (by linarith) (by linarith)
  rcases elliptic_integral_of_constCurvatureTorsionODE
      hρ hτ_diff hτ'_cont hτ_nz hτ_lt hdisc_pos hode with ⟨σ₀, hσ₀, heq⟩
  let σ := -α * σ₀
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hα with rfl | rfl <;> rcases hσ₀ with rfl | rfl <;> simp [σ]
  let x := fun t ↦ -α * u t
  have hx_bounds : ∀ t ∈ uIcc s₀ s₁, -3 < x t ∧ x t < 3 := fun t ht ↦ by
    rcases hu_bounds t ht with ⟨h1, h2⟩
    rcases hα with rfl | rfl <;> dsimp [x] <;> constructor <;> linarith
  have hx0 := hx_bounds s₀ left_mem_uIcc
  have hphi0_pos := cor34LogArg_pos hx0.1 hx0.2
  let C := cor34LogArg (x s₀) * Real.exp (-σ * (2 * √2 / ρ) * s₀)
  have hC_pos : 0 < C := mul_pos hphi0_pos (Real.exp_pos _)
  have htau_abs : ∀ t ∈ uIcc s₀ s₁, |τ t| = (6 * √2 / ρ) *
      (√(cor34Y C ρ σ t) * |cor34Y C ρ σ t - 1| /
        (cor34Y C ρ σ t ^ 2 + 6 * cor34Y C ρ σ t + 1)) := fun t ht ↦ by
    have hxt := hx_bounds t ht
    have hphit_pos := cor34LogArg_pos hxt.1 hxt.2
    have hint_branch : (-α) * (∫ y in (u s₀)..(u t), ellipticIntegrand ρ (1 / ρ) α y) =
        (1 / (6 * √2)) * Real.log (cor34LogArg (x t)) -
          (1 / (6 * √2)) * Real.log (cor34LogArg (x s₀)) := by
      rcases hα with rfl | rfl
      · dsimp [x]
        have hcomp : (∫ y in (u s₀)..(u t), ellipticIntegrand ρ (1 / ρ) 1 y) =
            ∫ y in (-u t)..(-u s₀), ellipticIntegrand ρ (1 / ρ) (-1) y := by
          rw [← intervalIntegral.integral_comp_neg]
          congr 1; ext y; simp only [ellipticIntegrand_def]; ring_nf
        rw [show -(1 : ℝ) * u s₀ = -u s₀ by ring, show -(1 : ℝ) * u t = -u t by ring,
          show -(1 : ℝ) * (∫ y in (u s₀)..(u t), ellipticIntegrand ρ (1 / ρ) 1 y) =
            ∫ y in (-u s₀)..(-u t), ellipticIntegrand ρ (1 / ρ) (-1) y by
            rw [hcomp, intervalIntegral.integral_symm]; ring]
        exact integral_ellipticIntegrand_inv hρ (by simpa [x] using hx0.1)
          (by simpa [x] using hx0.2) (by simpa [x] using hxt.1) (by simpa [x] using hxt.2)
      · simpa [x] using integral_ellipticIntegrand_inv hρ (by simpa [x] using hx0.1)
          (by simpa [x] using hx0.2) (by simpa [x] using hxt.1) (by simpa [x] using hxt.2)
    have hlog_eq : Real.log (cor34LogArg (x t) / cor34LogArg (x s₀)) =
        σ * (2 * √2 / ρ) * (t - s₀) := by
      have h1 : (-α) * (σ₀ * (t - s₀) / (3 * ρ)) =
          (1 / (6 * √2)) * Real.log (cor34LogArg (x t) / cor34LogArg (x s₀)) := by
        rw [Real.log_div hphit_pos.ne' hphi0_pos.ne', mul_sub (1 / (6 * √2)),
          ← hint_branch, heq t ht]
      have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
      dsimp [σ]; field_simp [hsqrt2] at h1 ⊢; linarith
    have hphi_eq_Y : cor34LogArg (x t) = cor34Y C ρ σ t := by
      have hexp := congrArg Real.exp hlog_eq
      rw [Real.exp_log (div_pos hphit_pos hphi0_pos)] at hexp
      rw [((div_eq_iff hphi0_pos.ne').mp hexp).trans (mul_comm _ _), cor34Y_def]
      dsimp only [C]; rw [mul_assoc (cor34LogArg (x s₀)), ← Real.exp_add]; congr 2; ring
    have hx_eq := (cor34_algebraic_inversion hxt.1.le hxt.2 (cor34Y_pos hC_pos) hphi_eq_Y).2
    have hu2 := constCurvatureVarU_sq (nine_sub_four_mul_sq_pos_of_abs_lt hρ (hτ_lt t ht)).le
    have hx2_eq_u2 : x t ^ 2 = u t ^ 2 := by rcases hα with rfl | rfl <;> simp [x]
    have h4 : 4 * ρ ^ 2 * τ t ^ 2 =
        9 - (3 * (cor34Y C ρ σ t ^ 2 - 10 * cor34Y C ρ σ t + 1) /
          (cor34Y C ρ σ t ^ 2 + 6 * cor34Y C ρ σ t + 1)) ^ 2 := by
      rw [← hx_eq, hx2_eq_u2, hu2]; ring
    have htau_sq := mul_left_cancel₀ (by positivity : 4 * ρ ^ 2 ≠ 0)
      (h4.trans (cor34_nine_sub_eq hρ.ne' (cor34Y_pos hC_pos)))
    have hD_pos := cor34Y_den_pos (ρ := ρ) (σ := σ) (s := t) hC_pos
    rw [← sq_abs (τ t)] at htau_sq
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp htau_sq
  have hτ_cont : ContinuousOn τ (uIcc s₀ s₁) :=
    fun t ht ↦ (hτ_diff t ht).continuousAt.continuousWithinAt
  rcases continuousOn_nonzero_sign_const hτ_cont hτ_nz with hτ_pos | hτ_neg
  · exact ⟨C, σ, 1, hC_pos, hσ, Or.inl rfl, fun t ht ↦ by
      rw [cor34TorsionAbs_def, one_mul, ← htau_abs t ht, abs_of_pos (hτ_pos t ht)]⟩
  · exact ⟨C, σ, -1, hC_pos, hσ, Or.inr rfl, fun t ht ↦ by
      rw [cor34TorsionAbs_def, mul_assoc (-1), ← htau_abs t ht, abs_of_neg (hτ_neg t ht)]; ring⟩

/-- Specialization of `cor34_torsion_eq_of_sqODE` to the `-` branch of
`constCurvatureTorsionSqODE`. -/
theorem cor34_torsion_eq_of_eqs {ρ s₀ s₁ : ℝ} {τ τ' : ℝ → ℝ} (hρ : 0 < ρ)
    (hτ_diff : ∀ t ∈ uIcc s₀ s₁, HasDerivAt τ (τ' t) t)
    (hτ'_cont : ContinuousOn τ' (uIcc s₀ s₁))
    (hτ_nz : ∀ t ∈ uIcc s₀ s₁, τ t ≠ 0) (hτ_lt : ∀ t ∈ uIcc s₀ s₁, |τ t| < 3 / (2 * ρ))
    (hode : ∀ t ∈ uIcc s₀ s₁, constCurvatureTorsionSqODE ρ (1 / ρ) (-1) (τ t) (τ' t)) :
    ∃ C σ ε : ℝ, 0 < C ∧ (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ uIcc s₀ s₁, τ t = cor34TorsionAbs C ρ σ ε t :=
  cor34_torsion_eq_of_sqODE hρ (Or.inr rfl) hτ_diff hτ'_cont hτ_nz hτ_lt hode

/-! #### Part B: Smoothness and Direct ODE Verification for `Corollary \ref{cor34}` -/

/-- Smoothness (`ContDiff ℝ n` for every $n \in \mathbb{N} \cup \{\infty, \omega\}$) of
`cor34TorsionSigned C ρ σ ε` when $C > 0$. -/
theorem cor34TorsionSigned_contDiff {C ρ σ ε : ℝ} (hC : 0 < C) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cor34TorsionSigned C ρ σ ε) := by
  have hY : ContDiff ℝ n (cor34Y C ρ σ) := by
    rw [show cor34Y C ρ σ = fun s ↦ C * Real.exp (σ * (2 * √2 / ρ) * s) from
      funext (cor34Y_def C ρ σ)]
    exact contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  rw [show cor34TorsionSigned C ρ σ ε = fun s ↦ ε * (6 * √2 / ρ) *
      (√(cor34Y C ρ σ s) * (cor34Y C ρ σ s - 1) /
        (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1)) from
    funext (cor34TorsionSigned_def C ρ σ ε)]
  exact contDiff_const.mul (((hY.sqrt fun s ↦ (cor34Y_pos hC).ne').mul
    (hY.sub contDiff_const)).div (((hY.pow 2).add (contDiff_const.mul hY)).add contDiff_const)
      fun s ↦ (cor34Y_den_pos hC).ne')

/-- Exact algebraic identity for $9 - 4\rho^2\tau(s)^2$ along `cor34TorsionSigned`. -/
theorem four_mul_sq_cor34TorsionSigned_eq {C ρ σ ε : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hε : ε = 1 ∨ ε = -1) (s : ℝ) :
    9 - 4 * ρ ^ 2 * cor34TorsionSigned C ρ σ ε s ^ 2 =
      (3 * (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) /
        (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1)) ^ 2 := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq_eq : cor34TorsionSigned C ρ σ ε s ^ 2 =
      ((6 * √2 / ρ) * (√(cor34Y C ρ σ s) * |cor34Y C ρ σ s - 1| /
        (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1))) ^ 2 := by
    rw [cor34TorsionSigned_def]; simp only [mul_pow, div_pow, hε2, one_mul, sq_abs]
  rw [hsq_eq, ← cor34_nine_sub_eq hρ (cor34Y_pos hC)]; ring

/-- Pointwise bound $|\tau(s)| \le \frac{3}{2\rho}$ for `cor34TorsionSigned`. -/
theorem abs_cor34TorsionSigned_le {C ρ σ ε : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hε : ε = 1 ∨ ε = -1) (s : ℝ) :
    |cor34TorsionSigned C ρ σ ε s| ≤ 3 / (2 * ρ) := by
  have hsq := four_mul_sq_cor34TorsionSigned_eq (σ := σ) hρ.ne' hC hε s
  have hnn : 0 ≤ (3 * (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) /
      (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1)) ^ 2 := sq_nonneg _
  have hle : cor34TorsionSigned C ρ σ ε s ^ 2 ≤ (3 / (2 * ρ)) ^ 2 := by
    rw [show (3 / (2 * ρ)) ^ 2 = 9 / (4 * ρ ^ 2) by field_simp [hρ.ne']; ring,
      le_div_iff₀ (by positivity)]
    linarith
  rw [← sq_abs] at hle; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hle

/-- Strict bound $|\tau(s)| < \frac{3}{2\rho}$ away from the roots of $Y(s)^2 - 10Y(s) + 1$. -/
theorem abs_cor34TorsionSigned_lt_of_ne {C ρ σ ε : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hroot : cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1 ≠ 0) :
    |cor34TorsionSigned C ρ σ ε s| < 3 / (2 * ρ) := by
  have hsq := four_mul_sq_cor34TorsionSigned_eq (σ := σ) hρ.ne' hC hε s
  have hpos : 0 < (3 * (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) /
      (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hroot)
      (cor34Y_den_pos hC).ne')
  have hlt : cor34TorsionSigned C ρ σ ε s ^ 2 < (3 / (2 * ρ)) ^ 2 := by
    rw [show (3 / (2 * ρ)) ^ 2 = 9 / (4 * ρ ^ 2) by field_simp [hρ.ne']; ring,
      lt_div_iff₀ (by positivity)]
    linarith
  rw [← sq_abs] at hlt; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hlt

/-- Magnitude equality `|cor34TorsionAbs C ρ σ ε s| = |cor34TorsionSigned C ρ σ ε s|`. -/
lemma abs_cor34TorsionAbs_eq (C ρ σ ε s : ℝ) :
    |cor34TorsionAbs C ρ σ ε s| = |cor34TorsionSigned C ρ σ ε s| := by
  simp only [cor34TorsionAbs_def, cor34TorsionSigned_def, abs_mul, abs_div, abs_abs]

/-- Pointwise bound $|\tau(s)| \le \frac{3}{2\rho}$ for `cor34TorsionAbs`. -/
theorem abs_cor34TorsionAbs_le {C ρ σ ε : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hε : ε = 1 ∨ ε = -1) (s : ℝ) :
    |cor34TorsionAbs C ρ σ ε s| ≤ 3 / (2 * ρ) := by
  rw [abs_cor34TorsionAbs_eq]; exact abs_cor34TorsionSigned_le hρ hC hε s

/-- Strict bound $|\tau(s)| < \frac{3}{2\rho}$ for `cor34TorsionAbs` away from
$Y(s)^2 - 10Y(s) + 1 = 0$. -/
theorem abs_cor34TorsionAbs_lt_of_ne {C ρ σ ε : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hroot : cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1 ≠ 0) :
    |cor34TorsionAbs C ρ σ ε s| < 3 / (2 * ρ) := by
  rw [abs_cor34TorsionAbs_eq]; exact abs_cor34TorsionSigned_lt_of_ne hρ hC hε hroot

/-- Explicit derivative of `cor34TorsionSigned C ρ σ ε`. -/
lemma hasDerivAt_cor34TorsionSigned {C ρ σ ε : ℝ} (hC : 0 < C) (s : ℝ) :
    HasDerivAt (cor34TorsionSigned C ρ σ ε)
      (-ε * σ * (12 / ρ ^ 2) * √(cor34Y C ρ σ s) * (cor34Y C ρ σ s + 1) *
        (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) /
          (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1) ^ 2) s := by
  by_cases hρ : ρ = 0
  · subst hρ
    have hconst : cor34TorsionSigned C 0 σ ε = fun _ ↦ 0 := by ext t; simp [cor34TorsionSigned_def]
    simpa [hconst] using hasDerivAt_const s (0 : ℝ)
  obtain ⟨Y, hY_eq⟩ : ∃ Y, cor34Y C ρ σ s = Y := ⟨_, rfl⟩
  have hY : 0 < Y := hY_eq ▸ cor34Y_pos hC
  have hD : 0 < Y ^ 2 + 6 * Y + 1 := hY_eq ▸ cor34Y_den_pos hC
  have hYd := hasDerivAt_cor34Y C ρ σ s
  have hnum := (hYd.sqrt (cor34Y_pos hC).ne').mul (hYd.sub_const 1)
  have hden := ((hYd.pow 2).add (hYd.const_mul 6)).add_const 1
  have hquot := ((hnum.div hden (cor34Y_den_pos hC).ne').const_mul
    (ε * (6 * √2 / ρ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cor34TorsionSigned_def C ρ σ ε t)
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at hquot
  rw [hY_eq] at hquot ⊢
  convert hquot using 1
  obtain ⟨r, hr_eq⟩ : ∃ r, √Y = r := ⟨_, rfl⟩
  have hr_ne : r ≠ 0 := hr_eq ▸ (Real.sqrt_pos.mpr hY).ne'
  have hsqY : Y = r ^ 2 := (hr_eq ▸ Real.sq_sqrt hY.le).symm
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hr_eq]; field_simp [hρ, hD.ne', hr_ne]; rw [hsqY]; ring_nf; rw [hsq2]; ring

private lemma cor34TorsionSigned_satisfies_sqODE_aux {C ρ σ ε α : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hroot : α * √(9 - 4 * ρ ^ 2 * cor34TorsionSigned C ρ σ ε s ^ 2) =
      -(3 * (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) /
        (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1))) :
    constCurvatureTorsionSqODE ρ (1 / ρ) α (cor34TorsionSigned C ρ σ ε s)
      (deriv (cor34TorsionSigned C ρ σ ε) s) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, cor34Y C ρ σ s = Y := ⟨_, rfl⟩
  have hY : 0 < Y := hY_eq ▸ cor34Y_pos hC
  have hD : 0 < Y ^ 2 + 6 * Y + 1 := hY_eq ▸ cor34Y_den_pos hC
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hderiv := (hasDerivAt_cor34TorsionSigned (ρ := ρ) (σ := σ) (ε := ε) hC s).deriv
  have h4sq := four_mul_sq_cor34TorsionSigned_eq (σ := σ) hρ hC hε s
  rw [hY_eq] at hderiv h4sq hroot
  have htau2 : ρ ^ 2 * cor34TorsionSigned C ρ σ ε s ^ 2 =
      (9 - (3 * (Y ^ 2 - 10 * Y + 1) / (Y ^ 2 + 6 * Y + 1)) ^ 2) / 4 := by linarith
  have hroot' : α * (1 / 6) * √(9 - 4 * ρ ^ 2 * cor34TorsionSigned C ρ σ ε s ^ 2) =
      (1 / 6) * -(3 * (Y ^ 2 - 10 * Y + 1) / (Y ^ 2 + 6 * Y + 1)) := by rw [← hroot]; ring
  rw [constCurvatureTorsionSqODE_def, hderiv, hroot', h4sq, htau2]
  field_simp [hρ, hD.ne']; ring_nf; rw [hε2, hσ2, Real.sq_sqrt hY.le]; ring

/-- Direct verification of the `-` branch of `constCurvatureTorsionSqODE` for `cor34TorsionSigned`
where $Y(s)^2 - 10Y(s) + 1 \ge 0$. -/
theorem cor34TorsionSigned_satisfies_sqODE_neg {C ρ σ ε : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hs : 0 ≤ cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) :
    constCurvatureTorsionSqODE ρ (1 / ρ) (-1) (cor34TorsionSigned C ρ σ ε s)
      (deriv (cor34TorsionSigned C ρ σ ε) s) := by
  refine cor34TorsionSigned_satisfies_sqODE_aux hρ hC hσ hε ?_
  have hnonneg : 0 ≤ 3 * (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) /
      (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1) :=
    div_nonneg (mul_nonneg (by norm_num) hs) (cor34Y_den_pos hC).le
  rw [four_mul_sq_cor34TorsionSigned_eq (σ := σ) hρ hC hε s, Real.sqrt_sq hnonneg]; ring

/-- Direct verification of the `+` branch of `constCurvatureTorsionSqODE` for `cor34TorsionSigned`
where $Y(s)^2 - 10Y(s) + 1 \le 0$. -/
theorem cor34TorsionSigned_satisfies_sqODE_pos {C ρ σ ε : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hs : cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1 ≤ 0) :
    constCurvatureTorsionSqODE ρ (1 / ρ) 1 (cor34TorsionSigned C ρ σ ε s)
      (deriv (cor34TorsionSigned C ρ σ ε) s) := by
  refine cor34TorsionSigned_satisfies_sqODE_aux hρ hC hσ hε ?_
  have hnonneg : 0 ≤ -(3 * (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) /
      (cor34Y C ρ σ s ^ 2 + 6 * cor34Y C ρ σ s + 1)) := by
    rw [← neg_div]; exact div_nonneg (by linarith) (cor34Y_den_pos hC).le
  rw [four_mul_sq_cor34TorsionSigned_eq (σ := σ) hρ hC hε s, ← neg_sq, Real.sqrt_sq hnonneg]; ring

/-- Global cleared-denominator verification of `constCurvatureTorsionSqODE` for
`cor34TorsionSigned` on all of $\mathbb{R}$ under $\kappa_0 = 1/\rho$. -/
theorem cor34TorsionSigned_satisfies_sqODE {C ρ σ ε : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) (s : ℝ) :
    constCurvatureTorsionSqODE ρ (1 / ρ) (-1) (cor34TorsionSigned C ρ σ ε s)
        (deriv (cor34TorsionSigned C ρ σ ε) s) ∨
      constCurvatureTorsionSqODE ρ (1 / ρ) 1 (cor34TorsionSigned C ρ σ ε s)
        (deriv (cor34TorsionSigned C ρ σ ε) s) := by
  rcases le_total 0 (cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1) with hge | hle
  · exact Or.inl (cor34TorsionSigned_satisfies_sqODE_neg hρ hC hσ hε hge)
  · exact Or.inr (cor34TorsionSigned_satisfies_sqODE_pos hρ hC hσ hε hle)

/-- Divided `constCurvatureTorsionODE` verification for `cor34TorsionSigned` away from the roots
of $Y(s)^2 - 10Y(s) + 1$. -/
theorem cor34TorsionSigned_satisfies_ode {C ρ σ ε : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hroot : cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1 ≠ 0) :
    constCurvatureTorsionODE ρ (1 / ρ) (-1) (cor34TorsionSigned C ρ σ ε s)
        (deriv (cor34TorsionSigned C ρ σ ε) s) ∨
      constCurvatureTorsionODE ρ (1 / ρ) 1 (cor34TorsionSigned C ρ σ ε s)
        (deriv (cor34TorsionSigned C ρ σ ε) s) := by
  have hne : 9 - 4 * ρ ^ 2 * cor34TorsionSigned C ρ σ ε s ^ 2 ≠ 0 := by
    rw [four_mul_sq_cor34TorsionSigned_eq (σ := σ) hρ hC hε s]
    exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero (by norm_num) hroot) (cor34Y_den_pos hC).ne')
  rcases cor34TorsionSigned_satisfies_sqODE hρ hC hσ hε s with hneg | hpos
  · exact Or.inl (hneg.toDivided hne)
  · exact Or.inr (hpos.toDivided hne)

/-- Differentiability of `cor34TorsionAbs C ρ σ ε` away from $Y(s) = 1$. -/
theorem differentiableAt_cor34TorsionAbs {C ρ σ ε : ℝ} (hC : 0 < C) {s : ℝ}
    (hY : cor34Y C ρ σ s ≠ 1) : DifferentiableAt ℝ (cor34TorsionAbs C ρ σ ε) s := by
  rcases cor34TorsionAbs_eventuallyEq_signed (ε := ε) hY with ⟨δ, _, hev⟩
  exact ((cor34TorsionSigned_contDiff hC (n := 1)).differentiable (by simp)
    s).congr_of_eventuallyEq hev

/-- Cleared-denominator `constCurvatureTorsionSqODE` verification for `cor34TorsionAbs` away
from $Y(s) = 1$. -/
theorem cor34TorsionAbs_satisfies_sqODE {C ρ σ ε : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hY : cor34Y C ρ σ s ≠ 1) :
    constCurvatureTorsionSqODE ρ (1 / ρ) (-1) (cor34TorsionAbs C ρ σ ε s)
        (deriv (cor34TorsionAbs C ρ σ ε) s) ∨
      constCurvatureTorsionSqODE ρ (1 / ρ) 1 (cor34TorsionAbs C ρ σ ε s)
        (deriv (cor34TorsionAbs C ρ σ ε) s) := by
  rcases cor34TorsionAbs_eventuallyEq_signed (ε := ε) hY with ⟨δ, hδ, hev⟩
  have hδε : δ * ε = 1 ∨ δ * ε = -1 := by
    rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  rw [hev.eq_of_nhds, hev.deriv_eq]; exact cor34TorsionSigned_satisfies_sqODE hρ hC hσ hδε s

/-- Divided `constCurvatureTorsionODE` verification for `cor34TorsionAbs` away from $Y(s) = 1$
and the roots of $Y(s)^2 - 10Y(s) + 1$ under $\kappa_0 = 1/\rho$. -/
theorem cor34TorsionAbs_satisfies_ode {C ρ σ ε : ℝ}
    (hρ : ρ ≠ 0) (hC : 0 < C) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hY : cor34Y C ρ σ s ≠ 1) (hroot : cor34Y C ρ σ s ^ 2 - 10 * cor34Y C ρ σ s + 1 ≠ 0) :
    constCurvatureTorsionODE ρ (1 / ρ) (-1) (cor34TorsionAbs C ρ σ ε s)
        (deriv (cor34TorsionAbs C ρ σ ε) s) ∨
      constCurvatureTorsionODE ρ (1 / ρ) 1 (cor34TorsionAbs C ρ σ ε s)
        (deriv (cor34TorsionAbs C ρ σ ε) s) := by
  rcases cor34TorsionAbs_eventuallyEq_signed (ε := ε) hY with ⟨δ, hδ, hev⟩
  have hδε : δ * ε = 1 ∨ δ * ε = -1 := by
    rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  rw [hev.eq_of_nhds, hev.deriv_eq]; exact cor34TorsionSigned_satisfies_ode hρ hC hσ hδε hroot

end Papers.arxiv_2605_13022
