module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez, "Commutative
   Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications",
   arXiv:2609.06932 (v1), https://arxiv.org/abs/2609.06932. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06932.Defs
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Riccati–Bernoulli Reduction, Five-Case Classification, and Bäcklund Transformation
(`arXiv:2609.06932v1`, Sections 2–3)

Formalizes Sections 2 and 3 (`\label{sec2}` and `\label{sec3}`) of Gabriel Gonzalez,
*"Commutative Factorization of Nonlinear Second-Order Differential Equations: Theory and
Applications"* (`arXiv:2609.06932v1`, 2026) under standard Lean axioms on top of
`ODE.IsRiccatiSolOn` / `ODE.IsRiccatiSol` (`PaperLib.Analysis.ODE.Riccati`) and the
predicates in `Papers.arxiv-2609.06932.Defs`:

1. Equivalence between the positive Riccati–Bernoulli equation (`eq03`) and the constant-coefficient
   Riccati equation for $w = \zeta^{1-m}$ (`m ≠ 1`), together with the extended commutative
   factorization reduction (`eq09` → `eq01`).
2. Counterexample and sharp algebraic repair for the missing factor `x` on `a₁` in `eq010`.
3. Complete verification of all five solution cases (`eq04`–`eq08a`) on `ODE.IsRiccatiSolOn` and
   `ODE.IsRiccatiSol`, together with a counterexample and sharp reciprocal-exponent repair for
   `eq07`.
4. Differential invariance, domain-authentic injectivity, iterative Bäcklund sequence `backlundSeq`,
   and concrete `coth` non-vacuity witness for the Möbius Bäcklund transformation (`eq13`, `eq14`).

## Main declarations

* `Papers.arxiv_2609_06932.isRiccatiBernoulliSolOn_iff_isRiccatiSolOn`,
  `Papers.arxiv_2609_06932.isRiccatiBernoulliSolOn_of_isRiccatiSolOn_pos`,
  `Papers.arxiv_2609_06932.isExtendedFactoredODEOn_of_isRiccatiSolOn`,
  `Papers.arxiv_2609_06932.isExtendedFactoredODEOn_of_isRiccatiBernoulliSolOn`
* `Papers.arxiv_2609_06932.eq010_literal_counterexample`,
  `Papers.arxiv_2609_06932.eq010_literal_ode_counterexample`,
  `Papers.arxiv_2609_06932.eq010_repaired_eq`
* `Papers.arxiv_2609_06932.riccatiDiscriminant`,
  `Papers.arxiv_2609_06932.c₂_ne_one_of_a_ne_zero`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_case1_tan`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_case1_cot`,
  `Papers.arxiv_2609_06932.isRiccatiSol_case2_const_pos`,
  `Papers.arxiv_2609_06932.isRiccatiSol_case2_const_neg`,
  `Papers.arxiv_2609_06932.isRiccatiSol_case2_tanh`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_case2_coth`,
  `Papers.arxiv_2609_06932.isRiccatiSol_case3_const`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_case3_rational`,
  `Papers.arxiv_2609_06932.isRiccatiSol_case4_zero`,
  `Papers.arxiv_2609_06932.isRiccatiSol_case4_const`,
  `Papers.arxiv_2609_06932.eq07_literal_counterexample`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_case4_repaired`,
  `Papers.arxiv_2609_06932.isRiccatiSol_case5_zero`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_case5_rational`
* `Papers.arxiv_2609_06932.isRiccatiSolOn_backlundTransform`,
  `Papers.arxiv_2609_06932.isRiccatiBernoulliSolOn_backlundTransform`,
  `Papers.arxiv_2609_06932.backlundSeq`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_backlundSeq`,
  `Papers.arxiv_2609_06932.isExtendedFactoredODEOn_of_backlundSeq`,
  `Papers.arxiv_2609_06932.backlundTransform_injOn`,
  `Papers.arxiv_2609_06932.backlund_coth_witness`

## Source correspondence

* `CommutativeFactorizationTheory1.tex`:
  - `\label{eq01}`, `\label{eq09}`: Riccati–Bernoulli reduction and extended
    factorization theorems.
  - `\label{eq04}`–`\label{eq08a}`: Cases 1–5 constant-coefficient Riccati solutions.
  - `\label{eq07}`, `\label{eq010}`: errata counterexamples and repaired forms.
  - `\label{eq13}`, `\label{eq14}`: Bäcklund transformation invariance, injectivity, and
    iterated sequence construction.

## Formalization Notes

1. `eq010` omits the factor `x` on `a₁` inside `(\dot{x} - x \varphi_1(x) - a_1)`; repaired by
   `- a₁ * x` (`eq010_literal_counterexample`, `eq010_literal_ode_counterexample`,
   `eq010_repaired_eq`).
2. `eq07` in Case 4 writes `\delta e^{(C_1 - 2c_1) t} - (C_2 - 1)/(C_1 - 2c_1)` without taking the
   reciprocal and with the opposite exponential sign; repaired by
   `(\delta e^{-(C_1 - 2c_1) t} - (C_2 - 1)/(C_1 - 2c_1))⁻¹` (`eq07_literal_counterexample`,
   `isRiccatiSolOn_case4_repaired`).
-/

public section

namespace Papers.arxiv_2609_06932

/-! ### 1. Riccati–Bernoulli Equivalence and Extended ODE Reduction -/

section Reduction

/-- Equivalence between the positive Riccati–Bernoulli equation (`eq03`)
$\zeta' = a \zeta^{2-m} + b \zeta + c \zeta^m$ (`m ≠ 1`) and the constant-coefficient scalar
Riccati equation $w' = C_0 + (C_1 - 2c_1) w + (C_2 - 1) w^2$ for $w = \zeta^{1-m}$. -/
theorem isRiccatiBernoulliSolOn_iff_isRiccatiSolOn
    {a b c C₀ C₁ C₂ c₁ m : ℝ} {ζ : ℝ → ℝ} {S : Set ℝ}
    (hm : m ≠ 1) (ha : a = (C₂ - 1) / (1 - m))
    (hb : b = (C₁ - 2 * c₁) / (1 - m)) (hc : c = C₀ / (1 - m))
    (hζ_pos : ∀ t ∈ S, 0 < ζ t) :
    IsRiccatiBernoulliSolOn a b c m ζ S ↔
      ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
        (fun t ↦ (ζ t) ^ (1 - m)) S := by
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  have ha' : (1 - m) * a = C₂ - 1 := by rw [ha, mul_div_cancel₀ _ hm1]
  have hb' : (1 - m) * b = C₁ - 2 * c₁ := by rw [hb, mul_div_cancel₀ _ hm1]
  have hc' : (1 - m) * c = C₀ := by rw [hc, mul_div_cancel₀ _ hm1]
  rw [isRiccatiBernoulliSolOn_iff, ODE.isRiccatiSolOn_iff]
  constructor
  · intro hζ t ht
    have hpos : 0 < ζ t := hζ_pos t ht
    have hder : HasDerivWithinAt ζ
        (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) S t := (hζ t ht).2
    have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 - m))
        ((1 - m) * (ζ t) ^ ((1 - m) - 1)) (ζ t) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    refine (hrpow.comp_hasDerivWithinAt t hder).congr_deriv ?_
    have h_m : (1 - m) - 1 = -m := by ring
    have hpow2 : (ζ t) ^ (-m) * (ζ t) ^ (2 - m) = ((ζ t) ^ (1 - m)) ^ 2 := by
      rw [← Real.rpow_add hpos, sq, ← Real.rpow_add hpos]
      ring_nf
    have hpow1 : (ζ t) ^ (-m) * ζ t = (ζ t) ^ (1 - m) := by
      conv_lhs => rhs; rw [← Real.rpow_one (ζ t)]
      rw [← Real.rpow_add hpos]
      ring_nf
    have hpow0 : (ζ t) ^ (-m) * (ζ t) ^ m = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    rw [h_m]
    calc
      (1 - m) * (ζ t) ^ (-m) * (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m)
          = (1 - m) * c * ((ζ t) ^ (-m) * (ζ t) ^ m) +
            (1 - m) * b * ((ζ t) ^ (-m) * ζ t) +
            (1 - m) * a * ((ζ t) ^ (-m) * (ζ t) ^ (2 - m)) := by ring
      _ = C₀ + (C₁ - 2 * c₁) * (ζ t) ^ (1 - m) +
            (C₂ - 1) * ((ζ t) ^ (1 - m)) ^ 2 := by
        rw [hpow0, hpow1, hpow2, hc', hb', ha', mul_one]
  · intro hw t ht
    have hpos : 0 < ζ t := hζ_pos t ht
    refine ⟨hpos, ?_⟩
    let w : ℝ → ℝ := fun s ↦ (ζ s) ^ (1 - m)
    have hwpos : 0 < w t := Real.rpow_pos_of_pos hpos (1 - m)
    have heq_on : Set.EqOn ζ (fun s ↦ (w s) ^ (1 / (1 - m))) S := fun s hs ↦ by
      dsimp [w]
      rw [← Real.rpow_mul (hζ_pos s hs).le, mul_one_div_cancel hm1, Real.rpow_one]
    have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 / (1 - m)))
        ((1 / (1 - m)) * (w t) ^ (1 / (1 - m) - 1)) (w t) :=
      Real.hasDerivAt_rpow_const (Or.inl hwpos.ne')
    have hcomp : HasDerivWithinAt (fun s ↦ (w s) ^ (1 / (1 - m)))
        ((1 / (1 - m)) * (w t) ^ (1 / (1 - m) - 1) *
          (C₀ + (C₁ - 2 * c₁) * w t + (C₂ - 1) * w t ^ 2)) S t :=
      hrpow.comp_hasDerivWithinAt t (hw t ht)
    refine (hcomp.congr heq_on (heq_on ht)).congr_deriv ?_
    have hexp : (w t) ^ (1 / (1 - m) - 1) = (ζ t) ^ m := by
      dsimp [w]
      rw [← Real.rpow_mul hpos.le]
      congr 1
      field_simp [hm1]
      ring
    have hpow2 : (ζ t) ^ m * w t ^ 2 = (ζ t) ^ (2 - m) := by
      dsimp [w]
      rw [sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
      ring_nf
    have hpow1 : (ζ t) ^ m * w t = ζ t := by
      dsimp [w]
      rw [← Real.rpow_add hpos]
      have hm_eq : m + (1 - m) = 1 := by ring
      rw [hm_eq, Real.rpow_one]
    rw [hexp, ← ha', ← hb', ← hc']
    calc
      1 / (1 - m) * (ζ t) ^ m *
          ((1 - m) * c + (1 - m) * b * w t + (1 - m) * a * w t ^ 2)
          = ((1 - m) / (1 - m)) *
            (a * ((ζ t) ^ m * w t ^ 2) + b * ((ζ t) ^ m * w t) + c * (ζ t) ^ m) := by ring
      _ = a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m := by
        rw [div_self hm1, one_mul, hpow2, hpow1]

/-- Lifting any strictly positive constant-coefficient Riccati solution `w` on `S` to a solution
$\zeta = w^{1/(1-m)}$ (`m ≠ 1`) of the Riccati–Bernoulli equation (`eq03`). -/
theorem isRiccatiBernoulliSolOn_of_isRiccatiSolOn_pos
    {a b c C₀ C₁ C₂ c₁ m : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hm : m ≠ 1) (ha : a = (C₂ - 1) / (1 - m))
    (hb : b = (C₁ - 2 * c₁) / (1 - m)) (hc : c = C₀ / (1 - m))
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1) w S)
    (hw_pos : ∀ t ∈ S, 0 < w t) :
    (∀ t ∈ S, 0 < (w t) ^ (1 / (1 - m)) ∧ ((w t) ^ (1 / (1 - m))) ^ (1 - m) = w t) ∧
      IsRiccatiBernoulliSolOn a b c m (fun t ↦ (w t) ^ (1 / (1 - m))) S := by
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  have hζ_pos : ∀ t ∈ S, 0 < (w t) ^ (1 / (1 - m)) :=
    fun t ht ↦ Real.rpow_pos_of_pos (hw_pos t ht) (1 / (1 - m))
  have hpow_eq : Set.EqOn (fun t ↦ ((w t) ^ (1 / (1 - m))) ^ (1 - m)) w S := fun t ht ↦ by
    dsimp only
    rw [← Real.rpow_mul (hw_pos t ht).le, one_div_mul_cancel hm1, Real.rpow_one]
  have hw_pow : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ ((w t) ^ (1 / (1 - m))) ^ (1 - m)) S :=
    hw.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hpow_eq.symm
  exact ⟨fun t ht ↦ ⟨hζ_pos t ht, hpow_eq ht⟩,
    (isRiccatiBernoulliSolOn_iff_isRiccatiSolOn hm ha hb hc hζ_pos).mpr hw_pow⟩

/-- Extended commutative factorization reduction (`eq09` → `eq01`): if `2 * c₁ = a₁ + b₁`, `w`
solves $w' = C_0 + (C_1 - 2c_1) w + (C_2 - 1) w^2$ on `S`, and `x` solves the first-order factor
ODE `x' = (φ₁(x) + a₁ + w) * x` on `S` (guarding `C₂ = 0 ∨ x t ≠ 0`), then `x` solves the
extended factored second-order equation `IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x`. -/
theorem isExtendedFactoredODEOn_of_isRiccatiSolOn
    {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ c₁ : ℝ} {w x : ℝ → ℝ} {S : Set ℝ}
    (hc₁ : 2 * c₁ = a₁ + b₁)
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1) w S)
    (hx : ∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivWithinAt x ((φ₁ (x t) + a₁ + w t) * x t) S t) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x := by
  rw [isExtendedFactoredODEOn_iff]
  let x' : ℝ → ℝ := fun s ↦ (φ₁ (x s) + a₁ + w s) * x s
  refine ⟨x', fun t ht ↦ (hx t ht).2, fun t ht ↦ ⟨(hx t ht).1, ?_⟩⟩
  have hPhi : (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s) = fun s ↦ w s * x s := by
    ext s
    dsimp [x']
    ring
  have hder_w := (ODE.isRiccatiSolOn_iff.mp hw) t ht
  have hder_x := (hx t ht).2
  have hprod := hder_w.fun_mul hder_x
  rw [hPhi]
  refine hprod.congr_deriv ?_
  have hΦt : x' t - (φ₁ (x t) + a₁) * x t = w t * x t := by
    dsimp [x']
    ring
  rw [hΦt]
  rcases (hx t ht).1 with hC₂ | hx_ne
  · subst hC₂
    rw [hc₁]
    ring
  · have hdiv : C₂ / x t * (w t * x t) ^ 2 = C₂ * w t ^ 2 * x t := by
      field_simp [hx_ne]
    rw [hdiv, hc₁]
    ring

/-- Extended commutative factorization reduction (`eq09` → `eq01`) driven directly by a
Riccati–Bernoulli solution $\zeta$ (`IsRiccatiBernoulliSolOn`). -/
theorem isExtendedFactoredODEOn_of_isRiccatiBernoulliSolOn
    {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ c₁ a b c m : ℝ} {ζ x : ℝ → ℝ} {S : Set ℝ}
    (hc₁ : 2 * c₁ = a₁ + b₁) (hm : m ≠ 1)
    (ha : a = (C₂ - 1) / (1 - m)) (hb : b = (C₁ - 2 * c₁) / (1 - m))
    (hc : c = C₀ / (1 - m))
    (hζ : IsRiccatiBernoulliSolOn a b c m ζ S)
    (hx : ∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivWithinAt x ((φ₁ (x t) + a₁ + (ζ t) ^ (1 - m)) * x t) S t) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x := by
  have hζ_pos : ∀ t ∈ S, 0 < ζ t := fun t ht ↦ (isRiccatiBernoulliSolOn_iff.mp hζ t ht).1
  exact isExtendedFactoredODEOn_of_isRiccatiSolOn hc₁
    ((isRiccatiBernoulliSolOn_iff_isRiccatiSolOn hm ha hb hc hζ_pos).mp hζ) hx

end Reduction

/-! ### 2. Erratum and Repair for `eq010` -/

section Eq010Erratum

/-- Literal counterexample to `eq010` (`CommutativeFactorizationTheory1.tex`, line 204): for
`a₁ = 1, C₀ = 0, C₁ = 1, C₂ = 0, x = 2, x' = 3, φ₁ = 0`, the literal RHS
`C₀ * x + C₁ * (x' - x * φ₁ x - a₁) + C₂ / x * (x' - x * φ₁ x - a₁)^2` evaluates to `2`, whereas
`eq01` (`C₀ * x + C₁ * Φ + C₂ / x * Φ^2` with `Φ = x' - (φ₁ x + a₁) * x`) evaluates to `1`. -/
theorem eq010_literal_counterexample :
    let φ₁ : ℝ → ℝ := fun _ ↦ 0
    let a₁ : ℝ := 1
    let C₀ : ℝ := 0
    let C₁ : ℝ := 1
    let C₂ : ℝ := 0
    let x : ℝ := 2
    let x' : ℝ := 3
    let Φ : ℝ := x' - (φ₁ x + a₁) * x
    C₀ * x + C₁ * (x' - x * φ₁ x - a₁) + C₂ / x * (x' - x * φ₁ x - a₁) ^ 2 ≠
      C₀ * x + C₁ * Φ + C₂ / x * Φ ^ 2 := by
  norm_num

/-- Genuine global ODE counterexample to literal `eq010`: the function `x(t) = (t + 2) * exp t`
solves `IsExtendedFactoredODE (fun _ ↦ 0) 1 0 0 1 0` globally (`eq01`), yet at `t = 0` (`x 0 = 2`,
`x' 0 = 3`) the derivative of `Φ(t) = x'(t) - (0 + 1) * x(t)` equals `1` whereas the literal
`eq010` RHS evaluates to `2`. -/
theorem eq010_literal_ode_counterexample :
    let φ₁ : ℝ → ℝ := fun _ ↦ 0
    let a₁ : ℝ := 1
    let b₁ : ℝ := 0
    let C₀ : ℝ := 0
    let C₁ : ℝ := 1
    let C₂ : ℝ := 0
    let x : ℝ → ℝ := fun t ↦ (t + 2) * Real.exp t
    let x' : ℝ → ℝ := fun t ↦ (t + 3) * Real.exp t
    IsExtendedFactoredODE φ₁ a₁ b₁ C₀ C₁ C₂ x ∧
      HasDerivAt (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s) 1 0 ∧
      (φ₁ (x 0) - b₁) * (x' 0 - (φ₁ (x 0) + a₁) * x 0) +
        C₀ * x 0 + C₁ * (x' 0 - x 0 * φ₁ (x 0) - a₁) +
        C₂ / x 0 * (x' 0 - x 0 * φ₁ (x 0) - a₁) ^ 2 ≠ 1 := by
  dsimp only
  have hx : ∀ t : ℝ, HasDerivAt (fun s ↦ (s + 2) * Real.exp s) ((t + 3) * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
    have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hPhi_eq : (fun s : ℝ ↦ (s + 3) * Real.exp s - (0 + 1) * ((s + 2) * Real.exp s)) =
      Real.exp := by
    ext s
    ring
  have hPhi0 : HasDerivAt (fun s : ℝ ↦ (s + 3) * Real.exp s - (0 + 1) * ((s + 2) * Real.exp s))
      1 0 := by
    rw [hPhi_eq]
    simpa using Real.hasDerivAt_exp 0
  refine ⟨?_, hPhi0, ?_⟩
  · rw [isExtendedFactoredODE_iff]
    refine ⟨fun t ↦ (t + 3) * Real.exp t, hx, fun t ↦ ⟨Or.inl rfl, ?_⟩⟩
    rw [hPhi_eq]
    refine (Real.hasDerivAt_exp t).congr_deriv ?_
    ring
  · norm_num [Real.exp_zero]

/-- Sharp algebraic repair for `eq010`: restoring the factor `x` on `a₁` (`- a₁ * x` in place of
`- a₁`) yields exact equality with the RHS of `eq01`. -/
theorem eq010_repaired_eq (φ₁ : ℝ → ℝ) (a₁ C₀ C₁ C₂ x x' : ℝ) :
    C₀ * x + C₁ * (x' - x * φ₁ x - a₁ * x) + C₂ / x * (x' - x * φ₁ x - a₁ * x) ^ 2 =
      C₀ * x + C₁ * (x' - (φ₁ x + a₁) * x) + C₂ / x * (x' - (φ₁ x + a₁) * x) ^ 2 := by
  ring

end Eq010Erratum

/-! ### 3. Section 2 Five-Case Classification and `eq07` Erratum -/

section FiveCases

/-- Riccati discriminant $\Delta = 4(C_2 - 1) C_0 - (C_1 - 2c_1)^2$ separating Cases 1, 2, 3. -/
def riccatiDiscriminant (C₀ C₁ C₂ c₁ : ℝ) : ℝ :=
  4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2

/-- Defining equality for `riccatiDiscriminant`. -/
theorem riccatiDiscriminant_def (C₀ C₁ C₂ c₁ : ℝ) :
    riccatiDiscriminant C₀ C₁ C₂ c₁ = 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 := by rfl

/-- Equational lemma for `riccatiDiscriminant`. -/
@[simp, grind =]
theorem riccatiDiscriminant_eq (C₀ C₁ C₂ c₁ : ℝ) :
    riccatiDiscriminant C₀ C₁ C₂ c₁ = 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 := by rfl

/-- Helper bridging `a = (C₂ - 1) / (1 - m) ≠ 0` to `C₂ ≠ 1`. -/
theorem c₂_ne_one_of_a_ne_zero {a C₂ m : ℝ}
    (ha_def : a = (C₂ - 1) / (1 - m)) (ha : a ≠ 0) : C₂ ≠ 1 := by
  intro h
  apply ha
  rw [ha_def, h, sub_self, zero_div]

/-- **Case 1 (`eq04`)**: when `C₂ ≠ 1` and $\Delta = 4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 > 0$, the
tangent family solves the constant-coefficient Riccati equation on
`{t | Real.cos (√Δ / 2 * (t + δ)) ≠ 0}`. -/
theorem isRiccatiSolOn_case1_tan (C₀ C₁ C₂ c₁ δ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) :
    let Δ := 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ -(C₁ - 2 * c₁) / (2 * (C₂ - 1)) +
        Real.sqrt Δ / (2 * (C₂ - 1)) * Real.tan (Real.sqrt Δ / 2 * (t + δ)))
      {t : ℝ | Real.cos (Real.sqrt Δ / 2 * (t + δ)) ≠ 0} := by
  intro Δ
  rw [ODE.isRiccatiSolOn_iff]
  intro t (ht : Real.cos (Real.sqrt Δ / 2 * (t + δ)) ≠ 0)
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.sqrt Δ / 2 * (s + δ)) (Real.sqrt Δ / 2) t := by
    simpa using (((hasDerivAt_id t).add_const δ).const_mul (Real.sqrt Δ / 2))
  have htan : HasDerivAt (fun s ↦ Real.tan (Real.sqrt Δ / 2 * (s + δ)))
      (1 / Real.cos (Real.sqrt Δ / 2 * (t + δ)) ^ 2 * (Real.sqrt Δ / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_tan ht) hθ
  have hw := ((htan.const_mul (Real.sqrt Δ / (2 * (C₂ - 1)))).const_add
    (-(C₁ - 2 * c₁) / (2 * (C₂ - 1)))).hasDerivWithinAt
    (s := {t : ℝ | Real.cos (Real.sqrt Δ / 2 * (t + δ)) ≠ 0})
  refine hw.congr_deriv ?_
  set θ := Real.sqrt Δ / 2 * (t + δ)
  have ht' : Real.cos θ ≠ 0 := ht
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
  rw [Real.tan_eq_sin_div_cos]
  generalize Real.sin θ = s at hcos_sq ⊢
  generalize Real.cos θ = c at ht' hcos_sq ⊢
  generalize Real.sqrt Δ = r at hsq ⊢
  dsimp only [Δ] at hsq
  field_simp [hA, ht']
  ring_nf
  rw [hcos_sq, hsq]
  ring

/-- **Case 1 (`eq04a`)**: when `C₂ ≠ 1` and $\Delta = 4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 > 0$, the
cotangent family solves the constant-coefficient Riccati equation on
`{t | Real.sin (√Δ / 2 * (t + δ)) ≠ 0}`. -/
theorem isRiccatiSolOn_case1_cot (C₀ C₁ C₂ c₁ δ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) :
    let Δ := 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ -(C₁ - 2 * c₁) / (2 * (C₂ - 1)) -
        Real.sqrt Δ / (2 * (C₂ - 1)) *
          (Real.cos (Real.sqrt Δ / 2 * (t + δ)) / Real.sin (Real.sqrt Δ / 2 * (t + δ))))
      {t : ℝ | Real.sin (Real.sqrt Δ / 2 * (t + δ)) ≠ 0} := by
  intro Δ
  rw [ODE.isRiccatiSolOn_iff]
  intro t (ht : Real.sin (Real.sqrt Δ / 2 * (t + δ)) ≠ 0)
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.sqrt Δ / 2 * (s + δ)) (Real.sqrt Δ / 2) t := by
    simpa using (((hasDerivAt_id t).add_const δ).const_mul (Real.sqrt Δ / 2))
  have hcos : HasDerivAt (fun s ↦ Real.cos (Real.sqrt Δ / 2 * (s + δ)))
      (-Real.sin (Real.sqrt Δ / 2 * (t + δ)) * (Real.sqrt Δ / 2)) t :=
    (Real.hasDerivAt_cos _).comp t hθ
  have hsin : HasDerivAt (fun s ↦ Real.sin (Real.sqrt Δ / 2 * (s + δ)))
      (Real.cos (Real.sqrt Δ / 2 * (t + δ)) * (Real.sqrt Δ / 2)) t :=
    (Real.hasDerivAt_sin _).comp t hθ
  have hcot : HasDerivAt
      (fun s ↦ Real.cos (Real.sqrt Δ / 2 * (s + δ)) / Real.sin (Real.sqrt Δ / 2 * (s + δ)))
      ((-Real.sin (Real.sqrt Δ / 2 * (t + δ)) * (Real.sqrt Δ / 2) *
          Real.sin (Real.sqrt Δ / 2 * (t + δ)) -
        Real.cos (Real.sqrt Δ / 2 * (t + δ)) *
          (Real.cos (Real.sqrt Δ / 2 * (t + δ)) * (Real.sqrt Δ / 2))) /
        Real.sin (Real.sqrt Δ / 2 * (t + δ)) ^ 2) t :=
    hcos.div hsin ht
  have hw := (((hcot.const_mul (Real.sqrt Δ / (2 * (C₂ - 1)))).const_sub
    (-(C₁ - 2 * c₁) / (2 * (C₂ - 1))))).hasDerivWithinAt
    (s := {t : ℝ | Real.sin (Real.sqrt Δ / 2 * (t + δ)) ≠ 0})
  refine hw.congr_deriv ?_
  set θ := Real.sqrt Δ / 2 * (t + δ)
  have ht' : Real.sin θ ≠ 0 := ht
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
  generalize Real.cos θ = c at hcos_sq ⊢
  generalize Real.sin θ = s at ht' hcos_sq ⊢
  generalize Real.sqrt Δ = r at hsq ⊢
  dsimp only [Δ] at hsq
  field_simp [hA, ht']
  ring_nf
  rw [hcos_sq, hsq]
  ring

/-- **Case 2 positive constant particular solution (`eq05a` `+`)**: when `C₂ ≠ 1` and
$4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 < 0$, the constant `(-(C₁ - 2*c₁) + √D) / (2*(C₂ - 1))`
solves the Riccati equation globally on `ℝ`. -/
theorem isRiccatiSol_case2_const_pos (C₀ C₁ C₂ c₁ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 < 0) :
    let D := (C₁ - 2 * c₁) ^ 2 - 4 * (C₂ - 1) * C₀
    ODE.IsRiccatiSol (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun _ ↦ (-(C₁ - 2 * c₁) + Real.sqrt D) / (2 * (C₂ - 1))) := by
  intro D
  rw [ODE.isRiccatiSol_iff]
  intro t
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hD : 0 < D := sub_pos.mpr (by linarith)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  refine (hasDerivAt_const t _).congr_deriv ?_
  generalize Real.sqrt D = r at hsq ⊢
  dsimp only [D] at hsq
  field_simp [hA]
  ring_nf
  rw [hsq]
  ring

/-- **Case 2 negative constant particular solution (`eq05a` `-`)**: when `C₂ ≠ 1` and
$4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 < 0$, the constant `(-(C₁ - 2*c₁) - √D) / (2*(C₂ - 1))`
solves the Riccati equation globally on `ℝ`. -/
theorem isRiccatiSol_case2_const_neg (C₀ C₁ C₂ c₁ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 < 0) :
    let D := (C₁ - 2 * c₁) ^ 2 - 4 * (C₂ - 1) * C₀
    ODE.IsRiccatiSol (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun _ ↦ (-(C₁ - 2 * c₁) - Real.sqrt D) / (2 * (C₂ - 1))) := by
  intro D
  rw [ODE.isRiccatiSol_iff]
  intro t
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hD : 0 < D := sub_pos.mpr (by linarith)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  refine (hasDerivAt_const t _).congr_deriv ?_
  generalize Real.sqrt D = r at hsq ⊢
  dsimp only [D] at hsq
  field_simp [hA]
  ring_nf
  rw [hsq]
  ring

/-- **Case 2 (`eq05`)**: when `C₂ ≠ 1` and $4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 < 0$, the hyperbolic
tangent family solves the constant-coefficient Riccati equation globally on `ℝ`. -/
theorem isRiccatiSol_case2_tanh (C₀ C₁ C₂ c₁ δ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 < 0) :
    let D := (C₁ - 2 * c₁) ^ 2 - 4 * (C₂ - 1) * C₀
    ODE.IsRiccatiSol (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ -(C₁ - 2 * c₁) / (2 * (C₂ - 1)) -
        Real.sqrt D / (2 * (C₂ - 1)) * Real.tanh (Real.sqrt D / 2 * (t + δ))) := by
  intro D
  rw [ODE.isRiccatiSol_iff]
  intro t
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hD : 0 < D := sub_pos.mpr (by linarith)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.sqrt D / 2 * (s + δ)) (Real.sqrt D / 2) t := by
    simpa using (((hasDerivAt_id t).add_const δ).const_mul (Real.sqrt D / 2))
  have htanh : HasDerivAt (fun s ↦ Real.tanh (Real.sqrt D / 2 * (s + δ)))
      ((1 / Real.cosh (Real.sqrt D / 2 * (t + δ)) ^ 2) * (Real.sqrt D / 2)) t := by
    have ht0 := Real.hasDerivAt_tanh (Real.sqrt D / 2 * (t + δ))
    have ht1 : HasDerivAt Real.tanh (1 / Real.cosh (Real.sqrt D / 2 * (t + δ)) ^ 2)
        (Real.sqrt D / 2 * (t + δ)) := by
      simpa [Real.cosh_sq] using ht0
    exact ht1.comp t hθ
  refine ((htanh.const_mul (Real.sqrt D / (2 * (C₂ - 1)))).const_sub
    (-(C₁ - 2 * c₁) / (2 * (C₂ - 1)))).congr_deriv ?_
  set θ := Real.sqrt D / 2 * (t + δ)
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hcosh_sq : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 :=
    eq_add_of_sub_eq (Real.cosh_sq_sub_sinh_sq θ)
  rw [Real.tanh_eq_sinh_div_cosh]
  generalize Real.sinh θ = s at hcosh_sq ⊢
  generalize Real.cosh θ = c at hcosh hcosh_sq ⊢
  generalize Real.sqrt D = r at hsq ⊢
  dsimp only [D] at hsq
  field_simp [hA, hcosh]
  ring_nf
  rw [hcosh_sq, hsq]
  ring

/-- **Case 2 (`eq05c`)**: when `C₂ ≠ 1` and $4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 < 0$, the hyperbolic
cotangent family solves the constant-coefficient Riccati equation on `{t | t + δ ≠ 0}`. -/
theorem isRiccatiSolOn_case2_coth (C₀ C₁ C₂ c₁ δ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 < 0) :
    let D := (C₁ - 2 * c₁) ^ 2 - 4 * (C₂ - 1) * C₀
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ -(C₁ - 2 * c₁) / (2 * (C₂ - 1)) -
        Real.sqrt D / (2 * (C₂ - 1)) *
          (Real.cosh (Real.sqrt D / 2 * (t + δ)) / Real.sinh (Real.sqrt D / 2 * (t + δ))))
      {t : ℝ | t + δ ≠ 0} := by
  intro D
  rw [ODE.isRiccatiSolOn_iff]
  intro t (ht : t + δ ≠ 0)
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hD : 0 < D := sub_pos.mpr (by linarith)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have harg_ne : Real.sqrt D / 2 * (t + δ) ≠ 0 :=
    mul_ne_zero (div_ne_zero hsqrt_pos.ne' two_ne_zero) ht
  have hsinh : Real.sinh (Real.sqrt D / 2 * (t + δ)) ≠ 0 :=
    mt Real.sinh_eq_zero.mp harg_ne
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.sqrt D / 2 * (s + δ)) (Real.sqrt D / 2) t := by
    simpa using (((hasDerivAt_id t).add_const δ).const_mul (Real.sqrt D / 2))
  have hcosh_der : HasDerivAt (fun s ↦ Real.cosh (Real.sqrt D / 2 * (s + δ)))
      (Real.sinh (Real.sqrt D / 2 * (t + δ)) * (Real.sqrt D / 2)) t :=
    (Real.hasDerivAt_cosh _).comp t hθ
  have hsinh_der : HasDerivAt (fun s ↦ Real.sinh (Real.sqrt D / 2 * (s + δ)))
      (Real.cosh (Real.sqrt D / 2 * (t + δ)) * (Real.sqrt D / 2)) t :=
    (Real.hasDerivAt_sinh _).comp t hθ
  have hcoth : HasDerivAt
      (fun s ↦ Real.cosh (Real.sqrt D / 2 * (s + δ)) / Real.sinh (Real.sqrt D / 2 * (s + δ)))
      ((Real.sinh (Real.sqrt D / 2 * (t + δ)) * (Real.sqrt D / 2) *
          Real.sinh (Real.sqrt D / 2 * (t + δ)) -
        Real.cosh (Real.sqrt D / 2 * (t + δ)) *
          (Real.cosh (Real.sqrt D / 2 * (t + δ)) * (Real.sqrt D / 2))) /
        Real.sinh (Real.sqrt D / 2 * (t + δ)) ^ 2) t :=
    hcosh_der.div hsinh_der hsinh
  have hw := ((hcoth.const_mul (Real.sqrt D / (2 * (C₂ - 1)))).const_sub
    (-(C₁ - 2 * c₁) / (2 * (C₂ - 1)))).hasDerivWithinAt (s := {t : ℝ | t + δ ≠ 0})
  refine hw.congr_deriv ?_
  set θ := Real.sqrt D / 2 * (t + δ)
  have hsinh' : Real.sinh θ ≠ 0 := hsinh
  have hcosh_sq : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 :=
    eq_add_of_sub_eq (Real.cosh_sq_sub_sinh_sq θ)
  generalize Real.cosh θ = c at hcosh_sq ⊢
  generalize Real.sinh θ = s at hsinh' hcosh_sq ⊢
  generalize Real.sqrt D = r at hsq ⊢
  dsimp only [D] at hsq
  field_simp [hA, hsinh']
  ring_nf
  rw [hcosh_sq, hsq]
  ring

/-- **Case 3 constant particular solution (`eq06a`)**: when `C₂ ≠ 1` and
$4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 = 0$, the constant `-(C₁ - 2*c₁) / (2*(C₂ - 1))` solves the
Riccati equation globally on `ℝ`. -/
theorem isRiccatiSol_case3_const (C₀ C₁ C₂ c₁ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 = 0) :
    ODE.IsRiccatiSol (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun _ ↦ -(C₁ - 2 * c₁) / (2 * (C₂ - 1))) := by
  rw [ODE.isRiccatiSol_iff]
  intro t
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  refine (hasDerivAt_const t _).congr_deriv ?_
  have hC₀ : C₀ = (C₁ - 2 * c₁) ^ 2 / (4 * (C₂ - 1)) := by
    field_simp [hA]
    linarith [hΔ]
  rw [hC₀]
  field_simp [hA]
  ring

/-- **Case 3 rational family (`eq06`)**: when `C₂ ≠ 1` and $4(C_2 - 1)C_0 - (C_1 - 2c_1)^2 = 0$,
`-(C₁ - 2*c₁)/(2*(C₂ - 1)) - 1 / ((C₂ - 1)*(t + δ))` solves the Riccati equation on
`{t | t + δ ≠ 0}`. -/
theorem isRiccatiSolOn_case3_rational (C₀ C₁ C₂ c₁ δ : ℝ) (hC₂ : C₂ ≠ 1)
    (hΔ : 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2 = 0) :
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ -(C₁ - 2 * c₁) / (2 * (C₂ - 1)) - 1 / ((C₂ - 1) * (t + δ)))
      {t : ℝ | t + δ ≠ 0} := by
  rw [ODE.isRiccatiSolOn_iff]
  intro t (ht : t + δ ≠ 0)
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hden : (C₂ - 1) * (t + δ) ≠ 0 := mul_ne_zero hA ht
  have hlin : HasDerivAt (fun s : ℝ ↦ (C₂ - 1) * (s + δ)) (C₂ - 1) t := by
    simpa using (((hasDerivAt_id t).add_const δ).const_mul (C₂ - 1))
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / ((C₂ - 1) * (s + δ)))
      (-(C₂ - 1) / ((C₂ - 1) * (t + δ)) ^ 2) t :=
    (hlin.inv hden).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ one_div _)
  refine (hinv.const_sub (-(C₁ - 2 * c₁) / (2 * (C₂ - 1)))).hasDerivWithinAt.congr_deriv ?_
  have hC₀ : C₀ = (C₁ - 2 * c₁) ^ 2 / (4 * (C₂ - 1)) := by
    field_simp [hA]
    linarith [hΔ]
  rw [hC₀]
  field_simp [hA, ht]
  ring

/-- **Case 4 zero particular solution (`eq07a`)**: when `C₀ = 0`, `w ≡ 0` solves the Riccati
equation globally on `ℝ`. -/
theorem isRiccatiSol_case4_zero (C₁ C₂ c₁ : ℝ) :
    ODE.IsRiccatiSol (fun _ ↦ (0 : ℝ)) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1) (fun _ ↦ 0) := by
  rw [ODE.isRiccatiSol_iff]
  intro t
  refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
  ring

/-- **Case 4 nonzero constant particular solution (`eq07b`)**: when `C₂ ≠ 1` and `C₀ = 0`, the
constant `-(C₁ - 2*c₁) / (C₂ - 1)` solves the Riccati equation globally on `ℝ`. -/
theorem isRiccatiSol_case4_const (C₁ C₂ c₁ : ℝ) (hC₂ : C₂ ≠ 1) :
    ODE.IsRiccatiSol (fun _ ↦ (0 : ℝ)) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun _ ↦ -(C₁ - 2 * c₁) / (C₂ - 1)) := by
  rw [ODE.isRiccatiSol_iff]
  intro t
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  refine (hasDerivAt_const t _).congr_deriv ?_
  field_simp [hA]
  ring

/-- Literal counterexample to `eq07` (`CommutativeFactorizationTheory1.tex`, line 190): with
`C₀ = 0, C₁ = 1, C₂ = 2, c₁ = 0, m = 0, δ = 1` (so `a = 1 ≠ 0`, `b = 1 ≠ 0`, `m ≠ 1`), the
literal formula `t ↦ 1 * exp t - 1` fails the constant-coefficient Riccati equation at `t = 0`. -/
theorem eq07_literal_counterexample :
    ¬ ODE.IsRiccatiSol (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun t ↦ 1 * Real.exp t - 1) := by
  intro h
  have hd := (ODE.isRiccatiSol_iff.mp h) 0
  have hd' : HasDerivAt (fun t : ℝ ↦ 1 * Real.exp t - 1) (Real.exp 0) 0 := by
    simpa using ((Real.hasDerivAt_exp 0).const_mul 1).sub_const 1
  have heq := hd'.unique hd
  norm_num [Real.exp_zero] at heq

/-- Even restricted to the strictly positive locus `Set.Ioi (0 : ℝ)`, the literal `eq07`
formula fails `IsRiccatiBernoulliSolOn 1 1 0 0` (at `t = 1`, `e ≠ e^2 - e` since `2 < e`). -/
theorem eq07_literal_pos_counterexample :
    ¬ IsRiccatiBernoulliSolOn 1 1 0 0 (fun t ↦ 1 * Real.exp t - 1) (Set.Ioi (0 : ℝ)) := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hd : HasDerivAt (fun t : ℝ ↦ 1 * Real.exp t - 1)
      (1 * (1 * Real.exp 1 - 1) ^ (2 - (0 : ℝ)) +
        1 * (1 * Real.exp 1 - 1) + 0 * (1 * Real.exp 1 - 1) ^ (0 : ℝ)) 1 :=
    (isRiccatiBernoulliSolOn_iff.mp h 1 h1).2.hasDerivAt (Ioi_mem_nhds zero_lt_one)
  have hd' : HasDerivAt (fun t : ℝ ↦ 1 * Real.exp t - 1) (Real.exp 1) 1 := by
    simpa using ((Real.hasDerivAt_exp 1).const_mul 1).sub_const 1
  have heq := hd'.unique hd
  have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  rw [sub_zero, Real.rpow_two] at heq
  nlinarith

/-- **Case 4 sharp repair (`eq07`)**: when `C₀ = 0` and `C₁ - 2 * c₁ ≠ 0`, the reciprocal
exponential family `(δ * exp (-(C₁ - 2*c₁)*t) - (C₂ - 1)/(C₁ - 2*c₁))⁻¹` solves the Riccati
equation on `{t | δ * exp (-(C₁ - 2*c₁)*t) - (C₂ - 1)/(C₁ - 2*c₁) ≠ 0}`. -/
theorem isRiccatiSolOn_case4_repaired (C₁ C₂ c₁ δ : ℝ) (hB : C₁ - 2 * c₁ ≠ 0) :
    ODE.IsRiccatiSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ (δ * Real.exp (-(C₁ - 2 * c₁) * t) - (C₂ - 1) / (C₁ - 2 * c₁))⁻¹)
      {t : ℝ | δ * Real.exp (-(C₁ - 2 * c₁) * t) - (C₂ - 1) / (C₁ - 2 * c₁) ≠ 0} := by
  rw [ODE.isRiccatiSolOn_iff]
  intro t (ht : δ * Real.exp (-(C₁ - 2 * c₁) * t) - (C₂ - 1) / (C₁ - 2 * c₁) ≠ 0)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(C₁ - 2 * c₁) * s))
      (Real.exp (-(C₁ - 2 * c₁) * t) * -(C₁ - 2 * c₁)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(C₁ - 2 * c₁) * s) (-(C₁ - 2 * c₁)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(C₁ - 2 * c₁))
    exact (Real.hasDerivAt_exp (-(C₁ - 2 * c₁) * t)).comp t hlin
  have hden : HasDerivAt (fun s ↦ δ * Real.exp (-(C₁ - 2 * c₁) * s) - (C₂ - 1) / (C₁ - 2 * c₁))
      (δ * (Real.exp (-(C₁ - 2 * c₁) * t) * -(C₁ - 2 * c₁))) t :=
    (hexp.const_mul δ).sub_const _
  refine (hden.inv ht).hasDerivWithinAt.congr_deriv ?_
  set B := C₁ - 2 * c₁
  set E := Real.exp (-B * t)
  have hB' : B ≠ 0 := hB
  have ht' : δ * E - (C₂ - 1) / B ≠ 0 := ht
  have hden_ne : δ * E * B - (C₂ - 1) ≠ 0 := by
    intro h0
    apply ht'
    rw [sub_eq_zero, eq_div_iff hB']
    linarith
  have h_inv : (δ * E - (C₂ - 1) / B)⁻¹ = B / (δ * E * B - (C₂ - 1)) := by
    field_simp [hB']
  rw [h_inv]
  field_simp [hB', hden_ne]
  ring

/-- **Case 5 zero particular solution (`eq08a`)**: when `C₀ = 0` and `C₁ = 2 * c₁`, `w ≡ 0` solves
the Riccati equation globally on `ℝ`. -/
theorem isRiccatiSol_case5_zero (C₂ : ℝ) :
    ODE.IsRiccatiSol (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ C₂ - 1) (fun _ ↦ 0) := by
  rw [ODE.isRiccatiSol_iff]
  intro t
  refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
  ring

/-- **Case 5 rational family (`eq08`)**: when `C₂ ≠ 1`, `C₀ = 0`, and `C₁ = 2 * c₁`, the family
`-(1 : ℝ) / ((C₂ - 1) * (t + δ))` solves the Riccati equation on `{t | t + δ ≠ 0}`. -/
theorem isRiccatiSolOn_case5_rational (C₂ δ : ℝ) (hC₂ : C₂ ≠ 1) :
    ODE.IsRiccatiSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ C₂ - 1)
      (fun t ↦ -(1 : ℝ) / ((C₂ - 1) * (t + δ))) {t : ℝ | t + δ ≠ 0} := by
  rw [ODE.isRiccatiSolOn_iff]
  intro t (ht : t + δ ≠ 0)
  have hA : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  have hden : (C₂ - 1) * (t + δ) ≠ 0 := mul_ne_zero hA ht
  have hlin : HasDerivAt (fun s : ℝ ↦ (C₂ - 1) * (s + δ)) (C₂ - 1) t := by
    simpa using (((hasDerivAt_id t).add_const δ).const_mul (C₂ - 1))
  have hinv : HasDerivAt (fun s : ℝ ↦ -(1 : ℝ) / ((C₂ - 1) * (s + δ)))
      (-(-(C₂ - 1) / ((C₂ - 1) * (t + δ)) ^ 2)) t :=
    ((hlin.inv hden).fun_neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [Pi.inv_apply]; ring)
  refine hinv.hasDerivWithinAt.congr_deriv ?_
  field_simp [hA, ht]
  ring

end FiveCases

/-! ### 4. Section 3 Bäcklund Transformation, Iterated Sequence, and Non-Vacuity Witness -/

section Backlund

/-- Derivative of the Möbius Bäcklund transformation `backlundTransform a b c A₁ A₂` with respect
to the Riccati variable `w` wherever `b * A₁ + a * A₂ + a * A₁ * w ≠ 0`. -/
theorem hasDerivAt_backlundTransform {a b c A₁ A₂ w : ℝ}
    (hden : b * A₁ + a * A₂ + a * A₁ * w ≠ 0) :
    HasDerivAt (backlundTransform a b c A₁ A₂)
      (a * (a * A₂ ^ 2 + b * A₁ * A₂ + c * A₁ ^ 2) /
        (b * A₁ + a * A₂ + a * A₁ * w) ^ 2) w := by
  have hfn : backlundTransform a b c A₁ A₂ =
      fun u ↦ (-c * A₁ + a * A₂ * u) / (b * A₁ + a * A₂ + a * A₁ * u) := by
    ext u
    exact backlundTransform_apply a b c A₁ A₂ u
  rw [hfn]
  have hnum : HasDerivAt (fun u : ℝ ↦ -c * A₁ + a * A₂ * u) (a * A₂) w := by
    simpa using ((hasDerivAt_id w).const_mul (a * A₂)).const_add (-c * A₁)
  have hden' : HasDerivAt (fun u : ℝ ↦ b * A₁ + a * A₂ + a * A₁ * u) (a * A₁) w := by
    simpa using ((hasDerivAt_id w).const_mul (a * A₁)).const_add (b * A₁ + a * A₂)
  refine (hnum.div hden' hden).congr_deriv ?_
  field_simp [hden]
  ring

/-- **Bäcklund invariance (`eq13`)**: if `w` solves the constant-coefficient Riccati equation on `S`
and `b * A₁ + a * A₂ + a * A₁ * w t ≠ 0` on `S`, then `t ↦ backlundTransform a b c A₁ A₂ (w t)`
solves the same Riccati equation on `S`. -/
theorem isRiccatiSolOn_backlundTransform
    {a b c C₀ C₁ C₂ c₁ m A₁ A₂ : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hm : m ≠ 1) (ha : a = (C₂ - 1) / (1 - m))
    (hb : b = (C₁ - 2 * c₁) / (1 - m)) (hc : c = C₀ / (1 - m))
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1) w S)
    (hden : ∀ t ∈ S, b * A₁ + a * A₂ + a * A₁ * w t ≠ 0) :
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (fun t ↦ backlundTransform a b c A₁ A₂ (w t)) S := by
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  have ha' : C₂ - 1 = (1 - m) * a := by rw [ha, mul_div_cancel₀ _ hm1]
  have hb' : C₁ - 2 * c₁ = (1 - m) * b := by rw [hb, mul_div_cancel₀ _ hm1]
  have hc' : C₀ = (1 - m) * c := by rw [hc, mul_div_cancel₀ _ hm1]
  rw [ODE.isRiccatiSolOn_iff]
  intro t ht
  have hwt := (ODE.isRiccatiSolOn_iff.mp hw) t ht
  have hbt := hasDerivAt_backlundTransform (a := a) (b := b) (c := c) (A₁ := A₁) (A₂ := A₂)
    (hden t ht)
  refine (hbt.comp_hasDerivWithinAt t hwt).congr_deriv ?_
  rw [backlundTransform_apply, ha', hb', hc']
  field_simp [hden t ht]
  ring

/-- Lifted **Riccati–Bernoulli Bäcklund invariance (`eq13`)**: if `ζ` solves
`IsRiccatiBernoulliSolOn` on `S`, the Bäcklund denominator is nonvanishing on `S`, and
`wₙ(t) = backlundTransform ... > 0` on `S`, then `ζₙ(t) = wₙ(t)^(1/(1-m))` solves
`IsRiccatiBernoulliSolOn` on `S`. -/
theorem isRiccatiBernoulliSolOn_backlundTransform
    {a b c C₀ C₁ C₂ c₁ m A₁ A₂ : ℝ} {ζ : ℝ → ℝ} {S : Set ℝ}
    (hm : m ≠ 1) (ha : a = (C₂ - 1) / (1 - m))
    (hb : b = (C₁ - 2 * c₁) / (1 - m)) (hc : c = C₀ / (1 - m))
    (hζ : IsRiccatiBernoulliSolOn a b c m ζ S)
    (hden : ∀ t ∈ S, b * A₁ + a * A₂ + a * A₁ * (ζ t) ^ (1 - m) ≠ 0)
    (hpos : ∀ t ∈ S, 0 < backlundTransform a b c A₁ A₂ ((ζ t) ^ (1 - m))) :
    IsRiccatiBernoulliSolOn a b c m
      (fun t ↦ (backlundTransform a b c A₁ A₂ ((ζ t) ^ (1 - m))) ^ (1 / (1 - m))) S := by
  have hζ_pos : ∀ t ∈ S, 0 < ζ t := fun t ht ↦ (isRiccatiBernoulliSolOn_iff.mp hζ t ht).1
  have hw := (isRiccatiBernoulliSolOn_iff_isRiccatiSolOn hm ha hb hc hζ_pos).mp hζ
  have hwₙ := isRiccatiSolOn_backlundTransform hm ha hb hc hw hden
  exact (isRiccatiBernoulliSolOn_of_isRiccatiSolOn_pos hm ha hb hc hwₙ hpos).2

/-- Iterated Bäcklund sequence `wₙ` generated from seed `w₀` and parameter sequences `A₁, A₂`. -/
noncomputable def backlundSeq (a b c : ℝ) (A₁ A₂ : ℕ → ℝ) (w₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => w₀
  | n + 1 => fun t ↦ backlundTransform a b c (A₁ n) (A₂ n) (backlundSeq a b c A₁ A₂ w₀ n t)

/-- Base evaluation formula for `backlundSeq`. -/
@[simp, grind =]
theorem backlundSeq_zero_apply (a b c : ℝ) (A₁ A₂ : ℕ → ℝ) (w₀ : ℝ → ℝ) (t : ℝ) :
    backlundSeq a b c A₁ A₂ w₀ 0 t = w₀ t := by rfl

/-- Step evaluation formula for `backlundSeq`. -/
@[simp, grind =]
theorem backlundSeq_succ_apply (a b c : ℝ) (A₁ A₂ : ℕ → ℝ) (w₀ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    backlundSeq a b c A₁ A₂ w₀ (n + 1) t =
      backlundTransform a b c (A₁ n) (A₂ n) (backlundSeq a b c A₁ A₂ w₀ n t) := by rfl

/-- Every iterate `backlundSeq a b c A₁ A₂ w₀ n` solves the constant-coefficient Riccati equation
on `S` provided all intermediate Bäcklund denominators up to step `n` are nonvanishing on `S`. -/
theorem isRiccatiSolOn_backlundSeq
    {a b c C₀ C₁ C₂ c₁ m : ℝ} {A₁ A₂ : ℕ → ℝ} {w₀ : ℝ → ℝ} {S : Set ℝ}
    (hm : m ≠ 1) (ha : a = (C₂ - 1) / (1 - m))
    (hb : b = (C₁ - 2 * c₁) / (1 - m)) (hc : c = C₀ / (1 - m))
    (hw₀ : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1) w₀ S)
    (n : ℕ)
    (hden : ∀ k < n, ∀ t ∈ S,
      b * A₁ k + a * A₂ k + a * A₁ k * backlundSeq a b c A₁ A₂ w₀ k t ≠ 0) :
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1)
      (backlundSeq a b c A₁ A₂ w₀ n) S := by
  induction n with
  | zero => exact hw₀
  | succ k ih =>
    have hprev := ih fun j hj ↦ hden j (Nat.lt_succ_of_lt hj)
    have hstep := isRiccatiSolOn_backlundTransform hm ha hb hc hprev
      (hden k (Nat.lt_succ_self k))
    exact hstep.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun t _ ↦ (backlundSeq_succ_apply a b c A₁ A₂ w₀ k t).symm)

/-- Extended commutative factorization solutions (`eq14`): every Bäcklund iterate
`backlundSeq a b c A₁ A₂ w₀ n` produces solutions of `IsExtendedFactoredODEOn` (`eq01`) via the
first-order factor ODE `[D - φ₁(x) - a₁] x = x * wₙ`. -/
theorem isExtendedFactoredODEOn_of_backlundSeq
    {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ c₁ a b c m : ℝ} {A₁ A₂ : ℕ → ℝ}
    {w₀ x : ℝ → ℝ} {S : Set ℝ}
    (hc₁ : 2 * c₁ = a₁ + b₁) (hm : m ≠ 1)
    (ha : a = (C₂ - 1) / (1 - m)) (hb : b = (C₁ - 2 * c₁) / (1 - m))
    (hc : c = C₀ / (1 - m))
    (hw₀ : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1) w₀ S)
    (n : ℕ)
    (hden : ∀ k < n, ∀ t ∈ S,
      b * A₁ k + a * A₂ k + a * A₁ k * backlundSeq a b c A₁ A₂ w₀ k t ≠ 0)
    (hx : ∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivWithinAt x ((φ₁ (x t) + a₁ + backlundSeq a b c A₁ A₂ w₀ n t) * x t) S t) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x :=
  isExtendedFactoredODEOn_of_isRiccatiSolOn hc₁
    (isRiccatiSolOn_backlundSeq hm ha hb hc hw₀ n hden) hx

/-- **Injectivity of the Möbius Bäcklund transformation**: whenever `C₂ ≠ 1`, `m ≠ 1`, and the
quadratic determinant `(C₂ - 1) * A₂ ^ 2 + (C₁ - 2 * c₁) * A₁ * A₂ + C₀ * A₁ ^ 2 ≠ 0`,
`backlundTransform a b c A₁ A₂` is injective on `{w | b * A₁ + a * A₂ + a * A₁ * w ≠ 0}`. -/
theorem backlundTransform_injOn
    {a b c C₀ C₁ C₂ c₁ m A₁ A₂ : ℝ}
    (hC₂ : C₂ ≠ 1) (hm : m ≠ 1) (ha : a = (C₂ - 1) / (1 - m))
    (hb : b = (C₁ - 2 * c₁) / (1 - m)) (hc : c = C₀ / (1 - m))
    (hdet : (C₂ - 1) * A₂ ^ 2 + (C₁ - 2 * c₁) * A₁ * A₂ + C₀ * A₁ ^ 2 ≠ 0) :
    Set.InjOn (backlundTransform a b c A₁ A₂)
      {w : ℝ | b * A₁ + a * A₂ + a * A₁ * w ≠ 0} := by
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  have ha_ne : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero (sub_ne_zero.mpr hC₂) hm1
  have hdet' : a * A₂ ^ 2 + b * A₁ * A₂ + c * A₁ ^ 2 ≠ 0 := by
    intro hzero
    apply hdet
    rw [ha, hb, hc] at hzero
    calc
      (C₂ - 1) * A₂ ^ 2 + (C₁ - 2 * c₁) * A₁ * A₂ + C₀ * A₁ ^ 2
          = (1 - m) * ((C₂ - 1) / (1 - m) * A₂ ^ 2 +
              (C₁ - 2 * c₁) / (1 - m) * A₁ * A₂ + C₀ / (1 - m) * A₁ ^ 2) := by
        field_simp [hm1]
      _ = 0 := by rw [hzero, mul_zero]
  intro w₁ hw₁ w₂ hw₂ heq
  change b * A₁ + a * A₂ + a * A₁ * w₁ ≠ 0 at hw₁
  change b * A₁ + a * A₂ + a * A₁ * w₂ ≠ 0 at hw₂
  rw [backlundTransform_apply, backlundTransform_apply, div_eq_div_iff hw₁ hw₂] at heq
  have hprod : a * (a * A₂ ^ 2 + b * A₁ * A₂ + c * A₁ ^ 2) * (w₁ - w₂) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hprod with hcoeff | hdiff
  · exfalso
    rcases mul_eq_zero.mp hcoeff with ha0 | hdet0
    · exact ha_ne ha0
    · exact hdet' hdet0
  · exact sub_eq_zero.mp hdiff

/-- Concrete non-vacuity witness for Cases 2 (`coth`) and Section 3 Bäcklund transformation:
for `C₀ = 1, C₁ = 0, C₂ = 0, c₁ = 0, m = 0` (`a = -1, b = 0, c = 1`) and `A₁ = -0.1, A₂ = 0.5`,
the seed `w₀(t) = cosh t / sinh t` and its Bäcklund image
`w₁(t) = backlundTransform (-1) 0 1 (-0.1) 0.5 (w₀ t)` are both strictly positive solutions of
`w' = 1 - w^2` on `Set.Ici (1 : ℝ)`, satisfy `w₁ t ≠ w₀ t` for every `t ≥ 1`, and
`backlundTransform` is injective on its regular domain. -/
theorem backlund_coth_witness :
    let w₀ : ℝ → ℝ := fun t ↦ Real.cosh t / Real.sinh t
    let w₁ : ℝ → ℝ := fun t ↦ backlundTransform (-1) 0 1 (-0.1) 0.5 (w₀ t)
    let S : Set ℝ := Set.Ici (1 : ℝ)
    ODE.IsRiccatiSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ -1) w₀ S ∧
      ODE.IsRiccatiSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ -1) w₁ S ∧
      (∀ t ∈ S, 0 < w₀ t ∧ 0 < w₁ t ∧ w₁ t ≠ w₀ t) ∧
      Set.InjOn (backlundTransform (-1) 0 1 (-0.1) 0.5)
        {w : ℝ | (0 : ℝ) * (-0.1) + (-1) * 0.5 + (-1) * (-0.1) * w ≠ 0} := by
  intro w₀ w₁ S
  have hcase2 := isRiccatiSolOn_case2_coth 1 0 0 0 0 (by norm_num) (by norm_num)
  have hsqrt4 : Real.sqrt ((0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * 1) = 2 := by
    rw [show (0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hw₀_eq : Set.EqOn
      (fun t : ℝ ↦ -(0 - 2 * (0 : ℝ)) / (2 * (0 - 1)) -
        Real.sqrt ((0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * 1) / (2 * (0 - 1)) *
          (Real.cosh (Real.sqrt ((0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * 1) / 2 * (t + 0)) /
            Real.sinh (Real.sqrt ((0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * 1) / 2 * (t + 0))))
      w₀ S := by
    intro t _
    dsimp [w₀]
    rw [hsqrt4]
    norm_num
  have hw₀_raw : ODE.IsRiccatiSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0 - 2 * 0) (fun _ ↦ 0 - 1)
      w₀ S := by
    have hsub : S ⊆ {t : ℝ | t + 0 ≠ 0} := fun t ht ↦ by
      have ht1 : (1 : ℝ) ≤ t := ht
      exact (by linarith : 0 < t + 0).ne'
    exact (hcase2.mono hsub).congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw₀_eq
  have hw₀_riccati : ODE.IsRiccatiSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ -1) w₀ S :=
    hw₀_raw.congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ rfl)
  have hw₀_bounds : ∀ t ∈ S, 1 < w₀ t ∧ w₀ t < 5 := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexpt : (2 : ℝ) < Real.exp t := lt_of_lt_of_le hexp1 (Real.exp_le_exp.mpr ht1)
    have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr (by linarith)
    have hcosh_gt : Real.sinh t < Real.cosh t := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have hexp_neg : 0 < Real.exp (-t) := Real.exp_pos (-t)
      linarith
    have hw₀_gt : 1 < w₀ t := (one_lt_div hsinh_pos).mpr hcosh_gt
    have hw₀_lt : w₀ t < 5 := by
      dsimp [w₀]
      rw [div_lt_iff₀ hsinh_pos, Real.cosh_eq, Real.sinh_eq]
      have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hexp_neg_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have hexp_neg_lt : 2 * Real.exp (-t) < 1 := by nlinarith
      linarith
    exact ⟨hw₀_gt, hw₀_lt⟩
  have hden : ∀ t ∈ S, (0 : ℝ) * (-0.1) + (-1) * 0.5 + (-1) * (-0.1) * w₀ t ≠ 0 := by
    intro t ht
    linarith [(hw₀_bounds t ht).2]
  have hw₁_raw := isRiccatiSolOn_backlundTransform (a := -1) (b := 0) (c := 1)
    (C₀ := 1) (C₁ := 0) (C₂ := 0) (c₁ := 0) (m := 0) (A₁ := -0.1) (A₂ := 0.5)
    zero_ne_one (by norm_num) (by norm_num) (by norm_num) hw₀_raw hden
  have hw₁_riccati : ODE.IsRiccatiSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ -1) w₁ S :=
    hw₁_raw.congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ rfl)
  have hinj := backlundTransform_injOn (a := -1) (b := 0) (c := 1)
    (C₀ := 1) (C₁ := 0) (C₂ := 0) (c₁ := 0) (m := 0) (A₁ := -0.1) (A₂ := 0.5)
    (by norm_num) zero_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hw₀_riccati, hw₁_riccati, fun t ht ↦ ?_, hinj⟩
  obtain ⟨hgt, hlt⟩ := hw₀_bounds t ht
  have hw₀_pos : 0 < w₀ t := by linarith
  have hnum_neg : -1 * (-0.1 : ℝ) + -1 * 0.5 * w₀ t < 0 := by linarith
  have hden_neg : (0 : ℝ) * (-0.1) + -1 * 0.5 + -1 * (-0.1) * w₀ t < 0 := by linarith
  have hw₁_pos : 0 < w₁ t := by
    dsimp [w₁]
    rw [backlundTransform_apply]
    exact div_pos_of_neg_of_neg hnum_neg hden_neg
  have hne : w₁ t ≠ w₀ t := by
    intro heq
    dsimp [w₁] at heq
    rw [backlundTransform_apply, div_eq_iff (hden t ht)] at heq
    nlinarith [heq, hgt]
  exact ⟨hw₀_pos, hw₁_pos, hne⟩

end Backlund

end Papers.arxiv_2609_06932
