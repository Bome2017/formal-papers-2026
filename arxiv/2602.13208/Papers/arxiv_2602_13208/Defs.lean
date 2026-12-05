module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuRight
public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuResolvent
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fundamental Fractional Definitions and Monkeypox Model Formulation

Formalizes the foundational fractional-calculus solution predicates, compiled-source Section 2
errata witnesses, and the eight-compartment human–rodent monkeypox transmission model under
standard Lean axioms:

1. **Section 2 fractional definitions, errata counterexamples, and local stability**:
   connects the canonical `PaperLib` Mittag-Leffler, Riemann–Liouville, Atangana–Baleanu (AB)
   integral, and Atangana–Baleanu–Caputo (ABC) derivative operators to the compiled-source
   display formulas, establishes explicit counterexamples and repaired identities for the two
   Section 2 display-formula typos, and defines global AB Volterra solutions, global classical ABC
   solutions, and local asymptotic stability on `EuclideanSpace ℝ (Fin 8)`.
2. **Section 3 monkeypox compartmental model and admissible controls**:
   defines the 15-parameter rate structure `MonkeypoxRates` (together with the benchmark parameter
   set `section7Rates`), the 8-compartment state vector constructors and continuous linear
   projections on `EuclideanSpace ℝ (Fin 8)`, fractional integral/derivative projection
   commutation lemmas, the auxiliary decay constants `k1`–`k5`, the uncontrolled integer-order
   drift and controlled fractional-order drift, the total human and rodent population balance
   identities, the ODE/ABC/Volterra solution predicates, and `admissibleControls`.

## Main declarations

- `Papers.«arxiv-2602.13208».literalEq9aABIntegral`,
  `Papers.«arxiv-2602.13208».literalEq9aABIntegral_abcDeriv_const_ne`,
  `Papers.«arxiv-2602.13208».abIntegral_abcDeriv_const_eq_sub`,
  `Papers.«arxiv-2602.13208».laplace_abcDeriv_erratum_counterexample`:
  compiled-source Section 2 errata counterexamples and sharp repaired identities.
- `Papers.«arxiv-2602.13208».IsGlobalABVolterraSolution`,
  `Papers.«arxiv-2602.13208».IsGlobalABCSolution`,
  `Papers.«arxiv-2602.13208».IsGlobalABCSolution.toABVolterra`,
  `Papers.«arxiv-2602.13208».IsLocallyAsymptoticallyStableABC`:
  autonomous ABC/Volterra solution predicates and local asymptotic stability.
- `Papers.«arxiv-2602.13208».MonkeypoxRates`, `Papers.«arxiv-2602.13208».section7Rates`,
  `Papers.«arxiv-2602.13208».mkCompartments`, `Papers.«arxiv-2602.13208».totalHuman`,
  `Papers.«arxiv-2602.13208».totalRodent`, `Papers.«arxiv-2602.13208».section7InitialPoint`:
  model parameters, compartmental projections, fractional commutation lemmas, and benchmark data.
- `Papers.«arxiv-2602.13208».k1`–`Papers.«arxiv-2602.13208».k5`,
  `Papers.«arxiv-2602.13208».uncontrolledDrift`, `Papers.«arxiv-2602.13208».controlledDrift`,
  `Papers.«arxiv-2602.13208».totalHuman_controlledDrift`,
  `Papers.«arxiv-2602.13208».totalRodent_controlledDrift`,
  `Papers.«arxiv-2602.13208».controlledDrift_one_zero`:
  auxiliary decay rates, integer-order and fractional controlled vector fields, and population sum
  identities.
- `Papers.«arxiv-2602.13208».IsUncontrolledODESolution`,
  `Papers.«arxiv-2602.13208».IsControlledABCSolution`,
  `Papers.«arxiv-2602.13208».IsControlledABCSolutionOnIoo`,
  `Papers.«arxiv-2602.13208».IsControlledABVolterraSolution`,
  `Papers.«arxiv-2602.13208».admissibleControls`:
  compartmental solution predicates and admissible control set.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`:
  - Section 2 (`\label{sec:2}`, lines 180–251): `\label{eq7}`, `\label{eq8}` (lines 191–195),
    `\label{eq1}` (lines 206–208), `\label{eq9a}` (lines 215–216), `\label{eq5}`, `\label{eq6}`
    (lines 224–229), `\label{eq9}` (lines 237–240), and Definition 6 (lines 244–250).
  - Section 3 (`\label{sec:3}`, lines 254–377) and auxiliary/benchmark constants: rate constants
    (lines 264–277, 1790–1794), compartments and initial data `\label{eq12}` (lines 259–263,
    367–369, 1794–1796), decay constants `\label{eq29}` (lines 1199–1203), integer-order system
    `\label{eq10}` (lines 281–307), fractional controlled system `\label{eq11}`, `\label{eq15a}`,
    `\label{eq17}`, `\label{eq18}` (lines 329–364, 460–462, 523–525, 570–631), and admissible
    controls `\label{eq32}` (lines 372–376).

## Formalization notes

- In Section 2 (`\label{eq9a}`, line 215), the printed display writes
  $\frac{1 - \alpha}{B(\alpha)} + \frac{\alpha}{B(\alpha)} {}^{RL}I_{0+}^\alpha f(t)$, omitting
  $f(t)$ on the first term (restored in `\label{eq17}`, lines 571–594); see
  `literalEq9aABIntegral_abcDeriv_const_ne` and `abIntegral_abcDeriv_const_eq_sub`.
- In Section 2 (`\label{eq9}`, line 239), the printed Laplace transform writes $-s^\alpha f(0)$ in
  place of $-s^{\alpha - 1} f(0)$ (restored on line 476); see
  `laplace_abcDeriv_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Fundamental Fractional Definitions, Errata Witnesses, and Local Stability -/

/-- Literal affine expression printed in the unamended display for the left-sided
Atangana–Baleanu fractional integral omitting the leading factor $f(t)$. -/
noncomputable def literalEq9aABIntegral (α B : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - α) / B + (α / B) * MeasureTheory.riemannLiouvilleIntegral α 0 f t

/-- Function-level unfolding of `literalEq9aABIntegral`. -/
theorem literalEq9aABIntegral_def (α B : ℝ) (f : ℝ → ℝ) :
    literalEq9aABIntegral α B f =
      fun t ↦ (1 - α) / B + (α / B) * MeasureTheory.riemannLiouvilleIntegral α 0 f t := by rfl

/-- Pointwise evaluation of `literalEq9aABIntegral`. -/
@[simp] theorem literalEq9aABIntegral_apply (α B : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    literalEq9aABIntegral α B f t =
      (1 - α) / B + (α / B) * MeasureTheory.riemannLiouvilleIntegral α 0 f t := by rfl

/-- Counterexample showing that `literalEq9aABIntegral` fails the Volterra right-inverse identity
on the constant function $f \equiv 1$ whenever $\alpha < 1$ and $B \ne 0$. -/
theorem literalEq9aABIntegral_abcDeriv_const_ne {α B : ℝ} (hα1 : α < 1) (hB : B ≠ 0) (t : ℝ) :
    literalEq9aABIntegral α B (MeasureTheory.abcDeriv α B 0 (fun _ : ℝ ↦ (1 : ℝ))) t ≠
      (1 : ℝ) - (1 : ℝ) := by
  have habc : MeasureTheory.abcDeriv α B 0 (fun _ : ℝ ↦ (1 : ℝ)) = 0 :=
    funext fun s ↦ MeasureTheory.abcDeriv_const α B 0 (1 : ℝ) s
  rw [literalEq9aABIntegral_apply, habc, MeasureTheory.riemannLiouvilleIntegral_zero, mul_zero,
    add_zero, sub_self]
  exact div_ne_zero (sub_pos.mpr hα1).ne' hB

/-- Sharp comparison on $t \ge 0$ between the canonical `MeasureTheory.abIntegral` (which
recovers $f(t) - f(0) = 0$ on $f \equiv 1$) and `literalEq9aABIntegral` (which is nonzero). -/
theorem abIntegral_abcDeriv_const_eq_sub {α B t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0)
    (ht : 0 ≤ t) :
    MeasureTheory.abIntegral α B 0 (MeasureTheory.abcDeriv α B 0 (fun _ : ℝ ↦ (1 : ℝ))) t =
        (1 : ℝ) - (1 : ℝ) ∧
      literalEq9aABIntegral α B (MeasureTheory.abcDeriv α B 0 (fun _ : ℝ ↦ (1 : ℝ))) t ≠
        (1 : ℝ) - (1 : ℝ) := by
  refine ⟨?_, literalEq9aABIntegral_abcDeriv_const_ne hα1 hB t⟩
  exact MeasureTheory.abIntegral_abcDeriv (b := t) hα0 hα1 hB continuousOn_const
    (fun _ _ ↦ differentiableAt_const (1 : ℝ))
    (by simp only [deriv_const']; exact continuousOn_const) ⟨ht, le_rfl⟩

/-- Counterexample and sharp repair for the unilateral real Laplace transform of the ABC Caputo
derivative at $\alpha = 1/2$, $B = 1$, $s = 2$, and $f \equiv 1$: all standing hypotheses of
`LaplaceTransform.realLaplaceTransform_abcDeriv` hold and give the repaired $-s^{\alpha - 1} f(0)$
identity, whereas the literal $-s^\alpha f(0)$ expression is unequal. -/
theorem laplace_abcDeriv_erratum_counterexample :
    (LaplaceTransform.realLaplaceTransform
        (MeasureTheory.abcDeriv (1 / 2) 1 0 (fun _ : ℝ ↦ (1 : ℝ))) 2 =
      (1 / (1 - (1 / 2 : ℝ))) *
        ((2 : ℝ) ^ (1 / 2 : ℝ) *
          LaplaceTransform.realLaplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) 2 -
          (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * 1) /
        ((2 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 - 1 / 2))) ∧
    (LaplaceTransform.realLaplaceTransform
        (MeasureTheory.abcDeriv (1 / 2) 1 0 (fun _ : ℝ ↦ (1 : ℝ))) 2 ≠
      (1 / (1 - (1 / 2 : ℝ))) *
        ((2 : ℝ) ^ (1 / 2 : ℝ) *
          LaplaceTransform.realLaplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) 2 -
          (2 : ℝ) ^ (1 / 2 : ℝ) * 1) /
        ((2 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 - 1 / 2))) := by
  refine ⟨?_, Real.not_eq_naive_laplace_abcDeriv⟩
  have hdom : (1 / 2 : ℝ) / (1 - 1 / 2) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (1 / 2 : ℝ) / (1 - 1 / 2) = (1 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    rw [h1]; exact Real.rpow_lt_rpow zero_le_one one_lt_two (by norm_num)
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) * (1 : ℝ)) (Ioi 0) := by
    simpa only [mul_one, neg_mul] using integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
  have hdint : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) * deriv (fun _ : ℝ ↦ (1 : ℝ)) t)
      (Ioi 0) := by simp [deriv_const]
  have htop : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t) * (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  exact LaplaceTransform.realLaplaceTransform_abcDeriv (by norm_num) (by norm_num) two_pos hdom
    continuousOn_const (fun _ _ ↦ differentiableAt_const (1 : ℝ)) hint hdint htop

/-- Global continuous solution on $[0, \infty)$ of the autonomous Atangana–Baleanu Volterra
integral equation $x(t) = x_0 + \prescript{\mathrm{AB}}{0}I^\alpha(F \circ x)(t)$ in
`EuclideanSpace ℝ (Fin 8)`. -/
def IsGlobalABVolterraSolution (α B : ℝ)
    (F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ ∀ t ≥ 0, x t = x₀ + MeasureTheory.abIntegral α B 0 (F ∘ x) t

/-- Unapplied definitional equality for `IsGlobalABVolterraSolution`. -/
theorem isGlobalABVolterraSolution_def (α B : ℝ)
    (F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsGlobalABVolterraSolution α B F x₀ x =
      (ContinuousOn x (Set.Ici 0) ∧
        ∀ t ≥ 0, x t = x₀ + MeasureTheory.abIntegral α B 0 (F ∘ x) t) := by rfl

/-- Unfolding equivalence for `IsGlobalABVolterraSolution`. -/
@[simp] theorem isGlobalABVolterraSolution_iff {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)} :
    IsGlobalABVolterraSolution α B F x₀ x ↔
      ContinuousOn x (Set.Ici 0) ∧
        ∀ t ≥ 0, x t = x₀ + MeasureTheory.abIntegral α B 0 (F ∘ x) t := by rfl

/-- Global classical $C^1$ solution on $[0, \infty)$ of the autonomous ABC fractional system
$(\prescript{\mathrm{ABC}}{0}D^\alpha x)(t) = F(x(t))$ in `EuclideanSpace ℝ (Fin 8)`. -/
def IsGlobalABCSolution (α B : ℝ) (F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (x : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ (∀ t > 0, DifferentiableAt ℝ x t) ∧
    ContinuousOn (deriv x) (Set.Ici 0) ∧ ∀ t ≥ 0, MeasureTheory.abcDeriv α B 0 x t = F (x t)

/-- Unapplied definitional equality for `IsGlobalABCSolution`. -/
theorem isGlobalABCSolution_def (α B : ℝ)
    (F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsGlobalABCSolution α B F x =
      (ContinuousOn x (Set.Ici 0) ∧ (∀ t > 0, DifferentiableAt ℝ x t) ∧
        ContinuousOn (deriv x) (Set.Ici 0) ∧
        ∀ t ≥ 0, MeasureTheory.abcDeriv α B 0 x t = F (x t)) := by rfl

/-- Unfolding equivalence for `IsGlobalABCSolution`. -/
@[simp] theorem isGlobalABCSolution_iff {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} :
    IsGlobalABCSolution α B F x ↔
      ContinuousOn x (Set.Ici 0) ∧ (∀ t > 0, DifferentiableAt ℝ x t) ∧
        ContinuousOn (deriv x) (Set.Ici 0) ∧
        ∀ t ≥ 0, MeasureTheory.abcDeriv α B 0 x t = F (x t) := by rfl

/-- Every global classical ABC solution on $[0, \infty)$ satisfies the associated global AB
Volterra integral equation with offset $x(0)$ when $0 < \alpha < 1$ and $B \ne 0$. -/
theorem IsGlobalABCSolution.toABVolterra {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (h : IsGlobalABCSolution α B F x) (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) :
    IsGlobalABVolterraSolution α B F (x 0) x := by
  rw [isGlobalABCSolution_iff] at h
  rcases h with ⟨hx_cont, hx_diff, hx_deriv, hx_eq⟩
  rw [isGlobalABVolterraSolution_iff]
  refine ⟨hx_cont, fun t ht ↦ ?_⟩
  have hinv := MeasureTheory.abIntegral_abcDeriv (b := t) hα0 hα1 hB
    (hx_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_diff s hs.1)
    (hx_deriv.mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩
  have hab_congr : MeasureTheory.abIntegral α B 0 (MeasureTheory.abcDeriv α B 0 x) t =
      MeasureTheory.abIntegral α B 0 (F ∘ x) t := by
    rw [MeasureTheory.abIntegral_def, MeasureTheory.abIntegral_def, hx_eq t ht]
    congr 2; exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ hx_eq s hs.1.le
  rw [hab_congr] at hinv; exact eq_add_of_sub_eq' hinv.symm

/-- Local asymptotic stability of an equilibrium $x^*$ for the autonomous ABC fractional system
$(\prescript{\mathrm{ABC}}{0}D^\alpha x)(t) = F(x(t))$ on `EuclideanSpace ℝ (Fin 8)` in its
Volterra formulation: $F(x^*) = 0$, Lyapunov stability with global forward Volterra existence for
nearby data, and asymptotic convergence $\|x(t) - x^*\| \to 0$ as $t \to \infty$ for all bounded
nearby trajectories. -/
def IsLocallyAsymptoticallyStableABC (α B : ℝ)
    (F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (xStar : EuclideanSpace ℝ (Fin 8)) : Prop :=
  F xStar = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin 8), ‖x₀ - xStar‖ < δ →
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
        IsGlobalABVolterraSolution α B F x₀ x ∧ ∀ t ≥ 0, ‖x t - xStar‖ < ε) ∧
    (∃ r₀ > 0, ∃ δ₀ > 0,
      (∀ x₀ : EuclideanSpace ℝ (Fin 8), ‖x₀ - xStar‖ < δ₀ →
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
          IsGlobalABVolterraSolution α B F x₀ x ∧ (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) ∧
            Filter.Tendsto (fun t ↦ ‖x t - xStar‖) Filter.atTop (nhds 0)) ∧
      (∀ x₀ x, ‖x₀ - xStar‖ < δ₀ → IsGlobalABVolterraSolution α B F x₀ x →
        (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) →
        Filter.Tendsto (fun t ↦ ‖x t - xStar‖) Filter.atTop (nhds 0)))

/-- Unapplied definitional equality for `IsLocallyAsymptoticallyStableABC`. -/
theorem isLocallyAsymptoticallyStableABC_def (α B : ℝ)
    (F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (xStar : EuclideanSpace ℝ (Fin 8)) :
    IsLocallyAsymptoticallyStableABC α B F xStar =
      (F xStar = 0 ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin 8), ‖x₀ - xStar‖ < δ →
          ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
            IsGlobalABVolterraSolution α B F x₀ x ∧ ∀ t ≥ 0, ‖x t - xStar‖ < ε) ∧
        (∃ r₀ > 0, ∃ δ₀ > 0,
          (∀ x₀ : EuclideanSpace ℝ (Fin 8), ‖x₀ - xStar‖ < δ₀ →
            ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
              IsGlobalABVolterraSolution α B F x₀ x ∧ (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) ∧
                Filter.Tendsto (fun t ↦ ‖x t - xStar‖) Filter.atTop (nhds 0)) ∧
          (∀ x₀ x, ‖x₀ - xStar‖ < δ₀ → IsGlobalABVolterraSolution α B F x₀ x →
            (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) →
            Filter.Tendsto (fun t ↦ ‖x t - xStar‖) Filter.atTop (nhds 0)))) := by rfl

/-- Unfolding equivalence for `IsLocallyAsymptoticallyStableABC`. -/
@[simp] theorem isLocallyAsymptoticallyStableABC_iff {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {xStar : EuclideanSpace ℝ (Fin 8)} :
    IsLocallyAsymptoticallyStableABC α B F xStar ↔
      F xStar = 0 ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin 8), ‖x₀ - xStar‖ < δ →
          ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
            IsGlobalABVolterraSolution α B F x₀ x ∧ ∀ t ≥ 0, ‖x t - xStar‖ < ε) ∧
        (∃ r₀ > 0, ∃ δ₀ > 0,
          (∀ x₀ : EuclideanSpace ℝ (Fin 8), ‖x₀ - xStar‖ < δ₀ →
            ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
              IsGlobalABVolterraSolution α B F x₀ x ∧ (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) ∧
                Filter.Tendsto (fun t ↦ ‖x t - xStar‖) Filter.atTop (nhds 0)) ∧
          (∀ x₀ x, ‖x₀ - xStar‖ < δ₀ → IsGlobalABVolterraSolution α B F x₀ x →
            (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) →
            Filter.Tendsto (fun t ↦ ‖x t - xStar‖) Filter.atTop (nhds 0))) := by rfl

/-! ### Part 2: Monkeypox Epidemiological Rate Constants and Benchmark Parameters -/

/-- Epidemiological recruitment, transmission, progression, recovery, and mortality rate constants
for the eight-compartment human–rodent monkeypox transmission dynamics. -/
@[ext]
structure MonkeypoxRates where
  /-- Human recruitment rate $\theta_h$. -/ θh : ℝ
  /-- Rodent recruitment rate $\theta_r$. -/ θr : ℝ
  /-- Rodent-to-human transmission rate $\beta_1$. -/ β1 : ℝ
  /-- Human-to-human transmission rate $\beta_2$. -/ β2 : ℝ
  /-- Rodent-to-rodent transmission rate $\beta_3$. -/ β3 : ℝ
  /-- Progression rate from exposed to infected humans $\alpha_1$. -/ α1 : ℝ
  /-- Progression rate from exposed to isolated humans $\alpha_2$. -/ α2 : ℝ
  /-- Progression rate from exposed to infected rodents $\alpha_3$. -/ α3 : ℝ
  /-- Return rate from isolated to susceptible humans $\varphi$. -/ φ : ℝ
  /-- Recovery rate from isolated humans $\tau$. -/ τ : ℝ
  /-- Recovery rate from infected humans $\gamma$. -/ γ : ℝ
  /-- Human natural mortality rate $\mu_h$. -/ μh : ℝ
  /-- Rodent natural mortality rate $\mu_r$. -/ μr : ℝ
  /-- Human disease-induced mortality rate $\delta_h$. -/ δh : ℝ
  /-- Rodent disease-induced mortality rate $\delta_r$. -/ δr : ℝ

/-- Strict positivity of all 15 rate constants in `MonkeypoxRates`. -/
def MonkeypoxRates.IsPositive (p : MonkeypoxRates) : Prop :=
  0 < p.θh ∧ 0 < p.θr ∧ 0 < p.β1 ∧ 0 < p.β2 ∧ 0 < p.β3 ∧ 0 < p.α1 ∧ 0 < p.α2 ∧ 0 < p.α3 ∧
    0 < p.φ ∧ 0 < p.τ ∧ 0 < p.γ ∧ 0 < p.μh ∧ 0 < p.μr ∧ 0 < p.δh ∧ 0 < p.δr

/-- Unapplied definitional equality for `MonkeypoxRates.IsPositive`. -/
theorem MonkeypoxRates.isPositive_def (p : MonkeypoxRates) :
    p.IsPositive = (0 < p.θh ∧ 0 < p.θr ∧ 0 < p.β1 ∧ 0 < p.β2 ∧ 0 < p.β3 ∧ 0 < p.α1 ∧
      0 < p.α2 ∧ 0 < p.α3 ∧ 0 < p.φ ∧ 0 < p.τ ∧ 0 < p.γ ∧ 0 < p.μh ∧ 0 < p.μr ∧
      0 < p.δh ∧ 0 < p.δr) := by rfl

/-- Unfolding equivalence for `MonkeypoxRates.IsPositive`. -/
@[simp] theorem MonkeypoxRates.isPositive_iff {p : MonkeypoxRates} :
    p.IsPositive ↔ 0 < p.θh ∧ 0 < p.θr ∧ 0 < p.β1 ∧ 0 < p.β2 ∧ 0 < p.β3 ∧ 0 < p.α1 ∧
      0 < p.α2 ∧ 0 < p.α3 ∧ 0 < p.φ ∧ 0 < p.τ ∧ 0 < p.γ ∧ 0 < p.μh ∧ 0 < p.μr ∧
      0 < p.δh ∧ 0 < p.δr := by rfl

/-- Nonnegativity of all 15 rate constants in `MonkeypoxRates`. -/
def MonkeypoxRates.IsNonneg (p : MonkeypoxRates) : Prop :=
  0 ≤ p.θh ∧ 0 ≤ p.θr ∧ 0 ≤ p.β1 ∧ 0 ≤ p.β2 ∧ 0 ≤ p.β3 ∧ 0 ≤ p.α1 ∧ 0 ≤ p.α2 ∧ 0 ≤ p.α3 ∧
    0 ≤ p.φ ∧ 0 ≤ p.τ ∧ 0 ≤ p.γ ∧ 0 ≤ p.μh ∧ 0 ≤ p.μr ∧ 0 ≤ p.δh ∧ 0 ≤ p.δr

/-- Unapplied definitional equality for `MonkeypoxRates.IsNonneg`. -/
theorem MonkeypoxRates.isNonneg_def (p : MonkeypoxRates) :
    p.IsNonneg = (0 ≤ p.θh ∧ 0 ≤ p.θr ∧ 0 ≤ p.β1 ∧ 0 ≤ p.β2 ∧ 0 ≤ p.β3 ∧ 0 ≤ p.α1 ∧
      0 ≤ p.α2 ∧ 0 ≤ p.α3 ∧ 0 ≤ p.φ ∧ 0 ≤ p.τ ∧ 0 ≤ p.γ ∧ 0 ≤ p.μh ∧ 0 ≤ p.μr ∧
      0 ≤ p.δh ∧ 0 ≤ p.δr) := by rfl

/-- Unfolding equivalence for `MonkeypoxRates.IsNonneg`. -/
@[simp] theorem MonkeypoxRates.isNonneg_iff {p : MonkeypoxRates} :
    p.IsNonneg ↔ 0 ≤ p.θh ∧ 0 ≤ p.θr ∧ 0 ≤ p.β1 ∧ 0 ≤ p.β2 ∧ 0 ≤ p.β3 ∧ 0 ≤ p.α1 ∧
      0 ≤ p.α2 ∧ 0 ≤ p.α3 ∧ 0 ≤ p.φ ∧ 0 ≤ p.τ ∧ 0 ≤ p.γ ∧ 0 ≤ p.μh ∧ 0 ≤ p.μr ∧
      0 ≤ p.δh ∧ 0 ≤ p.δr := by rfl

namespace MonkeypoxRates.IsPositive
variable {p : MonkeypoxRates}
/-- Positivity of $\theta_h$. -/ theorem θh_pos (h : p.IsPositive) : 0 < p.θh := h.1
/-- Positivity of $\theta_r$. -/ theorem θr_pos (h : p.IsPositive) : 0 < p.θr := h.2.1
/-- Positivity of $\beta_1$. -/ theorem β1_pos (h : p.IsPositive) : 0 < p.β1 := h.2.2.1
/-- Positivity of $\beta_2$. -/ theorem β2_pos (h : p.IsPositive) : 0 < p.β2 := h.2.2.2.1
/-- Positivity of $\beta_3$. -/ theorem β3_pos (h : p.IsPositive) : 0 < p.β3 := h.2.2.2.2.1
/-- Positivity of $\alpha_1$. -/ theorem α1_pos (h : p.IsPositive) : 0 < p.α1 := h.2.2.2.2.2.1
/-- Positivity of $\alpha_2$. -/ theorem α2_pos (h : p.IsPositive) : 0 < p.α2 := h.2.2.2.2.2.2.1
/-- Positivity of $\alpha_3$. -/ theorem α3_pos (h : p.IsPositive) : 0 < p.α3 := h.2.2.2.2.2.2.2.1
/-- Positivity of $\varphi$. -/ theorem φ_pos (h : p.IsPositive) : 0 < p.φ := h.2.2.2.2.2.2.2.2.1
/-- Positivity of $\tau$. -/ theorem τ_pos (h : p.IsPositive) : 0 < p.τ := h.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\gamma$. -/
theorem γ_pos (h : p.IsPositive) : 0 < p.γ := h.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\mu_h$. -/
theorem μh_pos (h : p.IsPositive) : 0 < p.μh := h.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\mu_r$. -/
theorem μr_pos (h : p.IsPositive) : 0 < p.μr := h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\delta_h$. -/
theorem δh_pos (h : p.IsPositive) : 0 < p.δh := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\delta_r$. -/
theorem δr_pos (h : p.IsPositive) : 0 < p.δr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
/-- Positivity of $\theta_h^\alpha$. -/
theorem θh_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.θh ^ α := Real.rpow_pos_of_pos h.θh_pos α
/-- Positivity of $\theta_r^\alpha$. -/
theorem θr_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.θr ^ α := Real.rpow_pos_of_pos h.θr_pos α
/-- Positivity of $\beta_1^\alpha$. -/
theorem β1_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.β1 ^ α := Real.rpow_pos_of_pos h.β1_pos α
/-- Positivity of $\beta_2^\alpha$. -/
theorem β2_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.β2 ^ α := Real.rpow_pos_of_pos h.β2_pos α
/-- Positivity of $\beta_3^\alpha$. -/
theorem β3_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.β3 ^ α := Real.rpow_pos_of_pos h.β3_pos α
/-- Positivity of $\alpha_1^\alpha$. -/
theorem α1_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.α1 ^ α := Real.rpow_pos_of_pos h.α1_pos α
/-- Positivity of $\alpha_2^\alpha$. -/
theorem α2_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.α2 ^ α := Real.rpow_pos_of_pos h.α2_pos α
/-- Positivity of $\alpha_3^\alpha$. -/
theorem α3_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.α3 ^ α := Real.rpow_pos_of_pos h.α3_pos α
/-- Positivity of $\varphi^\alpha$. -/
theorem φ_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.φ ^ α := Real.rpow_pos_of_pos h.φ_pos α
/-- Positivity of $\tau^\alpha$. -/
theorem τ_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.τ ^ α := Real.rpow_pos_of_pos h.τ_pos α
/-- Positivity of $\gamma^\alpha$. -/
theorem γ_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.γ ^ α := Real.rpow_pos_of_pos h.γ_pos α
/-- Positivity of $\mu_h^\alpha$. -/
theorem μh_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.μh ^ α := Real.rpow_pos_of_pos h.μh_pos α
/-- Positivity of $\mu_r^\alpha$. -/
theorem μr_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.μr ^ α := Real.rpow_pos_of_pos h.μr_pos α
/-- Positivity of $\delta_h^\alpha$. -/
theorem δh_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.δh ^ α := Real.rpow_pos_of_pos h.δh_pos α
/-- Positivity of $\delta_r^\alpha$. -/
theorem δr_rpow_pos (h : p.IsPositive) (α : ℝ) : 0 < p.δr ^ α := Real.rpow_pos_of_pos h.δr_pos α
/-- Strictly positive rates are nonnegative. -/
theorem isNonneg (h : p.IsPositive) : p.IsNonneg :=
  ⟨h.θh_pos.le, h.θr_pos.le, h.β1_pos.le, h.β2_pos.le, h.β3_pos.le,
    h.α1_pos.le, h.α2_pos.le, h.α3_pos.le, h.φ_pos.le, h.τ_pos.le,
    h.γ_pos.le, h.μh_pos.le, h.μr_pos.le, h.δh_pos.le, h.δr_pos.le⟩
end MonkeypoxRates.IsPositive

/-- Concrete epidemiological rate constants used in the numerical simulation study. -/
noncomputable def section7Rates : MonkeypoxRates :=
  { θh := 29 / 1000, θr := 2 / 10, β1 := 25 / 100000, β2 := 9, β3 := 6,
    α1 := 3 / 10, α2 := 2, α3 := 2 / 10, φ := 2, τ := 52 / 100, γ := 1 / 21,
    μh := 2 / 100, μr := 3 / 2, δh := 2 / 10, δr := 1 / 2 }

/-- Definitional unfolding of `section7Rates`. -/
theorem section7Rates_def :
    section7Rates =
      { θh := 29 / 1000, θr := 2 / 10, β1 := 25 / 100000, β2 := 9, β3 := 6,
        α1 := 3 / 10, α2 := 2, α3 := 2 / 10, φ := 2, τ := 52 / 100, γ := 1 / 21,
        μh := 2 / 100, μr := 3 / 2, δh := 2 / 10, δr := 1 / 2 } := by rfl

/-- Rate $\theta_h$. -/ @[simp] theorem section7Rates_θh : section7Rates.θh = 29 / 1000 := by rfl
/-- Rate $\theta_r$. -/ @[simp] theorem section7Rates_θr : section7Rates.θr = 2 / 10 := by rfl
/-- Rate $\beta_1$. -/ @[simp] theorem section7Rates_β1 : section7Rates.β1 = 25 / 100000 := by rfl
/-- Rate $\beta_2$. -/ @[simp] theorem section7Rates_β2 : section7Rates.β2 = 9 := by rfl
/-- Rate $\beta_3$. -/ @[simp] theorem section7Rates_β3 : section7Rates.β3 = 6 := by rfl
/-- Rate $\alpha_1$. -/ @[simp] theorem section7Rates_α1 : section7Rates.α1 = 3 / 10 := by rfl
/-- Rate $\alpha_2$. -/ @[simp] theorem section7Rates_α2 : section7Rates.α2 = 2 := by rfl
/-- Rate $\alpha_3$. -/ @[simp] theorem section7Rates_α3 : section7Rates.α3 = 2 / 10 := by rfl
/-- Rate $\varphi$. -/ @[simp] theorem section7Rates_φ : section7Rates.φ = 2 := by rfl
/-- Rate $\tau$. -/ @[simp] theorem section7Rates_τ : section7Rates.τ = 52 / 100 := by rfl
/-- Rate $\gamma$. -/ @[simp] theorem section7Rates_γ : section7Rates.γ = 1 / 21 := by rfl
/-- Rate $\mu_h$. -/ @[simp] theorem section7Rates_μh : section7Rates.μh = 2 / 100 := by rfl
/-- Rate $\mu_r$. -/ @[simp] theorem section7Rates_μr : section7Rates.μr = 3 / 2 := by rfl
/-- Rate $\delta_h$. -/ @[simp] theorem section7Rates_δh : section7Rates.δh = 2 / 10 := by rfl
/-- Rate $\delta_r$. -/ @[simp] theorem section7Rates_δr : section7Rates.δr = 1 / 2 := by rfl

/-- All 15 rate constants in `section7Rates` are strictly positive. -/
theorem section7Rates_isPositive : section7Rates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff]; norm_num

/-! ### Part 3: Eight-Compartment State Vector, Linear Projections, and Fractional Commutation -/

/-- Constructs an 8-compartment state vector
$(S_h, E_h, I_h, Q_h, R_h, S_r, E_r, I_r) \in \mathbb{R}^8$ in `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def mkCompartments (sh eh ih qh rh sr er ir : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![sh, eh, ih, qh, rh, sr, er, ir]

/-- Definitional equality for `mkCompartments`. -/
theorem mkCompartments_def (sh eh ih qh rh sr er ir : ℝ) :
    mkCompartments sh eh ih qh rh sr er ir =
      WithLp.toLp 2 ![sh, eh, ih, qh, rh, sr, er, ir] := by rfl

/-- Susceptible humans $S_h$. -/ def sh (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 0
/-- Exposed humans $E_h$. -/ def eh (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 1
/-- Infected humans $I_h$. -/ def ih (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 2
/-- Isolated humans $Q_h$. -/ def qh (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 3
/-- Recovered humans $R_h$. -/ def rh (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 4
/-- Susceptible rodents $S_r$. -/ def sr (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 5
/-- Exposed rodents $E_r$. -/ def er (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 6
/-- Infected rodents $I_r$. -/ def ir (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 7

/-- Unfolding of `sh`. -/ theorem sh_def : sh = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 0 := by rfl
/-- Unfolding of `eh`. -/ theorem eh_def : eh = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 1 := by rfl
/-- Unfolding of `ih`. -/ theorem ih_def : ih = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 2 := by rfl
/-- Unfolding of `qh`. -/ theorem qh_def : qh = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 3 := by rfl
/-- Unfolding of `rh`. -/ theorem rh_def : rh = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 4 := by rfl
/-- Unfolding of `sr`. -/ theorem sr_def : sr = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 5 := by rfl
/-- Unfolding of `er`. -/ theorem er_def : er = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 6 := by rfl
/-- Unfolding of `ir`. -/ theorem ir_def : ir = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 7 := by rfl

/-- Coordinate `sh`. -/ theorem sh_apply (x : EuclideanSpace ℝ (Fin 8)) : sh x = x 0 := by rfl
/-- Coordinate `eh`. -/ theorem eh_apply (x : EuclideanSpace ℝ (Fin 8)) : eh x = x 1 := by rfl
/-- Coordinate `ih`. -/ theorem ih_apply (x : EuclideanSpace ℝ (Fin 8)) : ih x = x 2 := by rfl
/-- Coordinate `qh`. -/ theorem qh_apply (x : EuclideanSpace ℝ (Fin 8)) : qh x = x 3 := by rfl
/-- Coordinate `rh`. -/ theorem rh_apply (x : EuclideanSpace ℝ (Fin 8)) : rh x = x 4 := by rfl
/-- Coordinate `sr`. -/ theorem sr_apply (x : EuclideanSpace ℝ (Fin 8)) : sr x = x 5 := by rfl
/-- Coordinate `er`. -/ theorem er_apply (x : EuclideanSpace ℝ (Fin 8)) : er x = x 6 := by rfl
/-- Coordinate `ir`. -/ theorem ir_apply (x : EuclideanSpace ℝ (Fin 8)) : ir x = x 7 := by rfl

/-- Coordinate extensionality on `EuclideanSpace ℝ (Fin 8)` via the eight named compartments. -/
theorem compartments_ext {x y : EuclideanSpace ℝ (Fin 8)}
    (hsh : sh x = sh y) (heh : eh x = eh y) (hih : ih x = ih y) (hqh : qh x = qh y)
    (hrh : rh x = rh y) (hsr : sr x = sr y) (her : er x = er y) (hir : ir x = ir y) : x = y := by
  ext i; fin_cases i
  exacts [hsh, heh, hih, hqh, hrh, hsr, her, hir]

/-- Reconstruction of any vector in `EuclideanSpace ℝ (Fin 8)` from its eight compartments. -/
@[simp] theorem mkCompartments_eta (x : EuclideanSpace ℝ (Fin 8)) :
    mkCompartments (sh x) (eh x) (ih x) (qh x) (rh x) (sr x) (er x) (ir x) = x := by
  ext i; fin_cases i <;> rfl

/-- `sh` of `mkCompartments`. -/
@[simp] theorem sh_mkCompartments (a b c d e f g h : ℝ) :
    sh (mkCompartments a b c d e f g h) = a := by rfl
/-- `eh` of `mkCompartments`. -/
@[simp] theorem eh_mkCompartments (a b c d e f g h : ℝ) :
    eh (mkCompartments a b c d e f g h) = b := by rfl
/-- `ih` of `mkCompartments`. -/
@[simp] theorem ih_mkCompartments (a b c d e f g h : ℝ) :
    ih (mkCompartments a b c d e f g h) = c := by rfl
/-- `qh` of `mkCompartments`. -/
@[simp] theorem qh_mkCompartments (a b c d e f g h : ℝ) :
    qh (mkCompartments a b c d e f g h) = d := by rfl
/-- `rh` of `mkCompartments`. -/
@[simp] theorem rh_mkCompartments (a b c d e f g h : ℝ) :
    rh (mkCompartments a b c d e f g h) = e := by rfl
/-- `sr` of `mkCompartments`. -/
@[simp] theorem sr_mkCompartments (a b c d e f g h : ℝ) :
    sr (mkCompartments a b c d e f g h) = f := by rfl
/-- `er` of `mkCompartments`. -/
@[simp] theorem er_mkCompartments (a b c d e f g h : ℝ) :
    er (mkCompartments a b c d e f g h) = g := by rfl
/-- `ir` of `mkCompartments`. -/
@[simp] theorem ir_mkCompartments (a b c d e f g h : ℝ) :
    ir (mkCompartments a b c d e f g h) = h := by rfl

/-- `sh` at `0`. -/ @[simp] theorem sh_zero : sh 0 = 0 := by rfl
/-- `eh` at `0`. -/ @[simp] theorem eh_zero : eh 0 = 0 := by rfl
/-- `ih` at `0`. -/ @[simp] theorem ih_zero : ih 0 = 0 := by rfl
/-- `qh` at `0`. -/ @[simp] theorem qh_zero : qh 0 = 0 := by rfl
/-- `rh` at `0`. -/ @[simp] theorem rh_zero : rh 0 = 0 := by rfl
/-- `sr` at `0`. -/ @[simp] theorem sr_zero : sr 0 = 0 := by rfl
/-- `er` at `0`. -/ @[simp] theorem er_zero : er 0 = 0 := by rfl
/-- `ir` at `0`. -/ @[simp] theorem ir_zero : ir 0 = 0 := by rfl
/-- Additivity of `sh`. -/ @[simp] theorem sh_add (x y) : sh (x + y) = sh x + sh y := by rfl
/-- Additivity of `eh`. -/ @[simp] theorem eh_add (x y) : eh (x + y) = eh x + eh y := by rfl
/-- Additivity of `ih`. -/ @[simp] theorem ih_add (x y) : ih (x + y) = ih x + ih y := by rfl
/-- Additivity of `qh`. -/ @[simp] theorem qh_add (x y) : qh (x + y) = qh x + qh y := by rfl
/-- Additivity of `rh`. -/ @[simp] theorem rh_add (x y) : rh (x + y) = rh x + rh y := by rfl
/-- Additivity of `sr`. -/ @[simp] theorem sr_add (x y) : sr (x + y) = sr x + sr y := by rfl
/-- Additivity of `er`. -/ @[simp] theorem er_add (x y) : er (x + y) = er x + er y := by rfl
/-- Additivity of `ir`. -/ @[simp] theorem ir_add (x y) : ir (x + y) = ir x + ir y := by rfl
/-- Subtractivity of `sh`. -/ @[simp] theorem sh_sub (x y) : sh (x - y) = sh x - sh y := by rfl
/-- Subtractivity of `eh`. -/ @[simp] theorem eh_sub (x y) : eh (x - y) = eh x - eh y := by rfl
/-- Subtractivity of `ih`. -/ @[simp] theorem ih_sub (x y) : ih (x - y) = ih x - ih y := by rfl
/-- Subtractivity of `qh`. -/ @[simp] theorem qh_sub (x y) : qh (x - y) = qh x - qh y := by rfl
/-- Subtractivity of `rh`. -/ @[simp] theorem rh_sub (x y) : rh (x - y) = rh x - rh y := by rfl
/-- Subtractivity of `sr`. -/ @[simp] theorem sr_sub (x y) : sr (x - y) = sr x - sr y := by rfl
/-- Subtractivity of `er`. -/ @[simp] theorem er_sub (x y) : er (x - y) = er x - er y := by rfl
/-- Subtractivity of `ir`. -/ @[simp] theorem ir_sub (x y) : ir (x - y) = ir x - ir y := by rfl
/-- Scaling of `sh`. -/ @[simp] theorem sh_smul (c : ℝ) (x) : sh (c • x) = c * sh x := by rfl
/-- Scaling of `eh`. -/ @[simp] theorem eh_smul (c : ℝ) (x) : eh (c • x) = c * eh x := by rfl
/-- Scaling of `ih`. -/ @[simp] theorem ih_smul (c : ℝ) (x) : ih (c • x) = c * ih x := by rfl
/-- Scaling of `qh`. -/ @[simp] theorem qh_smul (c : ℝ) (x) : qh (c • x) = c * qh x := by rfl
/-- Scaling of `rh`. -/ @[simp] theorem rh_smul (c : ℝ) (x) : rh (c • x) = c * rh x := by rfl
/-- Scaling of `sr`. -/ @[simp] theorem sr_smul (c : ℝ) (x) : sr (c • x) = c * sr x := by rfl
/-- Scaling of `er`. -/ @[simp] theorem er_smul (c : ℝ) (x) : er (c • x) = c * er x := by rfl
/-- Scaling of `ir`. -/ @[simp] theorem ir_smul (c : ℝ) (x) : ir (c • x) = c * ir x := by rfl

/-- Total human population $N_h = S_h + E_h + I_h + Q_h + R_h$. -/
def totalHuman (x : EuclideanSpace ℝ (Fin 8)) : ℝ := sh x + eh x + ih x + qh x + rh x
/-- Unapplied definitional equality for `totalHuman`. -/
theorem totalHuman_def :
    totalHuman = fun x : EuclideanSpace ℝ (Fin 8) ↦ sh x + eh x + ih x + qh x + rh x := by rfl
/-- Expansion of `totalHuman` into the five human compartments. -/
theorem totalHuman_apply (x : EuclideanSpace ℝ (Fin 8)) :
    totalHuman x = sh x + eh x + ih x + qh x + rh x := by rfl
/-- Evaluation of `totalHuman` on `mkCompartments`. -/
@[simp] theorem totalHuman_mkCompartments (a b c d e f g h : ℝ) :
    totalHuman (mkCompartments a b c d e f g h) = a + b + c + d + e := by rfl
/-- `totalHuman` at `0`. -/ @[simp] theorem totalHuman_zero : totalHuman 0 = 0 := by
  simp [totalHuman_apply]
/-- Additivity of `totalHuman`. -/
@[simp] theorem totalHuman_add (x y : EuclideanSpace ℝ (Fin 8)) :
    totalHuman (x + y) = totalHuman x + totalHuman y := by
  simp only [totalHuman_apply, sh_add, eh_add, ih_add, qh_add, rh_add]; ring
/-- Subtractivity of `totalHuman`. -/
@[simp] theorem totalHuman_sub (x y : EuclideanSpace ℝ (Fin 8)) :
    totalHuman (x - y) = totalHuman x - totalHuman y := by
  simp only [totalHuman_apply, sh_sub, eh_sub, ih_sub, qh_sub, rh_sub]; ring
/-- Scalar homogeneity of `totalHuman`. -/
@[simp] theorem totalHuman_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    totalHuman (c • x) = c * totalHuman x := by
  simp only [totalHuman_apply, sh_smul, eh_smul, ih_smul, qh_smul, rh_smul]; ring

/-- Total rodent population $N_r = S_r + E_r + I_r$. -/
def totalRodent (x : EuclideanSpace ℝ (Fin 8)) : ℝ := sr x + er x + ir x
/-- Unapplied definitional equality for `totalRodent`. -/
theorem totalRodent_def :
    totalRodent = fun x : EuclideanSpace ℝ (Fin 8) ↦ sr x + er x + ir x := by rfl
/-- Expansion of `totalRodent` into the three rodent compartments. -/
theorem totalRodent_apply (x : EuclideanSpace ℝ (Fin 8)) :
    totalRodent x = sr x + er x + ir x := by rfl
/-- Evaluation of `totalRodent` on `mkCompartments`. -/
@[simp] theorem totalRodent_mkCompartments (a b c d e f g h : ℝ) :
    totalRodent (mkCompartments a b c d e f g h) = f + g + h := by rfl
/-- `totalRodent` at `0`. -/ @[simp] theorem totalRodent_zero : totalRodent 0 = 0 := by
  simp [totalRodent_apply]
/-- Additivity of `totalRodent`. -/
@[simp] theorem totalRodent_add (x y : EuclideanSpace ℝ (Fin 8)) :
    totalRodent (x + y) = totalRodent x + totalRodent y := by
  simp only [totalRodent_apply, sr_add, er_add, ir_add]; ring
/-- Subtractivity of `totalRodent`. -/
@[simp] theorem totalRodent_sub (x y : EuclideanSpace ℝ (Fin 8)) :
    totalRodent (x - y) = totalRodent x - totalRodent y := by
  simp only [totalRodent_apply, sr_sub, er_sub, ir_sub]; ring
/-- Scalar homogeneity of `totalRodent`. -/
@[simp] theorem totalRodent_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    totalRodent (c • x) = c * totalRodent x := by
  simp only [totalRodent_apply, sr_smul, er_smul, ir_smul]; ring

/-- Continuous linear projection `sh`. -/
noncomputable def shCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 0
/-- Continuous linear projection `eh`. -/
noncomputable def ehCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 1
/-- Continuous linear projection `ih`. -/
noncomputable def ihCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 2
/-- Continuous linear projection `qh`. -/
noncomputable def qhCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 3
/-- Continuous linear projection `rh`. -/
noncomputable def rhCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 4
/-- Continuous linear projection `sr`. -/
noncomputable def srCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 5
/-- Continuous linear projection `er`. -/
noncomputable def erCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 6
/-- Continuous linear projection `ir`. -/
noncomputable def irCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj 7
/-- Continuous linear functional computing `totalHuman`. -/
noncomputable def totalHumanCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
  shCLM + ehCLM + ihCLM + qhCLM + rhCLM
/-- Continuous linear functional computing `totalRodent`. -/
noncomputable def totalRodentCLM : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := srCLM + erCLM + irCLM
/-- Eval `shCLM`. -/ @[simp] theorem shCLM_apply (x) : shCLM x = sh x := by rfl
/-- Eval `ehCLM`. -/ @[simp] theorem ehCLM_apply (x) : ehCLM x = eh x := by rfl
/-- Eval `ihCLM`. -/ @[simp] theorem ihCLM_apply (x) : ihCLM x = ih x := by rfl
/-- Eval `qhCLM`. -/ @[simp] theorem qhCLM_apply (x) : qhCLM x = qh x := by rfl
/-- Eval `rhCLM`. -/ @[simp] theorem rhCLM_apply (x) : rhCLM x = rh x := by rfl
/-- Eval `srCLM`. -/ @[simp] theorem srCLM_apply (x) : srCLM x = sr x := by rfl
/-- Eval `erCLM`. -/ @[simp] theorem erCLM_apply (x) : erCLM x = er x := by rfl
/-- Eval `irCLM`. -/ @[simp] theorem irCLM_apply (x) : irCLM x = ir x := by rfl
/-- Eval `totalHumanCLM`. -/
@[simp] theorem totalHumanCLM_apply (x) : totalHumanCLM x = totalHuman x := by rfl
/-- Eval `totalRodentCLM`. -/
@[simp] theorem totalRodentCLM_apply (x) : totalRodentCLM x = totalRodent x := by rfl

/-- Continuous linear maps commute with `MeasureTheory.abIntegral` for Riemann–Liouville
integrable integrands. -/
theorem clm_comp_abIntegral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {α B a t : ℝ} {g : ℝ → E}
    (hg : MeasureTheory.RiemannLiouvilleIntegrable α a g t) :
    MeasureTheory.abIntegral α B a (fun s ↦ L (g s)) t =
      L (MeasureTheory.abIntegral α B a g t) := by
  rw [MeasureTheory.abIntegral_def, MeasureTheory.abIntegral_def, map_add, map_smul, map_smul,
    MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    ← L.integral_comp_comm hg]
  congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (L.map_smul _ _).symm

/-- Continuous linear maps commute with `MeasureTheory.abIntegral` on compact-interval continuous
integrands for $\alpha > 0$. -/
theorem clm_comp_abIntegral_of_continuousOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {α B a t : ℝ} {g : ℝ → E} (hα0 : 0 < α) (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ L (g s)) t =
      L (MeasureTheory.abIntegral α B a g t) := by
  rcases le_or_gt t a with hta | _
  · exact clm_comp_abIntegral L (MeasureTheory.riemannLiouvilleIntegrable_of_le hta g)
  · exact clm_comp_abIntegral L (hg.riemannLiouvilleIntegrable hα0)

/-- Continuous linear maps commute with `MeasureTheory.abcDeriv` for $C^1$ functions on $[a, t]$
when $\alpha > 0$. -/
theorem clm_comp_abcDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {α B a t : ℝ} {x : ℝ → E} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ L (x s)) t =
      L (MeasureTheory.abcDeriv α B a x t) := by
  rcases le_or_gt t a with hta | _
  · rw [MeasureTheory.abcDeriv_of_le hta, MeasureTheory.abcDeriv_of_le hta, map_zero]
  · have hint : IntegrableOn
        (fun u ↦ Real.prabhakarKernel α 1 (-α / (1 - α)) 1 (t - u) • deriv x u) (Ioo a t) :=
      MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn hα0 one_pos hx_deriv
    rw [MeasureTheory.abcDeriv_def, MeasureTheory.abcDeriv_def, map_smul,
      MeasureTheory.prabhakarIntegral_def, MeasureTheory.prabhakarIntegral_def,
      ← L.integral_comp_comm hint]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    change _ • deriv (⇑L ∘ x) s = _
    rw [(L.hasFDerivAt.comp_hasDerivAt s (hx_diff s hs).hasDerivAt).deriv, L.map_smul]

/-- Commutation of `sh` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_sh {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ sh (g s)) t =
      sh (MeasureTheory.abIntegral α B a g t) := by
  simpa only [shCLM_apply] using clm_comp_abIntegral_of_continuousOn shCLM hα0 hg
/-- Commutation of `eh` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_eh {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ eh (g s)) t =
      eh (MeasureTheory.abIntegral α B a g t) := by
  simpa only [ehCLM_apply] using clm_comp_abIntegral_of_continuousOn ehCLM hα0 hg
/-- Commutation of `ih` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_ih {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ ih (g s)) t =
      ih (MeasureTheory.abIntegral α B a g t) := by
  simpa only [ihCLM_apply] using clm_comp_abIntegral_of_continuousOn ihCLM hα0 hg
/-- Commutation of `qh` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_qh {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ qh (g s)) t =
      qh (MeasureTheory.abIntegral α B a g t) := by
  simpa only [qhCLM_apply] using clm_comp_abIntegral_of_continuousOn qhCLM hα0 hg
/-- Commutation of `rh` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_rh {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ rh (g s)) t =
      rh (MeasureTheory.abIntegral α B a g t) := by
  simpa only [rhCLM_apply] using clm_comp_abIntegral_of_continuousOn rhCLM hα0 hg
/-- Commutation of `sr` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_sr {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ sr (g s)) t =
      sr (MeasureTheory.abIntegral α B a g t) := by
  simpa only [srCLM_apply] using clm_comp_abIntegral_of_continuousOn srCLM hα0 hg
/-- Commutation of `er` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_er {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ er (g s)) t =
      er (MeasureTheory.abIntegral α B a g t) := by
  simpa only [erCLM_apply] using clm_comp_abIntegral_of_continuousOn erCLM hα0 hg
/-- Commutation of `ir` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_ir {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ ir (g s)) t =
      ir (MeasureTheory.abIntegral α B a g t) := by
  simpa only [irCLM_apply] using clm_comp_abIntegral_of_continuousOn irCLM hα0 hg

/-- Commutation of `totalHuman` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_totalHuman {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ totalHuman (g s)) t =
      totalHuman (MeasureTheory.abIntegral α B a g t) := by
  simpa only [totalHumanCLM_apply] using
    clm_comp_abIntegral_of_continuousOn totalHumanCLM hα0 hg

/-- Commutation of `totalRodent` with `MeasureTheory.abIntegral`. -/
theorem abIntegral_totalRodent {α B a t : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hg : ContinuousOn g (Icc a t)) :
    MeasureTheory.abIntegral α B a (fun s ↦ totalRodent (g s)) t =
      totalRodent (MeasureTheory.abIntegral α B a g t) := by
  simpa only [totalRodentCLM_apply] using
    clm_comp_abIntegral_of_continuousOn totalRodentCLM hα0 hg

/-- Commutation of `sh` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_sh {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ sh (x s)) t =
      sh (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [shCLM_apply] using clm_comp_abcDeriv shCLM hα0 hx_diff hx_deriv
/-- Commutation of `eh` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_eh {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ eh (x s)) t =
      eh (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [ehCLM_apply] using clm_comp_abcDeriv ehCLM hα0 hx_diff hx_deriv
/-- Commutation of `ih` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_ih {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ ih (x s)) t =
      ih (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [ihCLM_apply] using clm_comp_abcDeriv ihCLM hα0 hx_diff hx_deriv
/-- Commutation of `qh` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_qh {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ qh (x s)) t =
      qh (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [qhCLM_apply] using clm_comp_abcDeriv qhCLM hα0 hx_diff hx_deriv
/-- Commutation of `rh` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_rh {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ rh (x s)) t =
      rh (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [rhCLM_apply] using clm_comp_abcDeriv rhCLM hα0 hx_diff hx_deriv
/-- Commutation of `sr` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_sr {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ sr (x s)) t =
      sr (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [srCLM_apply] using clm_comp_abcDeriv srCLM hα0 hx_diff hx_deriv
/-- Commutation of `er` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_er {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ er (x s)) t =
      er (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [erCLM_apply] using clm_comp_abcDeriv erCLM hα0 hx_diff hx_deriv
/-- Commutation of `ir` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_ir {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ ir (x s)) t =
      ir (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [irCLM_apply] using clm_comp_abcDeriv irCLM hα0 hx_diff hx_deriv

/-- Commutation of `totalHuman` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_totalHuman {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ totalHuman (x s)) t =
      totalHuman (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [totalHumanCLM_apply] using clm_comp_abcDeriv totalHumanCLM hα0 hx_diff hx_deriv

/-- Commutation of `totalRodent` with `MeasureTheory.abcDeriv`. -/
theorem abcDeriv_totalRodent {α B a t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α)
    (hx_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a t)) :
    MeasureTheory.abcDeriv α B a (fun s ↦ totalRodent (x s)) t =
      totalRodent (MeasureTheory.abcDeriv α B a x t) := by
  simpa only [totalRodentCLM_apply] using clm_comp_abcDeriv totalRodentCLM hα0 hx_diff hx_deriv

/-- Concrete benchmark initial state $(0.8, 0.1, 0.1, 0, 0, 0.8, 0.15, 0.05) \in \mathbb{R}^8$. -/
noncomputable def section7InitialPoint : EuclideanSpace ℝ (Fin 8) :=
  mkCompartments (4 / 5) (1 / 10) (1 / 10) 0 0 (4 / 5) (3 / 20) (1 / 20)

/-- Definitional unfolding of `section7InitialPoint`. -/
theorem section7InitialPoint_def :
    section7InitialPoint =
      mkCompartments (4 / 5) (1 / 10) (1 / 10) 0 0 (4 / 5) (3 / 20) (1 / 20) := by rfl

/-- Total human population at `section7InitialPoint` equals `1`. -/
@[simp] theorem totalHuman_section7InitialPoint : totalHuman section7InitialPoint = 1 := by
  rw [section7InitialPoint_def, totalHuman_mkCompartments]; norm_num

/-- Total rodent population at `section7InitialPoint` equals `1`. -/
@[simp] theorem totalRodent_section7InitialPoint : totalRodent section7InitialPoint = 1 := by
  rw [section7InitialPoint_def, totalRodent_mkCompartments]; norm_num

/-! ### Part 4: Auxiliary Decay Constants and Monkeypox Drift Vector Fields -/

/-- Auxiliary exposed-human outflow rate
$k_1 = \alpha_1^\alpha + \alpha_2^\alpha + \mu_h^\alpha$. -/
noncomputable def k1 (p : MonkeypoxRates) (α : ℝ) : ℝ := p.α1 ^ α + p.α2 ^ α + p.μh ^ α
/-- Auxiliary infected-human outflow rate
$k_2 = \mu_h^\alpha + \delta_h^\alpha + \gamma^\alpha + u_2 + u_3$. -/
noncomputable def k2 (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2
/-- Auxiliary isolated-human outflow rate
$k_3 = \varphi^\alpha + \tau^\alpha + \mu_h^\alpha + \delta_h^\alpha$. -/
noncomputable def k3 (p : MonkeypoxRates) (α : ℝ) : ℝ :=
  p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α
/-- Auxiliary exposed-rodent outflow rate $k_4 = \mu_r^\alpha + \alpha_3^\alpha$. -/
noncomputable def k4 (p : MonkeypoxRates) (α : ℝ) : ℝ := p.μr ^ α + p.α3 ^ α
/-- Auxiliary infected-rodent outflow rate $k_5 = \mu_r^\alpha + \delta_r^\alpha$. -/
noncomputable def k5 (p : MonkeypoxRates) (α : ℝ) : ℝ := p.μr ^ α + p.δr ^ α

/-- Pointwise evaluation of `k1`. -/
@[simp] theorem k1_apply (p : MonkeypoxRates) (α : ℝ) :
    k1 p α = p.α1 ^ α + p.α2 ^ α + p.μh ^ α := by rfl
/-- Pointwise evaluation of `k2`. -/
@[simp] theorem k2_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    k2 p α u = p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2 := by rfl
/-- Pointwise evaluation of `k3`. -/
@[simp] theorem k3_apply (p : MonkeypoxRates) (α : ℝ) :
    k3 p α = p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α := by rfl
/-- Pointwise evaluation of `k4`. -/
@[simp] theorem k4_apply (p : MonkeypoxRates) (α : ℝ) :
    k4 p α = p.μr ^ α + p.α3 ^ α := by rfl
/-- Pointwise evaluation of `k5`. -/
@[simp] theorem k5_apply (p : MonkeypoxRates) (α : ℝ) :
    k5 p α = p.μr ^ α + p.δr ^ α := by rfl

/-- Strict positivity of `k1` for positive rates. -/
theorem k1_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) : 0 < k1 p α :=
  add_pos (add_pos (hp.α1_rpow_pos α) (hp.α2_rpow_pos α)) (hp.μh_rpow_pos α)
/-- Strict positivity of `k2` for positive rates and nonnegative controls $u_2, u_3 \ge 0$. -/
theorem k2_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ}
    (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) : 0 < k2 p α u :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos (add_pos (hp.μh_rpow_pos α) (hp.δh_rpow_pos α)) (hp.γ_rpow_pos α)) hu1) hu2
/-- Strict positivity of `k3` for positive rates. -/
theorem k3_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) : 0 < k3 p α :=
  add_pos (add_pos (add_pos (hp.φ_rpow_pos α) (hp.τ_rpow_pos α)) (hp.μh_rpow_pos α))
    (hp.δh_rpow_pos α)
/-- Strict positivity of `k4` for positive rates. -/
theorem k4_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) : 0 < k4 p α :=
  add_pos (hp.μr_rpow_pos α) (hp.α3_rpow_pos α)
/-- Strict positivity of `k5` for positive rates. -/
theorem k5_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) : 0 < k5 p α :=
  add_pos (hp.μr_rpow_pos α) (hp.δr_rpow_pos α)

/-- Uncontrolled integer-order compartmental drift vector field on `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def uncontrolledDrift (p : MonkeypoxRates)
    (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  mkCompartments
    (p.θh - (p.β1 * ir x + p.β2 * ih x) * sh x / totalHuman x - p.μh * sh x + p.φ * qh x)
    ((p.β1 * ir x + p.β2 * ih x) * sh x / totalHuman x - (p.α1 + p.α2 + p.μh) * eh x)
    (p.α1 * eh x - (p.μh + p.δh + p.γ) * ih x)
    (p.α2 * eh x - (p.φ + p.τ + p.μh + p.δh) * qh x)
    (p.γ * ih x + p.τ * qh x - p.μh * rh x)
    (p.θr - p.β3 * sr x * ir x / totalRodent x - p.μr * sr x)
    (p.β3 * sr x * ir x / totalRodent x - (p.μr + p.α3) * er x)
    (p.α3 * er x - (p.μr + p.δr) * ir x)

/-- Definitional unfolding of `uncontrolledDrift`. -/
theorem uncontrolledDrift_def (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledDrift p x =
      mkCompartments
        (p.θh - (p.β1 * ir x + p.β2 * ih x) * sh x / totalHuman x - p.μh * sh x + p.φ * qh x)
        ((p.β1 * ir x + p.β2 * ih x) * sh x / totalHuman x - (p.α1 + p.α2 + p.μh) * eh x)
        (p.α1 * eh x - (p.μh + p.δh + p.γ) * ih x)
        (p.α2 * eh x - (p.φ + p.τ + p.μh + p.δh) * qh x)
        (p.γ * ih x + p.τ * qh x - p.μh * rh x)
        (p.θr - p.β3 * sr x * ir x / totalRodent x - p.μr * sr x)
        (p.β3 * sr x * ir x / totalRodent x - (p.μr + p.α3) * er x)
        (p.α3 * er x - (p.μr + p.δr) * ir x) := by rfl

/-- Coordinate `sh` of `uncontrolledDrift`. -/
@[simp] theorem sh_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    sh (uncontrolledDrift p x) = p.θh -
      (p.β1 * ir x + p.β2 * ih x) * sh x / totalHuman x - p.μh * sh x + p.φ * qh x := by rfl
/-- Coordinate `eh` of `uncontrolledDrift`. -/
@[simp] theorem eh_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    eh (uncontrolledDrift p x) =
      (p.β1 * ir x + p.β2 * ih x) * sh x / totalHuman x - (p.α1 + p.α2 + p.μh) * eh x := by rfl
/-- Coordinate `ih` of `uncontrolledDrift`. -/
@[simp] theorem ih_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    ih (uncontrolledDrift p x) = p.α1 * eh x - (p.μh + p.δh + p.γ) * ih x := by rfl
/-- Coordinate `qh` of `uncontrolledDrift`. -/
@[simp] theorem qh_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    qh (uncontrolledDrift p x) = p.α2 * eh x - (p.φ + p.τ + p.μh + p.δh) * qh x := by rfl
/-- Coordinate `rh` of `uncontrolledDrift`. -/
@[simp] theorem rh_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    rh (uncontrolledDrift p x) = p.γ * ih x + p.τ * qh x - p.μh * rh x := by rfl
/-- Coordinate `sr` of `uncontrolledDrift`. -/
@[simp] theorem sr_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    sr (uncontrolledDrift p x) = p.θr - p.β3 * sr x * ir x / totalRodent x - p.μr * sr x := by rfl
/-- Coordinate `er` of `uncontrolledDrift`. -/
@[simp] theorem er_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    er (uncontrolledDrift p x) =
      p.β3 * sr x * ir x / totalRodent x - (p.μr + p.α3) * er x := by rfl
/-- Coordinate `ir` of `uncontrolledDrift`. -/
@[simp] theorem ir_uncontrolledDrift (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    ir (uncontrolledDrift p x) = p.α3 * er x - (p.μr + p.δr) * ir x := by rfl

/-- Fractional unit-consistent controlled monkeypox drift vector field on
`EuclideanSpace ℝ (Fin 8)`, where `u 0`, `u 1`, `u 2` represent vaccination $u_1$, treatment
$u_2$, and quarantine $u_3$, respectively. -/
noncomputable def controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  mkCompartments
    (p.θh ^ α - (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
      p.μh ^ α * sh x + p.φ ^ α * qh x - u 0 * sh x)
    ((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
      (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * eh x)
    (p.α1 ^ α * eh x - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih x - u 1 * ih x - u 2 * ih x)
    (p.α2 ^ α * eh x - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh x + u 2 * ih x)
    (p.γ ^ α * ih x + p.τ ^ α * qh x - p.μh ^ α * rh x + u 0 * sh x + u 1 * ih x)
    (p.θr ^ α - p.β3 ^ α * sr x * ir x / totalRodent x - p.μr ^ α * sr x)
    (p.β3 ^ α * sr x * ir x / totalRodent x - (p.μr ^ α + p.α3 ^ α) * er x)
    (p.α3 ^ α * er x - (p.μr ^ α + p.δr ^ α) * ir x)

/-- Definitional unfolding of `controlledDrift`. -/
theorem controlledDrift_def (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    controlledDrift p α u x =
      mkCompartments
        (p.θh ^ α - (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
          p.μh ^ α * sh x + p.φ ^ α * qh x - u 0 * sh x)
        ((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
          (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * eh x)
        (p.α1 ^ α * eh x - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih x - u 1 * ih x - u 2 * ih x)
        (p.α2 ^ α * eh x - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh x + u 2 * ih x)
        (p.γ ^ α * ih x + p.τ ^ α * qh x - p.μh ^ α * rh x + u 0 * sh x + u 1 * ih x)
        (p.θr ^ α - p.β3 ^ α * sr x * ir x / totalRodent x - p.μr ^ α * sr x)
        (p.β3 ^ α * sr x * ir x / totalRodent x - (p.μr ^ α + p.α3 ^ α) * er x)
        (p.α3 ^ α * er x - (p.μr ^ α + p.δr ^ α) * ir x) := by rfl

/-- Coordinate `sh` of `controlledDrift`. -/
@[simp] theorem sh_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    sh (controlledDrift p α u x) = p.θh ^ α -
      (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
      p.μh ^ α * sh x + p.φ ^ α * qh x - u 0 * sh x := by rfl
/-- Coordinate `eh` of `controlledDrift`. -/
@[simp] theorem eh_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    eh (controlledDrift p α u x) =
      (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
        (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * eh x := by rfl
/-- Coordinate `ih` of `controlledDrift`. -/
@[simp] theorem ih_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    ih (controlledDrift p α u x) =
      p.α1 ^ α * eh x - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih x - u 1 * ih x - u 2 * ih x := by rfl
/-- Coordinate `qh` of `controlledDrift`. -/
@[simp] theorem qh_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    qh (controlledDrift p α u x) =
      p.α2 ^ α * eh x - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh x + u 2 * ih x := by rfl
/-- Coordinate `rh` of `controlledDrift`. -/
@[simp] theorem rh_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    rh (controlledDrift p α u x) =
      p.γ ^ α * ih x + p.τ ^ α * qh x - p.μh ^ α * rh x + u 0 * sh x + u 1 * ih x := by rfl
/-- Coordinate `sr` of `controlledDrift`. -/
@[simp] theorem sr_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    sr (controlledDrift p α u x) =
      p.θr ^ α - p.β3 ^ α * sr x * ir x / totalRodent x - p.μr ^ α * sr x := by rfl
/-- Coordinate `er` of `controlledDrift`. -/
@[simp] theorem er_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    er (controlledDrift p α u x) =
      p.β3 ^ α * sr x * ir x / totalRodent x - (p.μr ^ α + p.α3 ^ α) * er x := by rfl
/-- Coordinate `ir` of `controlledDrift`. -/
@[simp] theorem ir_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    ir (controlledDrift p α u x) = p.α3 ^ α * er x - (p.μr ^ α + p.δr ^ α) * ir x := by rfl

/-- Total human population balance for `controlledDrift`: all transmission, progression, recovery,
and control transfer terms cancel identically, leaving
$\theta_h^\alpha - \mu_h^\alpha N_h - \delta_h^\alpha (I_h + Q_h)$. -/
@[simp] theorem totalHuman_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    totalHuman (controlledDrift p α u x) =
      p.θh ^ α - p.μh ^ α * totalHuman x - p.δh ^ α * (ih x + qh x) := by
  simp only [totalHuman_apply, sh_controlledDrift, eh_controlledDrift, ih_controlledDrift,
    qh_controlledDrift, rh_controlledDrift]; ring

/-- Total rodent population balance for `controlledDrift`: rodent transmission and progression
terms cancel identically, leaving $\theta_r^\alpha - \mu_r^\alpha N_r - \delta_r^\alpha I_r$. -/
@[simp] theorem totalRodent_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    totalRodent (controlledDrift p α u x) =
      p.θr ^ α - p.μr ^ α * totalRodent x - p.δr ^ α * ir x := by
  simp only [totalRodent_apply, sr_controlledDrift, er_controlledDrift, ir_controlledDrift]; ring

/-- At fractional order $\alpha = 1$ and zero control $u = 0$, `controlledDrift` coincides with
the integer-order `uncontrolledDrift`. -/
theorem controlledDrift_one_zero (p : MonkeypoxRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlledDrift p 1 0 x = uncontrolledDrift p x := by
  apply compartments_ext <;> simp [Real.rpow_one]

/-- Total human population balance for `uncontrolledDrift`. -/
@[simp] theorem totalHuman_uncontrolledDrift (p : MonkeypoxRates)
    (x : EuclideanSpace ℝ (Fin 8)) :
    totalHuman (uncontrolledDrift p x) =
      p.θh - p.μh * totalHuman x - p.δh * (ih x + qh x) := by
  rw [← controlledDrift_one_zero, totalHuman_controlledDrift]; simp [Real.rpow_one]

/-- Total rodent population balance for `uncontrolledDrift`. -/
@[simp] theorem totalRodent_uncontrolledDrift (p : MonkeypoxRates)
    (x : EuclideanSpace ℝ (Fin 8)) :
    totalRodent (uncontrolledDrift p x) =
      p.θr - p.μr * totalRodent x - p.δr * ir x := by
  rw [← controlledDrift_one_zero, totalRodent_controlledDrift]; simp [Real.rpow_one]

/-! ### Part 5: Compartmental Solution Predicates and Admissible Controls -/

/-- Classical solution on $[0, T]$ of the uncontrolled integer-order monkeypox ODE system with
initial state $x_0$. -/
def IsUncontrolledODESolution (p : MonkeypoxRates) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (uncontrolledDrift p (x t)) t

/-- Unapplied definitional equality for `IsUncontrolledODESolution`. -/
theorem isUncontrolledODESolution_def (p : MonkeypoxRates) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsUncontrolledODESolution p T x₀ x =
      (x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (uncontrolledDrift p (x t)) t) := by rfl

/-- Unfolding equivalence for `IsUncontrolledODESolution`. -/
@[simp] theorem isUncontrolledODESolution_iff {p : MonkeypoxRates} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)} :
    IsUncontrolledODESolution p T x₀ x ↔
      x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (uncontrolledDrift p (x t)) t := by rfl

/-- Classical $C^1$ solution on $[0, T]$ of the controlled ABC fractional monkeypox system
$(\prescript{\mathrm{ABC}}{0}D^\alpha x)(t) = G(t, x(t))$ with initial condition $x(0) = x_0$. -/
def IsControlledABCSolution (p : MonkeypoxRates) (α B T : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ x t) ∧
    ContinuousOn (deriv x) (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, MeasureTheory.abcDeriv α B 0 x t = controlledDrift p α (u t) (x t)

/-- Unapplied definitional equality for `IsControlledABCSolution`. -/
theorem isControlledABCSolution_def (p : MonkeypoxRates) (α B T : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsControlledABCSolution p α B T u x₀ x =
      (x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ x t) ∧
        ContinuousOn (deriv x) (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          MeasureTheory.abcDeriv α B 0 x t = controlledDrift p α (u t) (x t)) := by rfl

/-- Unfolding equivalence for `IsControlledABCSolution`. -/
@[simp] theorem isControlledABCSolution_iff {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)} :
    IsControlledABCSolution p α B T u x₀ x ↔
      x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ x t) ∧
        ContinuousOn (deriv x) (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          MeasureTheory.abcDeriv α B 0 x t = controlledDrift p α (u t) (x t) := by rfl

/-- Classical $C^1$ solution on $[0, T]$ satisfying the controlled ABC fractional monkeypox
differential equation on the open interval $(0, T)$. -/
def IsControlledABCSolutionOnIoo (p : MonkeypoxRates) (α B T : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ x t) ∧
    ContinuousOn (deriv x) (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T, MeasureTheory.abcDeriv α B 0 x t = controlledDrift p α (u t) (x t)

/-- Unapplied definitional equality for `IsControlledABCSolutionOnIoo`. -/
theorem isControlledABCSolutionOnIoo_def (p : MonkeypoxRates) (α B T : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsControlledABCSolutionOnIoo p α B T u x₀ x =
      (x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ x t) ∧
        ContinuousOn (deriv x) (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T,
          MeasureTheory.abcDeriv α B 0 x t = controlledDrift p α (u t) (x t)) := by rfl

/-- Unfolding equivalence for `IsControlledABCSolutionOnIoo`. -/
@[simp] theorem isControlledABCSolutionOnIoo_iff {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)} :
    IsControlledABCSolutionOnIoo p α B T u x₀ x ↔
      x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ x t) ∧
        ContinuousOn (deriv x) (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T,
          MeasureTheory.abcDeriv α B 0 x t = controlledDrift p α (u t) (x t) := by rfl

/-- Every `IsControlledABCSolution` on $[0, T]$ restricts to `IsControlledABCSolutionOnIoo`. -/
theorem IsControlledABCSolution.toOnIoo {p : MonkeypoxRates} {α B T : ℝ} {u : ℝ → Fin 3 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (h : IsControlledABCSolution p α B T u x₀ x) :
    IsControlledABCSolutionOnIoo p α B T u x₀ x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun t ht ↦ h.2.2.2.2 t (Ioo_subset_Icc_self ht)⟩

/-- Continuous solution on $[0, T]$ of the controlled Atangana–Baleanu Volterra integral system
$x(t) = x_0 + \prescript{\mathrm{AB}}{0}I^\alpha(s \mapsto G(s, x(s)))(t)$. -/
def IsControlledABVolterraSolution (p : MonkeypoxRates) (α B T : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
    x t = x₀ + MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t

/-- Unapplied definitional equality for `IsControlledABVolterraSolution`. -/
theorem isControlledABVolterraSolution_def (p : MonkeypoxRates) (α B T : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsControlledABVolterraSolution p α B T u x₀ x =
      (ContinuousOn x (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
        x t = x₀ +
          MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t) := by rfl

/-- Unfolding equivalence for `IsControlledABVolterraSolution`. -/
@[simp] theorem isControlledABVolterraSolution_iff {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)} :
    IsControlledABVolterraSolution p α B T u x₀ x ↔
      ContinuousOn x (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
        x t = x₀ +
          MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t := by rfl

/-- Every `IsControlledABCSolution` on $[0, T]$ satisfies `IsControlledABVolterraSolution` when
$0 < \alpha < 1$ and $B \ne 0$. -/
theorem IsControlledABCSolution.toABVolterra {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (h : IsControlledABCSolution p α B T u x₀ x) (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) :
    IsControlledABVolterraSolution p α B T u x₀ x := by
  rw [isControlledABCSolution_iff] at h
  rcases h with ⟨hx0, hx_cont, hx_diff, hx_deriv, hx_eq⟩
  rw [isControlledABVolterraSolution_iff]
  refine ⟨hx_cont, fun t ht ↦ ?_⟩
  have hinv := MeasureTheory.abIntegral_abcDeriv hα0 hα1 hB hx_cont hx_diff hx_deriv ht
  have hab_congr : MeasureTheory.abIntegral α B 0 (MeasureTheory.abcDeriv α B 0 x) t =
      MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t := by
    rw [MeasureTheory.abIntegral_def, MeasureTheory.abIntegral_def, hx_eq t ht]
    congr 2
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
      hx_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [hab_congr, hx0] at hinv; exact eq_add_of_sub_eq' hinv.symm

/-- Admissible control set $U_{\mathrm{ad}} = \{u : \mathbb{R} \to \mathrm{Fin}\,3 \to \mathbb{R}
\mid \forall t \in [0, t_f], \forall k, 0 \le u_k(t) \le 9/10\}$. -/
def admissibleControls (tf : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u | ∀ t ∈ Set.Icc 0 tf, ∀ k : Fin 3, u t k ∈ Set.Icc 0 (9 / 10)}

/-- Unapplied definitional equality for `admissibleControls`. -/
theorem admissibleControls_def (tf : ℝ) :
    admissibleControls tf =
      {u | ∀ t ∈ Set.Icc 0 tf, ∀ k : Fin 3, u t k ∈ Set.Icc 0 (9 / 10)} := by rfl

/-- Membership characterization for `admissibleControls`. -/
@[simp] theorem mem_admissibleControls_iff {tf : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ admissibleControls tf ↔
      ∀ t ∈ Set.Icc 0 tf, ∀ k : Fin 3, u t k ∈ Set.Icc 0 (9 / 10) := by rfl

/-- The identically zero control triple belongs to `admissibleControls tf`. -/
theorem zero_mem_admissibleControls (tf : ℝ) :
    (0 : ℝ → Fin 3 → ℝ) ∈ admissibleControls tf :=
  fun _ _ _ ↦ ⟨le_rfl, by norm_num⟩

/-- Convexity of the admissible control set `admissibleControls tf`. -/
theorem convex_admissibleControls (tf : ℝ) : Convex ℝ (admissibleControls tf) :=
  fun _ hu _ hv _ _ ha hb hab t ht k ↦
    convex_Icc (0 : ℝ) (9 / 10) (hu t ht k) (hv t ht k) ha hb hab

end Papers.arxiv_2602_13208
