module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trang H. Tran, Luis Nunes Vicente,
   "Stochastic block coordinate and function alternation for multi-objective optimization and
   learning", arXiv:2605.12432 (v1), https://arxiv.org/abs/2605.12432. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2605_12432.Algorithm

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assumptions 3.1–3.4 and Stochastic Iterate Bounds (Lemma A.1)

This module formalizes the standing assumptions of Section 3 and the foundational gradient and
step-size bounds of Appendix A of Trang H. Tran and Luis Nunes Vicente,
*Stochastic block coordinate and function alternation for multi-objective optimization and learning*
(`arXiv:2605.12432v1`):

- **Assumption 3.1 (`\label{assump:L}`, `HasSmoothLowerBoundedObjectives`)**: each objective
  `f_k` is `L`-smooth (`TauCeti.HasLipschitzGrad L (f k) (gradF k)`) with `0 < L`, and the
  weighted-sum function `F_m` is bounded below by `fStar` (`∀ x, fStar ≤ weightedSumObj m f x`).
- **Assumption 3.2 (`\label{assump:conds}`, `HasUnbiasedBoundedStochGrad`)**: for every objective
  `k : Fin q`, point `x : EuclideanSpace ℝ (Fin n)`, and step `(t, i, j)`, the stochastic
  gradient estimator `g_k(x, ξ^{t,i,j})` is jointly measurable, adapted (`ξ^{t,i,j}` is
  `ℱ_{r+1}`-measurable and independent of `ℱ_r` where `r = (t * s + i) * p + j`), integrable
  (including square-integrable norm), unbiased (`𝔼[g_k(x, ξ^{t,i,j})] = ∇ f_k(x)`), and has
  second moment bounded by `σ ^ 2` (`𝔼[‖g_k(x, ξ^{t,i,j})‖ ^ 2] ≤ σ ^ 2`). We also formulate
  the trajectory-localized variant `HasUnbiasedBoundedStochGradOn S` restricting the pointwise
  unbiasedness and second-moment assumptions to a measurable set `S` containing the iterates.
- **Assumption 3.3 (`\label{assump:convex}`, `HasConvexBoundedIterates`)**: each `f_k` is convex
  on `ℝ^n`, `xStar` globally minimizes `F_m`, and the outer iterates satisfy
  `‖x^{t,0,0} - xStar‖ ≤ Δ` almost surely for `t < T`.
- **Assumption 3.4**: `F_m` satisfies the `μ`-Polyak–Łojasiewicz condition
  `TauCeti.IsPolyakLojasiewicz μ fStar (weightedSumObj m f) (weightedSumGrad m gradF)` from
  `PaperLib.Optimization.FirstOrder.ProximalGradient`.
- **Joint PL/bounded-gradient collapse** (`weightedSumObj_eq_const_of_assump_pl`): proving that
  imposing Assumptions 3.1, 3.2, and 3.4 globally on all of `ℝ^n` (`0 < s`, `0 < p`) forces
  `F_m(x) = fStar` identically, motivating the localized hypothesis `HasUnbiasedBoundedStochGradOn`.
- **Lemma A.1**: proving `‖∇ f_k(x)‖ ≤ σ`, `‖∇ F_m(x)‖ ≤ σ`,
  conditional and total squared step bounds
  `𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖ ^ 2 | ℱ_{t,i,j}] ≤ α_t^2 σ^2` and
  `𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖ ^ 2] ≤ α_t^2 σ^2`, and `𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖] ≤ |α_t| σ`
  automatically via Tonelli's theorem without extra iterate-integrability hypotheses.

## Main declarations

- `Papers.arxiv_2605_12432.HasSmoothLowerBoundedObjectives`,
  `Papers.arxiv_2605_12432.HasUnbiasedBoundedStochGradOn`,
  `Papers.arxiv_2605_12432.HasUnbiasedBoundedStochGrad`,
  `Papers.arxiv_2605_12432.HasConvexBoundedIterates`.
- `Papers.arxiv_2605_12432.weightedSumObj_eq_const_of_assump_pl`.
- `Papers.arxiv_2605_12432.norm_grad_le_of_assump`,
  `Papers.arxiv_2605_12432.norm_weightedSumGrad_le_of_assump` (`Lemma A.1(a)`).
- `Papers.arxiv_2605_12432.integrable_norm_sq_stochGrad_iterate_on`,
  `Papers.arxiv_2605_12432.condExp_and_integral_norm_step_sq_le_on`,
  `Papers.arxiv_2605_12432.condExp_and_integral_norm_step_sq_le`,
  `Papers.arxiv_2605_12432.integral_norm_step_le_on`,
  `Papers.arxiv_2605_12432.integral_norm_step_le` (`Lemma A.1(b)`).

## Source correspondence

- Section 3 and Appendix A (`\label{lem:bounds}`, lines 752–791).

## Formalization Notes

- Assumptions 3.1, 3.2, and 3.4 imposed globally on `ℝ^n` (`0 < s`, `0 < p`) force `F_m` to be
  identically constant (`weightedSumObj_eq_const_of_assump_pl`). `HasUnbiasedBoundedStochGradOn S`
  provides the trajectory-localized assumption supporting non-constant `μ`-PL objectives.
-/

public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

/-! ### Standing assumptions (Assumptions 3.1–3.4) -/

/-- **Assumption 3.1**: each objective `f_k` is `L`-smooth (`0 < L`) and the
weighted-sum objective `F_m` is bounded below by `fStar` (`∀ x, fStar ≤ weightedSumObj m f x`). -/
def HasSmoothLowerBoundedObjectives {n q : ℕ} (L : ℝ)
    (f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : Fin q → ℕ) (fStar : ℝ) : Prop :=
  0 < L ∧ (∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), fStar ≤ weightedSumObj m f x

/-- Definitional formula for `HasSmoothLowerBoundedObjectives`. -/
theorem hasSmoothLowerBoundedObjectives_def {n q : ℕ} (L : ℝ)
    (f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : Fin q → ℕ) (fStar : ℝ) :
    HasSmoothLowerBoundedObjectives L f gradF m fStar =
      (0 < L ∧ (∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), fStar ≤ weightedSumObj m f x) := by rfl

/-- Unfolding characterization of `HasSmoothLowerBoundedObjectives`. -/
@[simp, grind =]
theorem hasSmoothLowerBoundedObjectives_iff {n q : ℕ} {L : ℝ}
    {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ} {fStar : ℝ} :
    HasSmoothLowerBoundedObjectives L f gradF m fStar ↔
      0 < L ∧ (∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), fStar ≤ weightedSumObj m f x := by rfl

/-- **Localized Assumption 3.2**: at every step `(t, i, j)`, the stochastic gradient oracle
`g_k(x, ξ^{t,i,j})` is jointly measurable, adapted (`ξ^{t,i,j}` is `ℱ_{r+1}`-measurable and
independent of `ℱ_r`), and for every `x ∈ S` is square-integrable, unbiased, and has second
moment bounded by `σ ^ 2`. -/
def HasUnbiasedBoundedStochGradOn {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ k : Fin q, Measurable (Function.uncurry (g k))) ∧
    (∀ (t : ℕ) (i : Fin s) (j : Fin p),
      Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] (ξ t i j) ∧
      Indep (MeasurableSpace.comap (ξ t i j) inferInstance)
        (ℱ (lexStepIndex s p t i.1 j.1)) P ∧
      (∀ (k : Fin q), ∀ x ∈ S,
        Integrable (fun ω ↦ g k x (ξ t i j ω)) P ∧
        Integrable (fun ω ↦ ‖g k x (ξ t i j ω)‖ ^ 2) P ∧
        (∫ ω, g k x (ξ t i j ω) ∂P) = gradF k x ∧
        (∫ ω, ‖g k x (ξ t i j ω)‖ ^ 2 ∂P) ≤ σ ^ 2))

/-- Definitional formula for `HasUnbiasedBoundedStochGradOn`. -/
theorem hasUnbiasedBoundedStochGradOn_def {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (σ : ℝ) :
    HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ =
      (0 ≤ σ ∧
        (∀ k : Fin q, Measurable (Function.uncurry (g k))) ∧
        (∀ (t : ℕ) (i : Fin s) (j : Fin p),
          Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] (ξ t i j) ∧
          Indep (MeasurableSpace.comap (ξ t i j) inferInstance)
            (ℱ (lexStepIndex s p t i.1 j.1)) P ∧
          (∀ (k : Fin q), ∀ x ∈ S,
            Integrable (fun ω ↦ g k x (ξ t i j ω)) P ∧
            Integrable (fun ω ↦ ‖g k x (ξ t i j ω)‖ ^ 2) P ∧
            (∫ ω, g k x (ξ t i j ω) ∂P) = gradF k x ∧
            (∫ ω, ‖g k x (ξ t i j ω)‖ ^ 2 ∂P) ≤ σ ^ 2))) := by rfl

/-- Unfolding characterization of `HasUnbiasedBoundedStochGradOn`. -/
@[simp, grind =]
theorem hasUnbiasedBoundedStochGradOn_iff {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ} :
    HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ ↔
      0 ≤ σ ∧
        (∀ k : Fin q, Measurable (Function.uncurry (g k))) ∧
        (∀ (t : ℕ) (i : Fin s) (j : Fin p),
          Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] (ξ t i j) ∧
          Indep (MeasurableSpace.comap (ξ t i j) inferInstance)
            (ℱ (lexStepIndex s p t i.1 j.1)) P ∧
          (∀ (k : Fin q), ∀ x ∈ S,
            Integrable (fun ω ↦ g k x (ξ t i j ω)) P ∧
            Integrable (fun ω ↦ ‖g k x (ξ t i j ω)‖ ^ 2) P ∧
            (∫ ω, g k x (ξ t i j ω) ∂P) = gradF k x ∧
            (∫ ω, ‖g k x (ξ t i j ω)‖ ^ 2 ∂P) ≤ σ ^ 2)) := by rfl

/-- **Assumption 3.2**: global version of
`HasUnbiasedBoundedStochGradOn` on `Set.univ` (`∀ x : EuclideanSpace ℝ (Fin n)`). -/
def HasUnbiasedBoundedStochGrad {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ k : Fin q, Measurable (Function.uncurry (g k))) ∧
    (∀ (t : ℕ) (i : Fin s) (j : Fin p),
      Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] (ξ t i j) ∧
      Indep (MeasurableSpace.comap (ξ t i j) inferInstance)
        (ℱ (lexStepIndex s p t i.1 j.1)) P ∧
      (∀ (k : Fin q) (x : EuclideanSpace ℝ (Fin n)),
        Integrable (fun ω ↦ g k x (ξ t i j ω)) P ∧
        Integrable (fun ω ↦ ‖g k x (ξ t i j ω)‖ ^ 2) P ∧
        (∫ ω, g k x (ξ t i j ω) ∂P) = gradF k x ∧
        (∫ ω, ‖g k x (ξ t i j ω)‖ ^ 2 ∂P) ≤ σ ^ 2))

/-- Definitional formula for `HasUnbiasedBoundedStochGrad`. -/
theorem hasUnbiasedBoundedStochGrad_def {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (σ : ℝ) :
    HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ =
      (0 ≤ σ ∧
        (∀ k : Fin q, Measurable (Function.uncurry (g k))) ∧
        (∀ (t : ℕ) (i : Fin s) (j : Fin p),
          Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] (ξ t i j) ∧
          Indep (MeasurableSpace.comap (ξ t i j) inferInstance)
            (ℱ (lexStepIndex s p t i.1 j.1)) P ∧
          (∀ (k : Fin q) (x : EuclideanSpace ℝ (Fin n)),
            Integrable (fun ω ↦ g k x (ξ t i j ω)) P ∧
            Integrable (fun ω ↦ ‖g k x (ξ t i j ω)‖ ^ 2) P ∧
            (∫ ω, g k x (ξ t i j ω) ∂P) = gradF k x ∧
            (∫ ω, ‖g k x (ξ t i j ω)‖ ^ 2 ∂P) ≤ σ ^ 2))) := by rfl

/-- Unfolding characterization of `HasUnbiasedBoundedStochGrad`. -/
@[simp, grind =]
theorem hasUnbiasedBoundedStochGrad_iff {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ} :
    HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ ↔
      0 ≤ σ ∧
        (∀ k : Fin q, Measurable (Function.uncurry (g k))) ∧
        (∀ (t : ℕ) (i : Fin s) (j : Fin p),
          Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] (ξ t i j) ∧
          Indep (MeasurableSpace.comap (ξ t i j) inferInstance)
            (ℱ (lexStepIndex s p t i.1 j.1)) P ∧
          (∀ (k : Fin q) (x : EuclideanSpace ℝ (Fin n)),
            Integrable (fun ω ↦ g k x (ξ t i j ω)) P ∧
            Integrable (fun ω ↦ ‖g k x (ξ t i j ω)‖ ^ 2) P ∧
            (∫ ω, g k x (ξ t i j ω) ∂P) = gradF k x ∧
            (∫ ω, ‖g k x (ξ t i j ω)‖ ^ 2 ∂P) ≤ σ ^ 2)) := by rfl

/-- Global `HasUnbiasedBoundedStochGrad` implies `HasUnbiasedBoundedStochGradOn S` for any `S`. -/
theorem HasUnbiasedBoundedStochGrad.on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (h : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ := by
  refine ⟨h.1, h.2.1, fun t i j ↦ ?_⟩
  obtain ⟨hm, hi, ho⟩ := h.2.2 t i j
  exact ⟨hm, hi, fun k x _ ↦ ho k x⟩

/-- **Assumption 3.3**: each objective `f_k` is convex on `ℝ^n`,
`xStar` is a global minimizer of `F_m`, and the outer iterates satisfy `‖x^{t,0,0}(ω) - xStar‖ ≤ Δ`
almost surely for all `t < T` (`0 ≤ Δ`). -/
def HasConvexBoundedIterates {n s q p : ℕ} {Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (BP : BlockPartition n s)
    (f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ) (m : Fin q → ℕ)
    (xStar : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (T : ℕ) : Prop :=
  (∀ k : Fin q, ConvexOn ℝ Set.univ (f k)) ∧
    IsMinOn (weightedSumObj m f) Set.univ xStar ∧
    0 ≤ Δ ∧
    ∀ t : ℕ, t < T →
      ∀ᵐ ω ∂P,
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
          xStar‖ ≤ Δ

/-- Definitional formula for `HasConvexBoundedIterates`. -/
theorem hasConvexBoundedIterates_def {n s q p : ℕ} {Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (BP : BlockPartition n s)
    (f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ) (m : Fin q → ℕ)
    (xStar : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (T : ℕ) :
    HasConvexBoundedIterates P BP f m xStar Δ x₀ α σ_perm π g ξ T =
      ((∀ k : Fin q, ConvexOn ℝ Set.univ (f k)) ∧
        IsMinOn (weightedSumObj m f) Set.univ xStar ∧
        0 ≤ Δ ∧
        ∀ t : ℕ, t < T →
          ∀ᵐ ω ∂P,
            ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
              xStar‖ ≤ Δ) := by rfl

/-- Unfolding characterization of `HasConvexBoundedIterates`. -/
@[simp, grind =]
theorem hasConvexBoundedIterates_iff {n s q p : ℕ} {Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {BP : BlockPartition n s}
    {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ} {m : Fin q → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ_perm : ℕ → Equiv.Perm (Fin s)}
    {π : ℕ → Fin s → Fin p → Fin q}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {T : ℕ} :
    HasConvexBoundedIterates P BP f m xStar Δ x₀ α σ_perm π g ξ T ↔
      (∀ k : Fin q, ConvexOn ℝ Set.univ (f k)) ∧
        IsMinOn (weightedSumObj m f) Set.univ xStar ∧
        0 ≤ Δ ∧
        ∀ t : ℕ, t < T →
          ∀ᵐ ω ∂P,
            ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
              xStar‖ ≤ Δ := by rfl

/-! ### Lemma A.1: gradient norm and step bounds -/

section LemmaBounds

/-- Jensen bound `‖∫ ω, Z ω ∂P‖ ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P` on a probability space. -/
theorem norm_integral_sq_le_integral_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Ω → E} (hZ : Integrable Z P) (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    ‖∫ ω, Z ω ∂P‖ ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
  have h1 : ‖∫ ω, Z ω ∂P‖ ≤ ∫ ω, ‖Z ω‖ ∂P := norm_integral_le_integral_norm Z
  have h2 : (∫ ω, ‖Z ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
    have hj := ConvexOn.map_integral_le (g := fun r : ℝ ↦ r ^ 2)
      (convexOn_pow 2) (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (norm_nonneg (Z ω))) hZ.norm hZ2
    simpa using hj
  exact (sq_le_sq' (by linarith [norm_nonneg (∫ ω, Z ω ∂P)]) h1).trans h2

/-- Scalar Jensen bound `(∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, (X ω) ^ 2 ∂P` on a probability space. -/
theorem integral_sq_le_integral_pow_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, (X ω) ^ 2 ∂P := by
  have hj := ConvexOn.map_integral_le (g := fun r : ℝ ↦ r ^ 2)
    ((by decide : Even 2).convexOn_pow) (continuous_pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hX hX2
  simpa using hj

/-- **Lemma A.1(a), localized Part 1**: under `HasUnbiasedBoundedStochGradOn S`, every true
objective gradient satisfies `‖∇ f_k(x)‖ ≤ σ` for all `x ∈ S`. -/
theorem norm_grad_le_of_assump_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hs : 0 < s) (hp : 0 < p)
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (k : Fin q) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    ‖gradF k x‖ ≤ σ := by
  obtain ⟨hσ, _, hstep⟩ := hcond
  obtain ⟨_, _, horacle⟩ := hstep 0 ⟨0, hs⟩ ⟨0, hp⟩
  obtain ⟨hint, hint2, hunb, hbd⟩ := horacle k x hx
  have hsq : ‖gradF k x‖ ^ 2 ≤ σ ^ 2 := by
    calc ‖gradF k x‖ ^ 2
        = ‖∫ ω, g k x (ξ 0 ⟨0, hs⟩ ⟨0, hp⟩ ω) ∂P‖ ^ 2 := by rw [hunb]
      _ ≤ ∫ ω, ‖g k x (ξ 0 ⟨0, hs⟩ ⟨0, hp⟩ ω)‖ ^ 2 ∂P :=
          norm_integral_sq_le_integral_norm_sq hint hint2
      _ ≤ σ ^ 2 := hbd
  nlinarith [norm_nonneg (gradF k x)]

/-- **Lemma A.1(a), Part 1**: under Assumption 3.2, every true objective
gradient satisfies `‖∇ f_k(x)‖ ≤ σ`. -/
theorem norm_grad_le_of_assump {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hs : 0 < s) (hp : 0 < p)
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (k : Fin q) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradF k x‖ ≤ σ :=
  norm_grad_le_of_assump_on hs hp (hcond.on Set.univ) k (Set.mem_univ x)

/-- **Lemma A.1(a), localized Part 2**: under `HasUnbiasedBoundedStochGradOn S`, the weighted-sum
gradient satisfies `‖∇ F_m(x)‖ ≤ σ` for all `x ∈ S`. -/
theorem norm_weightedSumGrad_le_of_assump_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hs : 0 < s) (hp : 0 < p)
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (m : Fin q → ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    ‖weightedSumGrad m gradF x‖ ≤ σ := by
  have hσ : 0 ≤ σ := hcond.1
  set M : ℝ := ∑ r : Fin q, (m r : ℝ)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ Nat.cast_nonneg _
  have hw_nonneg : ∀ k : Fin q, 0 ≤ (m k : ℝ) / M :=
    fun k ↦ div_nonneg (Nat.cast_nonneg _) hM_nonneg
  have hsum_le_one : ∑ k : Fin q, (m k : ℝ) / M ≤ 1 := by
    rw [← Finset.sum_div]
    by_cases hM0 : M = 0
    · simp [hM0]
    · rw [div_self hM0]
  calc ‖weightedSumGrad m gradF x‖
      = ‖∑ k : Fin q, ((m k : ℝ) / M) • gradF k x‖ := by rw [weightedSumGrad_def]
    _ ≤ ∑ k : Fin q, ‖((m k : ℝ) / M) • gradF k x‖ := norm_sum_le _ _
    _ = ∑ k : Fin q, ((m k : ℝ) / M) * ‖gradF k x‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg k)]
    _ ≤ ∑ k : Fin q, ((m k : ℝ) / M) * σ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (norm_grad_le_of_assump_on hs hp hcond k hx) (hw_nonneg k)
    _ = (∑ k : Fin q, (m k : ℝ) / M) * σ := by rw [← Finset.sum_mul]
    _ ≤ 1 * σ := mul_le_mul_of_nonneg_right hsum_le_one hσ
    _ = σ := one_mul σ

/-- **Lemma A.1(a), Part 2**: under Assumption 3.2, the weighted-sum
gradient satisfies `‖∇ F_m(x)‖ ≤ σ`. -/
theorem norm_weightedSumGrad_le_of_assump {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hs : 0 < s) (hp : 0 < p)
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (m : Fin q → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖weightedSumGrad m gradF x‖ ≤ σ :=
  norm_weightedSumGrad_le_of_assump_on hs hp (hcond.on Set.univ) m (Set.mem_univ x)

/-- **Joint degeneracy of global Assumptions 3.1, 3.2, and 3.4**: if `0 < s`, `0 < p`, every
`f_k` is `L`-smooth with `0 < L`, `HasUnbiasedBoundedStochGrad` holds globally on `ℝ^n`, and
`weightedSumObj m f` satisfies `TauCeti.IsPolyakLojasiewicz μ fStar`, then
`weightedSumObj m f x = fStar` identically for all `x : EuclideanSpace ℝ (Fin n)`. -/
theorem weightedSumObj_eq_const_of_assump_pl {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L μ fStar σ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {m : Fin q → ℕ}
    (hs : 0 < s) (hp : 0 < p)
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (weightedSumObj m f) (weightedSumGrad m gradF)) :
    ∀ x : EuclideanSpace ℝ (Fin n), weightedSumObj m f x = fStar := by
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL.1.le hL.2.1
  let F := weightedSumObj m f
  let G := weightedSumGrad m gradF
  let step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ y + (1 / L) • G y
  have hstep_grow : ∀ y : EuclideanSpace ℝ (Fin n),
      (1 + μ / L) * (F y - fStar) ≤ F (step y) - fStar := by
    intro y
    have hneg := hF_smooth.neg.apply_le_add_inner_add_div_norm_sq y (step y)
    simp only [Pi.neg_apply, inner_neg_left] at hneg
    have hdiff : step y - y = (1 / L) • G y := add_sub_cancel_left y ((1 / L) • G y)
    have hinner : ⟪G y, step y - y⟫_ℝ - L / 2 * ‖step y - y‖ ^ 2 =
        1 / (2 * L) * ‖G y‖ ^ 2 := by
      rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (div_nonneg zero_le_one hL.1.le)]
      have hL_ne : L ≠ 0 := hL.1.ne'
      field_simp
      ring
    have hF_le : F y + 1 / (2 * L) * ‖G y‖ ^ 2 ≤ F (step y) := by
      dsimp only [F, G]
      linarith
    have hpl_y := hpl.two_mul_sub_le_norm_sq y
    have hmul : (μ / L) * (F y - fStar) ≤ 1 / (2 * L) * ‖G y‖ ^ 2 := by
      have hdiv : (1 / (2 * L)) * (2 * μ * (F y - fStar)) ≤ 1 / (2 * L) * ‖G y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hpl_y (div_nonneg zero_le_one (mul_pos two_pos hL.1).le)
      have hL_ne : L ≠ 0 := hL.1.ne'
      linarith [show (1 / (2 * L)) * (2 * μ * (F y - fStar)) = (μ / L) * (F y - fStar) by
        field_simp]
    linarith
  have hiter_grow : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)),
      (1 + μ / L) ^ k * (F y - fStar) ≤ F (step^[k] y) - fStar := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hμ_pos : 0 < μ := hpl.pos
      have hL_pos : 0 < L := hL.1
      have h1 : 0 ≤ 1 + μ / L := by positivity
      exact (mul_le_mul_of_nonneg_left ih h1).trans (hstep_grow (step^[k] y))
  have hupper : ∀ y : EuclideanSpace ℝ (Fin n), F y - fStar ≤ σ ^ 2 / (2 * μ) := by
    intro y
    have hg : ‖G y‖ ≤ σ := norm_weightedSumGrad_le_of_assump hs hp hcond m y
    have hsq : ‖G y‖ ^ 2 ≤ σ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (G y), hcond.1]) hg
    have h2μ : 0 < 2 * μ := mul_pos two_pos hpl.pos
    rw [le_div_iff₀ h2μ]
    linarith [hpl.two_mul_sub_le_norm_sq y]
  intro x
  by_contra hne
  have hpos : 0 < F x - fStar :=
    lt_of_le_of_ne (hpl.sub_nonneg x) (fun h ↦ hne (sub_eq_zero.mp h.symm))
  have hr_pos : 0 < μ / L := div_pos hpl.pos hL.1
  obtain ⟨k, hk⟩ := exists_nat_gt ((σ ^ 2 / (2 * μ)) / ((μ / L) * (F x - fStar)))
  have hbern : 1 + (k : ℝ) * (μ / L) ≤ (1 + μ / L) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have h1 : (1 + (k : ℝ) * (μ / L)) * (F x - fStar) ≤ σ ^ 2 / (2 * μ) :=
    (mul_le_mul_of_nonneg_right hbern hpos.le).trans ((hiter_grow k x).trans (hupper (step^[k] x)))
  have hden : 0 < (μ / L) * (F x - fStar) := mul_pos hr_pos hpos
  have hk_mul : σ ^ 2 / (2 * μ) < (k : ℝ) * ((μ / L) * (F x - fStar)) := (div_lt_iff₀ hden).mp hk
  linarith

section StepBounds

variable {n s q p : ℕ} {Ξ : Type*}

/-- Single-step norm identity
`‖x^{t,i,j+1} - x^{t,i,j}‖ = |α_t| * ‖U_{σ_t(i)}† g_{π_{t,i}(j)}(x^{t,i,j}, ξ^{t,i,j})‖`
(`Appendix A`, line 774). -/
theorem norm_blockSmooIterate_step_sub (BP : BlockPartition n s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p) :
    ‖blockSmooIterate BP x₀ α σ_perm π g ξ t i (j + 1) -
      blockSmooIterate BP x₀ α σ_perm π g ξ t i j‖ =
      |α t| * ‖BP.blockProj (σ_perm t ⟨i, hi⟩)
        (g (π t ⟨i, hi⟩ ⟨j, hj⟩) (blockSmooIterate BP x₀ α σ_perm π g ξ t i j)
          (ξ t ⟨i, hi⟩ ⟨j, hj⟩))‖ := by
  rw [blockSmooIterate_succ_inner BP x₀ α σ_perm π g ξ t hi hj, blockSmooStep_def,
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    (BP.blockEmbed (σ_perm t ⟨i, hi⟩)).norm_map]

/-- Single-step squared-norm upper bound
`‖x^{t,i,j+1} - x^{t,i,j}‖ ^ 2 ≤ α_t ^ 2 * ‖g_{π_{t,i}(j)}(x^{t,i,j}, ξ^{t,i,j})‖ ^ 2`. -/
theorem norm_sq_blockSmooIterate_step_sub_le (BP : BlockPartition n s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p) :
    ‖blockSmooIterate BP x₀ α σ_perm π g ξ t i (j + 1) -
      blockSmooIterate BP x₀ α σ_perm π g ξ t i j‖ ^ 2 ≤
      (α t) ^ 2 * ‖g (π t ⟨i, hi⟩ ⟨j, hj⟩) (blockSmooIterate BP x₀ α σ_perm π g ξ t i j)
        (ξ t ⟨i, hi⟩ ⟨j, hj⟩)‖ ^ 2 := by
  rw [norm_blockSmooIterate_step_sub BP x₀ α σ_perm π g ξ t hi hj, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (BP.norm_blockProj_le _ _))
    (sq_nonneg _)

end StepBounds

/-- Automatic Tonelli square-integrability of the stochastic gradient evaluated at iterate
`x^{t,i,j}` whenever `x^{t,i,j} ∈ S` almost surely and `HasUnbiasedBoundedStochGradOn S` holds. -/
theorem integrable_norm_sq_stochGrad_iterate_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    {t i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (k : Fin q) :
    Integrable (fun ω ↦
      ‖g k (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)
        (ξ t ⟨i, hi⟩ ⟨j, hj⟩ ω)‖ ^ 2) P ∧
      (∫ ω,
        ‖g k (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)
          (ξ t ⟨i, hi⟩ ⟨j, hj⟩ ω)‖ ^ 2 ∂P) ≤ σ ^ 2 := by
  classical
  let X : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
  let iFin : Fin s := ⟨i, hi⟩
  let jFin : Fin p := ⟨j, hj⟩
  obtain ⟨hσ, hg_meas, hstep⟩ := hcond
  obtain ⟨hξ_meas_step, hindep_step, horacle⟩ := hstep t iFin jFin
  have hX_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] X :=
    stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)
  let φ : EuclideanSpace ℝ (Fin n) → Ξ → ℝ :=
    fun x y ↦ if x ∈ S then ‖g k x y‖ ^ 2 else 0
  have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
    have hmeas : Measurable (Function.uncurry φ) :=
      Measurable.ite (hS.preimage measurable_fst) ((hg_meas k).norm.pow_const 2) measurable_const
    exact hmeas.stronglyMeasurable
  have hφ_nn : ∀ x y, 0 ≤ φ x y := fun x y ↦ by
    dsimp [φ]; split_ifs <;> positivity
  have hφ_int : ∀ x, Integrable (fun ω ↦ φ x (ξ t iFin jFin ω)) P := fun x ↦ by
    by_cases hx : x ∈ S
    · simpa [φ, hx] using (horacle k x hx).2.1
    · simp [φ, hx]
  have hφ_le : ∀ x, (∫ ω, φ x (ξ t iFin jFin ω) ∂P) ≤ σ ^ 2 := fun x ↦ by
    by_cases hx : x ∈ S
    · simpa [φ, hx] using (horacle k x hx).2.2.2
    · simpa [φ, hx] using sq_nonneg σ
  have hton := integrable_comp_of_indep_nonneg (ℱ.le (lexStepIndex s p t i j))
    hX_sm.measurable (hξ_meas_step.mono (ℱ.le _) le_rfl) hindep_step hφ_sm hφ_nn hφ_int hφ_le
  have hae : (fun ω ↦ φ (X ω) (ξ t iFin jFin ω)) =ᵐ[P]
      fun ω ↦ ‖g k (X ω) (ξ t iFin jFin ω)‖ ^ 2 := by
    filter_upwards [hx_in] with ω hω
    simp [φ, X, hω]
  exact ⟨hton.1.congr hae, (integral_congr_ae hae).symm ▸ hton.2⟩

/-- **Lemma A.1(b), localized Conditional & Total Squared-Norm Bound**:
under `HasUnbiasedBoundedStochGradOn S` (with `S` measurable and containing `x^{t,i,j}` a.s.),
`𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖ ^ 2 | ℱ_{t,i,j}] ≤ᵃ.ᵉ. α_t ^ 2 σ ^ 2` and
`𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖ ^ 2] ≤ α_t ^ 2 σ ^ 2`. -/
theorem condExp_and_integral_norm_step_sq_le_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (P[fun ω ↦
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2 |
        ℱ (lexStepIndex s p t i j)] ≤ᵐ[P] fun _ ↦ (α t) ^ 2 * σ ^ 2) ∧
    (∫ ω,
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2 ∂P) ≤
      (α t) ^ 2 * σ ^ 2 := by
  let iFin : Fin s := ⟨i, hi⟩
  let jFin : Fin p := ⟨j, hj⟩
  let X : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
  let diffSq : Ω → ℝ :=
    fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
      X ω‖ ^ 2
  let boundFn : Ω → ℝ :=
    fun ω ↦ (α t) ^ 2 * ‖g (π t iFin jFin) (X ω) (ξ t iFin jFin ω)‖ ^ 2
  have hg_int := integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hi hj
    hx_in (π t iFin jFin)
  obtain ⟨_, hg_meas, hstep⟩ := hcond
  obtain ⟨hξ_meas_step, hindep_step, horacle⟩ := hstep t iFin jFin
  have hX_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] X :=
    stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)
  have hdiff_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j + 1)] diffSq := by
    have hX1 : StronglyMeasurable[ℱ (lexStepIndex s p t i j + 1)]
        (fun ω ↦ blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω)
          t i (j + 1)) := by
      rw [← lexStepIndex_succ_inner]
      exact stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)
    have hX0 : StronglyMeasurable[ℱ (lexStepIndex s p t i j + 1)] X :=
      hX_sm.mono (ℱ.mono (Nat.le_succ _))
    exact ((hX1.sub hX0).norm.pow 2)
  have hbound_int : Integrable boundFn P := hg_int.1.const_mul ((α t) ^ 2)
  have hdiff_int : Integrable diffSq P := by
    refine hbound_int.mono' (hdiff_sm.mono (ℱ.le _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hi hj
  have hce_mono : P[diffSq | ℱ (lexStepIndex s p t i j)] ≤ᵐ[P]
      P[boundFn | ℱ (lexStepIndex s p t i j)] :=
    condExp_mono hdiff_int hbound_int (Filter.Eventually.of_forall fun ω ↦
      norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t hi hj)
  let φ : EuclideanSpace ℝ (Fin n) → Ξ → ℝ :=
    fun x y ↦ (α t) ^ 2 * ‖g (π t iFin jFin) x y‖ ^ 2
  have hφ_sm : StronglyMeasurable (Function.uncurry φ) :=
    (measurable_const.mul ((hg_meas (π t iFin jFin)).norm.pow_const 2)).stronglyMeasurable
  have hξ_meas : Measurable (ξ t iFin jFin) := hξ_meas_step.mono (ℱ.le _) le_rfl
  have hce_eq := condExp_comp_ae_eq_of_indep (ℱ.le (lexStepIndex s p t i j))
    hX_sm.measurable hξ_meas hindep_step hφ_sm hbound_int
  have hce_bound : P[diffSq | ℱ (lexStepIndex s p t i j)] ≤ᵐ[P] fun _ ↦ (α t) ^ 2 * σ ^ 2 := by
    filter_upwards [hce_mono, hce_eq, hx_in] with ω h1 h2 hω_in
    calc P[diffSq | ℱ (lexStepIndex s p t i j)] ω
        ≤ P[boundFn | ℱ (lexStepIndex s p t i j)] ω := h1
      _ = ∫ ω', (α t) ^ 2 * ‖g (π t iFin jFin) (X ω) (ξ t iFin jFin ω')‖ ^ 2 ∂P := h2
      _ = (α t) ^ 2 * ∫ ω', ‖g (π t iFin jFin) (X ω) (ξ t iFin jFin ω')‖ ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ (α t) ^ 2 * σ ^ 2 :=
          mul_le_mul_of_nonneg_left (horacle (π t iFin jFin) (X ω) hω_in).2.2.2 (sq_nonneg _)
  refine ⟨hce_bound, ?_⟩
  calc ∫ ω, diffSq ω ∂P
      = ∫ ω, P[diffSq | ℱ (lexStepIndex s p t i j)] ω ∂P := (integral_condExp (ℱ.le _)).symm
    _ ≤ ∫ _ω : Ω, (α t) ^ 2 * σ ^ 2 ∂P :=
        integral_mono_ae integrable_condExp (integrable_const _) hce_bound
    _ = (α t) ^ 2 * σ ^ 2 := by simp

/-- **Lemma A.1(b), Conditional & Total Squared-Norm Bound**:
`𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖ ^ 2 | ℱ_{t,i,j}] ≤ᵃ.ᵉ. α_t ^ 2 σ ^ 2` and
`𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖ ^ 2] ≤ α_t ^ 2 σ ^ 2`. -/
theorem condExp_and_integral_norm_step_sq_le {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p) :
    (P[fun ω ↦
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2 |
        ℱ (lexStepIndex s p t i j)] ≤ᵐ[P] fun _ ↦ (α t) ^ 2 * σ ^ 2) ∧
    (∫ ω,
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2 ∂P) ≤
      (α t) ^ 2 * σ ^ 2 :=
  condExp_and_integral_norm_step_sq_le_on MeasurableSet.univ BP hx₀ α σ_perm π
    (hcond.on Set.univ) t hi hj (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)

/-- **Lemma A.1(b), localized Total First-Moment Step Bound**:
`𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖] ≤ |α_t| σ` under `HasUnbiasedBoundedStochGradOn S`. -/
theorem integral_norm_step_le_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (∫ ω,
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ∂P) ≤
      |α t| * σ := by
  let diffNorm : Ω → ℝ :=
    fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖
  have hσ : 0 ≤ σ := hcond.1
  have hg_int := integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hi hj
    hx_in (π t ⟨i, hi⟩ ⟨j, hj⟩)
  have hstep_sq : (∫ ω, (diffNorm ω) ^ 2 ∂P) ≤ (α t) ^ 2 * σ ^ 2 :=
    (condExp_and_integral_norm_step_sq_le_on hS BP hx₀ α σ_perm π hcond t hi hj hx_in).2
  obtain ⟨_, hg_meas, hstep⟩ := hcond
  have hdiff_sm : StronglyMeasurable diffNorm := by
    have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _)
    have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)).mono (ℱ.le _)
    exact (h1.sub h0).norm
  have hdiff2_int : Integrable (fun ω ↦ (diffNorm ω) ^ 2) P := by
    have hbound_int : Integrable (fun ω ↦
        (α t) ^ 2 * ‖g (π t ⟨i, hi⟩ ⟨j, hj⟩)
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)
          (ξ t ⟨i, hi⟩ ⟨j, hj⟩ ω)‖ ^ 2) P :=
      hg_int.1.const_mul ((α t) ^ 2)
    refine hbound_int.mono' (hdiff_sm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hi hj
  have hdiff1_int : Integrable diffNorm P :=
    (memLp_two_iff_integrable_sq hdiff_sm.aestronglyMeasurable).mpr hdiff2_int |>.integrable
      one_le_two
  have hsq : (∫ ω, diffNorm ω ∂P) ^ 2 ≤ (|α t| * σ) ^ 2 := by
    calc (∫ ω, diffNorm ω ∂P) ^ 2
        ≤ ∫ ω, (diffNorm ω) ^ 2 ∂P := integral_sq_le_integral_pow_two hdiff1_int hdiff2_int
      _ ≤ (α t) ^ 2 * σ ^ 2 := hstep_sq
      _ = (|α t| * σ) ^ 2 := by rw [mul_pow, sq_abs]
  have hnonneg_lhs : 0 ≤ ∫ ω, diffNorm ω ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have hnonneg_rhs : 0 ≤ |α t| * σ := mul_nonneg (abs_nonneg _) hσ
  nlinarith

/-- **Lemma A.1(b), Total First-Moment Step Bound**:
`𝔼[‖x^{t,i,j+1} - x^{t,i,j}‖] ≤ |α_t| σ` (in particular `≤ α_t σ` for `0 ≤ α_t`). -/
theorem integral_norm_step_le {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p) :
    (∫ ω,
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ∂P) ≤
      |α t| * σ :=
  integral_norm_step_le_on MeasurableSet.univ BP hx₀ α σ_perm π (hcond.on Set.univ) t hi hj
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)

end LemmaBounds

end Papers.arxiv_2605_12432
