module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Proper Scoring Rules for Unnormalized Statistical Models

This module formalizes the foundational setup and propriety theory for scoring rules induced by
linear operators and concave generators (Sections 2.1–2.2, Section 3.1, and Appendix A.1 of
`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.IsParametricDensityModel`: positive, normalized, identifiable
  parametric family of probability densities `p : EuclideanSpace ℝ (Fin d) → X → ℝ` with respect to
  a measure `μ`.
- `Papers.arxiv_2610_29510.partialDeriv`, `Papers.arxiv_2610_29510.densityExpect`:
  coordinate partial derivatives on `EuclideanSpace ℝ (Fin d)` and density-weighted expectations.
- `Papers.arxiv_2610_29510.IsScoringRule`,
  `Papers.arxiv_2610_29510.IsProperScoringRule`,
  `Papers.arxiv_2610_29510.IsStrictlyProperScoringRule`,
  `Papers.arxiv_2610_29510.scoringDivergence`: scoring rules, propriety, strict propriety,
  and statistical divergences.
- `Papers.arxiv_2610_29510.IsLinearOp`,
  `Papers.arxiv_2610_29510.IsAdjointPair`,
  `Papers.arxiv_2610_29510.HasLIdentifiability`,
  `Papers.arxiv_2610_29510.HasScoringRuleRegularity`: operator subspace linearity, adjointness,
  `L`-identifiability, and Appendix A integrability/domain conditions.
- `Papers.arxiv_2610_29510.unifiedScoringRule`,
  `Papers.arxiv_2610_29510.unifiedScoringRule_scale_invariant`,
  `Papers.arxiv_2610_29510.scoringDivergence_unifiedScoringRule_eq`,
  `Papers.arxiv_2610_29510.isProper_unifiedScoringRule`,
  `Papers.arxiv_2610_29510.isStrictlyProper_unifiedScoringRule`,
  `Papers.arxiv_2610_29510.unifiedScoringRule_generalizedScoreMatching`: scoring rule
  definition, normalizing-constant invariance, Bregman divergence identity, propriety and strict
  propriety, and generalized score matching specialization.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Section 2.1–2.2: `IsParametricDensityModel`, `IsScoringRule`, `IsProperScoringRule`,
    `IsStrictlyProperScoringRule`, `scoringDivergence`.
  - Section 3.1 & Appendix A.1: `IsLinearOp`, `IsAdjointPair`, `HasLIdentifiability`,
    `HasScoringRuleRegularity`, `unifiedScoringRule`.
  - `\label{thm:propriety}`: `isProper_unifiedScoringRule`, `isStrictlyProper_unifiedScoringRule`.
  - Remark 1: `unifiedScoringRule_generalizedScoreMatching`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29510

open MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! ### Parametric Models, Partial Derivatives, and Density Expectations -/

section Preliminaries

variable {X : Type*} {d : ℕ}

/-- A parametric family of probability densities `p θ` on `(X, μ)` indexed by `θ ∈ Θ ⊆ ℝ^d` is
measurable, everywhere strictly positive, normalized to integrate to `1`, and almost-everywhere
identifiable. -/
def IsParametricDensityModel [MeasurableSpace X] (μ : Measure X)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → X → ℝ) : Prop :=
  (∀ θ ∈ Θ, Measurable (p θ)) ∧
  (∀ θ ∈ Θ, ∀ x, 0 < p θ x) ∧
  (∀ θ ∈ Θ, ∫ x, p θ x ∂μ = 1) ∧
  (∀ θ ∈ Θ, ∀ θ' ∈ Θ, (p θ =ᵐ[μ] p θ') ↔ θ = θ')

lemma IsParametricDensityModel.measurable [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    Measurable (p θ) :=
  hp.1 θ hθ

lemma IsParametricDensityModel.pos [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (x : X) :
    0 < p θ x :=
  hp.2.1 θ hθ x

lemma IsParametricDensityModel.integral_eq_one [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ∫ x, p θ x ∂μ = 1 :=
  hp.2.2.1 θ hθ

lemma IsParametricDensityModel.ae_eq_iff [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ θ' : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    (p θ =ᵐ[μ] p θ') ↔ θ = θ' :=
  hp.2.2.2 θ hθ θ' hθ'

/-- Partial derivative `∂_{θ_j} g(θ)` of a map `g : EuclideanSpace ℝ (Fin d) → E` along the `j`-th
standard basis vector. -/
noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (g : EuclideanSpace ℝ (Fin d) → E) (θ : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ g θ (EuclideanSpace.single j (1 : ℝ))

theorem partialDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (g : EuclideanSpace ℝ (Fin d) → E) (θ : EuclideanSpace ℝ (Fin d)) :
    partialDeriv j g θ = fderiv ℝ g θ (EuclideanSpace.single j (1 : ℝ)) := rfl

@[simp]
theorem partialDeriv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (c : E) (θ : EuclideanSpace ℝ (Fin d)) :
    partialDeriv j (fun _ ↦ c) θ = 0 := by
  simp [partialDeriv_def]

theorem partialDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : Fin d} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → E} {θ : EuclideanSpace ℝ (Fin d)}
    (hg₁ : DifferentiableAt ℝ g₁ θ) (hg₂ : DifferentiableAt ℝ g₂ θ) :
    partialDeriv j (fun ϑ ↦ g₁ ϑ + g₂ ϑ) θ = partialDeriv j g₁ θ + partialDeriv j g₂ θ := by
  rw [partialDeriv_def, fderiv_fun_add hg₁ hg₂]
  rfl

theorem partialDeriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : Fin d} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → E} {θ : EuclideanSpace ℝ (Fin d)}
    (hg₁ : DifferentiableAt ℝ g₁ θ) (hg₂ : DifferentiableAt ℝ g₂ θ) :
    partialDeriv j (fun ϑ ↦ g₁ ϑ - g₂ ϑ) θ = partialDeriv j g₁ θ - partialDeriv j g₂ θ := by
  rw [partialDeriv_def, fderiv_fun_sub hg₁ hg₂]
  rfl

theorem partialDeriv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : Fin d} (c : ℝ) {g : EuclideanSpace ℝ (Fin d) → E} {θ : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g θ) :
    partialDeriv j (fun ϑ ↦ c • g ϑ) θ = c • partialDeriv j g θ := by
  rw [partialDeriv_def, fderiv_fun_const_smul hg c]
  rfl

theorem partialDeriv_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (g : EuclideanSpace ℝ (Fin d) → E) (θ : EuclideanSpace ℝ (Fin d)) :
    partialDeriv j (fun ϑ ↦ -g ϑ) θ = -partialDeriv j g θ := by
  rw [partialDeriv_def, fderiv_fun_neg]
  rfl

/-- Expectation `E_q[f(X)] = ∫ x, q x * f x ∂μ` under a density `q` with respect to `μ`. -/
noncomputable def densityExpect [MeasurableSpace X] (μ : Measure X) (q f : X → ℝ) : ℝ :=
  ∫ x, q x * f x ∂μ

theorem densityExpect_def [MeasurableSpace X] (μ : Measure X) (q f : X → ℝ) :
    densityExpect μ q f = ∫ x, q x * f x ∂μ := rfl

@[simp]
theorem densityExpect_zero [MeasurableSpace X] (μ : Measure X) (q : X → ℝ) :
    densityExpect μ q 0 = 0 := by
  simp [densityExpect_def]

theorem densityExpect_const [MeasurableSpace X] (μ : Measure X) (q : X → ℝ) (c : ℝ) :
    densityExpect μ q (fun _ ↦ c) = c * ∫ x, q x ∂μ := by
  simp_rw [densityExpect_def, mul_comm (q _), integral_const_mul]

theorem densityExpect_add [MeasurableSpace X] (μ : Measure X) {q f g : X → ℝ}
    (hf : Integrable (fun x ↦ q x * f x) μ) (hg : Integrable (fun x ↦ q x * g x) μ) :
    densityExpect μ q (fun x ↦ f x + g x) = densityExpect μ q f + densityExpect μ q g := by
  simp only [densityExpect_def, mul_add]
  exact integral_add hf hg

theorem densityExpect_sub [MeasurableSpace X] (μ : Measure X) {q f g : X → ℝ}
    (hf : Integrable (fun x ↦ q x * f x) μ) (hg : Integrable (fun x ↦ q x * g x) μ) :
    densityExpect μ q (fun x ↦ f x - g x) = densityExpect μ q f - densityExpect μ q g := by
  simp only [densityExpect_def, mul_sub]
  exact integral_sub hf hg

theorem densityExpect_const_mul [MeasurableSpace X] (μ : Measure X)
    (q : X → ℝ) (c : ℝ) (f : X → ℝ) :
    densityExpect μ q (fun x ↦ c * f x) = c * densityExpect μ q f := by
  simp only [densityExpect_def, mul_left_comm (q _), integral_const_mul]

theorem densityExpect_neg [MeasurableSpace X] (μ : Measure X) (q f : X → ℝ) :
    densityExpect μ q (fun x ↦ -f x) = -densityExpect μ q f := by
  simp only [densityExpect_def, mul_neg, integral_neg]

theorem densityExpect_nonneg [MeasurableSpace X] {μ : Measure X} {q f : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ densityExpect μ q f :=
  integral_nonneg fun x ↦ mul_nonneg (hq x) (hf x)

theorem densityExpect_mono [MeasurableSpace X] {μ : Measure X} {q f g : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hf : Integrable (fun x ↦ q x * f x) μ)
    (hg : Integrable (fun x ↦ q x * g x) μ) (hfg : ∀ x, f x ≤ g x) :
    densityExpect μ q f ≤ densityExpect μ q g :=
  integral_mono hf hg fun x ↦ mul_le_mul_of_nonneg_left (hfg x) (hq x)

theorem densityExpect_eq_zero_iff_of_nonneg [MeasurableSpace X] {μ : Measure X} {q f : X → ℝ}
    (hq : ∀ x, 0 < q x) (hf_int : Integrable (fun x ↦ q x * f x) μ) (hf_nn : ∀ x, 0 ≤ f x) :
    densityExpect μ q f = 0 ↔ f =ᵐ[μ] 0 := by
  rw [densityExpect_def, integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ mul_nonneg (hq x).le (hf_nn x)) hf_int]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp [(hq x).ne']

end Preliminaries

/-! ### Scoring Rules, Propriety, and Statistical Divergences -/

section ScoringRules

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- A loss function `S : X → (X → ℝ) → ℝ` is a scoring rule for `(Θ, p)` if `x ↦ S x (p θ)`
is integrable under `p θStar` for all `θ, θStar ∈ Θ`. -/
def IsScoringRule (μ : Measure X) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (S : X → (X → ℝ) → ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ θStar ∈ Θ, Integrable (fun x ↦ p θStar x * S x (p θ)) μ

/-- A scoring rule `S` is proper if for every true parameter `θStar ∈ Θ`, the expected score
`θ ↦ E_{θStar}[S(X, p θ)]` is minimized at `θ = θStar`. -/
def IsProperScoringRule (μ : Measure X) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (S : X → (X → ℝ) → ℝ) : Prop :=
  IsScoringRule μ Θ p S ∧
    ∀ θStar ∈ Θ, ∀ θ ∈ Θ,
      densityExpect μ (p θStar) (fun x ↦ S x (p θStar)) ≤
        densityExpect μ (p θStar) (fun x ↦ S x (p θ))

/-- A scoring rule `S` is strictly proper if `θ = θStar` is the unique minimizer of
`θ ↦ E_{θStar}[S(X, p θ)]` over `Θ`. -/
def IsStrictlyProperScoringRule (μ : Measure X) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (S : X → (X → ℝ) → ℝ) : Prop :=
  IsProperScoringRule μ Θ p S ∧
    ∀ θStar ∈ Θ, ∀ θ ∈ Θ,
      densityExpect μ (p θStar) (fun x ↦ S x (p θ)) =
        densityExpect μ (p θStar) (fun x ↦ S x (p θStar)) → θ = θStar

/-- Statistical divergence `D(qStar ‖ q) = E_{qStar}[S(X, q)] - E_{qStar}[S(X, qStar)]` induced
by a scoring rule `S`. -/
noncomputable def scoringDivergence (μ : Measure X) (S : X → (X → ℝ) → ℝ)
    (qStar q : X → ℝ) : ℝ :=
  densityExpect μ qStar (fun x ↦ S x q) - densityExpect μ qStar (fun x ↦ S x qStar)

theorem scoringDivergence_def (μ : Measure X) (S : X → (X → ℝ) → ℝ) (qStar q : X → ℝ) :
    scoringDivergence μ S qStar q =
      densityExpect μ qStar (fun x ↦ S x q) - densityExpect μ qStar (fun x ↦ S x qStar) := rfl

@[simp]
theorem scoringDivergence_self (μ : Measure X) (S : X → (X → ℝ) → ℝ) (q : X → ℝ) :
    scoringDivergence μ S q q = 0 :=
  sub_self _

theorem scoringDivergence_nonneg_of_isProper {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {S : X → (X → ℝ) → ℝ} (hS : IsProperScoringRule μ Θ p S)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ) :
    0 ≤ scoringDivergence μ S (p θStar) (p θ) :=
  sub_nonneg.mpr (hS.2 θStar hθStar θ hθ)

theorem scoringDivergence_eq_zero_iff_of_isStrictlyProper {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {S : X → (X → ℝ) → ℝ} (hS : IsStrictlyProperScoringRule μ Θ p S)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ) :
    scoringDivergence μ S (p θStar) (p θ) = 0 ↔ θ = θStar := by
  rw [scoringDivergence_def, sub_eq_zero]
  refine ⟨fun h ↦ hS.2 θStar hθStar θ hθ h, fun h ↦ by subst h; rfl⟩

end ScoringRules

/-! ### Unnormalized Operator-Generated Scoring Rules and Propriety -/

section UnifiedScoringRule

variable {X : Type*} {d m : ℕ}

/-- Gradient `h_y(x, y)` of `y ↦ h x y` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def yGrad (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradient (h x) y

theorem yGrad_def (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (y : EuclideanSpace ℝ (Fin m)) :
    yGrad h x y = gradient (h x) y := rfl

/-- Subspace linearity of an operator `T : (X → E) → (X → F)` on domain `dom`. -/
def IsLinearOp {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (dom : Set (X → E)) (T : (X → E) → (X → F)) : Prop :=
  (0 ∈ dom) ∧
  (∀ {f g}, f ∈ dom → g ∈ dom → f + g ∈ dom) ∧
  (∀ (c : ℝ) {f}, f ∈ dom → c • f ∈ dom) ∧
  (∀ {f g}, f ∈ dom → g ∈ dom → T (f + g) = T f + T g) ∧
  (∀ (c : ℝ) {f}, f ∈ dom → T (c • f) = c • T f)

lemma IsLinearOp.zero_mem {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) : (0 : X → E) ∈ dom := hT.1

lemma IsLinearOp.add_mem {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) {f g : X → E} (hf : f ∈ dom) (hg : g ∈ dom) :
    f + g ∈ dom := hT.2.1 hf hg

lemma IsLinearOp.smul_mem {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) (c : ℝ) {f : X → E} (hf : f ∈ dom) :
    c • f ∈ dom := hT.2.2.1 c hf

lemma IsLinearOp.neg_mem {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) {f : X → E} (hf : f ∈ dom) : -f ∈ dom := by
  simpa using hT.smul_mem (-1 : ℝ) hf

lemma IsLinearOp.sub_mem {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) {f g : X → E} (hf : f ∈ dom) (hg : g ∈ dom) :
    f - g ∈ dom := by
  rw [sub_eq_add_neg]
  exact hT.add_mem hf (hT.neg_mem hg)

lemma IsLinearOp.map_add {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) {f g : X → E} (hf : f ∈ dom) (hg : g ∈ dom) :
    T (f + g) = T f + T g := hT.2.2.2.1 hf hg

lemma IsLinearOp.map_smul {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) (c : ℝ) {f : X → E} (hf : f ∈ dom) :
    T (c • f) = c • T f := hT.2.2.2.2 c hf

lemma IsLinearOp.map_neg {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) {f : X → E} (hf : f ∈ dom) :
    T (-f) = -T f := by
  have h1 : (-1 : ℝ) • f = -f := neg_one_smul ℝ f
  rw [← h1, hT.map_smul (-1 : ℝ) hf, neg_one_smul]

lemma IsLinearOp.map_sub {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) {f g : X → E} (hf : f ∈ dom) (hg : g ∈ dom) :
    T (f - g) = T f - T g := by
  rw [sub_eq_add_neg, hT.map_add hf (hT.neg_mem hg), hT.map_neg hg, ← sub_eq_add_neg]

lemma IsLinearOp.map_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) : T 0 = 0 := by
  have h0 : (0 : ℝ) • (0 : X → E) = 0 := zero_smul ℝ 0
  rw [← h0, hT.map_smul (0 : ℝ) hT.zero_mem, zero_smul]

lemma IsLinearOp.sum_mem {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, f i ∈ dom) : (∑ i ∈ s, f i) ∈ dom := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hT.zero_mem
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hT.add_mem (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma IsLinearOp.map_sum {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {dom : Set (X → E)} {T : (X → E) → (X → F)}
    (hT : IsLinearOp dom T) (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, f i ∈ dom) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hT.map_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hT.map_add (hf a (Finset.mem_insert_self a s))
          (hT.sum_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Adjointness relation `∫ f (LStar V) dμ = ∫ ⟪V, L f⟫ dμ` on domains `domL` and `domLStar`
whenever both integrands are integrable. -/
def IsAdjointPair [MeasurableSpace X] (μ : Measure X)
    (domL : Set (X → ℝ)) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) : Prop :=
  ∀ f ∈ domL, ∀ V ∈ domLStar,
    Integrable (fun x ↦ f x * LStar V x) μ →
    Integrable (fun x ↦ ⟪V x, L f x⟫_ℝ) μ →
    ∫ x, f x * LStar V x ∂μ = ∫ x, ⟪V x, L f x⟫_ℝ ∂μ

/-- `L`-identifiability assumption: `L p_θ / p_θ = L p_{θStar} / p_{θStar}` holds `μ`-a.e. if and
only if `θ = θStar`. -/
def HasLIdentifiability [MeasurableSpace X] (μ : Measure X)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ θ ∈ Θ, ∀ θStar ∈ Θ,
    ((fun x ↦ (p θ x)⁻¹ • L (p θ) x) =ᵐ[μ] (fun x ↦ (p θStar x)⁻¹ • L (p θStar) x)) ↔
      θ = θStar

/-- Domain and integrability conditions ensuring that `unifiedScoringRule L LStar h` is well-defined
and integrable under all model distributions. -/
def HasScoringRuleRegularity [MeasurableSpace X] (μ : Measure X)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (domL : Set (X → ℝ)) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ θ ∈ Θ, p θ ∈ domL) ∧
  (∀ θ ∈ Θ, ∀ x, (p θ x)⁻¹ • L (p θ) x ∈ Y) ∧
  (∀ θ ∈ Θ, ∀ θStar ∈ Θ,
    Integrable (fun x ↦ p θStar x * h x ((p θ x)⁻¹ • L (p θ) x)) μ) ∧
  (∀ θ ∈ Θ, (fun x ↦ yGrad h x ((p θ x)⁻¹ • L (p θ) x)) ∈ domLStar) ∧
  (∀ θ ∈ Θ, ∀ θStar ∈ Θ,
    Integrable (fun x ↦
      p θStar x * LStar (fun z ↦ yGrad h z ((p θ z)⁻¹ • L (p θ) z)) x) μ) ∧
  (∀ θ ∈ Θ, ∀ θStar ∈ Θ,
    Integrable (fun x ↦
      p θStar x * ⟪yGrad h x ((p θ x)⁻¹ • L (p θ) x), (p θ x)⁻¹ • L (p θ) x⟫_ℝ) μ) ∧
  (∀ θ ∈ Θ, ∀ θStar ∈ Θ,
    Integrable (fun x ↦
      p θStar x * ⟪yGrad h x ((p θ x)⁻¹ • L (p θ) x), (p θStar x)⁻¹ • L (p θStar) x⟫_ℝ) μ)

/-- Operator-induced scoring rule
`S(x, q) = h(x, L q(x) / q(x)) + LStar(h_y(·, L q / q))(x) - ⟪h_y(x, L q(x) / q(x)), ·⟫`. -/
noncomputable def unifiedScoringRule
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (q : X → ℝ) : ℝ :=
  h x ((q x)⁻¹ • L q x) + LStar (fun z ↦ yGrad h z ((q z)⁻¹ • L q z)) x -
    ⟪yGrad h x ((q x)⁻¹ • L q x), (q x)⁻¹ • L q x⟫_ℝ

theorem unifiedScoringRule_def
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ))
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (q : X → ℝ) :
    unifiedScoringRule L LStar h x q =
      h x ((q x)⁻¹ • L q x) + LStar (fun z ↦ yGrad h z ((q z)⁻¹ • L q z)) x -
        ⟪yGrad h x ((q x)⁻¹ • L q x), (q x)⁻¹ • L q x⟫_ℝ := rfl

/-- When `L` is positive-homogeneous on densities, `unifiedScoringRule` is invariant under
multiplying the density by a nonzero constant `c` (such as the normalizing constant `Z(θ)`). -/
theorem unifiedScoringRule_scale_invariant
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    {c : ℝ} (hc : c ≠ 0) (q : X → ℝ) (hL : L (fun z ↦ c * q z) = fun z ↦ c • L q z) (x : X) :
    unifiedScoringRule L LStar h x (fun z ↦ c * q z) = unifiedScoringRule L LStar h x q := by
  have hux : ∀ z, (c * q z)⁻¹ • L (fun w ↦ c * q w) z = (q z)⁻¹ • L q z := by
    intro z
    rw [hL, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  simp only [unifiedScoringRule_def, hux]

/-- Subspace-linearity variant of `unifiedScoringRule_scale_invariant`. -/
theorem unifiedScoringRule_scale_invariant_of_isLinearOp
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    (hL : IsLinearOp domL L) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    {c : ℝ} (hc : c ≠ 0) {q : X → ℝ} (hq : q ∈ domL) (x : X) :
    unifiedScoringRule L LStar h x (fun z ↦ c * q z) = unifiedScoringRule L LStar h x q :=
  unifiedScoringRule_scale_invariant h hc q (hL.map_smul c hq) x

/-- Under `HasScoringRuleRegularity`, `unifiedScoringRule L LStar h` is an integrable scoring rule
on `(Θ, p)`. -/
theorem isScoringRule_unifiedScoringRule [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hReg : HasScoringRuleRegularity μ Θ p Y domL L domLStar LStar h) :
    IsScoringRule μ Θ p (unifiedScoringRule L LStar h) := by
  intro θ hθ θStar hθStar
  simp only [unifiedScoringRule_def, mul_sub, mul_add]
  exact ((hReg.2.2.1 θ hθ θStar hθStar).add (hReg.2.2.2.2.1 θ hθ θStar hθStar)).sub
    (hReg.2.2.2.2.2.1 θ hθ θStar hθStar)

/-- Exact Bregman-type expectation formula for the statistical divergence induced by
`unifiedScoringRule L LStar h`. -/
theorem scoringDivergence_unifiedScoringRule_eq [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hp : IsParametricDensityModel μ Θ p)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hReg : HasScoringRuleRegularity μ Θ p Y domL L domLStar LStar h)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ) :
    scoringDivergence μ (unifiedScoringRule L LStar h) (p θStar) (p θ) =
      densityExpect μ (p θStar) fun x ↦
        h x ((p θ x)⁻¹ • L (p θ) x) - h x ((p θStar x)⁻¹ • L (p θStar) x) -
          ⟪yGrad h x ((p θ x)⁻¹ • L (p θ) x),
            (p θ x)⁻¹ • L (p θ) x - (p θStar x)⁻¹ • L (p θStar) x⟫_ℝ := by
  let u := fun (ϑ : EuclideanSpace ℝ (Fin d)) (z : X) ↦ (p ϑ z)⁻¹ • L (p ϑ) z
  let V := fun (ϑ : EuclideanSpace ℝ (Fin d)) (z : X) ↦ yGrad h z (u ϑ z)
  have h1 : Integrable (fun x ↦ p θStar x * h x (u θ x)) μ :=
    hReg.2.2.1 θ hθ θStar hθStar
  have h1Star : Integrable (fun x ↦ p θStar x * h x (u θStar x)) μ :=
    hReg.2.2.1 θStar hθStar θStar hθStar
  have h3 : Integrable (fun x ↦ p θStar x * LStar (V θ) x) μ :=
    hReg.2.2.2.2.1 θ hθ θStar hθStar
  have h3Star : Integrable (fun x ↦ p θStar x * LStar (V θStar) x) μ :=
    hReg.2.2.2.2.1 θStar hθStar θStar hθStar
  have h4 : Integrable (fun x ↦ p θStar x * ⟪V θ x, u θ x⟫_ℝ) μ :=
    hReg.2.2.2.2.2.1 θ hθ θStar hθStar
  have h4Star : Integrable (fun x ↦ p θStar x * ⟪V θStar x, u θStar x⟫_ℝ) μ :=
    hReg.2.2.2.2.2.1 θStar hθStar θStar hθStar
  have h5 : Integrable (fun x ↦ p θStar x * ⟪V θ x, u θStar x⟫_ℝ) μ :=
    hReg.2.2.2.2.2.2 θ hθ θStar hθStar
  have h5Star : Integrable (fun x ↦ p θStar x * ⟪V θStar x, u θStar x⟫_ℝ) μ :=
    hReg.2.2.2.2.2.2 θStar hθStar θStar hθStar
  have hInner_eq : ∀ (ϑ : EuclideanSpace ℝ (Fin d)) (z : X),
      p θStar z * ⟪V ϑ z, u θStar z⟫_ℝ = ⟪V ϑ z, L (p θStar) z⟫_ℝ := by
    intro ϑ z
    have hpz : p θStar z ≠ 0 := (hp.pos hθStar z).ne'
    rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ hpz, one_smul]
  have hadj_cross :
      ∫ x, p θStar x * LStar (V θ) x ∂μ = ∫ x, p θStar x * ⟪V θ x, u θStar x⟫_ℝ ∂μ := by
    have hint2 : Integrable (fun x ↦ ⟪V θ x, L (p θStar) x⟫_ℝ) μ := by
      simpa only [← hInner_eq θ] using h5
    rw [hAdj (p θStar) (hReg.1 θStar hθStar) (V θ) (hReg.2.2.2.1 θ hθ) h3 hint2]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (hInner_eq θ z).symm)
  have hadj_self :
      ∫ x, p θStar x * LStar (V θStar) x ∂μ = ∫ x, p θStar x * ⟪V θStar x, u θStar x⟫_ℝ ∂μ := by
    have hint2 : Integrable (fun x ↦ ⟪V θStar x, L (p θStar) x⟫_ℝ) μ := by
      simpa only [← hInner_eq θStar] using h5Star
    rw [hAdj (p θStar) (hReg.1 θStar hθStar) (V θStar) (hReg.2.2.2.1 θStar hθStar) h3Star hint2]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (hInner_eq θStar z).symm)
  have hEθ : densityExpect μ (p θStar) (fun x ↦ unifiedScoringRule L LStar h x (p θ)) =
      (∫ x, p θStar x * h x (u θ x) ∂μ) + (∫ x, p θStar x * ⟪V θ x, u θStar x⟫_ℝ ∂μ) -
        (∫ x, p θStar x * ⟪V θ x, u θ x⟫_ℝ ∂μ) := by
    simp only [densityExpect_def, unifiedScoringRule_def, mul_sub, mul_add]
    erw [integral_sub (h1.add h3) h4, integral_add h1 h3]
    rw [hadj_cross]
  have hEθStar :
      densityExpect μ (p θStar) (fun x ↦ unifiedScoringRule L LStar h x (p θStar)) =
        ∫ x, p θStar x * h x (u θStar x) ∂μ := by
    simp only [densityExpect_def, unifiedScoringRule_def, mul_sub, mul_add]
    erw [integral_sub (h1Star.add h3Star) h4Star, integral_add h1Star h3Star]
    rw [hadj_self, add_sub_cancel_right]
  have hrhs :
      (densityExpect μ (p θStar) fun x ↦
        h x (u θ x) - h x (u θStar x) - ⟪V θ x, u θ x - u θStar x⟫_ℝ) =
      (∫ x, p θStar x * h x (u θ x) ∂μ) - (∫ x, p θStar x * h x (u θStar x) ∂μ) -
        ((∫ x, p θStar x * ⟪V θ x, u θ x⟫_ℝ ∂μ) -
          (∫ x, p θStar x * ⟪V θ x, u θStar x⟫_ℝ ∂μ)) := by
    simp only [densityExpect_def, inner_sub_right, mul_sub]
    erw [integral_sub (h1.sub h1Star) (h4.sub h5), integral_sub h1 h1Star, integral_sub h4 h5]
  rw [scoringDivergence_def, hEθ, hEθStar, hrhs]
  ring

private lemma concaveOn_tangent_bregman_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Y : Set E} (hY : Convex ℝ Y)
    {φ : E → ℝ} (hφ : ConcaveOn ℝ Y φ) (hDiff : ∀ y ∈ Y, DifferentiableAt ℝ φ y)
    {y yStar : E} (hy : y ∈ Y) (hyStar : yStar ∈ Y) :
    0 ≤ φ y - φ yStar - ⟪gradient φ y, y - yStar⟫_ℝ := by
  have hConv : ConvexOn ℝ Y (fun z ↦ -φ z) := hφ.neg
  have hFDeriv : ∀ z ∈ Y, HasFDerivWithinAt (fun w ↦ -φ w)
      (-(InnerProductSpace.toDual ℝ E (gradient φ z))) Y z := fun z hz ↦
    (hDiff z hz).hasGradientAt.hasFDerivAt.neg.hasFDerivWithinAt
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hY hFDeriv).mp hConv yStar hyStar y hy
  simp only [neg_apply, InnerProductSpace.toDual_apply_apply] at htan
  rw [← neg_sub y yStar, inner_neg_right] at htan
  linarith

private lemma strictConcaveOn_tangent_bregman_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Y : Set E} (hY : Convex ℝ Y)
    {φ : E → ℝ} (hφ : StrictConcaveOn ℝ Y φ) (hDiff : ∀ y ∈ Y, DifferentiableAt ℝ φ y)
    {y yStar : E} (hy : y ∈ Y) (hyStar : yStar ∈ Y) (hne : y ≠ yStar) :
    0 < φ y - φ yStar - ⟪gradient φ y, y - yStar⟫_ℝ := by
  have hSConv : StrictConvexOn ℝ Y (fun z ↦ -φ z) := hφ.neg
  have hFDeriv : ∀ z ∈ Y, HasFDerivWithinAt (fun w ↦ -φ w)
      (-(InnerProductSpace.toDual ℝ E (gradient φ z))) Y z := fun z hz ↦
    (hDiff z hz).hasGradientAt.hasFDerivAt.neg.hasFDerivWithinAt
  have htan :=
    (strictConvexOn_iff_tangent_lt_of_hasFDerivWithinAt hY hFDeriv).mp hSConv
      yStar hyStar y hy hne.symm
  simp only [neg_apply, InnerProductSpace.toDual_apply_apply] at htan
  rw [← neg_sub y yStar, inner_neg_right] at htan
  linarith

/-- If `y ↦ h x y` is concave on the open convex set `Y`, then `unifiedScoringRule L LStar h`
is a proper scoring rule. -/
theorem isProper_unifiedScoringRule [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : Convex ℝ Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hp : IsParametricDensityModel μ Θ p)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hReg : HasScoringRuleRegularity μ Θ p Y domL L domLStar LStar h)
    (hConcave : ∀ x, ConcaveOn ℝ Y (h x))
    (hDiff : ∀ x, ∀ y ∈ Y, DifferentiableAt ℝ (h x) y) :
    IsProperScoringRule μ Θ p (unifiedScoringRule L LStar h) := by
  refine ⟨isScoringRule_unifiedScoringRule hReg, fun θStar hθStar θ hθ ↦ ?_⟩
  rw [← sub_nonneg, ← scoringDivergence_def,
    scoringDivergence_unifiedScoringRule_eq hp hAdj hReg hθStar hθ]
  exact densityExpect_nonneg (fun x ↦ (hp.pos hθStar x).le) fun x ↦
    concaveOn_tangent_bregman_nonneg hY (hConcave x) (hDiff x)
      (hReg.2.1 θ hθ x) (hReg.2.1 θStar hθStar x)

/-- If `y ↦ h x y` is strictly concave on `Y` and `L` satisfies `HasLIdentifiability`, then
`unifiedScoringRule L LStar h` is a strictly proper scoring rule. -/
theorem isStrictlyProper_unifiedScoringRule [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : Convex ℝ Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hp : IsParametricDensityModel μ Θ p)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hReg : HasScoringRuleRegularity μ Θ p Y domL L domLStar LStar h)
    (hStrictConcave : ∀ x, StrictConcaveOn ℝ Y (h x))
    (hDiff : ∀ x, ∀ y ∈ Y, DifferentiableAt ℝ (h x) y)
    (hIdent : HasLIdentifiability μ Θ p L) :
    IsStrictlyProperScoringRule μ Θ p (unifiedScoringRule L LStar h) := by
  refine ⟨isProper_unifiedScoringRule hY hp hAdj hReg
    (fun x ↦ (hStrictConcave x).concaveOn) hDiff, fun θStar hθStar θ hθ hEq ↦ ?_⟩
  let u := fun (ϑ : EuclideanSpace ℝ (Fin d)) (z : X) ↦ (p ϑ z)⁻¹ • L (p ϑ) z
  let Δ := fun x : X ↦ h x (u θ x) - h x (u θStar x) - ⟪yGrad h x (u θ x), u θ x - u θStar x⟫_ℝ
  have hDivZero : densityExpect μ (p θStar) Δ = 0 := by
    rw [← scoringDivergence_unifiedScoringRule_eq hp hAdj hReg hθStar hθ, scoringDivergence_def,
      sub_eq_zero]
    exact hEq
  have hΔ_nn : ∀ x, 0 ≤ Δ x := fun x ↦
    concaveOn_tangent_bregman_nonneg hY (hStrictConcave x).concaveOn (hDiff x)
      (hReg.2.1 θ hθ x) (hReg.2.1 θStar hθStar x)
  have hΔ_int : Integrable (fun x ↦ p θStar x * Δ x) μ := by
    simp only [Δ, inner_sub_right, mul_sub]
    exact ((hReg.2.2.1 θ hθ θStar hθStar).sub (hReg.2.2.1 θStar hθStar θStar hθStar)).sub
      ((hReg.2.2.2.2.2.1 θ hθ θStar hθStar).sub (hReg.2.2.2.2.2.2 θ hθ θStar hθStar))
  have hΔ_ae : Δ =ᵐ[μ] 0 :=
    (densityExpect_eq_zero_iff_of_nonneg (hp.pos hθStar) hΔ_int hΔ_nn).mp hDivZero
  have hu_ae : u θ =ᵐ[μ] u θStar := by
    filter_upwards [hΔ_ae] with x hx
    by_contra hne
    have hpos : 0 < Δ x :=
      strictConcaveOn_tangent_bregman_pos hY (hStrictConcave x) (hDiff x)
        (hReg.2.1 θ hθ x) (hReg.2.1 θStar hθStar x) hne
    exact hpos.ne' hx
  exact (hIdent θ hθ θStar hθStar).mp hu_ae

/-- Generalized score matching specialization (Remark 1): choosing `h(x, y) = -‖y‖² / 2` yields
`S(x, q) = (1 / 2) * ‖L q(x) / q(x)‖² - LStar(L q / q)(x)`. -/
theorem unifiedScoringRule_generalizedScoreMatching
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)}
    (hLStar : IsLinearOp domLStar LStar)
    {q : X → ℝ} (hq : (fun z ↦ (q z)⁻¹ • L q z) ∈ domLStar) (x : X) :
    unifiedScoringRule L LStar (fun (_ : X) y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x q =
      (1 / 2 : ℝ) * ‖(q x)⁻¹ • L q x‖ ^ 2 - LStar (fun z ↦ (q z)⁻¹ • L q z) x := by
  have hGrad : ∀ (z : X) (y : EuclideanSpace ℝ (Fin m)),
      yGrad (fun (_ : X) w ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) z y = -y := by
    intro z y
    have hEq : (fun w : EuclideanSpace ℝ (Fin m) ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) =
        fun w ↦ ((-1 : ℝ) / 2) * ‖w‖ ^ 2 + 0 := by
      ext w
      ring
    rw [yGrad_def, hEq, TauCeti.gradient_mul_norm_sq_add]
    simp
  simp only [unifiedScoringRule_def, hGrad]
  have hNegFun : (fun z ↦ -((q z)⁻¹ • L q z)) = -(fun z ↦ (q z)⁻¹ • L q z) := rfl
  rw [hNegFun, hLStar.map_neg hq, Pi.neg_apply, inner_neg_left, real_inner_self_eq_norm_sq]
  ring

end UnifiedScoringRule

end Papers.arxiv_2610_29510
