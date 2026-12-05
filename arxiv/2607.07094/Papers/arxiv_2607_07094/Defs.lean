module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomei Sun, Anqiang Zhu, "A note on the
   first variation of the total mass", arXiv:2607.07094, https://arxiv.org/abs/2607.07094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.LogConcave

/-!
# Core Definitions and Function Classes for the $L_p$ First Variation of Total Mass

Core definitions, convex and log-concave function classes ($\mathcal{C}$, $\mathscr{L}$,
$\mathscr{A}$, $\mathscr{L}_0$, $\mathscr{A}_0$, $\mathscr{L}_0'$, $\mathscr{A}_0'$), the total
mass functional $J$, the $L_p$ Asplund sum and $p$-scaling, Legendre-type pairs, admissible
$p$-perturbations, the $L_p$-first variation $\delta J_p$, and the Legendre pushforward measure
$\mu(f, \cdot)$ for Sun and Zhu's note on the first variation of log-concave total mass.

## Main declarations

- Total mass and log-concave potentials: `totalMass`, `logConcaveOfPotential`,
  `totalMass_logConcaveOfPotential`.
- Function classes: `InClassC`, `InClassL`, `InClassA`, `InClassL0`, `InClassA0`,
  `HasSmoothPosDefHessianOffZero`, `InClassL0Prime`, `InClassA0Prime`.
- $L_p$ Asplund sum and scaling: `lpScale`, `lpRadialSum`, `lpAsplundSum`, `lpRadialPath`,
  `lpAsplundPath`, `scaledLpRadialSum`.
- Legendre type, admissibility, variation, and dual measure: `IsLegendrePair`,
  `IsAdmissiblePerturbation`, `HasFirstVariationLp`, `firstVariationLp`, `legendreMeasure`,
  `hessianMatrix`.

## Source correspondence

- `A_note_on_first_variation_of_logconcave_mass.tex`
  (`arXiv:2607.07094`): Section 1 (total mass $J$, $L_p$-first variation $\delta J_p$, dual
  measure $\mu(f, y)$) and Section 2 (`\label{sec:nota}`: $\mathcal{C}$, $\mathscr{L}$,
  $\mathscr{A}$, $\mathscr{L}_0$, $\mathscr{A}_0$, $\mathscr{L}_0'$, $\mathscr{A}_0'$,
  Legendre-type pairs, admissible $p$-perturbations).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open Optimization (legendreConj)
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 IsCoercive IsLegendre IsSupercoercive)
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2607_07094

/-! ### Total Mass Functional and Log-Concave Potentials -/

section MassAndPotentials

/-- The total mass functional $J(f) = \int f(x)\,d\mu(x)$ acting on extended-real nonnegative
functions $f : E \to [0, \infty]$. -/
noncomputable def totalMass {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (f : E → ℝ≥0∞) : ℝ :=
  ∫ x, (f x).toReal ∂μ

theorem totalMass_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ≥0∞) :
    totalMass μ f = ∫ x, (f x).toReal ∂μ := rfl

@[simp]
theorem totalMass_apply {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ≥0∞) :
    totalMass μ f = ∫ x, (f x).toReal ∂μ := rfl

/-- The log-concave density $f = e^{-\varphi} : E \to [0, \infty]$ associated with an extended-real
potential $\varphi : E \to \overline{\mathbb{R}}$, taking the value $0$ where
$\varphi(x) = +\infty$. -/
noncomputable def logConcaveOfPotential {E : Type*} (φ : E → EReal) (x : E) : ℝ≥0∞ :=
  if φ x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(φ x).toReal))

theorem logConcaveOfPotential_def {E : Type*} (φ : E → EReal) :
    logConcaveOfPotential φ =
      fun x ↦ if φ x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(φ x).toReal)) := rfl

@[simp]
theorem logConcaveOfPotential_apply_of_ne_top {E : Type*} {φ : E → EReal} {x : E}
    (hx : φ x ≠ ⊤) :
    logConcaveOfPotential φ x = ENNReal.ofReal (Real.exp (-(φ x).toReal)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

@[simp]
theorem logConcaveOfPotential_apply_of_eq_top {E : Type*} {φ : E → EReal} {x : E}
    (hx : φ x = ⊤) :
    logConcaveOfPotential φ x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem toReal_logConcaveOfPotential_of_ne_top {E : Type*} {φ : E → EReal} {x : E}
    (hx : φ x ≠ ⊤) :
    (logConcaveOfPotential φ x).toReal = Real.exp (-(φ x).toReal) := by
  rw [logConcaveOfPotential_apply_of_ne_top hx, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem totalMass_logConcaveOfPotential {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {φ : E → EReal} (hfin : ∀ x, φ x ≠ ⊤) :
    totalMass μ (logConcaveOfPotential φ) = ∫ x, Real.exp (-(φ x).toReal) ∂μ := by
  simp only [totalMass_apply, toReal_logConcaveOfPotential_of_ne_top (hfin _)]

end MassAndPotentials

/-! ### Convex and Log-Concave Function Classes -/

section FunctionClasses

/-- The class $\mathcal{C}$ of proper convex functions $\varphi : E \to \overline{\mathbb{R}}$. -/
def InClassC {E : Type*} [AddCommMonoid E] [Module ℝ E] (φ : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} ∧ (∀ x, φ x ≠ ⊥) ∧ (∃ x, φ x ≠ ⊤)

theorem inClassC_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (φ : E → EReal) :
    InClassC φ =
      (Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} ∧ (∀ x, φ x ≠ ⊥) ∧ (∃ x, φ x ≠ ⊤)) := rfl

/-- The class $\mathscr{L}$ of proper coercive convex functions $\varphi \in \mathcal{C}$ with
$\lim_{\|x\| \to \infty} \varphi(x) = +\infty$. -/
def InClassL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → EReal) : Prop :=
  InClassC φ ∧ IsCoercive φ

theorem inClassL_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → EReal) :
    InClassL φ = (InClassC φ ∧ IsCoercive φ) := rfl

/-- The class $\mathscr{A} = \{e^{-\varphi} \mid \varphi \in \mathscr{L}\}$ of coercive
log-concave functions. -/
def InClassA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ≥0∞) : Prop :=
  ∃ φ : E → EReal, InClassL φ ∧ f = logConcaveOfPotential φ

/-- The class $\mathscr{L}_0$ of proper, lower semicontinuous, coercive, nonnegative convex
functions vanishing at the origin. -/
def InClassL0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → EReal) : Prop :=
  InGamma0 φ ∧ IsCoercive φ ∧ (∀ x, 0 ≤ φ x) ∧ φ 0 = 0

theorem inClassL0_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → EReal) :
    InClassL0 φ = (InGamma0 φ ∧ IsCoercive φ ∧ (∀ x, 0 ≤ φ x) ∧ φ 0 = 0) := rfl

theorem InClassL0.inGamma0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (h : InClassL0 φ) : InGamma0 φ := h.1

theorem InClassL0.isCoercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (h : InClassL0 φ) : IsCoercive φ := h.2.1

theorem InClassL0.nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (h : InClassL0 φ) (x : E) : 0 ≤ φ x := h.2.2.1 x

theorem InClassL0.apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (h : InClassL0 φ) : φ 0 = 0 := h.2.2.2

theorem InClassL0.inClassL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (h : InClassL0 φ) : InClassL φ :=
  ⟨⟨h.1.convex_epigraph, h.1.ne_bot, ⟨0, by simp [h.apply_zero]⟩⟩, h.isCoercive⟩

/-- The class $\mathscr{A}_0 = \{e^{-\varphi} \mid \varphi \in \mathscr{L}_0\}$. -/
def InClassA0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ≥0∞) : Prop :=
  ∃ φ : E → EReal, InClassL0 φ ∧ f = logConcaveOfPotential φ

/-- The regularity class $C^2_+(E \setminus \{0\})$: twice continuously differentiable on
$E \setminus \{0\}$ with positive definite Hessian operator at every nonzero point. -/
def HasSmoothPosDefHessianOffZero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u ({0}ᶜ) ∧
    ∀ x : E, x ≠ 0 → ∀ v : E, v ≠ 0 → 0 < inner ℝ (TauCeti.hessianOperator u x v) v

theorem hasSmoothPosDefHessianOffZero_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → ℝ) :
    HasSmoothPosDefHessianOffZero u =
      (ContDiffOn ℝ 2 u ({0}ᶜ) ∧
        ∀ x : E, x ≠ 0 → ∀ v : E, v ≠ 0 → 0 < inner ℝ (TauCeti.hessianOperator u x v) v) := rfl

/-- The smooth supercoercive class $\mathscr{L}_0'$: potentials $\varphi \in \mathscr{L}_0$
with full domain $\mathrm{dom}(\varphi) = E$ that belong to $C^1(E) \cap C^2_+(E \setminus \{0\})$
and are strictly convex and supercoercive. -/
def InClassL0Prime {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → EReal) : Prop :=
  InClassL0 φ ∧
    (∀ x, φ x ≠ ⊤) ∧
    ContDiff ℝ 1 (fun x ↦ (φ x).toReal) ∧
    HasSmoothPosDefHessianOffZero (fun x ↦ (φ x).toReal) ∧
    StrictConvexOn ℝ Set.univ (fun x ↦ (φ x).toReal) ∧
    IsSupercoercive φ

theorem inClassL0Prime_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → EReal) :
    InClassL0Prime φ =
      (InClassL0 φ ∧
        (∀ x, φ x ≠ ⊤) ∧
        ContDiff ℝ 1 (fun x ↦ (φ x).toReal) ∧
        HasSmoothPosDefHessianOffZero (fun x ↦ (φ x).toReal) ∧
        StrictConvexOn ℝ Set.univ (fun x ↦ (φ x).toReal) ∧
        IsSupercoercive φ) := rfl

theorem InClassL0Prime.inClassL0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (h : InClassL0Prime φ) : InClassL0 φ := h.1

theorem InClassL0Prime.ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (h : InClassL0Prime φ) (x : E) : φ x ≠ ⊤ := h.2.1 x

theorem InClassL0Prime.ne_bot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (h : InClassL0Prime φ) (x : E) : φ x ≠ ⊥ :=
  h.1.1.ne_bot x

theorem InClassL0Prime.contDiff_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (h : InClassL0Prime φ) :
    ContDiff ℝ 1 (fun x ↦ (φ x).toReal) := h.2.2.1

theorem InClassL0Prime.hasSmoothPosDefHessianOffZero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal} (h : InClassL0Prime φ) :
    HasSmoothPosDefHessianOffZero (fun x ↦ (φ x).toReal) := h.2.2.2.1

theorem InClassL0Prime.strictConvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (h : InClassL0Prime φ) :
    StrictConvexOn ℝ Set.univ (fun x ↦ (φ x).toReal) := h.2.2.2.2.1

theorem InClassL0Prime.isSupercoercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (h : InClassL0Prime φ) :
    IsSupercoercive φ := h.2.2.2.2.2

/-- The smooth supercoercive log-concave class $\mathscr{A}_0' = \{e^{-\varphi} \mid \varphi \in
\mathscr{L}_0'\}$. -/
def InClassA0Prime {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ≥0∞) : Prop :=
  ∃ φ : E → EReal, InClassL0Prime φ ∧ f = logConcaveOfPotential φ

end FunctionClasses

/-! ### $L_p$ Scaling and $L_p$ Asplund Sum -/

section LpAsplund

/-- The $p$-scaling $(\varphi \cdot_p \alpha)(x) = \alpha^{1/p} \varphi(\alpha^{-1/p} x)$ for
$\alpha > 0$, extended continuously at $\alpha = 0$ by the indicator of $\{0\}$. -/
noncomputable def lpScale {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (φ : E → EReal) (α : ℝ) (x : E) : EReal := by
  classical
  exact if α = 0 then (if x = 0 then 0 else ⊤)
  else ((α ^ (1 / p) : ℝ) : EReal) * φ ((α ^ (-(1 / p)) : ℝ) • x)

theorem lpScale_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (φ : E → EReal) (α : ℝ) (x : E) :
    lpScale p φ α x = by
      classical
      exact if α = 0 then (if x = 0 then 0 else ⊤)
      else ((α ^ (1 / p) : ℝ) : EReal) * φ ((α ^ (-(1 / p)) : ℝ) • x) := rfl

@[simp]
theorem lpScale_apply_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (φ : E → EReal) {α : ℝ} (hα : 0 < α) (x : E) :
    lpScale p φ α x = ((α ^ (1 / p) : ℝ) : EReal) * φ ((α ^ (-(1 / p)) : ℝ) • x) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne'

@[simp]
theorem lpScale_zero_apply_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (φ : E → EReal) :
    lpScale p φ 0 0 = 0 := by
  classical
  simp [lpScale]

@[simp]
theorem lpScale_zero_apply_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (φ : E → EReal) {x : E} (hx : x ≠ 0) :
    lpScale p φ 0 x = ⊤ := by
  classical
  simp [lpScale, hx]

theorem lpScale_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℝ) (φ : E → EReal) (x : E) :
    lpScale p φ 1 x = φ x := by
  rw [lpScale_apply_of_pos p φ zero_lt_one x, Real.one_rpow, Real.one_rpow,
    one_smul, EReal.coe_one, one_mul]

/-- The dual $L_p$ radial combination $y \mapsto ((\varphi^*(y))^p + (\psi^*(y))^p)^{1/p}$,
taking the value $+\infty$ whenever $\varphi^*(y) = +\infty$ or $\psi^*(y) = +\infty$. -/
noncomputable def lpRadialSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) (y : E) : EReal := by
  classical
  exact if fenchelConjugate (innerₗ E) φ y = ⊤ ∨ fenchelConjugate (innerₗ E) ψ y = ⊤ then ⊤
  else (((legendreConj φ y) ^ p + (legendreConj ψ y) ^ p) ^ (1 / p) : ℝ)

theorem lpRadialSum_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) (y : E) :
    lpRadialSum p φ ψ y = by
      classical
      exact if fenchelConjugate (innerₗ E) φ y = ⊤ ∨ fenchelConjugate (innerₗ E) ψ y = ⊤ then ⊤
      else (((legendreConj φ y) ^ p + (legendreConj ψ y) ^ p) ^ (1 / p) : ℝ) := rfl

@[simp]
theorem lpRadialSum_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) {φ ψ : E → EReal} {y : E}
    (hφ : fenchelConjugate (innerₗ E) φ y ≠ ⊤)
    (hψ : fenchelConjugate (innerₗ E) ψ y ≠ ⊤) :
    lpRadialSum p φ ψ y = (((legendreConj φ y) ^ p + (legendreConj ψ y) ^ p) ^ (1 / p) : ℝ) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hφ, hψ⟩)

@[simp]
theorem lpRadialSum_apply_of_eq_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) {φ ψ : E → EReal} {y : E}
    (h : fenchelConjugate (innerₗ E) φ y = ⊤ ∨ fenchelConjugate (innerₗ E) ψ y = ⊤) :
    lpRadialSum p φ ψ y = ⊤ := by
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- The $L_p$ Asplund sum $\varphi \Box_p \psi = [((\varphi^*)^p + (\psi^*)^p)^{1/p}]^*$ on
convex potentials. -/
noncomputable def lpAsplundSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) : E → EReal :=
  fenchelConjugate (innerₗ E) (lpRadialSum p φ ψ)

theorem lpAsplundSum_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) :
    lpAsplundSum p φ ψ = fenchelConjugate (innerₗ E) (lpRadialSum p φ ψ) := rfl

/-- The real dual $L_p$ radial path $y \mapsto ((\varphi^*(y))^p + t (\psi^*(y))^p)^{1/p}$ for
$t \ge 0$. -/
noncomputable def lpRadialPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) (t : ℝ) (y : E) : ℝ :=
  ((legendreConj φ y) ^ p + t * (legendreConj ψ y) ^ p) ^ (1 / p)

theorem lpRadialPath_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) (t : ℝ) (y : E) :
    lpRadialPath p φ ψ t y = ((legendreConj φ y) ^ p + t * (legendreConj ψ y) ^ p) ^ (1 / p) := rfl

@[simp]
theorem lpRadialPath_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) (t : ℝ) (y : E) :
    lpRadialPath p φ ψ t y = ((legendreConj φ y) ^ p + t * (legendreConj ψ y) ^ p) ^ (1 / p) := rfl

/-- The $L_p$ Asplund perturbation path $\varphi_t = \varphi \Box_p (\psi \cdot_p t)$ for
$t \ge 0$. -/
noncomputable def lpAsplundPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) (t : ℝ) : E → EReal :=
  lpAsplundSum p φ (lpScale p ψ t)

theorem lpAsplundPath_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) (t : ℝ) :
    lpAsplundPath p φ ψ t = lpAsplundSum p φ (lpScale p ψ t) := rfl

/-- The scaled dual $L_p$ radial combination
$y \mapsto (\alpha (\varphi^*(y))^p + \beta (\psi^*(y))^p)^{1/p}$ for $\alpha, \beta > 0$,
taking the value $+\infty$ whenever $\varphi^*(y) = +\infty$ or $\psi^*(y) = +\infty$. -/
noncomputable def scaledLpRadialSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p α β : ℝ) (φ ψ : E → EReal) (y : E) : EReal := by
  classical
  exact if fenchelConjugate (innerₗ E) φ y = ⊤ ∨ fenchelConjugate (innerₗ E) ψ y = ⊤ then ⊤
  else ((α * (legendreConj φ y) ^ p + β * (legendreConj ψ y) ^ p) ^ (1 / p) : ℝ)

theorem scaledLpRadialSum_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p α β : ℝ) (φ ψ : E → EReal) (y : E) :
    scaledLpRadialSum p α β φ ψ y = by
      classical
      exact if fenchelConjugate (innerₗ E) φ y = ⊤ ∨ fenchelConjugate (innerₗ E) ψ y = ⊤ then ⊤
      else ((α * (legendreConj φ y) ^ p + β * (legendreConj ψ y) ^ p) ^ (1 / p) : ℝ) := rfl

@[simp]
theorem scaledLpRadialSum_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p α β : ℝ) {φ ψ : E → EReal} {y : E}
    (hφ : fenchelConjugate (innerₗ E) φ y ≠ ⊤)
    (hψ : fenchelConjugate (innerₗ E) ψ y ≠ ⊤) :
    scaledLpRadialSum p α β φ ψ y =
      ((α * (legendreConj φ y) ^ p + β * (legendreConj ψ y) ^ p) ^ (1 / p) : ℝ) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hφ, hψ⟩)

end LpAsplund

/-! ### Legendre Type, Admissibility, First Variation, and Dual Measure -/

section VariationDefs

/-- A pair $(C, f)$ with open convex domain $C$ is of Legendre type if $C$ is nonempty, $f$ is
differentiable and strictly convex on $C$, and $\|\nabla f(x_i)\| \to +\infty$ along every
sequence in $C$ converging to a boundary point of $C$. -/
def IsLegendrePair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ C ∧
    IsOpen C ∧
    C.Nonempty ∧
    (∀ x ∈ C, DifferentiableAt ℝ f x) ∧
    StrictConvexOn ℝ C f ∧
    ∀ u : ℕ → E, (∀ i, u i ∈ C) → ∀ x₀ ∈ frontier C,
      Tendsto u atTop (nhds x₀) → Tendsto (fun i ↦ ‖gradient f (u i)‖) atTop atTop

theorem isLegendrePair_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : Set E) (f : E → ℝ) :
    IsLegendrePair C f =
      (Convex ℝ C ∧
        IsOpen C ∧
        C.Nonempty ∧
        (∀ x ∈ C, DifferentiableAt ℝ f x) ∧
        StrictConvexOn ℝ C f ∧
        ∀ u : ℕ → E, (∀ i, u i ∈ C) → ∀ x₀ ∈ frontier C,
          Tendsto u atTop (nhds x₀) → Tendsto (fun i ↦ ‖gradient f (u i)‖) atTop atTop) := rfl

/-- $g = e^{-\psi}$ is an admissible $p$-perturbation of $f = e^{-\varphi}$ if $\varphi^*$ and
$\psi^*$ are finite on $E$ and there exists $c > 0$ such that $(\varphi^*)^p - c (\psi^*)^p$ is
convex on $E$. -/
def IsAdmissiblePerturbation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) : Prop :=
  (∀ y : E, fenchelConjugate (innerₗ E) φ y ≠ ⊤) ∧
    (∀ y : E, fenchelConjugate (innerₗ E) ψ y ≠ ⊤) ∧
    ∃ c : ℝ, 0 < c ∧
      ConvexOn ℝ Set.univ (fun y : E ↦ (legendreConj φ y) ^ p - c * (legendreConj ψ y) ^ p)

theorem isAdmissiblePerturbation_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (φ ψ : E → EReal) :
    IsAdmissiblePerturbation p φ ψ =
      ((∀ y : E, fenchelConjugate (innerₗ E) φ y ≠ ⊤) ∧
        (∀ y : E, fenchelConjugate (innerₗ E) ψ y ≠ ⊤) ∧
        ∃ c : ℝ, 0 < c ∧ ConvexOn ℝ Set.univ
          (fun y : E ↦ (legendreConj φ y) ^ p - c * (legendreConj ψ y) ^ p)) := rfl

/-- Predicate stating that the $L_p$-first variation $\delta J_p(e^{-\varphi}, e^{-\psi})$
exists and equals $v \in \mathbb{R}$. -/
def HasFirstVariationLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (p : ℝ) (φ ψ : E → EReal) (v : ℝ) : Prop :=
  Tendsto
    (fun t : ℝ ↦
      (totalMass μ (logConcaveOfPotential (lpAsplundPath p φ ψ t)) -
        totalMass μ (logConcaveOfPotential φ)) / t)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds v)

theorem hasFirstVariationLp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (p : ℝ) (φ ψ : E → EReal) (v : ℝ) :
    HasFirstVariationLp μ p φ ψ v =
      Tendsto
        (fun t : ℝ ↦
          (totalMass μ (logConcaveOfPotential (lpAsplundPath p φ ψ t)) -
            totalMass μ (logConcaveOfPotential φ)) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := rfl

/-- The $L_p$-first variation $\delta J_p(e^{-\varphi}, e^{-\psi}) =
\lim_{t \to 0^+} \frac{J(e^{-\varphi_t}) - J(e^{-\varphi})}{t}$. -/
noncomputable def firstVariationLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (p : ℝ) (φ ψ : E → EReal) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0))
    (fun t : ℝ ↦
      (totalMass μ (logConcaveOfPotential (lpAsplundPath p φ ψ t)) -
        totalMass μ (logConcaveOfPotential φ)) / t)

theorem firstVariationLp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (p : ℝ) (φ ψ : E → EReal) :
    firstVariationLp μ p φ ψ =
      limUnder (nhdsWithin 0 (Set.Ioi 0))
        (fun t : ℝ ↦
          (totalMass μ (logConcaveOfPotential (lpAsplundPath p φ ψ t)) -
            totalMass μ (logConcaveOfPotential φ)) / t) := rfl

theorem HasFirstVariationLp.firstVariationLp_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {p : ℝ}
    {φ ψ : E → EReal} {v : ℝ} (h : HasFirstVariationLp μ p φ ψ v) :
    firstVariationLp μ p φ ψ = v :=
  h.limUnder_eq

/-- The surface area / Legendre pushforward measure $\mu(e^{-\varphi}, \cdot) =
(\nabla \varphi)_* (e^{-\varphi} d\mu)$ associated with a potential $\varphi$. -/
noncomputable def legendreMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (φ : E → EReal) : Measure E :=
  Measure.map (gradient (fun x ↦ (φ x).toReal)) (μ.withDensity (logConcaveOfPotential φ))

theorem legendreMeasure_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (φ : E → EReal) :
    legendreMeasure μ φ =
      Measure.map (gradient (fun x ↦ (φ x).toReal)) (μ.withDensity (logConcaveOfPotential φ)) :=
  rfl

/-- The Hessian matrix $\nabla^2 u(y)$ in the standard orthonormal basis of $\mathbb{R}^n$. -/
noncomputable def hessianMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator u y).toLinearMap

theorem hessianMatrix_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix u y =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator u y).toLinearMap :=
  rfl

end VariationDefs

end Papers.arxiv_2607_07094
