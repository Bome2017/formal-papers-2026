module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BoundaryEquilibrium.Basic
public import Papers.arxiv_2603_00779.BiochemicalSystem

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonsmooth Biochemical Ca²⁺–NO Dynamics: Lie Calculus, Tangencies, and Switching Manifold

This module formalizes the directional and second Lie derivatives, tangential singularities
`S₁` and `S₂`, and exhaustive three-case switching-manifold classification for the dimensionless
$\mathrm{Ca}^{2+}$–$\mathrm{NO}$ kinetic subsystem of Jaszczak-Dyka and Płociniczak
(`arXiv:2603.00779v1`).

## Main declarations

1. **First and second Lie derivatives and zero-locus curves**:
   - `switchingFn_hasFDerivAt`, `ODE_switchingNormal_eq`, `fun_ODE_switchingNormal_eq`,
     `lieDeriv_fieldMinus_switchingFn`, `lieDeriv_fieldPlus_switchingFn`,
     `lieDeriv_fieldMinus_switchingFn_eq_zero_iff`, `lieDeriv_fieldPlus_switchingFn_eq_zero_iff`,
     `iteratedLieDeriv_two_fieldMinus_switchingFn`, and
     `iteratedLieDeriv_two_fieldPlus_switchingFn`.
2. **Tangential singularities and invisible quadratic tangencies**:
   - `tangentPointMinus` ($S_1$), `tangentPointPlus` ($S_2$), exact first and second Lie
     derivatives at $S_1$ and $S_2$, `OscillationRegime.doubleInvisibleTangencies`, and
     `physiologicalParams_doubleInvisibleTangencies`.
3. **Three-case switching-manifold classification**:
   - `crossingRegion_of_beta_add_gamma_div_alpha_lt_one`,
     `switchingBoundary_of_beta_add_gamma_div_alpha_eq_one`,
     `switchingBoundary_of_beta_div_alpha_lt_one`,
     `switchingBoundary_of_beta_div_alpha_eq_one`,
     `switchingBoundary_of_one_lt_beta_div_alpha`,
     `OscillationRegime.switchingBoundary_decomposition`, and
     `switchingBoundary_three_cases`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Sections 3.2 and 3.3.

## Formalization notes

- In Section 3.2, the second Lie derivative formula for $F_1$ writes $-\alpha B N$ in place of
  $-\alpha \beta N$, and at $S_2 = ((\beta + \gamma)/\alpha - 1, 1)$ the value $F_1^2.H(S_2)$
  equals $\gamma^2 + \beta \gamma + \gamma + \beta - \alpha$ rather than
  $\beta^2 + \beta \gamma + \gamma + \beta - \alpha$. Because $\gamma > 0$, positivity of
  $F_1^2.H(S_2)$ when $\beta > \alpha$ remains valid.
- In Section 3.3, $S_1$ and $S_2$ are described as invisible tangential singularities for both
  $F_1$ and $F_2$ based on the signs of $F_1^2.H$ and $F_2^2.H$. Since $\gamma > 0$, the opposite
  first Lie derivatives $F_2.H(S_1) = \gamma > 0$ and $F_1.H(S_2) = -\gamma < 0$ are nonzero;
  hence $S_1$ is an invisible quadratic tangency of $F_1$ (with $F_2$ transversal) and $S_2$ is
  an invisible quadratic tangency of $F_2$ (with $F_1$ transversal).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_00779

/-! ### 1. First and Second Lie Derivatives Along `fieldMinus` and `fieldPlus` -/

section LieDerivatives

/-- Total Fréchet derivative of `switchingFn (N, C) = C - 1` is `ContinuousLinearMap.snd ℝ ℝ ℝ`. -/
theorem switchingFn_hasFDerivAt (x : ℝ × ℝ) :
    HasFDerivAt switchingFn (ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  rw [switchingFn_def]
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const (1 : ℝ)

/-- Pointwise normal covector `ODE.switchingNormal switchingFn x` coincides with
`switchingNormal`. -/
theorem ODE_switchingNormal_eq (x : ℝ × ℝ) :
    ODE.switchingNormal switchingFn x = switchingNormal := by
  refine LinearMap.ext fun v ↦ ?_
  rw [ODE.switchingNormal_apply, (switchingFn_hasFDerivAt x).fderiv, switchingNormal_apply]
  rfl

/-- Function-level equality `ODE.switchingNormal switchingFn = fun _ ↦ switchingNormal`. -/
theorem fun_ODE_switchingNormal_eq :
    ODE.switchingNormal switchingFn = fun _ ↦ switchingNormal :=
  funext ODE_switchingNormal_eq

/-- First Lie derivative of `switchingFn` along `fieldMinus p`:
`L_{F₁} H(N, C) = -α (N + 1) C + β`. -/
theorem lieDeriv_fieldMinus_switchingFn (p : BiochemicalParams) (x : ℝ × ℝ) :
    ODE.lieDeriv (fieldMinus p) switchingFn x = -p.α * (x.1 + 1) * x.2 + p.β := by
  rw [ODE.lieDeriv_eq_of_hasFDerivAt (switchingFn_hasFDerivAt x), fieldMinus_apply]
  rfl

/-- First Lie derivative of `switchingFn` along `fieldPlus p`:
`L_{F₂} H(N, C) = -α (N + 1) C + β + γ`. -/
theorem lieDeriv_fieldPlus_switchingFn (p : BiochemicalParams) (x : ℝ × ℝ) :
    ODE.lieDeriv (fieldPlus p) switchingFn x = -p.α * (x.1 + 1) * x.2 + p.β + p.γ := by
  rw [ODE.lieDeriv_eq_of_hasFDerivAt (switchingFn_hasFDerivAt x), fieldPlus_apply]
  rfl

private lemma neg_mul_add_eq_zero_iff {a b c : ℝ} (ha : a ≠ 0) :
    -a * b + c = 0 ↔ b = c / a := by
  rw [eq_div_iff ha]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Zero locus of `L_{F₁} H(N, C)` when `N + 1 ≠ 0`: `C = β / (α * (N + 1))`. -/
theorem lieDeriv_fieldMinus_switchingFn_eq_zero_iff (p : BiochemicalParams) {x : ℝ × ℝ}
    (hx : x.1 + 1 ≠ 0) :
    ODE.lieDeriv (fieldMinus p) switchingFn x = 0 ↔ x.2 = p.β / (p.α * (x.1 + 1)) := by
  rw [lieDeriv_fieldMinus_switchingFn,
    show -p.α * (x.1 + 1) * x.2 + p.β = -(p.α * (x.1 + 1)) * x.2 + p.β by ring]
  exact neg_mul_add_eq_zero_iff (mul_ne_zero p.α_ne_zero hx)

/-- Zero locus of `L_{F₂} H(N, C)` when `N + 1 ≠ 0`: `C = (β + γ) / (α * (N + 1))`. -/
theorem lieDeriv_fieldPlus_switchingFn_eq_zero_iff (p : BiochemicalParams) {x : ℝ × ℝ}
    (hx : x.1 + 1 ≠ 0) :
    ODE.lieDeriv (fieldPlus p) switchingFn x = 0 ↔
      x.2 = (p.β + p.γ) / (p.α * (x.1 + 1)) := by
  rw [lieDeriv_fieldPlus_switchingFn,
    show -p.α * (x.1 + 1) * x.2 + p.β + p.γ = -(p.α * (x.1 + 1)) * x.2 + (p.β + p.γ) by ring]
  exact neg_mul_add_eq_zero_iff (mul_ne_zero p.α_ne_zero hx)

private lemma hasFDerivAt_quadratic_switching (α c x₁ x₂ : ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ ↦ -α * (y.1 + 1) * y.2 + c)
      ((-α * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-α * (x₁ + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₁, x₂) := by
  let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ -α * (y.1 + 1)) ((-α) • π₁) (x₁, x₂) :=
    (π₁.hasFDerivAt.add_const (1 : ℝ)).const_mul (-α)
  refine ((h1.mul π₂.hasFDerivAt).add_const c).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [π₁, π₂]
  ring

private lemma switchingFn_fderiv_ne_zero (x : ℝ × ℝ) : fderiv ℝ switchingFn x ≠ 0 := by
  rw [(switchingFn_hasFDerivAt x).fderiv]
  intro h
  have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) h
  simp at h1

private lemma differentiableAt_lieDeriv_fieldMinus (p : BiochemicalParams) (x : ℝ × ℝ) :
    DifferentiableAt ℝ (ODE.lieDeriv (fieldMinus p) switchingFn) x := by
  have hfn : ODE.lieDeriv (fieldMinus p) switchingFn =
      fun y : ℝ × ℝ ↦ -p.α * (y.1 + 1) * y.2 + p.β :=
    funext (lieDeriv_fieldMinus_switchingFn p)
  rw [hfn]
  exact (hasFDerivAt_quadratic_switching p.α p.β x.1 x.2).differentiableAt

private lemma differentiableAt_lieDeriv_fieldPlus (p : BiochemicalParams) (x : ℝ × ℝ) :
    DifferentiableAt ℝ (ODE.lieDeriv (fieldPlus p) switchingFn) x := by
  have hfn : ODE.lieDeriv (fieldPlus p) switchingFn =
      fun y : ℝ × ℝ ↦ -p.α * (y.1 + 1) * y.2 + (p.β + p.γ) :=
    funext fun y ↦ by rw [lieDeriv_fieldPlus_switchingFn]; ring
  rw [hfn]
  exact (hasFDerivAt_quadratic_switching p.α (p.β + p.γ) x.1 x.2).differentiableAt

private lemma iteratedLieDeriv_two_switchingFn_of_snd {F : ℝ × ℝ → ℝ × ℝ} (α c : ℝ)
    (hF2 : ∀ y : ℝ × ℝ, (F y).2 = -α * (y.1 + 1) * y.2 + c) (x : ℝ × ℝ) :
    Dynamics.iteratedLieDeriv F 2 switchingFn x =
      (-α * x.2) * (F x).1 + (-α * (x.1 + 1)) * (F x).2 := by
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ (F y))
      ((-α * x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-α * (x.1 + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have hfn : (fun y : ℝ × ℝ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ (F y)) =
        fun y ↦ -α * (y.1 + 1) * y.2 + c := funext hF2
    rw [hfn]
    exact hasFDerivAt_quadratic_switching α c x.1 x.2
  rw [ODE.iteratedLieDeriv_two_eq_of_hasFDerivAt
    (Eventually.of_forall switchingFn_hasFDerivAt) h2]
  simp

/-- Second Lie derivative of `switchingFn` along `fieldMinus p`. -/
theorem iteratedLieDeriv_two_fieldMinus_switchingFn (p : BiochemicalParams) (x : ℝ × ℝ) :
    Dynamics.iteratedLieDeriv (fieldMinus p) 2 switchingFn x =
      p.α ^ 2 * x.1 ^ 2 * x.2 + 2 * p.α ^ 2 * x.1 * x.2 + p.α * x.1 * x.2 +
        p.α ^ 2 * x.2 - p.α * p.β * x.1 - p.α * p.β := by
  rw [iteratedLieDeriv_two_switchingFn_of_snd p.α p.β (fun y ↦ by rw [fieldMinus_apply]),
    fieldMinus_apply]
  ring

/-- Second Lie derivative of `switchingFn` along `fieldPlus p`. -/
theorem iteratedLieDeriv_two_fieldPlus_switchingFn (p : BiochemicalParams) (x : ℝ × ℝ) :
    Dynamics.iteratedLieDeriv (fieldPlus p) 2 switchingFn x =
      p.α ^ 2 * x.1 ^ 2 * x.2 + 2 * p.α ^ 2 * x.1 * x.2 + p.α * x.1 * x.2 +
        p.α ^ 2 * x.2 - p.α * p.ζ * x.2 - p.α * p.β * x.1 - p.α * p.γ * x.1 -
        p.α * p.β - p.α * p.γ := by
  rw [iteratedLieDeriv_two_switchingFn_of_snd p.α (p.β + p.γ)
    (fun y ↦ by rw [fieldPlus_apply]; dsimp only; ring), fieldPlus_apply]
  ring

end LieDerivatives

/-! ### 2. Tangential Singularities `S₁`, `S₂` and Invisible Quadratic Tangencies -/

section TangentialSingularities

/-- First tangential singularity `S₁ = (β / α - 1, 1)` where `fieldMinus p` is tangent to
`sigmaBoundary`. -/
noncomputable def tangentPointMinus (p : BiochemicalParams) : ℝ × ℝ := (p.β / p.α - 1, 1)

theorem tangentPointMinus_def (p : BiochemicalParams) :
    tangentPointMinus p = (p.β / p.α - 1, 1) := rfl

@[simp, grind =] theorem tangentPointMinus_fst (p : BiochemicalParams) :
    (tangentPointMinus p).1 = p.β / p.α - 1 := rfl
@[simp, grind =] theorem tangentPointMinus_snd (p : BiochemicalParams) :
    (tangentPointMinus p).2 = 1 := rfl

/-- Second tangential singularity `S₂ = ((β + γ) / α - 1, 1)` where `fieldPlus p` is tangent to
`sigmaBoundary`. -/
noncomputable def tangentPointPlus (p : BiochemicalParams) : ℝ × ℝ := ((p.β + p.γ) / p.α - 1, 1)

theorem tangentPointPlus_def (p : BiochemicalParams) :
    tangentPointPlus p = ((p.β + p.γ) / p.α - 1, 1) := rfl

@[simp, grind =] theorem tangentPointPlus_fst (p : BiochemicalParams) :
    (tangentPointPlus p).1 = (p.β + p.γ) / p.α - 1 := rfl
@[simp, grind =] theorem tangentPointPlus_snd (p : BiochemicalParams) :
    (tangentPointPlus p).2 = 1 := rfl

private lemma mem_sigmaBoundary_of_snd_eq_one {x : ℝ × ℝ} (hx1 : 0 ≤ x.1) (hx2 : x.2 = 1) :
    x ∈ sigmaBoundary := by
  rw [mem_sigmaBoundary_iff, mem_positiveQuadrant_iff, switchingFn_apply, hx2]
  exact ⟨⟨hx1, zero_le_one⟩, sub_self 1⟩

/-- Membership of `tangentPointMinus p` in `sigmaBoundary` whenever `0 ≤ β / α - 1`. -/
theorem tangentPointMinus_mem_sigmaBoundary {p : BiochemicalParams} (h : 0 ≤ p.β / p.α - 1) :
    tangentPointMinus p ∈ sigmaBoundary :=
  mem_sigmaBoundary_of_snd_eq_one h (tangentPointMinus_snd p)

/-- Membership of `tangentPointPlus p` in `sigmaBoundary` whenever `0 ≤ (β + γ) / α - 1`. -/
theorem tangentPointPlus_mem_sigmaBoundary {p : BiochemicalParams}
    (h : 0 ≤ (p.β + p.γ) / p.α - 1) :
    tangentPointPlus p ∈ sigmaBoundary :=
  mem_sigmaBoundary_of_snd_eq_one h (tangentPointPlus_snd p)

/-- First Lie derivative of `switchingFn` along `fieldMinus p` vanishes at `tangentPointMinus p`. -/
theorem lieDeriv_fieldMinus_tangentPointMinus (p : BiochemicalParams) :
    ODE.lieDeriv (fieldMinus p) switchingFn (tangentPointMinus p) = 0 := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [lieDeriv_fieldMinus_switchingFn, tangentPointMinus_fst, tangentPointMinus_snd]
  field_simp [hα]; ring

/-- First Lie derivative of `switchingFn` along `fieldPlus p` at `tangentPointMinus p` equals
`p.γ > 0`. -/
theorem lieDeriv_fieldPlus_tangentPointMinus (p : BiochemicalParams) :
    ODE.lieDeriv (fieldPlus p) switchingFn (tangentPointMinus p) = p.γ := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [lieDeriv_fieldPlus_switchingFn, tangentPointMinus_fst, tangentPointMinus_snd]
  field_simp [hα]; ring

/-- First Lie derivative of `switchingFn` along `fieldMinus p` at `tangentPointPlus p` equals
`-p.γ < 0`. -/
theorem lieDeriv_fieldMinus_tangentPointPlus (p : BiochemicalParams) :
    ODE.lieDeriv (fieldMinus p) switchingFn (tangentPointPlus p) = -p.γ := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [lieDeriv_fieldMinus_switchingFn, tangentPointPlus_fst, tangentPointPlus_snd]
  field_simp [hα]; ring

/-- First Lie derivative of `switchingFn` along `fieldPlus p` vanishes at `tangentPointPlus p`. -/
theorem lieDeriv_fieldPlus_tangentPointPlus (p : BiochemicalParams) :
    ODE.lieDeriv (fieldPlus p) switchingFn (tangentPointPlus p) = 0 := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [lieDeriv_fieldPlus_switchingFn, tangentPointPlus_fst, tangentPointPlus_snd]
  field_simp [hα]; ring

/-- Second Lie derivative of `switchingFn` along `fieldMinus p` at `tangentPointMinus p` equals
`p.β - p.α`. -/
theorem iteratedLieDeriv_two_fieldMinus_tangentPointMinus (p : BiochemicalParams) :
    Dynamics.iteratedLieDeriv (fieldMinus p) 2 switchingFn (tangentPointMinus p) = p.β - p.α := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [iteratedLieDeriv_two_fieldMinus_switchingFn, tangentPointMinus_fst, tangentPointMinus_snd]
  field_simp [hα]; ring

/-- Second Lie derivative of `switchingFn` along `fieldMinus p` at `tangentPointPlus p` equals
`p.γ ^ 2 + p.β * p.γ + p.γ + p.β - p.α`. -/
theorem iteratedLieDeriv_two_fieldMinus_tangentPointPlus (p : BiochemicalParams) :
    Dynamics.iteratedLieDeriv (fieldMinus p) 2 switchingFn (tangentPointPlus p) =
      p.γ ^ 2 + p.β * p.γ + p.γ + p.β - p.α := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [iteratedLieDeriv_two_fieldMinus_switchingFn, tangentPointPlus_fst, tangentPointPlus_snd]
  field_simp [hα]; ring

/-- Second Lie derivative of `switchingFn` along `fieldPlus p` at `tangentPointMinus p` equals
`p.β - p.α - p.α * p.ζ - p.β * p.γ`. -/
theorem iteratedLieDeriv_two_fieldPlus_tangentPointMinus (p : BiochemicalParams) :
    Dynamics.iteratedLieDeriv (fieldPlus p) 2 switchingFn (tangentPointMinus p) =
      p.β - p.α - p.α * p.ζ - p.β * p.γ := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [iteratedLieDeriv_two_fieldPlus_switchingFn, tangentPointMinus_fst, tangentPointMinus_snd]
  field_simp [hα]; ring

/-- Second Lie derivative of `switchingFn` along `fieldPlus p` at `tangentPointPlus p` equals
`p.β + p.γ - p.α * (p.ζ + 1)`. -/
theorem iteratedLieDeriv_two_fieldPlus_tangentPointPlus (p : BiochemicalParams) :
    Dynamics.iteratedLieDeriv (fieldPlus p) 2 switchingFn (tangentPointPlus p) =
      p.β + p.γ - p.α * (p.ζ + 1) := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [iteratedLieDeriv_two_fieldPlus_switchingFn, tangentPointPlus_fst, tangentPointPlus_snd]
  field_simp [hα]; ring

/-- Membership of `tangentPointMinus p` in `ODE.filippovTangentSet` when `0 ≤ β / α - 1`. -/
theorem tangentPointMinus_mem_filippovTangentSet {p : BiochemicalParams}
    (h : 0 ≤ p.β / p.α - 1) :
    tangentPointMinus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) :=
  (mem_filippovTangentSet_iff (p := p)).mpr ⟨tangentPointMinus_mem_sigmaBoundary h, Or.inl rfl⟩

/-- Membership of `tangentPointPlus p` in `ODE.filippovTangentSet` when `0 ≤ (β + γ) / α - 1`. -/
theorem tangentPointPlus_mem_filippovTangentSet {p : BiochemicalParams}
    (h : 0 ≤ (p.β + p.γ) / p.α - 1) :
    tangentPointPlus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) :=
  (mem_filippovTangentSet_iff (p := p)).mpr ⟨tangentPointPlus_mem_sigmaBoundary h, Or.inr rfl⟩

namespace OscillationRegime

/-- In `OscillationRegime p`, `tangentPointMinus p` lies on `sigmaBoundary`. -/
theorem tangentPointMinus_mem_sigmaBoundary {p : BiochemicalParams} (hp : OscillationRegime p) :
    tangentPointMinus p ∈ sigmaBoundary :=
  Papers.arxiv_2603_00779.tangentPointMinus_mem_sigmaBoundary
    hp.zero_lt_beta_div_alpha_sub_one.le

/-- In `OscillationRegime p`, `tangentPointPlus p` lies on `sigmaBoundary`. -/
theorem tangentPointPlus_mem_sigmaBoundary {p : BiochemicalParams} (hp : OscillationRegime p) :
    tangentPointPlus p ∈ sigmaBoundary :=
  Papers.arxiv_2603_00779.tangentPointPlus_mem_sigmaBoundary
    (hp.zero_lt_beta_div_alpha_sub_one.trans (beta_div_alpha_sub_one_lt_add_gamma p)).le

/-- Strict ordering `0 < (tangentPointMinus p).1 < (tangentPointPlus p).1` in
`OscillationRegime p`. -/
theorem tangentPoint_fst_chain {p : BiochemicalParams} (hp : OscillationRegime p) :
    0 < (tangentPointMinus p).1 ∧ (tangentPointMinus p).1 < (tangentPointPlus p).1 :=
  ⟨hp.zero_lt_beta_div_alpha_sub_one, beta_div_alpha_sub_one_lt_add_gamma p⟩

/-- In `OscillationRegime p`, `fieldMinus p` has an invisible quadratic tangency at
`tangentPointMinus p` from the negative side (`H < 0`). -/
theorem isInvisibleTangency_fieldMinus_tangentPointMinus {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    ODE.IsInvisibleTangency (fieldMinus p) switchingFn false (tangentPointMinus p) := by
  have h1 : p.α < p.β := (oscillationRegime_iff_algebraic.mp hp).1
  refine ⟨(mem_sigmaBoundary_iff.mp hp.tangentPointMinus_mem_sigmaBoundary).2,
    (switchingFn_hasFDerivAt _).differentiableAt, switchingFn_fderiv_ne_zero _,
    differentiableAt_lieDeriv_fieldMinus p _, lieDeriv_fieldMinus_tangentPointMinus p, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, iteratedLieDeriv_two_fieldMinus_tangentPointMinus]
  linarith

/-- In `OscillationRegime p`, `fieldPlus p` has an invisible quadratic tangency at
`tangentPointPlus p` from the positive side (`H > 0`). -/
theorem isInvisibleTangency_fieldPlus_tangentPointPlus {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    ODE.IsInvisibleTangency (fieldPlus p) switchingFn true (tangentPointPlus p) := by
  have h2 : p.β < p.α * (p.ζ + 1) - p.γ := (oscillationRegime_iff_algebraic.mp hp).2
  refine ⟨(mem_sigmaBoundary_iff.mp hp.tangentPointPlus_mem_sigmaBoundary).2,
    (switchingFn_hasFDerivAt _).differentiableAt, switchingFn_fderiv_ne_zero _,
    differentiableAt_lieDeriv_fieldPlus p _, lieDeriv_fieldPlus_tangentPointPlus p, ?_⟩
  simp only [↓reduceIte, iteratedLieDeriv_two_fieldPlus_tangentPointPlus]
  linarith

/-- At `tangentPointMinus p` in `OscillationRegime p`, `fieldPlus p` is strictly upward-transversal
(`0 < L_{F₂} H(S₁) = γ`, so `fieldPlus p` is not tangent at `S₁`) while `L_{F₂}^2 H(S₁) < 0`. -/
theorem fieldPlus_transversal_at_tangentPointMinus {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    0 < ODE.lieDeriv (fieldPlus p) switchingFn (tangentPointMinus p) ∧
      Dynamics.iteratedLieDeriv (fieldPlus p) 2 switchingFn (tangentPointMinus p) < 0 ∧
      ¬ ODE.IsInvisibleTangency (fieldPlus p) switchingFn true (tangentPointMinus p) := by
  have h2 : p.β < p.α * (p.ζ + 1) - p.γ := (oscillationRegime_iff_algebraic.mp hp).2
  have hlie : 0 < ODE.lieDeriv (fieldPlus p) switchingFn (tangentPointMinus p) := by
    rw [lieDeriv_fieldPlus_tangentPointMinus]; exact p.γ_pos
  refine ⟨hlie, ?_, fun hinv ↦ hlie.ne' hinv.lieDeriv_eq_zero⟩
  rw [iteratedLieDeriv_two_fieldPlus_tangentPointMinus]
  nlinarith [p.β_pos, p.γ_pos]

/-- At `tangentPointPlus p` in `OscillationRegime p`, `fieldMinus p` is strictly
downward-transversal (`L_{F₁} H(S₂) = -γ < 0`, so `fieldMinus p` is not tangent at `S₂`) while
`0 < L_{F₁}^2 H(S₂)`. -/
theorem fieldMinus_transversal_at_tangentPointPlus {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    ODE.lieDeriv (fieldMinus p) switchingFn (tangentPointPlus p) < 0 ∧
      0 < Dynamics.iteratedLieDeriv (fieldMinus p) 2 switchingFn (tangentPointPlus p) ∧
      ¬ ODE.IsInvisibleTangency (fieldMinus p) switchingFn false (tangentPointPlus p) := by
  have h1 : p.α < p.β := (oscillationRegime_iff_algebraic.mp hp).1
  have hlie : ODE.lieDeriv (fieldMinus p) switchingFn (tangentPointPlus p) < 0 := by
    rw [lieDeriv_fieldMinus_tangentPointPlus]; exact neg_neg_of_pos p.γ_pos
  refine ⟨hlie, ?_, fun hinv ↦ hlie.ne hinv.lieDeriv_eq_zero⟩
  rw [iteratedLieDeriv_two_fieldMinus_tangentPointPlus]
  nlinarith [p.β_pos, p.γ_pos]

/-- In `OscillationRegime p`, `tangentPointMinus p` lies in `ODE.filippovTangentSet`. -/
theorem tangentPointMinus_mem_filippovTangentSet {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    tangentPointMinus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) :=
  Papers.arxiv_2603_00779.tangentPointMinus_mem_filippovTangentSet
    hp.zero_lt_beta_div_alpha_sub_one.le

/-- In `OscillationRegime p`, `tangentPointPlus p` lies in `ODE.filippovTangentSet`. -/
theorem tangentPointPlus_mem_filippovTangentSet {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    tangentPointPlus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) :=
  Papers.arxiv_2603_00779.tangentPointPlus_mem_filippovTangentSet
    (hp.zero_lt_beta_div_alpha_sub_one.trans (beta_div_alpha_sub_one_lt_add_gamma p)).le

/-- Complete double-invisible quadratic tangency package in `OscillationRegime p`:
`S₁` and `S₂` lie on `sigmaBoundary` with `0 < S₁.1 < S₂.1`, belong to `filippovTangentSet`,
exhibit invisible quadratic tangencies for `fieldMinus` at `S₁` and `fieldPlus` at `S₂`, and
have strict transversal opposite first Lie derivatives and second-order curvature signs. -/
theorem doubleInvisibleTangencies {p : BiochemicalParams} (hp : OscillationRegime p) :
    tangentPointMinus p ∈ sigmaBoundary ∧ tangentPointPlus p ∈ sigmaBoundary ∧
    0 < (tangentPointMinus p).1 ∧ (tangentPointMinus p).1 < (tangentPointPlus p).1 ∧
    ODE.IsInvisibleTangency (fieldMinus p) switchingFn false (tangentPointMinus p) ∧
    ODE.IsInvisibleTangency (fieldPlus p) switchingFn true (tangentPointPlus p) ∧
    0 < ODE.lieDeriv (fieldPlus p) switchingFn (tangentPointMinus p) ∧
    Dynamics.iteratedLieDeriv (fieldPlus p) 2 switchingFn (tangentPointMinus p) < 0 ∧
    ODE.lieDeriv (fieldMinus p) switchingFn (tangentPointPlus p) < 0 ∧
    0 < Dynamics.iteratedLieDeriv (fieldMinus p) 2 switchingFn (tangentPointPlus p) ∧
    tangentPointMinus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ∧
    tangentPointPlus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) :=
  ⟨hp.tangentPointMinus_mem_sigmaBoundary, hp.tangentPointPlus_mem_sigmaBoundary,
   hp.tangentPoint_fst_chain.1, hp.tangentPoint_fst_chain.2,
   hp.isInvisibleTangency_fieldMinus_tangentPointMinus,
   hp.isInvisibleTangency_fieldPlus_tangentPointPlus,
   hp.fieldPlus_transversal_at_tangentPointMinus.1,
   hp.fieldPlus_transversal_at_tangentPointMinus.2.1,
   hp.fieldMinus_transversal_at_tangentPointPlus.1,
   hp.fieldMinus_transversal_at_tangentPointPlus.2.1,
   hp.tangentPointMinus_mem_filippovTangentSet,
   hp.tangentPointPlus_mem_filippovTangentSet⟩

end OscillationRegime

/-- Concrete instantiation of the double-invisible quadratic tangency pair `(S₁, S₂)` at the
physiological parameter set `physiologicalParams`. -/
theorem physiologicalParams_doubleInvisibleTangencies :
    tangentPointMinus physiologicalParams ∈ sigmaBoundary ∧
    tangentPointPlus physiologicalParams ∈ sigmaBoundary ∧
    0 < (tangentPointMinus physiologicalParams).1 ∧
    (tangentPointMinus physiologicalParams).1 < (tangentPointPlus physiologicalParams).1 ∧
    ODE.IsInvisibleTangency (fieldMinus physiologicalParams) switchingFn false
      (tangentPointMinus physiologicalParams) ∧
    ODE.IsInvisibleTangency (fieldPlus physiologicalParams) switchingFn true
      (tangentPointPlus physiologicalParams) ∧
    0 < ODE.lieDeriv (fieldPlus physiologicalParams) switchingFn
      (tangentPointMinus physiologicalParams) ∧
    Dynamics.iteratedLieDeriv (fieldPlus physiologicalParams) 2 switchingFn
      (tangentPointMinus physiologicalParams) < 0 ∧
    ODE.lieDeriv (fieldMinus physiologicalParams) switchingFn
      (tangentPointPlus physiologicalParams) < 0 ∧
    0 < Dynamics.iteratedLieDeriv (fieldMinus physiologicalParams) 2 switchingFn
      (tangentPointPlus physiologicalParams) ∧
    tangentPointMinus physiologicalParams ∈ ODE.filippovTangentSet sigmaBoundary
      (fun _ ↦ switchingNormal) (fieldPlus physiologicalParams) (fieldMinus physiologicalParams) ∧
    tangentPointPlus physiologicalParams ∈ ODE.filippovTangentSet sigmaBoundary
      (fun _ ↦ switchingNormal) (fieldPlus physiologicalParams) (fieldMinus physiologicalParams) :=
  physiologicalParams_oscillationRegime.doubleInvisibleTangencies

end TangentialSingularities

/-! ### 3. Three-Case Switching-Manifold Classification -/

section SwitchingManifoldCases

private lemma eq_tangentPointMinus_iff_of_mem_sigmaBoundary {p : BiochemicalParams}
    {x : ℝ × ℝ} (hx : x ∈ sigmaBoundary) :
    x = tangentPointMinus p ↔ x.1 = p.β / p.α - 1 := by
  have hx2 : x.2 = 1 := sub_eq_zero.mp (mem_sigmaBoundary_iff.mp hx).2
  rw [Prod.ext_iff, tangentPointMinus_fst, tangentPointMinus_snd, hx2]
  exact and_iff_left rfl

private lemma eq_tangentPointPlus_iff_of_mem_sigmaBoundary {p : BiochemicalParams}
    {x : ℝ × ℝ} (hx : x ∈ sigmaBoundary) :
    x = tangentPointPlus p ↔ x.1 = (p.β + p.γ) / p.α - 1 := by
  have hx2 : x.2 = 1 := sub_eq_zero.mp (mem_sigmaBoundary_iff.mp hx).2
  rw [Prod.ext_iff, tangentPointPlus_fst, tangentPointPlus_snd, hx2]
  exact and_iff_left rfl

private lemma mem_crossing_iff_of_mem {p : BiochemicalParams} {x : ℝ × ℝ}
    (hx : x ∈ sigmaBoundary) :
    x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔
      x.1 < p.β / p.α - 1 ∨ (p.β + p.γ) / p.α - 1 < x.1 := by
  rw [mem_filippovCrossingRegion_iff]
  exact and_iff_right_of_imp fun _ ↦ hx

private lemma mem_escaping_iff_of_mem {p : BiochemicalParams} {x : ℝ × ℝ}
    (hx : x ∈ sigmaBoundary) :
    x ∈ ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔
      p.β / p.α - 1 < x.1 ∧ x.1 < (p.β + p.γ) / p.α - 1 := by
  rw [mem_filippovEscapingRegion_iff]
  exact and_iff_right_of_imp fun _ ↦ hx

private lemma mem_tangent_iff_of_mem {p : BiochemicalParams} {x : ℝ × ℝ}
    (hx : x ∈ sigmaBoundary) :
    x ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔
      x = tangentPointMinus p ∨ x = tangentPointPlus p := by
  rw [mem_filippovTangentSet_iff, eq_tangentPointMinus_iff_of_mem_sigmaBoundary hx,
    eq_tangentPointPlus_iff_of_mem_sigmaBoundary hx]
  exact and_iff_right_of_imp fun _ ↦ hx

private lemma filippovEscapingRegion_eq_empty_of_le {p : BiochemicalParams}
    (h : (p.β + p.γ) / p.α ≤ 1) :
    ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) = ∅ := by
  ext x
  simp only [mem_filippovEscapingRegion_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx _ h2
  have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
  linarith

/-- Case 1 (strict subcase `(β + γ) / α < 1`): the entire switching boundary `sigmaBoundary` lies
in `ODE.filippovCrossingRegion`, and both `filippovTangentSet` and `filippovEscapingRegion` are
empty. -/
theorem crossingRegion_of_beta_add_gamma_div_alpha_lt_one {p : BiochemicalParams}
    (h : (p.β + p.γ) / p.α < 1) :
    (∀ x ∈ sigmaBoundary, x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p)) ∧
    ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) = ∅ ∧
    ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) = ∅ := by
  have hgap : p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 := beta_div_alpha_sub_one_lt_add_gamma p
  refine ⟨fun x hx ↦ ?_, ?_, filippovEscapingRegion_eq_empty_of_le h.le⟩
  · have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
    exact (mem_crossing_iff_of_mem hx).mpr (Or.inr (by linarith))
  · ext x
    simp only [mem_filippovTangentSet_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx
    have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
    rintro (h1 | h2) <;> linarith

/-- Case 1 (equality subcase `(β + γ) / α = 1`): `(0, 1) = tangentPointPlus p` is the unique
tangency point on `sigmaBoundary`, and every `x ∈ sigmaBoundary` with `0 < x.1` lies in
`ODE.filippovCrossingRegion`. -/
theorem switchingBoundary_of_beta_add_gamma_div_alpha_eq_one {p : BiochemicalParams}
    (h : (p.β + p.γ) / p.α = 1) :
    (0, 1) = tangentPointPlus p ∧ (0, 1) ∈ sigmaBoundary ∧
    (∀ x ∈ sigmaBoundary, x ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔ x = (0, 1)) ∧
    (∀ x ∈ sigmaBoundary, x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔ 0 < x.1) ∧
    ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) = ∅ := by
  have hgap : p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 := beta_div_alpha_sub_one_lt_add_gamma p
  have htp : (0, 1) = tangentPointPlus p := by
    rw [Prod.ext_iff, tangentPointPlus_fst, tangentPointPlus_snd, h, sub_self]; exact ⟨rfl, rfl⟩
  have h01_mem : (0, 1) ∈ sigmaBoundary := htp ▸ tangentPointPlus_mem_sigmaBoundary (by linarith)
  refine ⟨htp, h01_mem, fun x hx ↦ ?_, fun x hx ↦ ?_, filippovEscapingRegion_eq_empty_of_le h.le⟩
  · have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
    rw [mem_filippovTangentSet_iff, htp, eq_tangentPointPlus_iff_of_mem_sigmaBoundary hx]
    exact ⟨fun ht ↦ ht.2.resolve_left (by linarith), fun ht ↦ ⟨hx, Or.inr ht⟩⟩
  · have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
    rw [mem_crossing_iff_of_mem hx]
    exact ⟨by rintro (hc | hc) <;> linarith, fun hx_pos ↦ Or.inr (by linarith)⟩

/-- Whenever `1 < (β + γ) / α`, `tangentPointPlus p` lies in `sigmaBoundary` with strictly
positive first coordinate. -/
theorem tangentPointPlus_mem_sigmaBoundary_of_one_lt {p : BiochemicalParams}
    (h : 1 < (p.β + p.γ) / p.α) :
    tangentPointPlus p ∈ sigmaBoundary ∧ 0 < (tangentPointPlus p).1 := by
  have hpos : 0 < (tangentPointPlus p).1 := by rw [tangentPointPlus_fst]; exact sub_pos.mpr h
  exact ⟨tangentPointPlus_mem_sigmaBoundary hpos.le, hpos⟩

/-- Case 2 (strict subcase `β / α < 1` and `1 < (β + γ) / α`): `sigmaBoundary` splits into
escaping sliding `[0, (β + γ) / α - 1)`, the single tangency `tangentPointPlus p`, and crossing
`((β + γ) / α - 1, ∞)`. -/
theorem switchingBoundary_of_beta_div_alpha_lt_one {p : BiochemicalParams}
    (h1 : p.β / p.α < 1) (h2 : 1 < (p.β + p.γ) / p.α) :
    tangentPointPlus p ∈ sigmaBoundary ∧ 0 < (tangentPointPlus p).1 ∧
    (∀ x ∈ sigmaBoundary,
      (x ∈ ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔ x.1 < (tangentPointPlus p).1) ∧
      (x ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔ x = tangentPointPlus p) ∧
      (x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔ (tangentPointPlus p).1 < x.1)) := by
  obtain ⟨htp_mem, htp_pos⟩ := tangentPointPlus_mem_sigmaBoundary_of_one_lt h2
  refine ⟨htp_mem, htp_pos, fun x hx ↦ ?_⟩
  have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_escaping_iff_of_mem hx, tangentPointPlus_fst]
    exact ⟨fun he ↦ he.2, fun hlt ↦ ⟨by linarith, hlt⟩⟩
  · rw [mem_filippovTangentSet_iff, eq_tangentPointPlus_iff_of_mem_sigmaBoundary hx]
    exact ⟨fun ht ↦ ht.2.resolve_left (by linarith), fun ht ↦ ⟨hx, Or.inr ht⟩⟩
  · rw [mem_crossing_iff_of_mem hx, tangentPointPlus_fst]
    exact ⟨fun hc ↦ hc.resolve_left (by linarith), fun hgt ↦ Or.inr hgt⟩

/-- Case 2 (equality subcase `β / α = 1`): `(0, 1) = tangentPointMinus p` lies in
`filippovTangentSet`, `sigmaBoundary` has escaping sliding on `(0, (β + γ) / α - 1)`, a second
tangency at `tangentPointPlus p`, and crossing on `((β + γ) / α - 1, ∞)`. -/
theorem switchingBoundary_of_beta_div_alpha_eq_one {p : BiochemicalParams}
    (h1 : p.β / p.α = 1) :
    (0, 1) = tangentPointMinus p ∧
    tangentPointMinus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ∧
    tangentPointPlus p ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ∧
    0 < (tangentPointPlus p).1 ∧
    (∀ x ∈ sigmaBoundary,
      (x ∈ ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔ 0 < x.1 ∧ x.1 < (tangentPointPlus p).1) ∧
      (x ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔ x = tangentPointMinus p ∨ x = tangentPointPlus p) ∧
      (x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔ (tangentPointPlus p).1 < x.1)) := by
  have hgap : p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 := beta_div_alpha_sub_one_lt_add_gamma p
  have h2 : 1 < (p.β + p.γ) / p.α := by linarith
  have htm : (0, 1) = tangentPointMinus p := by
    rw [Prod.ext_iff, tangentPointMinus_fst, tangentPointMinus_snd, h1, sub_self]; exact ⟨rfl, rfl⟩
  refine ⟨htm, tangentPointMinus_mem_filippovTangentSet (by linarith),
    tangentPointPlus_mem_filippovTangentSet (by linarith),
    (tangentPointPlus_mem_sigmaBoundary_of_one_lt h2).2, fun x hx ↦ ?_⟩
  have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
  refine ⟨?_, mem_tangent_iff_of_mem hx, ?_⟩
  · rw [mem_escaping_iff_of_mem hx, tangentPointPlus_fst, h1, sub_self]
  · rw [mem_crossing_iff_of_mem hx, tangentPointPlus_fst]
    exact ⟨fun hc ↦ hc.resolve_left (by linarith), fun hgt ↦ Or.inr hgt⟩

/-- Case 3 (`1 < β / α`): exact five-piece decomposition of `sigmaBoundary` into crossing
`[0, β / α - 1)`, tangency `S₁`, escaping `(β / α - 1, (β + γ) / α - 1)`, tangency `S₂`, and
crossing `((β + γ) / α - 1, ∞)`. -/
theorem switchingBoundary_of_one_lt_beta_div_alpha {p : BiochemicalParams}
    (h : 1 < p.β / p.α) :
    0 < p.β / p.α - 1 ∧ p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 ∧
    tangentPointMinus p ∈ sigmaBoundary ∧ tangentPointPlus p ∈ sigmaBoundary ∧
    (∀ x ∈ sigmaBoundary,
      (x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔
        x.1 ∈ Set.Ico 0 (p.β / p.α - 1) ∨ x.1 ∈ Set.Ioi ((p.β + p.γ) / p.α - 1)) ∧
      (x ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔
        x = tangentPointMinus p ∨ x = tangentPointPlus p) ∧
      (x ∈ ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔
        x.1 ∈ Set.Ioo (p.β / p.α - 1) ((p.β + p.γ) / p.α - 1))) := by
  have h0 : 0 < p.β / p.α - 1 := sub_pos.mpr h
  have hgap : p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 := beta_div_alpha_sub_one_lt_add_gamma p
  refine ⟨h0, hgap, tangentPointMinus_mem_sigmaBoundary h0.le,
    tangentPointPlus_mem_sigmaBoundary (h0.trans hgap).le, fun x hx ↦ ?_⟩
  have hx1 : 0 ≤ x.1 := (mem_sigmaBoundary_iff.mp hx).1.1
  refine ⟨?_, mem_tangent_iff_of_mem hx, ?_⟩
  · rw [mem_crossing_iff_of_mem hx, Set.mem_Ico, Set.mem_Ioi]
    constructor
    · rintro (hc | hc)
      · exact Or.inl ⟨hx1, hc⟩
      · exact Or.inr hc
    · rintro (⟨_, hc⟩ | hc)
      · exact Or.inl hc
      · exact Or.inr hc
  · rw [mem_escaping_iff_of_mem hx, Set.mem_Ioo]

/-- Five-piece switching-manifold decomposition on `sigmaBoundary` in `OscillationRegime p`. -/
theorem OscillationRegime.switchingBoundary_decomposition {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    0 < p.β / p.α - 1 ∧ p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 ∧
    (p.β + p.γ) / p.α - 1 < p.ζ ∧
    tangentPointMinus p ∈ sigmaBoundary ∧ tangentPointPlus p ∈ sigmaBoundary ∧
    (∀ x ∈ sigmaBoundary,
      (x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔
        x.1 ∈ Set.Ico 0 (p.β / p.α - 1) ∨ x.1 ∈ Set.Ioi ((p.β + p.γ) / p.α - 1)) ∧
      (x ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔
        x = tangentPointMinus p ∨ x = tangentPointPlus p) ∧
      (x ∈ ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ↔
        x.1 ∈ Set.Ioo (p.β / p.α - 1) ((p.β + p.γ) / p.α - 1))) := by
  obtain ⟨h0, hgap, htm, htp, hdec⟩ := switchingBoundary_of_one_lt_beta_div_alpha hp.1
  exact ⟨h0, hgap, hp.beta_add_gamma_div_alpha_sub_one_lt_zeta, htm, htp, hdec⟩

/-- Exhaustive three-case switching-manifold trichotomy for any `p : BiochemicalParams`. -/
theorem switchingBoundary_three_cases (p : BiochemicalParams) :
    (p.β + p.γ) / p.α ≤ 1 ∨ (p.β / p.α ≤ 1 ∧ 1 < (p.β + p.γ) / p.α) ∨ 1 < p.β / p.α := by
  by_cases h1 : (p.β + p.γ) / p.α ≤ 1
  · exact Or.inl h1
  · push Not at h1
    by_cases h2 : p.β / p.α ≤ 1
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · push Not at h2; exact Or.inr (Or.inr h2)

end SwitchingManifoldCases

end Papers.arxiv_2603_00779

end
