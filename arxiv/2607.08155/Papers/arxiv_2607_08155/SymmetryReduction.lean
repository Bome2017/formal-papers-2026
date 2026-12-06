module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tshifhiwa Murovhi, Mensah Folly-Gbetoula,
   Anani Kwassi, "Group reduction, formulas solutions and asymptotic behavior of a class of
   fourth order difference equations", arXiv:2607.08155v1, https://arxiv.org/abs/2607.08155v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie Symmetry Analysis and Algebra Classification

This module formalizes Section 1.1 and the Lie symmetry classification of Section 2 of Murovhi,
Folly-Gbetoula, and Kwassi (`arXiv:2607.08155v1`): the forward shift operator, the third prolonged
infinitesimal generator and Lie symmetry criterion for fourth-order difference equations, the
differential elimination and Euler-Cauchy separation equations for
$$x_{n+4} = \frac{x_n x_{n+3}}{a_n x_{n+1} + b_n x_n x_{n+2}},$$
and the classification $Q(n, x_n) = \alpha_n x_n$ with $\alpha_n - \alpha_{n+1} + \alpha_{n+2} = 0$
spanned by $\alpha_n = \exp(\pm i n \pi / 3)$.

## Main declarations

- `Papers.arxiv_2607_08155.forwardShift`: forward shift operator $S^{(j)} : n \mapsto n + j$.
- `Papers.arxiv_2607_08155.prolongedGenerator`: third prolonged infinitesimal generator
  $\mathbf{X}^{[3]}$.
- `Papers.arxiv_2607_08155.IsLieSymmetry`: Lie point symmetry criterion
  $S^4 Q(n, x_n) - \mathbf{X}^{[3]}\Omega = 0$.
- `Papers.arxiv_2607_08155.eqRhs` / `Papers.arxiv_2607_08155.IsEqSolution`: the fourth-order
  difference equation $x_{n+4} = x_n x_{n+3}/(a_n x_{n+1} + b_n x_n x_{n+2})$.
- `Papers.arxiv_2607_08155.lieElimination_eq` & `Papers.arxiv_2607_08155.lieSeparation_eq`:
  differential elimination and Euler-Cauchy separation equations for the symmetry characteristic.
- `Papers.arxiv_2607_08155.lieSymmetry_classification`: exact classification
  $Q(n, x) = \alpha_n x$ with $\alpha_n - \alpha_{n+1} + \alpha_{n+2} = 0$.
- `Papers.arxiv_2607_08155.alphaRecurrence_complex_span` &
  `Papers.arxiv_2607_08155.alphaRecurrence_real_span`: basis representations of solutions to
  $\alpha_n - \alpha_{n+1} + \alpha_{n+2} = 0$.

## Source correspondence

- Definition 1.1 (`Folly_N_21.tex:68-73`): `forwardShift`.
- Equations (4)–(7) & Definition 1.2 (`Folly_N_21.tex:75-93`): `prolongedGenerator`,
  `IsLieSymmetry`.
- Equations (1), (9)–(17) (`Folly_N_21.tex:54-56`, `103-145`): `eqRhs`, `IsEqSolution`,
  `lieElimination_eq`, `erratum_eq14_counterexample`, `lieSeparation_eq`,
  `lieSymmetry_classification`, `alphaRecurrence_complex_span`, `alphaRecurrence_real_span`.
-/

public section

namespace Papers.arxiv_2607_08155

open Finset Real

/-! ### Section 1.1: Shift Operator, Prolonged Generator, and Symmetry Criterion -/

/-- Forward shift operator $S^{(j)} : n \mapsto n + j$ on natural-number indices. -/
@[nolint defsWithUnderscore]
def forwardShift (j n : ℕ) : ℕ := n + j

@[simp]
theorem forwardShift_apply (j n : ℕ) : forwardShift j n = n + j := by
  simp [forwardShift]

theorem forwardShift_zero (n : ℕ) : forwardShift 0 n = n := by
  simp [forwardShift]

theorem forwardShift_add (j k n : ℕ) :
    forwardShift j (forwardShift k n) = forwardShift (j + k) n := by
  simp only [forwardShift]
  omega

/-- Action of the third prolonged infinitesimal generator
$\mathbf{X}^{[3]} = \sum_{j=0}^3 Q(n+j, y_j)\,\partial_{y_j}$ on a function
$F : \mathbb{N} \to \mathbb{R}^4 \to \mathbb{R}$ at index $n$ and point $(y_0, y_1, y_2, y_3)$. -/
@[nolint defsWithUnderscore]
noncomputable def prolongedGenerator (Q : ℕ → ℝ → ℝ) (F : ℕ → (Fin 4 → ℝ) → ℝ)
    (n : ℕ) (y : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, Q (forwardShift j n) (y j) *
    deriv (fun t : ℝ ↦ F n (Function.update y j t)) (y j)

@[simp]
theorem prolongedGenerator_apply (Q : ℕ → ℝ → ℝ) (F : ℕ → (Fin 4 → ℝ) → ℝ)
    (n : ℕ) (y : Fin 4 → ℝ) :
    prolongedGenerator Q F n y =
      ∑ j : Fin 4, Q (forwardShift j n) (y j) *
        deriv (fun t : ℝ ↦ F n (Function.update y j t)) (y j) := by
  simp [prolongedGenerator]

/-- A fourth-order difference equation $x_{n+4} = \Omega(n, x_n, x_{n+1}, x_{n+2}, x_{n+3})$. -/
@[nolint defsWithUnderscore]
def IsFourthOrderSolution (Ω : ℕ → (Fin 4 → ℝ) → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x (n + 4) = Ω n ![x n, x (n + 1), x (n + 2), x (n + 3)]

@[simp]
theorem isFourthOrderSolution_iff (Ω : ℕ → (Fin 4 → ℝ) → ℝ) (x : ℕ → ℝ) :
    IsFourthOrderSolution Ω x ↔
      ∀ n : ℕ, x (n + 4) = Ω n ![x n, x (n + 1), x (n + 2), x (n + 3)] := by
  simp [IsFourthOrderSolution]

/-- Lie point symmetry criterion $S^4 Q(n, y_0) - \mathbf{X}^{[3]}\Omega = 0$ on a domain
$D_n \subseteq \mathbb{R}^4$. -/
@[nolint defsWithUnderscore]
def IsLieSymmetry (Ω : ℕ → (Fin 4 → ℝ) → ℝ) (D : ℕ → Set (Fin 4 → ℝ))
    (Q : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (y : Fin 4 → ℝ), y ∈ D n →
    Q (forwardShift 4 n) (Ω n y) - prolongedGenerator Q Ω n y = 0

@[simp]
theorem isLieSymmetry_iff (Ω : ℕ → (Fin 4 → ℝ) → ℝ) (D : ℕ → Set (Fin 4 → ℝ))
    (Q : ℕ → ℝ → ℝ) :
    IsLieSymmetry Ω D Q ↔
      ∀ (n : ℕ) (y : Fin 4 → ℝ), y ∈ D n →
        Q (forwardShift 4 n) (Ω n y) - prolongedGenerator Q Ω n y = 0 := by
  simp [IsLieSymmetry]

/-! ### Section 2.1: Lie Point Symmetries of
$x_{n+4} = \frac{x_n x_{n+3}}{a_n x_{n+1} + b_n x_n x_{n+2}}$ -/

/-- Right-hand side $\Omega(n, y_0, y_1, y_2, y_3) = \frac{y_0 y_3}{a_n y_1 + b_n y_0 y_2}$ of the
fourth-order difference equation under study. -/
@[nolint defsWithUnderscore]
noncomputable def eqRhs (a b : ℕ → ℝ) (n : ℕ) (y : Fin 4 → ℝ) : ℝ :=
  (y 0 * y 3) / (a n * y 1 + b n * y 0 * y 2)

@[simp]
theorem eqRhs_apply (a b : ℕ → ℝ) (n : ℕ) (y : Fin 4 → ℝ) :
    eqRhs a b n y = (y 0 * y 3) / (a n * y 1 + b n * y 0 * y 2) := by
  simp [eqRhs]

/-- Nonvanishing domain $a_n y_1 + b_n y_0 y_2 \neq 0$ of `eqRhs a b n`. -/
@[nolint defsWithUnderscore]
def eqDomain (a b : ℕ → ℝ) (n : ℕ) : Set (Fin 4 → ℝ) :=
  {y | a n * y 1 + b n * y 0 * y 2 ≠ 0}

@[simp]
theorem mem_eqDomain_iff (a b : ℕ → ℝ) (n : ℕ) (y : Fin 4 → ℝ) :
    y ∈ eqDomain a b n ↔ a n * y 1 + b n * y 0 * y 2 ≠ 0 := by
  simp [eqDomain]

/-- Predicate stating that $(x_n)_{n \ge 0}$ is a well-defined solution of
$x_{n+4} = \frac{x_n x_{n+3}}{a_n x_{n+1} + b_n x_n x_{n+2}}$ with nonzero denominators at all
steps. -/
@[nolint defsWithUnderscore]
def IsEqSolution (a b x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a n * x (n + 1) + b n * x n * x (n + 2) ≠ 0 ∧
    x (n + 4) = (x n * x (n + 3)) / (a n * x (n + 1) + b n * x n * x (n + 2))

@[simp]
theorem isEqSolution_iff (a b x : ℕ → ℝ) :
    IsEqSolution a b x ↔
      ∀ n : ℕ, a n * x (n + 1) + b n * x n * x (n + 2) ≠ 0 ∧
        x (n + 4) = (x n * x (n + 3)) / (a n * x (n + 1) + b n * x n * x (n + 2)) := by
  simp [IsEqSolution]

private lemma hasDerivAt_eqRhs_0 {a b y₀ y₁ y₂ y₃ : ℝ}
    (hden : a * y₁ + b * y₀ * y₂ ≠ 0) :
    HasDerivAt (fun t ↦ (t * y₃) / (a * y₁ + b * t * y₂))
      ((a * y₁ * y₃) / (a * y₁ + b * y₀ * y₂) ^ 2) y₀ := by
  have hnum : HasDerivAt (fun t ↦ t * y₃) y₃ y₀ := by
    simpa using (hasDerivAt_id y₀).mul_const y₃
  have hden' : HasDerivAt (fun t ↦ a * y₁ + b * t * y₂) (b * y₂) y₀ := by
    have h1 : HasDerivAt (fun t ↦ b * t * y₂) (b * y₂) y₀ := by
      simpa [mul_comm, mul_left_comm] using ((hasDerivAt_id y₀).const_mul (b * y₂))
    simpa using h1.const_add (a * y₁)
  convert hnum.div hden' hden using 1
  ring

private lemma hasDerivAt_eqRhs_1 {a b y₀ y₁ y₂ y₃ : ℝ}
    (hden : a * y₁ + b * y₀ * y₂ ≠ 0) :
    HasDerivAt (fun t ↦ (y₀ * y₃) / (a * t + b * y₀ * y₂))
      ((-a * y₀ * y₃) / (a * y₁ + b * y₀ * y₂) ^ 2) y₁ := by
  have hden' : HasDerivAt (fun t ↦ a * t + b * y₀ * y₂) a y₁ := by
    simpa using ((hasDerivAt_id y₁).const_mul a).add_const (b * y₀ * y₂)
  convert (hasDerivAt_const y₁ (y₀ * y₃)).div hden' hden using 1
  ring

private lemma hasDerivAt_eqRhs_2 {a b y₀ y₁ y₂ y₃ : ℝ}
    (hden : a * y₁ + b * y₀ * y₂ ≠ 0) :
    HasDerivAt (fun t ↦ (y₀ * y₃) / (a * y₁ + b * y₀ * t))
      ((-b * y₀ ^ 2 * y₃) / (a * y₁ + b * y₀ * y₂) ^ 2) y₂ := by
  have hden' : HasDerivAt (fun t ↦ a * y₁ + b * y₀ * t) (b * y₀) y₂ := by
    simpa using ((hasDerivAt_id y₂).const_mul (b * y₀)).const_add (a * y₁)
  convert (hasDerivAt_const y₂ (y₀ * y₃)).div hden' hden using 1
  ring

private lemma hasDerivAt_eqRhs_3 {a b y₀ y₁ y₂ y₃ : ℝ} :
    HasDerivAt (fun t ↦ (y₀ * t) / (a * y₁ + b * y₀ * y₂))
      (y₀ / (a * y₁ + b * y₀ * y₂)) y₃ := by
  have hnum : HasDerivAt (fun t ↦ y₀ * t) y₀ y₃ := by
    simpa using (hasDerivAt_id y₃).const_mul y₀
  convert hnum.div_const (a * y₁ + b * y₀ * y₂) using 1

private lemma hasDerivAt_sq (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
  · ext s; simp [pow_two]
  · simp [id]; ring

/-- Explicit expansion of the invariance condition $Q(n+4, \Omega) - \mathbf{X}^{[3]}\Omega = 0$
for `eqRhs a b`. -/
theorem eqRhs_symmetry_iff (a b : ℕ → ℝ) (Q : ℕ → ℝ → ℝ) :
    IsLieSymmetry (eqRhs a b) (eqDomain a b) Q ↔
      ∀ (n : ℕ) (y₀ y₁ y₂ y₃ : ℝ),
        let den := a n * y₁ + b n * y₀ * y₂
        den ≠ 0 →
        Q (n + 4) ((y₀ * y₃) / den) -
          (Q n y₀ * (a n * y₁ * y₃ / den ^ 2) +
           Q (n + 1) y₁ * (-a n * y₀ * y₃ / den ^ 2) +
           Q (n + 2) y₂ * (-b n * y₀ ^ 2 * y₃ / den ^ 2) +
           Q (n + 3) y₃ * (y₀ / den)) = 0 := by
  constructor
  · intro hsym n y₀ y₁ y₂ y₃ den hden
    let y : Fin 4 → ℝ := ![y₀, y₁, y₂, y₃]
    have hy : y ∈ eqDomain a b n := by simpa [eqDomain, y, den] using hden
    have h0 := hsym n y hy
    have hd0 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 0 t)) y₀ =
        (a n * y₁ * y₃) / den ^ 2 := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 0 t)) =
          (fun t : ℝ ↦ (t * y₃) / (a n * y₁ + b n * t * y₂)) := by
        ext t; simp [eqRhs, y]
      rw [hfn]; exact (hasDerivAt_eqRhs_0 hden).deriv
    have hd1 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 1 t)) y₁ =
        (-a n * y₀ * y₃) / den ^ 2 := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 1 t)) =
          (fun t : ℝ ↦ (y₀ * y₃) / (a n * t + b n * y₀ * y₂)) := by
        ext t; simp [eqRhs, y]
      rw [hfn]; exact (hasDerivAt_eqRhs_1 hden).deriv
    have hd2 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 2 t)) y₂ =
        (-b n * y₀ ^ 2 * y₃) / den ^ 2 := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 2 t)) =
          (fun t : ℝ ↦ (y₀ * y₃) / (a n * y₁ + b n * y₀ * t)) := by
        ext t; simp [eqRhs, y]
      rw [hfn]; exact (hasDerivAt_eqRhs_2 hden).deriv
    have hd3 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 3 t)) y₃ =
        y₀ / den := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 3 t)) =
          (fun t : ℝ ↦ (y₀ * t) / (a n * y₁ + b n * y₀ * y₂)) := by
        ext t; simp [eqRhs, y]
      rw [hfn]; exact hasDerivAt_eqRhs_3.deriv
    simp only [prolongedGenerator, Fin.sum_univ_four, forwardShift] at h0
    have hy0 : y 0 = y₀ := rfl
    have hy1 : y 1 = y₁ := rfl
    have hy2 : y 2 = y₂ := rfl
    have hy3 : y 3 = y₃ := rfl
    rw [hy0, hy1, hy2, hy3, hd0, hd1, hd2, hd3] at h0
    simp only [eqRhs, hy0, hy1, hy2, hy3] at h0
    simpa [den, add_comm, add_left_comm, add_assoc] using h0
  · intro hall n y hy
    have hden : a n * y 1 + b n * y 0 * y 2 ≠ 0 := hy
    have h1 := hall n (y 0) (y 1) (y 2) (y 3) hden
    have hd0 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 0 t)) (y 0) =
        (a n * y 1 * y 3) / (a n * y 1 + b n * y 0 * y 2) ^ 2 := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 0 t)) =
          (fun t : ℝ ↦ (t * y 3) / (a n * y 1 + b n * t * y 2)) := by
        ext t; simp [eqRhs]
      rw [hfn]; exact (hasDerivAt_eqRhs_0 hden).deriv
    have hd1 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 1 t)) (y 1) =
        (-a n * y 0 * y 3) / (a n * y 1 + b n * y 0 * y 2) ^ 2 := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 1 t)) =
          (fun t : ℝ ↦ (y 0 * y 3) / (a n * t + b n * y 0 * y 2)) := by
        ext t; simp [eqRhs]
      rw [hfn]; exact (hasDerivAt_eqRhs_1 hden).deriv
    have hd2 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 2 t)) (y 2) =
        (-b n * y 0 ^ 2 * y 3) / (a n * y 1 + b n * y 0 * y 2) ^ 2 := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 2 t)) =
          (fun t : ℝ ↦ (y 0 * y 3) / (a n * y 1 + b n * y 0 * t)) := by
        ext t; simp [eqRhs]
      rw [hfn]; exact (hasDerivAt_eqRhs_2 hden).deriv
    have hd3 : deriv (fun t : ℝ ↦ eqRhs a b n (Function.update y 3 t)) (y 3) =
        y 0 / (a n * y 1 + b n * y 0 * y 2) := by
      have hfn : (fun t : ℝ ↦ eqRhs a b n (Function.update y 3 t)) =
          (fun t : ℝ ↦ (y 0 * t) / (a n * y 1 + b n * y 0 * y 2)) := by
        ext t; simp [eqRhs]
      rw [hfn]; exact hasDerivAt_eqRhs_3.deriv
    simp only [prolongedGenerator, Fin.sum_univ_four, forwardShift]
    rw [hd0, hd1, hd2, hd3]
    simp only [eqRhs, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
    exact h1

/-- First differential elimination identity (Equation (11) of `Folly_N_21.tex`, repaired) obtained
by applying $L = \partial_{y_0} - \frac{a_n y_1 y_3}{b_n y_0^2 y_2 + a_n y_0 y_1}\partial_{y_3}$
to the invariance equation. -/
theorem lieElimination_eq (a b : ℕ → ℝ) (Q : ℕ → ℝ → ℝ)
    (hQ : ∀ m, Differentiable ℝ (Q m))
    (hsym : IsLieSymmetry (eqRhs a b) (eqDomain a b) Q)
    (n : ℕ) (y₀ y₁ y₂ y₃ : ℝ) (hy₀ : y₀ ≠ 0)
    (hden : a n * y₁ + b n * y₀ * y₂ ≠ 0) :
    let den := a n * y₁ + b n * y₀ * y₂
    (a n * y₁ * y₃ / den ^ 2) * deriv (Q (n + 3)) y₃ -
      (a n * y₁ / den ^ 2) * Q (n + 3) y₃ +
      (a n * b n * y₀ * y₁ * y₃ / den ^ 3) * Q (n + 2) y₂ -
      (a n * b n * y₀ * y₂ * y₃ / den ^ 3) * Q (n + 1) y₁ -
      (a n * y₁ * y₃ / den ^ 2) * deriv (Q n) y₀ +
      (a n * y₁ * y₃ * (2 * b n * y₀ * y₂ + a n * y₁) / (y₀ * den ^ 3)) * Q n y₀ = 0 := by
  intro den
  have hall := (eqRhs_symmetry_iff a b Q).mp hsym
  have hΦ_zero_y₀ : ∀ᶠ t₀ in nhds y₀,
      Q (n + 4) ((t₀ * y₃) / (a n * y₁ + b n * t₀ * y₂)) -
        (Q n t₀ * (a n * y₁ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2) +
         Q (n + 1) y₁ * (-a n * t₀ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2) +
         Q (n + 2) y₂ * (-b n * t₀ ^ 2 * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2) +
         Q (n + 3) y₃ * (t₀ / (a n * y₁ + b n * t₀ * y₂))) = 0 := by
    have hcont : Continuous (fun t₀ : ℝ ↦ a n * y₁ + b n * t₀ * y₂) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hden)] with t₀ ht₀
    exact hall n t₀ y₁ y₂ y₃ ht₀
  have hΦ_zero_y₃ : ∀ t₃ : ℝ,
      Q (n + 4) ((y₀ * t₃) / den) -
        (Q n y₀ * (a n * y₁ * t₃ / den ^ 2) +
         Q (n + 1) y₁ * (-a n * y₀ * t₃ / den ^ 2) +
         Q (n + 2) y₂ * (-b n * y₀ ^ 2 * t₃ / den ^ 2) +
         Q (n + 3) t₃ * (y₀ / den)) = 0 := fun t₃ ↦ hall n y₀ y₁ y₂ t₃ hden
  have hd_y₀ : HasDerivAt
      (fun t₀ ↦ Q (n + 4) ((t₀ * y₃) / (a n * y₁ + b n * t₀ * y₂)) -
        (Q n t₀ * (a n * y₁ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2) +
         Q (n + 1) y₁ * (-a n * t₀ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2) +
         Q (n + 2) y₂ * (-b n * t₀ ^ 2 * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2) +
         Q (n + 3) y₃ * (t₀ / (a n * y₁ + b n * t₀ * y₂))))
      (deriv (Q (n + 4)) ((y₀ * y₃) / den) * ((a n * y₁ * y₃) / den ^ 2) -
        (deriv (Q n) y₀ * (a n * y₁ * y₃ / den ^ 2) +
         Q n y₀ * (-2 * a n * b n * y₁ * y₂ * y₃ / den ^ 3) +
         Q (n + 1) y₁ * (a n * y₃ * (b n * y₀ * y₂ - a n * y₁) / den ^ 3) +
         Q (n + 2) y₂ * (-2 * a n * b n * y₀ * y₁ * y₃ / den ^ 3) +
         Q (n + 3) y₃ * (a n * y₁ / den ^ 2))) y₀ := by
    have hq4 := ((hQ (n + 4)).differentiableAt (x := (y₀ * y₃) / den)).hasDerivAt.comp
      y₀ (hasDerivAt_eqRhs_0 hden)
    have hden_t₀ : HasDerivAt (fun t₀ ↦ a n * y₁ + b n * t₀ * y₂) (b n * y₂) y₀ := by
      have h1 : HasDerivAt (fun t₀ ↦ b n * t₀ * y₂) (b n * y₂) y₀ := by
        simpa [mul_comm, mul_left_comm] using ((hasDerivAt_id y₀).const_mul (b n * y₂))
      simpa using h1.const_add (a n * y₁)
    have hden2 : HasDerivAt (fun t₀ ↦ (a n * y₁ + b n * t₀ * y₂) ^ 2)
        (2 * den * (b n * y₂)) y₀ := by
      convert hden_t₀.mul hden_t₀ using 1
      · ext t₀; simp [pow_two]
      · dsimp [den]; ring
    have hden_ne2 : den ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have ht1 : HasDerivAt (fun t₀ ↦ Q n t₀ * (a n * y₁ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2))
        (deriv (Q n) y₀ * (a n * y₁ * y₃ / den ^ 2) +
         Q n y₀ * (-2 * a n * b n * y₁ * y₂ * y₃ / den ^ 3)) y₀ := by
      have hinv : HasDerivAt (fun t₀ ↦ a n * y₁ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2)
          (-2 * a n * b n * y₁ * y₂ * y₃ / den ^ 3) y₀ := by
        convert (hasDerivAt_const y₀ (a n * y₁ * y₃)).div hden2 hden_ne2 using 1
        dsimp [den]; field_simp [hden]; ring
      exact ((hQ n).differentiableAt (x := y₀)).hasDerivAt.mul hinv
    have ht2 : HasDerivAt (fun t₀ ↦ Q (n + 1) y₁ *
          (-a n * t₀ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2))
        (Q (n + 1) y₁ * (a n * y₃ * (b n * y₀ * y₂ - a n * y₁) / den ^ 3)) y₀ := by
      have hnum2 : HasDerivAt (fun t₀ ↦ -a n * t₀ * y₃) (-a n * y₃) y₀ := by
        simpa [mul_comm, mul_left_comm] using ((hasDerivAt_id y₀).const_mul (-a n * y₃))
      have hdiv2 : HasDerivAt (fun t₀ ↦ -a n * t₀ * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2)
          (a n * y₃ * (b n * y₀ * y₂ - a n * y₁) / den ^ 3) y₀ := by
        convert hnum2.div hden2 hden_ne2 using 1
        dsimp [den]; field_simp [hden]; ring
      exact hdiv2.const_mul (Q (n + 1) y₁)
    have ht3 : HasDerivAt (fun t₀ ↦ Q (n + 2) y₂ *
          (-b n * t₀ ^ 2 * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2))
        (Q (n + 2) y₂ * (-2 * a n * b n * y₀ * y₁ * y₃ / den ^ 3)) y₀ := by
      have hnum3 : HasDerivAt (fun t₀ ↦ -b n * t₀ ^ 2 * y₃) (-2 * b n * y₀ * y₃) y₀ := by
        convert ((hasDerivAt_sq y₀).const_mul (-b n)).mul_const y₃ using 1; ring
      have hdiv3 : HasDerivAt (fun t₀ ↦ -b n * t₀ ^ 2 * y₃ / (a n * y₁ + b n * t₀ * y₂) ^ 2)
          (-2 * a n * b n * y₀ * y₁ * y₃ / den ^ 3) y₀ := by
        convert hnum3.div hden2 hden_ne2 using 1
        dsimp [den]; field_simp [hden]; ring
      exact hdiv3.const_mul (Q (n + 2) y₂)
    have ht4 : HasDerivAt (fun t₀ ↦ Q (n + 3) y₃ * (t₀ / (a n * y₁ + b n * t₀ * y₂)))
        (Q (n + 3) y₃ * (a n * y₁ / den ^ 2)) y₀ := by
      have hdiv4 : HasDerivAt (fun t₀ ↦ t₀ / (a n * y₁ + b n * t₀ * y₂))
          (a n * y₁ / den ^ 2) y₀ := by
        have hinv4 : HasDerivAt (fun t₀ ↦ (a n * y₁ + b n * t₀ * y₂)⁻¹)
            (-(b n * y₂) / den ^ 2) y₀ := hden_t₀.inv hden
        convert (hasDerivAt_id y₀).mul hinv4 using 1
        · ext t₀; simp [div_eq_mul_inv]
        · dsimp [den]; field_simp [hden]; ring
      exact hdiv4.const_mul (Q (n + 3) y₃)
    convert hq4.sub (((ht1.add ht2).add ht3).add ht4) using 1
    ext t₀; simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply]
  have hd_y₃ : HasDerivAt
      (fun t₃ ↦ Q (n + 4) ((y₀ * t₃) / den) -
        (Q n y₀ * (a n * y₁ * t₃ / den ^ 2) +
         Q (n + 1) y₁ * (-a n * y₀ * t₃ / den ^ 2) +
         Q (n + 2) y₂ * (-b n * y₀ ^ 2 * t₃ / den ^ 2) +
         Q (n + 3) t₃ * (y₀ / den)))
      (deriv (Q (n + 4)) ((y₀ * y₃) / den) * (y₀ / den) -
        (Q n y₀ * (a n * y₁ / den ^ 2) +
         Q (n + 1) y₁ * (-a n * y₀ / den ^ 2) +
         Q (n + 2) y₂ * (-b n * y₀ ^ 2 / den ^ 2) +
         deriv (Q (n + 3)) y₃ * (y₀ / den))) y₃ := by
    have hq4 : HasDerivAt (fun t₃ ↦ Q (n + 4) ((y₀ * t₃) / den))
        (deriv (Q (n + 4)) ((y₀ * y₃) / den) * (y₀ / den)) y₃ :=
      ((hQ (n + 4)).differentiableAt (x := (y₀ * y₃) / den)).hasDerivAt.comp
        y₃ hasDerivAt_eqRhs_3
    have ht1 : HasDerivAt (fun t₃ ↦ Q n y₀ * (a n * y₁ * t₃ / den ^ 2))
        (Q n y₀ * (a n * y₁ / den ^ 2)) y₃ := by
      have hfn : (fun t₃ ↦ a n * y₁ * t₃ / den ^ 2) =
          (fun t₃ ↦ (a n * y₁ / den ^ 2) * t₃) := by ext t₃; ring
      have h1 : HasDerivAt (fun t₃ ↦ a n * y₁ * t₃ / den ^ 2) (a n * y₁ / den ^ 2) y₃ := by
        rw [hfn]; simpa using (hasDerivAt_id y₃).const_mul (a n * y₁ / den ^ 2)
      exact h1.const_mul (Q n y₀)
    have ht2 : HasDerivAt (fun t₃ ↦ Q (n + 1) y₁ * (-a n * y₀ * t₃ / den ^ 2))
        (Q (n + 1) y₁ * (-a n * y₀ / den ^ 2)) y₃ := by
      have hfn : (fun t₃ ↦ -a n * y₀ * t₃ / den ^ 2) =
          (fun t₃ ↦ (-a n * y₀ / den ^ 2) * t₃) := by ext t₃; ring
      have h1 : HasDerivAt (fun t₃ ↦ -a n * y₀ * t₃ / den ^ 2) (-a n * y₀ / den ^ 2) y₃ := by
        rw [hfn]; simpa using (hasDerivAt_id y₃).const_mul (-a n * y₀ / den ^ 2)
      exact h1.const_mul (Q (n + 1) y₁)
    have ht3 : HasDerivAt (fun t₃ ↦ Q (n + 2) y₂ * (-b n * y₀ ^ 2 * t₃ / den ^ 2))
        (Q (n + 2) y₂ * (-b n * y₀ ^ 2 / den ^ 2)) y₃ := by
      have hfn : (fun t₃ ↦ -b n * y₀ ^ 2 * t₃ / den ^ 2) =
          (fun t₃ ↦ (-b n * y₀ ^ 2 / den ^ 2) * t₃) := by ext t₃; ring
      have h1 : HasDerivAt (fun t₃ ↦ -b n * y₀ ^ 2 * t₃ / den ^ 2)
          (-b n * y₀ ^ 2 / den ^ 2) y₃ := by
        rw [hfn]
        convert (hasDerivAt_id y₃).const_mul (-b n * y₀ ^ 2 / den ^ 2) using 1
        · ext t₃; simp
        · ring
      exact h1.const_mul (Q (n + 2) y₂)
    have ht4 : HasDerivAt (fun t₃ ↦ Q (n + 3) t₃ * (y₀ / den))
        (deriv (Q (n + 3)) y₃ * (y₀ / den)) y₃ :=
      ((hQ (n + 3)).differentiableAt (x := y₃)).hasDerivAt.mul_const (y₀ / den)
    exact hq4.sub (((ht1.add ht2).add ht3).add ht4)
  have hval_y₀ : deriv (Q (n + 4)) ((y₀ * y₃) / den) * ((a n * y₁ * y₃) / den ^ 2) -
      (deriv (Q n) y₀ * (a n * y₁ * y₃ / den ^ 2) +
       Q n y₀ * (-2 * a n * b n * y₁ * y₂ * y₃ / den ^ 3) +
       Q (n + 1) y₁ * (a n * y₃ * (b n * y₀ * y₂ - a n * y₁) / den ^ 3) +
       Q (n + 2) y₂ * (-2 * a n * b n * y₀ * y₁ * y₃ / den ^ 3) +
       Q (n + 3) y₃ * (a n * y₁ / den ^ 2)) = 0 := by
    have hz : deriv (fun _ : ℝ ↦ (0 : ℝ)) y₀ = 0 := deriv_const y₀ 0
    rw [← Filter.EventuallyEq.deriv_eq hΦ_zero_y₀] at hz
    rw [hd_y₀.deriv] at hz
    exact hz
  have hval_y₃ : deriv (Q (n + 4)) ((y₀ * y₃) / den) * (y₀ / den) -
      (Q n y₀ * (a n * y₁ / den ^ 2) +
       Q (n + 1) y₁ * (-a n * y₀ / den ^ 2) +
       Q (n + 2) y₂ * (-b n * y₀ ^ 2 / den ^ 2) +
       deriv (Q (n + 3)) y₃ * (y₀ / den)) = 0 := by
    have hfn_zero : (fun t₃ ↦ Q (n + 4) ((y₀ * t₃) / den) -
        (Q n y₀ * (a n * y₁ * t₃ / den ^ 2) +
         Q (n + 1) y₁ * (-a n * y₀ * t₃ / den ^ 2) +
         Q (n + 2) y₂ * (-b n * y₀ ^ 2 * t₃ / den ^ 2) +
         Q (n + 3) t₃ * (y₀ / den))) = fun _ ↦ 0 := funext hΦ_zero_y₃
    have hz : deriv (fun _ : ℝ ↦ (0 : ℝ)) y₃ = 0 := deriv_const y₃ 0
    rw [← hfn_zero, hd_y₃.deriv] at hz
    exact hz
  have hid :
      (a n * y₁ * y₃ / den ^ 2) * deriv (Q (n + 3)) y₃ -
        (a n * y₁ / den ^ 2) * Q (n + 3) y₃ +
        (a n * b n * y₀ * y₁ * y₃ / den ^ 3) * Q (n + 2) y₂ -
        (a n * b n * y₀ * y₂ * y₃ / den ^ 3) * Q (n + 1) y₁ -
        (a n * y₁ * y₃ / den ^ 2) * deriv (Q n) y₀ +
        (a n * y₁ * y₃ * (2 * b n * y₀ * y₂ + a n * y₁) / (y₀ * den ^ 3)) * Q n y₀ =
      (deriv (Q (n + 4)) ((y₀ * y₃) / den) * ((a n * y₁ * y₃) / den ^ 2) -
        (deriv (Q n) y₀ * (a n * y₁ * y₃ / den ^ 2) +
         Q n y₀ * (-2 * a n * b n * y₁ * y₂ * y₃ / den ^ 3) +
         Q (n + 1) y₁ * (a n * y₃ * (b n * y₀ * y₂ - a n * y₁) / den ^ 3) +
         Q (n + 2) y₂ * (-2 * a n * b n * y₀ * y₁ * y₃ / den ^ 3) +
         Q (n + 3) y₃ * (a n * y₁ / den ^ 2))) -
      (a n * y₁ * y₃ / (y₀ * den)) *
        (deriv (Q (n + 4)) ((y₀ * y₃) / den) * (y₀ / den) -
          (Q n y₀ * (a n * y₁ / den ^ 2) +
           Q (n + 1) y₁ * (-a n * y₀ / den ^ 2) +
           Q (n + 2) y₂ * (-b n * y₀ ^ 2 / den ^ 2) +
           deriv (Q (n + 3)) y₃ * (y₀ / den))) := by
    field_simp [hy₀, hden, den]; ring
  rw [hid, hval_y₀, hval_y₃]
  ring

/-- Counterexample witnessing that the printed Equation (11) (`Folly_N_21.tex:118`, with an extra
$x_n$ factor in the $Q'(n, x_n)$ term) does not vanish on the genuine Lie symmetry
$Q(m, x) = (\cos(m\pi/3) + \frac{1}{\sqrt{3}}\sin(m\pi/3))x$ of
$x_{n+4} = \frac{x_n x_{n+3}}{x_{n+1} + x_n x_{n+2}}$ at
$(n, y_0, y_1, y_2, y_3) = (0, 2, 1, 1, 1)$. -/
theorem erratum_eq14_counterexample :
    let α : ℕ → ℝ := fun m ↦
      Real.cos (m * Real.pi / 3) + (1 / Real.sqrt 3) * Real.sin (m * Real.pi / 3)
    let Q : ℕ → ℝ → ℝ := fun m x ↦ α m * x
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun _ ↦ 1
    let den : ℝ := a 0 * 1 + b 0 * 2 * 1
    IsLieSymmetry (eqRhs a b) (eqDomain a b) Q ∧
      (a 0 * 1 * 1 / den ^ 2) * deriv (Q 3) 1 -
        (a 0 * 1 / den ^ 2) * Q 3 1 +
        (a 0 * b 0 * 2 * 1 * 1 / den ^ 3) * Q 2 1 -
        (a 0 * b 0 * 2 * 1 * 1 / den ^ 3) * Q 1 1 -
        (a 0 * 2 * 1 * 1 / den ^ 2) * deriv (Q 0) 2 +
        (a 0 * 1 * 1 * (2 * b 0 * 2 * 1 + a 0 * 1) / (2 * den ^ 3)) * Q 0 2 = -(1 / 9) := by
  intro α Q a b den
  have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hα_rec : ∀ n : ℕ, α n - α (n + 1) + α (n + 2) = 0 := by
    intro n
    have h1 : ((n + 1 : ℕ) : ℝ) * Real.pi / 3 = n * Real.pi / 3 + Real.pi / 3 := by
      push_cast; ring
    have h2 : ((n + 2 : ℕ) : ℝ) * Real.pi / 3 = n * Real.pi / 3 + 2 * (Real.pi / 3) := by
      push_cast; ring
    simp only [α, h1, h2, Real.cos_add, Real.sin_add]
    have hc2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
      rw [two_mul, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
      rw [two_mul, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [hc2, hs2, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp [hsq3]; ring
  have hsym : IsLieSymmetry (eqRhs a b) (eqDomain a b) Q := by
    rw [eqRhs_symmetry_iff]
    intro n y₀ y₁ y₂ y₃ d hd
    simp only [Q]
    have h0 := hα_rec n
    have h1 := hα_rec (n + 1)
    have h2 := hα_rec (n + 2)
    have c4 : α (n + 4) = α (n + 3) - α (n + 2) := by linarith
    have c3 : α (n + 3) = α (n + 2) - α (n + 1) := by linarith
    have c2 : α (n + 2) = α (n + 1) - α n := by linarith
    rw [c4, c3, c2]
    field_simp [hd, d]; ring
  refine ⟨hsym, ?_⟩
  have hα0 : α 0 = 1 := by simp [α]
  have hα1 : α 1 = 1 := by
    simp only [α, Nat.cast_one, one_mul, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp [hsq3]; ring
  have hα2 : α 2 = 0 := by linarith [hα_rec 0]
  have hα3 : α 3 = -1 := by linarith [hα_rec 1]
  have hd3 : deriv (Q 3) 1 = α 3 := by
    have hd : HasDerivAt (fun t : ℝ ↦ α 3 * t) (α 3) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (α 3)
    exact hd.deriv
  have hd0 : deriv (Q 0) 2 = α 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ α 0 * t) (α 0) 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul (α 0)
    exact hd.deriv
  rw [hd3, hd0]
  simp only [Q, a, b, den, hα0, hα1, hα2, hα3]
  norm_num

/-- Second differential elimination identity (Equation (12) of `Folly_N_21.tex`): multiplying
Equation (11) by $(a_n y_1 + b_n y_0 y_2)^3$ and differentiating twice with respect to $y_0$ yields
the third-order Euler-Cauchy differential equation for $Q(n, y_0)$. -/
theorem lieSeparation_eq (a b : ℕ → ℝ) (Q : ℕ → ℝ → ℝ)
    (hQ3 : ∀ m, ContDiff ℝ 3 (Q m))
    (hsym : IsLieSymmetry (eqRhs a b) (eqDomain a b) Q)
    (n : ℕ) (y₀ y₁ y₂ y₃ : ℝ) (hy₀ : y₀ ≠ 0) (ha : a n ≠ 0) (hy₃ : y₃ ≠ 0) :
    let Q1 := deriv (Q n)
    let Q2 := deriv Q1
    let Q3 := deriv Q2
    (-(b n * y₀ * y₂ + a n * y₁)) * Q3 y₀ +
      (a n * y₁ / y₀) * Q2 y₀ -
      (2 * a n * y₁ / y₀ ^ 2) * Q1 y₀ +
      (2 * a n * y₁ / y₀ ^ 3) * Q n y₀ = 0 := by
  intro Q1 Q2 Q3
  have hQ0_diff : Differentiable ℝ (Q n) := (hQ3 n).differentiable (by simp)
  have hQ1_cd : ContDiff ℝ 2 Q1 := ((contDiff_succ_iff_deriv (n := 2)).mp (hQ3 n)).2.2
  have hQ1_diff : Differentiable ℝ Q1 := hQ1_cd.differentiable (by simp)
  have hQ2_cd : ContDiff ℝ 1 Q2 := ((contDiff_succ_iff_deriv (n := 1)).mp hQ1_cd).2.2
  have hQ2_diff : Differentiable ℝ Q2 := hQ2_cd.differentiable (by simp)
  have hQ_all : ∀ m, Differentiable ℝ (Q m) := fun m ↦ (hQ3 m).differentiable (by simp)
  have hsecond_nondeg : ∀ (u₂ : ℝ), a n + b n * y₀ * u₂ ≠ 0 →
      -(b n * y₀ * u₂ + a n) * Q3 y₀ +
        (a n / y₀) * Q2 y₀ -
        (2 * a n / y₀ ^ 2) * Q1 y₀ +
        (2 * a n / y₀ ^ 3) * Q n y₀ = 0 := by
    intro u₂ hden0
    let C1 := a n * y₃ * deriv (Q (n + 3)) y₃ - a n * Q (n + 3) y₃
    let C2 := a n * b n * y₃ * Q (n + 2) u₂ - a n * b n * u₂ * y₃ * Q (n + 1) 1
    let K := a n * y₃
    let Φ : ℝ → ℝ := fun t ↦
      C1 * (a n + b n * t * u₂) + C2 * t +
        K * (-(a n + b n * u₂ * t) * Q1 t + 2 * b n * u₂ * Q n t + a n * (Q n t / t))
    let Φ' : ℝ → ℝ := fun t ↦
      C1 * (b n * u₂) + C2 +
        K * (b n * u₂ * Q1 t - (a n + b n * u₂ * t) * Q2 t +
          (a n / t) * Q1 t - (a n / t ^ 2) * Q n t)
    let Φ'' : ℝ → ℝ := fun t ↦
      K * (-(b n * t * u₂ + a n) * Q3 t + (a n / t) * Q2 t -
        (2 * a n / t ^ 2) * Q1 t + (2 * a n / t ^ 3) * Q n t)
    let U : Set ℝ := {t : ℝ | t ≠ 0 ∧ a n + b n * t * u₂ ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_ne.inter (isOpen_ne.preimage (by fun_prop))
    have hy₀_mem : y₀ ∈ U := ⟨hy₀, hden0⟩
    have hΦ_on_U : ∀ t ∈ U, Φ t = 0 := by
      rintro t ⟨ht, hden'⟩
      have hden'3 : (a n + b n * t * u₂) ^ 3 ≠ 0 := pow_ne_zero 3 hden'
      have helim := lieElimination_eq a b Q hQ_all hsym n t 1 u₂ y₃ ht (by simpa using hden')
      have hmul := congrArg (fun u ↦ (a n * 1 + b n * t * u₂) ^ 3 * u) helim
      simp only [mul_zero] at hmul
      convert hmul using 1
      simp only [Φ, C1, C2, K, Q1]
      field_simp [ht, hden', hden'3]; ring
    have hd1 : ∀ t : ℝ, t ≠ 0 → HasDerivAt Φ (Φ' t) t := by
      intro t ht
      have hq0 := (hQ0_diff.differentiableAt (x := t)).hasDerivAt
      have hq1 := (hQ1_diff.differentiableAt (x := t)).hasDerivAt
      have hlin1 : HasDerivAt (fun s ↦ C1 * (a n + b n * s * u₂)) (C1 * (b n * u₂)) t := by
        have h1 : HasDerivAt (fun s ↦ b n * s * u₂) (b n * u₂) t := by
          simpa [mul_comm, mul_left_comm] using ((hasDerivAt_id t).const_mul (b n * u₂))
        exact (h1.const_add (a n)).const_mul C1
      have hlin2 : HasDerivAt (fun s ↦ C2 * s) C2 t := by
        simpa using (hasDerivAt_id t).const_mul C2
      have hk1 : HasDerivAt (fun s ↦ -(a n + b n * u₂ * s) * Q1 s)
          (-(b n * u₂) * Q1 t + -(a n + b n * u₂ * t) * Q2 t) t := by
        have hf : HasDerivAt (fun s ↦ -(a n + b n * u₂ * s)) (-(b n * u₂)) t := by
          have h1 : HasDerivAt (fun s ↦ b n * u₂ * s) (b n * u₂) t := by
            simpa using (hasDerivAt_id t).const_mul (b n * u₂)
          exact (h1.const_add (a n)).neg
        exact hf.mul hq1
      have hk2 : HasDerivAt (fun s ↦ 2 * b n * u₂ * Q n s) (2 * b n * u₂ * Q1 t) t :=
        hq0.const_mul (2 * b n * u₂)
      have hk3 : HasDerivAt (fun s ↦ a n * (Q n s / s))
          (a n * ((Q1 t * t - Q n t * 1) / t ^ 2)) t :=
        (hq0.div (hasDerivAt_id t) ht).const_mul (a n)
      have hsum := (hlin1.add hlin2).add (((hk1.add hk2).add hk3).const_mul K)
      convert hsum using 1
      simp only [Φ']
      field_simp [ht]; ring
    have hΦ'_nhds : ∀ᶠ t in nhds y₀, Φ' t = 0 := by
      filter_upwards [hU_open.mem_nhds hy₀_mem] with s hs
      have hloc : ∀ᶠ t in nhds s, Φ t = 0 := by
        filter_upwards [hU_open.mem_nhds hs] with t ht
        exact hΦ_on_U t ht
      have hz : deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := deriv_const s 0
      rw [← Filter.EventuallyEq.deriv_eq hloc, (hd1 s hs.1).deriv] at hz
      exact hz
    have hd2 : HasDerivAt Φ' (Φ'' y₀) y₀ := by
      have hq0 := (hQ0_diff.differentiableAt (x := y₀)).hasDerivAt
      have hq1 := (hQ1_diff.differentiableAt (x := y₀)).hasDerivAt
      have hq2 := (hQ2_diff.differentiableAt (x := y₀)).hasDerivAt
      have hk1 : HasDerivAt (fun s ↦ b n * u₂ * Q1 s) (b n * u₂ * Q2 y₀) y₀ :=
        hq1.const_mul (b n * u₂)
      have hk2 : HasDerivAt (fun s ↦ (a n + b n * u₂ * s) * Q2 s)
          (b n * u₂ * Q2 y₀ + (a n + b n * u₂ * y₀) * Q3 y₀) y₀ := by
        have hf : HasDerivAt (fun s ↦ a n + b n * u₂ * s) (b n * u₂) y₀ := by
          have h1 : HasDerivAt (fun s ↦ b n * u₂ * s) (b n * u₂) y₀ := by
            simpa using (hasDerivAt_id y₀).const_mul (b n * u₂)
          exact h1.const_add (a n)
        exact hf.mul hq2
      have hk3 : HasDerivAt (fun s ↦ (a n / s) * Q1 s)
          ((-a n / y₀ ^ 2) * Q1 y₀ + (a n / y₀) * Q2 y₀) y₀ := by
        have hf : HasDerivAt (fun s ↦ a n / s) (-a n / y₀ ^ 2) y₀ := by
          simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id y₀).inv hy₀).const_mul (a n)
        exact hf.mul hq1
      have hk4 : HasDerivAt (fun s ↦ (a n / s ^ 2) * Q n s)
          ((-a n * (2 * y₀) / (y₀ ^ 2) ^ 2) * Q n y₀ + (a n / y₀ ^ 2) * Q1 y₀) y₀ := by
        have hf : HasDerivAt (fun s ↦ a n / s ^ 2) (-a n * (2 * y₀) / (y₀ ^ 2) ^ 2) y₀ := by
          simpa [div_eq_mul_inv, neg_div, mul_assoc] using
            ((hasDerivAt_sq y₀).inv (pow_ne_zero 2 hy₀)).const_mul (a n)
        exact hf.mul hq0
      have htot := (((hk1.sub hk2).add hk3).sub hk4).const_mul K
      have htot' := htot.const_add (C1 * (b n * u₂) + C2)
      convert htot' using 1
      simp only [Φ'']
      field_simp [hy₀]; ring
    have hval2 : Φ'' y₀ = 0 := by
      have hz : deriv (fun _ : ℝ ↦ (0 : ℝ)) y₀ = 0 := deriv_const y₀ 0
      rw [← Filter.EventuallyEq.deriv_eq hΦ'_nhds, hd2.deriv] at hz
      exact hz
    have hK : K ≠ 0 := mul_ne_zero ha hy₃
    exact (mul_eq_zero.mp hval2).resolve_left hK
  have heq0 := hsecond_nondeg 0 (by simpa using ha)
  let u₂ : ℝ := if a n + b n * y₀ = 0 then 2 else 1
  have hu₂_ne : u₂ ≠ 0 := by
    simp only [u₂]
    split_ifs <;> norm_num
  have hden_u₂ : a n + b n * y₀ * u₂ ≠ 0 := by
    simp only [u₂]
    split_ifs with h0
    · intro h2
      have : a n = 0 := by linarith
      exact ha this
    · simpa using h0
  have heq1 := hsecond_nondeg u₂ hden_u₂
  have hQ3_zero : b n * y₀ * Q3 y₀ = 0 := by
    have hsub :
        (-(b n * y₀ * u₂ + a n) * Q3 y₀ + (a n / y₀) * Q2 y₀ -
          (2 * a n / y₀ ^ 2) * Q1 y₀ + (2 * a n / y₀ ^ 3) * Q n y₀) -
        (-(b n * y₀ * 0 + a n) * Q3 y₀ + (a n / y₀) * Q2 y₀ -
          (2 * a n / y₀ ^ 2) * Q1 y₀ + (2 * a n / y₀ ^ 3) * Q n y₀) = 0 := by
      rw [heq1, heq0, sub_self]
    have hfac : (b n * y₀ * Q3 y₀) * u₂ = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_right hu₂_ne
  calc
    -(b n * y₀ * y₂ + a n * y₁) * Q3 y₀ +
      (a n * y₁ / y₀) * Q2 y₀ -
      (2 * a n * y₁ / y₀ ^ 2) * Q1 y₀ +
      (2 * a n * y₁ / y₀ ^ 3) * Q n y₀
      = y₁ * (-(b n * y₀ * 0 + a n) * Q3 y₀ + (a n / y₀) * Q2 y₀ -
          (2 * a n / y₀ ^ 2) * Q1 y₀ + (2 * a n / y₀ ^ 3) * Q n y₀) -
        y₂ * (b n * y₀ * Q3 y₀) := by ring
    _ = y₁ * 0 - y₂ * 0 := by rw [heq0, hQ3_zero]
    _ = 0 := by ring

/-- Exact classification of $C^3$ Lie point symmetries of
$x_{n+4} = \frac{x_n x_{n+3}}{a_n x_{n+1} + b_n x_n x_{n+2}}$ when $a_n, b_n \neq 0$
(Equations (15)–(16) of `Folly_N_21.tex`): a $C^3$ characteristic $Q(n, x)$ generates a Lie
symmetry if and only if $Q(n, x) = \alpha_n x$ for a sequence $(\alpha_n)_{n \ge 0}$ satisfying
$\alpha_n - \alpha_{n+1} + \alpha_{n+2} = 0$. -/
theorem lieSymmetry_classification (a b : ℕ → ℝ) (ha : ∀ m, a m ≠ 0) (hb : ∀ m, b m ≠ 0)
    (Q : ℕ → ℝ → ℝ) (hQ3 : ∀ m, ContDiff ℝ 3 (Q m)) :
    IsLieSymmetry (eqRhs a b) (eqDomain a b) Q ↔
      ∃ α : ℕ → ℝ, (∀ n, α n - α (n + 1) + α (n + 2) = 0) ∧ ∀ n x, Q n x = α n * x := by
  constructor
  · intro hsym
    have hpoly_form : ∀ m : ℕ, ∃ c₀ c₁ c₂ : ℝ, ∀ x : ℝ, Q m x = c₀ + c₁ * x + c₂ * x ^ 2 := by
      intro m
      let Q1 := deriv (Q m)
      let Q2 := deriv Q1
      let Q3 := deriv Q2
      have hQ0_diff : Differentiable ℝ (Q m) := (hQ3 m).differentiable (by simp)
      have hQ1_cd : ContDiff ℝ 2 Q1 := ((contDiff_succ_iff_deriv (n := 2)).mp (hQ3 m)).2.2
      have hQ1_diff : Differentiable ℝ Q1 := hQ1_cd.differentiable (by simp)
      have hQ2_cd : ContDiff ℝ 1 Q2 := ((contDiff_succ_iff_deriv (n := 1)).mp hQ1_cd).2.2
      have hQ2_diff : Differentiable ℝ Q2 := hQ2_cd.differentiable (by simp)
      have hQ3_cd : ContDiff ℝ 0 Q3 := ((contDiff_succ_iff_deriv (n := 0)).mp hQ2_cd).2.2
      have hQ3_ne : ∀ y₀ : ℝ, y₀ ≠ 0 → Q3 y₀ = 0 := by
        intro y₀ hy₀
        have hsep := lieSeparation_eq a b Q hQ3 hsym m y₀ 0 1 1 hy₀ (ha m) one_ne_zero
        simp only [mul_zero, zero_mul, zero_div, add_zero, sub_zero, mul_one] at hsep
        dsimp only [Q3]
        have hbm : -(b m * y₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (hb m) hy₀)
        exact (mul_eq_zero.mp hsep).resolve_left hbm
      have hQ3_zero : ∀ y₀ : ℝ, Q3 y₀ = 0 := by
        intro y₀
        by_cases hy₀ : y₀ = 0
        · subst hy₀
          have hlim1 : Filter.Tendsto Q3 (nhdsWithin 0 {0}ᶜ) (nhds (Q3 0)) :=
            hQ3_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hlim2 : Filter.Tendsto Q3 (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with x hx
              exact (hQ3_ne x hx).symm)
          exact tendsto_nhds_unique hlim1 hlim2
        · exact hQ3_ne y₀ hy₀
      have hQ2_const : ∀ x : ℝ, Q2 x = Q2 0 :=
        fun x ↦ is_const_of_deriv_eq_zero hQ2_diff hQ3_zero x 0
      have hQ1_lin : ∀ x : ℝ, Q1 x = Q1 0 + Q2 0 * x := by
        intro x
        let g : ℝ → ℝ := fun t ↦ Q1 t - Q2 0 * t
        have hg_diff : Differentiable ℝ g := hQ1_diff.sub ((differentiable_id).const_mul (Q2 0))
        have hg_deriv : ∀ t : ℝ, deriv g t = 0 := by
          intro t
          have hd : HasDerivAt g (Q2 t - Q2 0) t := by
            have h1 := (hQ1_diff.differentiableAt (x := t)).hasDerivAt
            have h2 : HasDerivAt (fun s ↦ Q2 0 * s) (Q2 0) t := by
              simpa using (hasDerivAt_id t).const_mul (Q2 0)
            exact h1.sub h2
          rw [hd.deriv, hQ2_const t, sub_self]
        have hc := is_const_of_deriv_eq_zero hg_diff hg_deriv x 0
        simp only [g, mul_zero, sub_zero] at hc
        linarith
      refine ⟨Q m 0, Q1 0, Q2 0 / 2, fun x ↦ ?_⟩
      let h : ℝ → ℝ := fun t ↦ Q m t - (Q m 0 + Q1 0 * t + (Q2 0 / 2) * t ^ 2)
      have hh_diff : Differentiable ℝ h := by
        have hp : Differentiable ℝ (fun t : ℝ ↦ (Q2 0 / 2) * t ^ 2) := by fun_prop
        have hl : Differentiable ℝ (fun t : ℝ ↦ Q m 0 + Q1 0 * t) :=
          (differentiable_const (Q m 0)).add (differentiable_id.const_mul (Q1 0))
        exact hQ0_diff.sub (hl.add hp)
      have hh_deriv : ∀ t : ℝ, deriv h t = 0 := by
        intro t
        have hd : HasDerivAt h (Q1 t - (Q1 0 + Q2 0 * t)) t := by
          have h1 := (hQ0_diff.differentiableAt (x := t)).hasDerivAt
          have h2 : HasDerivAt (fun s ↦ Q m 0 + Q1 0 * s) (Q1 0) t := by
            simpa using ((hasDerivAt_id t).const_mul (Q1 0)).const_add (Q m 0)
          have h3 : HasDerivAt (fun s ↦ (Q2 0 / 2) * s ^ 2) (Q2 0 * t) t := by
            convert (hasDerivAt_sq t).const_mul (Q2 0 / 2) using 1; ring
          exact h1.sub (h2.add h3)
        rw [hd.deriv, hQ1_lin t, sub_self]
      have hc := is_const_of_deriv_eq_zero hh_diff hh_deriv x 0
      simp only [h, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_self] at hc
      linarith
    choose c₀ c₁ c₂ hc using hpoly_form
    have hc₀_zero : ∀ m : ℕ, c₀ m = 0 := by
      intro m
      have hsep := lieSeparation_eq a b Q hQ3 hsym m 1 1 0 1 one_ne_zero (ha m) one_ne_zero
      dsimp only at hsep
      have hq0 : Q m 1 = c₀ m + c₁ m + c₂ m := by simpa using hc m 1
      have hq1 : deriv (Q m) 1 = c₁ m + 2 * c₂ m := by
        have hd : HasDerivAt (fun t ↦ c₀ m + c₁ m * t + c₂ m * t ^ 2) (c₁ m + 2 * c₂ m) 1 := by
          have h1 : HasDerivAt (fun t ↦ c₀ m + c₁ m * t) (c₁ m) 1 := by
            simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (c₁ m)).const_add (c₀ m)
          have h2 : HasDerivAt (fun t ↦ c₂ m * t ^ 2) (2 * c₂ m) 1 := by
            convert (hasDerivAt_sq 1).const_mul (c₂ m) using 1; ring
          exact h1.add h2
        have hfn : Q m = fun t ↦ c₀ m + c₁ m * t + c₂ m * t ^ 2 := funext (hc m)
        rw [hfn, hd.deriv]
      have hq2 : deriv (deriv (Q m)) 1 = 2 * c₂ m := by
        have hfn1 : deriv (Q m) = fun t ↦ c₁ m + 2 * c₂ m * t := by
          ext t
          have hd : HasDerivAt (fun s ↦ c₀ m + c₁ m * s + c₂ m * s ^ 2)
              (c₁ m + 2 * c₂ m * t) t := by
            have h1 : HasDerivAt (fun s ↦ c₀ m + c₁ m * s) (c₁ m) t := by
              simpa using ((hasDerivAt_id t).const_mul (c₁ m)).const_add (c₀ m)
            have h2 : HasDerivAt (fun s ↦ c₂ m * s ^ 2) (2 * c₂ m * t) t := by
              convert (hasDerivAt_sq t).const_mul (c₂ m) using 1; ring
            exact h1.add h2
          have hfn : Q m = fun s ↦ c₀ m + c₁ m * s + c₂ m * s ^ 2 := funext (hc m)
          rw [hfn, hd.deriv]
        have hd2 : HasDerivAt (fun t ↦ c₁ m + 2 * c₂ m * t) (2 * c₂ m) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (2 * c₂ m)).const_add (c₁ m)
        rw [hfn1, hd2.deriv]
      have hq3 : deriv (deriv (deriv (Q m))) 1 = 0 := by
        have hfn2 : deriv (deriv (Q m)) = fun _ : ℝ ↦ 2 * c₂ m := by
          ext t
          have hfn1 : deriv (Q m) = fun s ↦ c₁ m + 2 * c₂ m * s := by
            ext s
            have hd : HasDerivAt (fun r ↦ c₀ m + c₁ m * r + c₂ m * r ^ 2)
                (c₁ m + 2 * c₂ m * s) s := by
              have h1 : HasDerivAt (fun r ↦ c₀ m + c₁ m * r) (c₁ m) s := by
                simpa using ((hasDerivAt_id s).const_mul (c₁ m)).const_add (c₀ m)
              have h2 : HasDerivAt (fun r ↦ c₂ m * r ^ 2) (2 * c₂ m * s) s := by
                convert (hasDerivAt_sq s).const_mul (c₂ m) using 1; ring
              exact h1.add h2
            have hfn : Q m = fun r ↦ c₀ m + c₁ m * r + c₂ m * r ^ 2 := funext (hc m)
            rw [hfn, hd.deriv]
          rw [hfn1, deriv_const_add, deriv_const_mul] <;> simp
        rw [hfn2, deriv_const]
      rw [hq0, hq1, hq2, hq3] at hsep
      have hprod : (2 * a m) * c₀ m = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero (ha m))
    have hall := (eqRhs_symmetry_iff a b Q).mp hsym
    have hquad_sym : ∀ (n : ℕ) (y₀ y₁ y₂ y₃ : ℝ),
        let den := a n * y₁ + b n * y₀ * y₂
        den ≠ 0 →
        (c₁ (n + 4) * y₀ * y₃ * den + c₂ (n + 4) * y₀ ^ 2 * y₃ ^ 2) -
          ((c₁ n * y₀ + c₂ n * y₀ ^ 2) * (a n * y₁ * y₃) +
           (c₁ (n + 1) * y₁ + c₂ (n + 1) * y₁ ^ 2) * (-a n * y₀ * y₃) +
           (c₁ (n + 2) * y₂ + c₂ (n + 2) * y₂ ^ 2) * (-b n * y₀ ^ 2 * y₃) +
           (c₁ (n + 3) * y₃ + c₂ (n + 3) * y₃ ^ 2) * (y₀ * den)) = 0 := by
      intro n y₀ y₁ y₂ y₃ den hden
      have h0 := hall n y₀ y₁ y₂ y₃ hden
      simp only [hc, hc₀_zero, zero_add] at h0
      have hden2 : den ^ 2 ≠ 0 := pow_ne_zero 2 hden
      have hmul := congrArg (fun u ↦ den ^ 2 * u) h0
      simp only [mul_zero] at hmul
      have hclear :
          den ^ 2 *
            (c₁ (n + 4) * (y₀ * y₃ / den) + c₂ (n + 4) * (y₀ * y₃ / den) ^ 2 -
              ((c₁ n * y₀ + c₂ n * y₀ ^ 2) * (a n * y₁ * y₃ / den ^ 2) +
               (c₁ (n + 1) * y₁ + c₂ (n + 1) * y₁ ^ 2) * (-a n * y₀ * y₃ / den ^ 2) +
               (c₁ (n + 2) * y₂ + c₂ (n + 2) * y₂ ^ 2) * (-b n * y₀ ^ 2 * y₃ / den ^ 2) +
               (c₁ (n + 3) * y₃ + c₂ (n + 3) * y₃ ^ 2) * (y₀ / den))) =
          (c₁ (n + 4) * y₀ * y₃ * den + c₂ (n + 4) * y₀ ^ 2 * y₃ ^ 2) -
            ((c₁ n * y₀ + c₂ n * y₀ ^ 2) * (a n * y₁ * y₃) +
             (c₁ (n + 1) * y₁ + c₂ (n + 1) * y₁ ^ 2) * (-a n * y₀ * y₃) +
             (c₁ (n + 2) * y₂ + c₂ (n + 2) * y₂ ^ 2) * (-b n * y₀ ^ 2 * y₃) +
             (c₁ (n + 3) * y₃ + c₂ (n + 3) * y₃ ^ 2) * (y₀ * den)) := by
        field_simp [hden, hden2]
      rw [← hclear]
      exact hmul
    have hc₂_shift : ∀ n : ℕ, c₂ (n + 3) = 0 ∧ c₂ (n + 4) = 0 := by
      intro n
      have h1_pos := hquad_sym n 1 1 0 1 (by simpa using ha n)
      have h1_neg := hquad_sym n 1 1 0 (-1) (by simpa using ha n)
      have h2_pos := hquad_sym n 2 1 0 1 (by simpa using ha n)
      have h2_neg := hquad_sym n 2 1 0 (-1) (by simpa using ha n)
      have eq1 : c₂ (n + 4) = c₂ (n + 3) * a n := by linarith
      have eq2 : 4 * c₂ (n + 4) = 2 * c₂ (n + 3) * a n := by linarith
      have h3a : c₂ (n + 3) * a n = 0 := by linarith
      have h3 : c₂ (n + 3) = 0 := (mul_eq_zero.mp h3a).resolve_right (ha n)
      exact ⟨h3, by simp [eq1, h3]⟩
    have hc₂_one : ∀ n : ℕ, c₂ (n + 1) = 0 := by
      intro n
      have h1 := hquad_sym n 1 1 0 1 (by simpa using ha n)
      have h2 := hquad_sym n 1 2 0 1 (by simpa [mul_ne_zero] using ha n)
      rw [(hc₂_shift n).1, (hc₂_shift n).2] at h1 h2
      have hprod : c₂ (n + 1) * a n = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_right (ha n)
    have hc₂_zero : ∀ m : ℕ, c₂ m = 0 := by
      intro m
      cases m with
      | zero =>
        have h1 := hquad_sym 0 1 1 0 1 (by simpa using ha 0)
        have h2 := hquad_sym 0 2 1 0 1 (by simpa using ha 0)
        rw [(hc₂_shift 0).1, (hc₂_shift 0).2, hc₂_one 0] at h1 h2
        have hprod : c₂ 0 * a 0 = 0 := by linarith
        exact (mul_eq_zero.mp hprod).resolve_right (ha 0)
      | succ k => exact hc₂_one k
    refine ⟨c₁, fun n ↦ ?_, fun m x ↦ by simp [hc m x, hc₀_zero m, hc₂_zero m]⟩
    have ha_eq := hquad_sym n 1 1 0 1 (by simpa using ha n)
    have hb_eq := hquad_sym n 1 0 1 1 (by simpa using hb n)
    simp only [hc₂_zero, zero_mul, add_zero, mul_zero, zero_add] at ha_eq hb_eq
    have ha_fac : a n * (c₁ (n + 4) - c₁ (n + 3) - (c₁ n - c₁ (n + 1))) = 0 := by linarith
    have hb_fac : b n * (c₁ (n + 4) - c₁ (n + 3) + c₁ (n + 2)) = 0 := by linarith
    have ha_lin := (mul_eq_zero.mp ha_fac).resolve_left (ha n)
    have hb_lin := (mul_eq_zero.mp hb_fac).resolve_left (hb n)
    linarith
  · rintro ⟨α, hα, hQ⟩
    rw [eqRhs_symmetry_iff]
    intro n y₀ y₁ y₂ y₃ den hden
    simp only [hQ]
    have hrec := hα n
    have hrec1 := hα (n + 1)
    have hrec2 := hα (n + 2)
    have hcomb : α (n + 4) = α (n + 3) - α (n + 2) := by linarith
    have hcomb2 : α (n + 3) = α (n + 2) - α (n + 1) := by linarith
    have hcomb3 : α (n + 2) = α (n + 1) - α n := by linarith
    rw [hcomb, hcomb2, hcomb3]
    field_simp [hden, den]; ring

private lemma complex_exp_pi_div_three_quad :
    Complex.exp (Complex.I * Real.pi / 3) ^ 2 - Complex.exp (Complex.I * Real.pi / 3) + 1 = 0 ∧
      Complex.exp (-Complex.I * Real.pi / 3) ^ 2 - Complex.exp (-Complex.I * Real.pi / 3) + 1 = 0 ∧
      Complex.exp (Complex.I * Real.pi / 3) - Complex.exp (-Complex.I * Real.pi / 3) ≠ 0 := by
  have hωp_val : Complex.exp (Complex.I * Real.pi / 3) =
      (1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℝ) := by
    have harg : Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_pi_div_three, Real.sin_pi_div_three, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hωm_val : Complex.exp (-Complex.I * Real.pi / 3) =
      (1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℝ) := by
    have harg : -Complex.I * (Real.pi : ℂ) / 3 = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
      Real.sin_pi_div_three, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hωp_val]
    apply Complex.ext
    · simp [pow_two]; linarith
    · simp [pow_two]; ring
  · rw [hωm_val]
    apply Complex.ext
    · simp [pow_two]; linarith
    · simp [pow_two]; ring
  · rw [hωp_val, hωm_val]
    intro hdiff
    have him := congrArg Complex.im hdiff
    simp at him

/-- Complex Lie algebra basis representation (Equation (17) of `Folly_N_21.tex`): a complex
sequence $(\alpha_n)_{n \ge 0}$ satisfies $\alpha_n - \alpha_{n+1} + \alpha_{n+2} = 0$ if and only
if it is a linear combination of $\exp(-i n \pi / 3)$ and $\exp(i n \pi / 3)$. -/
theorem alphaRecurrence_complex_span (α : ℕ → ℂ) :
    (∀ n : ℕ, α n - α (n + 1) + α (n + 2) = 0) ↔
      ∃ c₁ c₂ : ℂ, ∀ n : ℕ,
        α n = c₁ * Complex.exp (-Complex.I * n * Real.pi / 3) +
          c₂ * Complex.exp (Complex.I * n * Real.pi / 3) := by
  obtain ⟨hqp, hqm, hdiff⟩ := complex_exp_pi_div_three_quad
  have hstep_m1 : ∀ n : ℕ, Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * Real.pi / 3) =
      Complex.exp (-Complex.I * (n : ℂ) * Real.pi / 3) *
        Complex.exp (-Complex.I * Real.pi / 3) := by
    intro n; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hstep_m2 : ∀ n : ℕ, Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℂ) * Real.pi / 3) =
      Complex.exp (-Complex.I * (n : ℂ) * Real.pi / 3) *
        Complex.exp (-Complex.I * Real.pi / 3) ^ 2 := by
    intro n; rw [pow_two, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hstep_p1 : ∀ n : ℕ, Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * Real.pi / 3) =
      Complex.exp (Complex.I * (n : ℂ) * Real.pi / 3) * Complex.exp (Complex.I * Real.pi / 3) := by
    intro n; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hstep_p2 : ∀ n : ℕ, Complex.exp (Complex.I * ((n + 2 : ℕ) : ℂ) * Real.pi / 3) =
      Complex.exp (Complex.I * (n : ℂ) * Real.pi / 3) *
        Complex.exp (Complex.I * Real.pi / 3) ^ 2 := by
    intro n; rw [pow_two, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · intro hrec
    set ωp := Complex.exp (Complex.I * Real.pi / 3)
    set ωm := Complex.exp (-Complex.I * Real.pi / 3)
    let c₁ := (α 0 * ωp - α 1) / (ωp - ωm)
    let c₂ := (α 1 - α 0 * ωm) / (ωp - ωm)
    refine ⟨c₁, c₂, fun n ↦ ?_⟩
    induction n using Nat.twoStepInduction with
    | zero =>
      have hz1 : -Complex.I * ((0 : ℕ) : ℂ) * Real.pi / 3 = 0 := by simp
      have hz2 : Complex.I * ((0 : ℕ) : ℂ) * Real.pi / 3 = 0 := by simp
      rw [hz1, hz2, Complex.exp_zero, mul_one, mul_one]
      dsimp only [c₁, c₂]
      field_simp [hdiff]; ring
    | one =>
      have ho1 : -Complex.I * ((1 : ℕ) : ℂ) * Real.pi / 3 = -Complex.I * Real.pi / 3 := by
        simp
      have ho2 : Complex.I * ((1 : ℕ) : ℂ) * Real.pi / 3 = Complex.I * Real.pi / 3 := by
        simp
      rw [ho1, ho2]
      change α 1 = c₁ * ωm + c₂ * ωp
      dsimp only [c₁, c₂]
      field_simp [hdiff]; ring
    | more k ih0 ih1 =>
      have hk := hrec k
      have hstep : α (k + 2) = α (k + 1) - α k := by linear_combination hk
      rw [hstep, ih1, ih0, hstep_m1 k, hstep_m2 k, hstep_p1 k, hstep_p2 k]
      change _ = c₁ * (Complex.exp (-Complex.I * (k : ℂ) * Real.pi / 3) * ωm ^ 2) +
        c₂ * (Complex.exp (Complex.I * (k : ℂ) * Real.pi / 3) * ωp ^ 2)
      linear_combination -(c₁ * Complex.exp (-Complex.I * (k : ℂ) * Real.pi / 3)) * hqm -
        (c₂ * Complex.exp (Complex.I * (k : ℂ) * Real.pi / 3)) * hqp
  · rintro ⟨c₁, c₂, hα⟩ n
    simp only [hα, hstep_m1 n, hstep_m2 n, hstep_p1 n, hstep_p2 n]
    linear_combination (c₁ * Complex.exp (-Complex.I * (n : ℂ) * Real.pi / 3)) * hqm +
      (c₂ * Complex.exp (Complex.I * (n : ℂ) * Real.pi / 3)) * hqp

/-- Real Lie algebra basis representation: a real sequence $(\alpha_n)_{n \ge 0}$ satisfies
$\alpha_n - \alpha_{n+1} + \alpha_{n+2} = 0$ if and only if it is a linear combination of
$\cos(n \pi / 3)$ and $\sin(n \pi / 3)$. -/
theorem alphaRecurrence_real_span (α : ℕ → ℝ) :
    (∀ n : ℕ, α n - α (n + 1) + α (n + 2) = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ n : ℕ,
        α n = c₁ * Real.cos (n * Real.pi / 3) + c₂ * Real.sin (n * Real.pi / 3) := by
  have hcos_rec : ∀ n : ℕ, Real.cos (n * Real.pi / 3) - Real.cos ((n + 1 : ℕ) * Real.pi / 3) +
      Real.cos ((n + 2 : ℕ) * Real.pi / 3) = 0 := by
    intro n
    have h1 : ((n + 1 : ℕ) : ℝ) * Real.pi / 3 = (n * Real.pi / 3) + Real.pi / 3 := by
      push_cast; ring
    have h2 : ((n + 2 : ℕ) : ℝ) * Real.pi / 3 = (n * Real.pi / 3) + 2 * (Real.pi / 3) := by
      push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_add]
    have hc2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
      rw [two_mul, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
      rw [two_mul, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [hc2, hs2, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hsin_rec : ∀ n : ℕ, Real.sin (n * Real.pi / 3) - Real.sin ((n + 1 : ℕ) * Real.pi / 3) +
      Real.sin ((n + 2 : ℕ) * Real.pi / 3) = 0 := by
    intro n
    have h1 : ((n + 1 : ℕ) : ℝ) * Real.pi / 3 = (n * Real.pi / 3) + Real.pi / 3 := by
      push_cast; ring
    have h2 : ((n + 2 : ℕ) : ℝ) * Real.pi / 3 = (n * Real.pi / 3) + 2 * (Real.pi / 3) := by
      push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_add]
    have hc2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
      rw [two_mul, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
      rw [two_mul, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [hc2, hs2, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  constructor
  · intro hrec
    have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    refine ⟨α 0, (2 * α 1 - α 0) / Real.sqrt 3, fun n ↦ ?_⟩
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp only [Nat.cast_one, one_mul, Real.cos_pi_div_three, Real.sin_pi_div_three]
      field_simp [hsq3]; ring
    | more k ih0 ih1 =>
      have hk := hrec k
      have hc := hcos_rec k
      have hs := hsin_rec k
      have hstep : α (k + 2) = α (k + 1) - α k := by linear_combination hk
      rw [hstep, ih1, ih0]
      set u0 := Real.cos (k * Real.pi / 3)
      set u1 := Real.cos ((k + 1 : ℕ) * Real.pi / 3)
      set u2 := Real.cos ((k + 2 : ℕ) * Real.pi / 3)
      set v0 := Real.sin (k * Real.pi / 3)
      set v1 := Real.sin ((k + 1 : ℕ) * Real.pi / 3)
      set v2 := Real.sin ((k + 2 : ℕ) * Real.pi / 3)
      field_simp [hsq3]
      linear_combination -(Real.sqrt 3 * α 0) * hc + (α 0 - 2 * α 1) * hs
  · rintro ⟨c₁, c₂, hα⟩ n
    simp only [hα]
    linear_combination c₁ * hcos_rec n + c₂ * hsin_rec n

end Papers.arxiv_2607_08155
