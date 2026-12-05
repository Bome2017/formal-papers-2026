module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailyn Hall, Kimsear Lor, "Theory and
   Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer
   Transformation", arXiv:2607.15300, https://arxiv.org/abs/2607.15300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15300.Preliminaries
public import Papers.arxiv_2607_15300.Prufer
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Shooting, Grid Families, and Continuous Test Problem

This module formalizes Section 5 of Hall--Lor (`arXiv:2607.15300`) under standard Lean axioms:
the classical shooting recurrence equivalent to the real Sturm--Liouville difference equation, the
constant-coefficient test problem and its specialized Prüfer phase and amplitude equations, the
three grid families (uniform, clustered, and graded) partitioning $[0, \pi]$, the closed-form
continuous reference spectrum $\lambda_k = k^2$, and the exactness of the classical fourth-order
Runge--Kutta update for the constant phase equation $\theta'(t) = \sqrt{\lambda}$.

## Main declarations

- `SatisfiesClassicalShooting` and `satisfiesSLDiffEqR_iff_classicalShooting`: explicit three-term
  shooting recurrence and equivalence with `SatisfiesSLDiffEqR`.
- `SatisfiesTestDiscrete`, `IsTestPruferCoords`, `SatisfiesTestPruferPhase`,
  `SatisfiesTestPruferAmp`, `satisfiesTestDiscrete_iff_prufer`,
  `satisfiesSLDiffEqR_test_iff_prufer`, and specialization equivalences to `IsPruferRelation`,
  `IsPruferPhaseEq`, and `IsPruferAmpEq`: constant-coefficient problem `r = 1, w = 1, q = 0` and
  its specialized Prüfer phase/amplitude equivalence.
- `uniformSpacing`, `uniformNodes`, `clusteredSpacing`, `clusteredNodes`, `gradedSpacing`,
  `gradedNodes`: the three grid families on `[0, π]` with positivity, endpoint, step-difference,
  and strict monotonicity proofs.
- `continuousTestEigenfunction_solves`, `continuousTestEigenfunction_nontrivial`, and
  `continuousTestEigenvalue_eq_sq`: complete characterization of the continuous Dirichlet
  eigenvalues `λ = k ^ 2` (`1 ≤ k`) on `[0, π]`.
- `rk4Step`, `rk4Step_const_rhs`, `rk4Step_sqrt_lam`: classical 4-stage Runge--Kutta step and its
  exactness on constant right-hand sides.

## Source correspondence

- Equation `\eqref{eq:test-discrete}`: `SatisfiesTestDiscrete`,
  `satisfiesTestDiscrete_iff_slDiffEqR`.
- Equation `\eqref{eq:test-continuous}`: `continuousTestEigenfunction_solves`,
  `continuousTestEigenfunction_nontrivial`, `continuousTestEigenvalue_eq_sq`.
- Equation `\eqref{eq:classical-recurrence}`: `SatisfiesClassicalShooting`,
  `satisfiesSLDiffEqR_iff_classicalShooting`, `classicalShooting_unique`.
- Equations `\eqref{eq:prufer-phase-test}` and `\eqref{eq:prufer-amp-test}`:
  `SatisfiesTestPruferPhase`, `SatisfiesTestPruferAmp`, `satisfiesSLDiffEqR_test_iff_prufer`.
- Subsection `\label{gridfam}`: `uniformSpacing`, `uniformNodes`, `clusteredSpacing`,
  `clusteredNodes`, `gradedSpacing`, `gradedNodes` and their grid properties.
- Remark in Subsection `\label{subsec:accuracy}` on RK4 exactness: `rk4Step`, `rk4Step_const_rhs`,
  `rk4Step_sqrt_lam`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15300

noncomputable section

/-! ### Classical Shooting Recurrence -/

section ClassicalShooting

/-- Explicit three-term forward shooting recurrence associated with the Sturm--Liouville
difference equation. -/
def SatisfiesClassicalShooting (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ k < n,
    x (k + 2) =
      (1 + (h (k + 1) * r k) / (h k * r (k + 1)) -
        (h (k + 1) * h k / r (k + 1)) * (lam * w k - q k)) * x (k + 1) -
        (h (k + 1) * r k / (h k * r (k + 1))) * x k

/-- Definitional unfolding of `SatisfiesClassicalShooting`. -/
lemma satisfiesClassicalShooting_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) :
    SatisfiesClassicalShooting h r w q n lam x =
      (∀ k < n,
        x (k + 2) =
          (1 + (h (k + 1) * r k) / (h k * r (k + 1)) -
            (h (k + 1) * h k / r (k + 1)) * (lam * w k - q k)) * x (k + 1) -
            (h (k + 1) * r k / (h k * r (k + 1))) * x k) := rfl

/-- Characterization of `SatisfiesClassicalShooting`. -/
lemma satisfiesClassicalShooting_iff (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) :
    SatisfiesClassicalShooting h r w q n lam x ↔
      ∀ k < n,
        x (k + 2) =
          (1 + (h (k + 1) * r k) / (h k * r (k + 1)) -
            (h (k + 1) * h k / r (k + 1)) * (lam * w k - q k)) * x (k + 1) -
            (h (k + 1) * r k / (h k * r (k + 1))) * x k := Iff.rfl

/-- Equivalence between `SatisfiesSLDiffEqR` and the explicit classical shooting recurrence when
`h k ≠ 0` and `r k ≠ 0` for all `k ≤ n`. -/
theorem satisfiesSLDiffEqR_iff_classicalShooting {h r w q : ℕ → ℝ} {n : ℕ}
    (hh_r : ∀ k ≤ n, h k ≠ 0 ∧ r k ≠ 0) (lam : ℝ) (x : ℕ → ℝ) :
    SatisfiesSLDiffEqR h r w q n lam x ↔ SatisfiesClassicalShooting h r w q n lam x := by
  rw [satisfiesSLDiffEqR_def, satisfiesClassicalShooting_def]
  simp only [deltaH_apply]
  refine forall₂_congr fun k hk ↦ ?_
  have hk_h : h k ≠ 0 := (hh_r k hk.le).1
  have hk1_h : h (k + 1) ≠ 0 := (hh_r (k + 1) hk).1
  have hk1_r : r (k + 1) ≠ 0 := (hh_r (k + 1) hk).2
  constructor
  · intro hde
    field_simp at hde
    field_simp
    linarith
  · intro hrec
    field_simp at hrec
    field_simp
    linarith

/-- Initial slope determined by the left Dirichlet condition `x 0 = 0`. -/
lemma classicalShooting_initial_slope {h : ℕ → ℝ} {x : ℕ → ℝ} (hx0 : x 0 = 0) :
    deltaH h x 0 = x 1 / h 0 := by
  simp [deltaH_apply, hx0]

/-- Two solutions of the classical shooting recurrence agreeing at `0` and `1` coincide on
`0, ..., n + 1`. -/
theorem classicalShooting_unique {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x y : ℕ → ℝ}
    (hx : SatisfiesClassicalShooting h r w q n lam x)
    (hy : SatisfiesClassicalShooting h r w q n lam y)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    ∀ k ≤ n + 1, x k = y k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | m + 2 =>
      have hm_lt : m < n := by omega
      have hm_eq : x m = y m := ih m (by omega) (by omega)
      have hm1_eq : x (m + 1) = y (m + 1) := ih (m + 1) (by omega) (by omega)
      rw [hx m hm_lt, hy m hm_lt, hm_eq, hm1_eq]

end ClassicalShooting

/-! ### Constant-Coefficient Test Problem and Prüfer Specialization -/

section TestProblemPrufer

/-- Constant-coefficient test difference equation $\Delta_h(\Delta_h x_k) + \lambda x_{k+1} = 0$
for $k = 0, \dots, n - 1$ (corresponding to $r \equiv 1$, $w \equiv 1$, $q \equiv 0$). -/
def SatisfiesTestDiscrete (h : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ k < n, deltaH h (deltaH h x) k + lam * x (k + 1) = 0

/-- Definitional unfolding of `SatisfiesTestDiscrete`. -/
lemma satisfiesTestDiscrete_def (h : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) :
    SatisfiesTestDiscrete h n lam x =
      (∀ k < n, deltaH h (deltaH h x) k + lam * x (k + 1) = 0) := rfl

/-- Equivalence of `SatisfiesTestDiscrete` with `SatisfiesSLDiffEqR` at `r = 1`, `w = 1`,
`q = 0`. -/
theorem satisfiesTestDiscrete_iff_slDiffEqR (h : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) :
    SatisfiesTestDiscrete h n lam x ↔
      SatisfiesSLDiffEqR h (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) n lam x := by
  rw [satisfiesTestDiscrete_def, satisfiesSLDiffEqR_def]
  simp

/-- Prüfer substitution predicate for the constant-coefficient test problem (`r = 1`) on indices
`0, ..., n`. -/
def IsTestPruferCoords (h : ℕ → ℝ) (n : ℕ) (x μ θ : ℕ → ℝ) : Prop :=
  ∀ k ≤ n, 0 < μ k ∧ x k = μ k * Real.sin (θ k) ∧ deltaH h x k = μ k * Real.cos (θ k)

/-- Definitional unfolding of `IsTestPruferCoords`. -/
lemma isTestPruferCoords_def (h : ℕ → ℝ) (n : ℕ) (x μ θ : ℕ → ℝ) :
    IsTestPruferCoords h n x μ θ =
      (∀ k ≤ n, 0 < μ k ∧ x k = μ k * Real.sin (θ k) ∧
        deltaH h x k = μ k * Real.cos (θ k)) := rfl

/-- Recovery of the Prüfer amplitude $\mu_k = \sqrt{x_k^2 + (\Delta_h x_k)^2}$. -/
lemma isTestPruferCoords_amp_eq_sqrt {h : ℕ → ℝ} {n : ℕ} {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) {k : ℕ} (hk : k ≤ n) :
    μ k = Real.sqrt (x k ^ 2 + deltaH h x k ^ 2) := by
  rcases hpr k hk with ⟨hμ, hx, hdx⟩
  rw [hx, hdx]
  have hid : (μ k * Real.sin (θ k)) ^ 2 + (μ k * Real.cos (θ k)) ^ 2 = μ k ^ 2 := by
    calc
      (μ k * Real.sin (θ k)) ^ 2 + (μ k * Real.cos (θ k)) ^ 2 =
          μ k ^ 2 * (Real.sin (θ k) ^ 2 + Real.cos (θ k) ^ 2) := by ring
      _ = μ k ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = μ k ^ 2 := mul_one _
  rw [hid, Real.sqrt_sq hμ.le]

/-- Any sequence admitting positive Prüfer coordinates is nontrivial on `0, ..., n + 1`. -/
lemma isTestPruferCoords_nontrivial {h : ℕ → ℝ} {n : ℕ} {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) : IsNontrivialOnR n x := by
  rcases hpr 0 (Nat.zero_le n) with ⟨hμ0, hx0, hdx0⟩
  by_cases h0 : x 0 = 0
  · refine ⟨1, by omega, ?_⟩
    intro h1
    have hdx_zero : deltaH h x 0 = 0 := by simp [deltaH_apply, h0, h1]
    rw [hdx_zero] at hdx0
    have hsq : μ 0 ^ 2 = 0 := by
      calc
        μ 0 ^ 2 = μ 0 ^ 2 * (Real.sin (θ 0) ^ 2 + Real.cos (θ 0) ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (μ 0 * Real.sin (θ 0)) ^ 2 + (μ 0 * Real.cos (θ 0)) ^ 2 := by ring
        _ = x 0 ^ 2 + 0 ^ 2 := by rw [← hx0, ← hdx0]
        _ = 0 := by simp [h0]
    exact hμ0.ne' (sq_eq_zero_iff.mp hsq)
  · exact ⟨0, Nat.zero_le _, h0⟩

/-- Specialized Prüfer phase equation for the constant-coefficient test problem. -/
def SatisfiesTestPruferPhase (h : ℕ → ℝ) (n : ℕ) (lam : ℝ) (θ : ℕ → ℝ) : Prop :=
  ∀ k < n,
    Real.sin (h k * deltaH h θ k) =
      h k * (Real.cos (θ k) * Real.cos (θ (k + 1)) +
        lam * h k * Real.cos (θ k) * Real.sin (θ (k + 1)) +
        lam * Real.sin (θ k) * Real.sin (θ (k + 1)))

/-- Definitional unfolding of `SatisfiesTestPruferPhase`. -/
lemma satisfiesTestPruferPhase_def (h : ℕ → ℝ) (n : ℕ) (lam : ℝ) (θ : ℕ → ℝ) :
    SatisfiesTestPruferPhase h n lam θ =
      (∀ k < n,
        Real.sin (h k * deltaH h θ k) =
          h k * (Real.cos (θ k) * Real.cos (θ (k + 1)) +
            lam * h k * Real.cos (θ k) * Real.sin (θ (k + 1)) +
            lam * Real.sin (θ k) * Real.sin (θ (k + 1)))) := rfl

/-- Specialized Prüfer amplitude equation for the constant-coefficient test problem. -/
def SatisfiesTestPruferAmp (h : ℕ → ℝ) (n : ℕ) (lam : ℝ) (μ θ : ℕ → ℝ) : Prop :=
  ∀ k < n,
    deltaH h μ k =
      -μ k *
        ((h k / 2) *
          (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
            deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) -
          Real.sin (θ (k + 1)) * Real.cos (θ k) +
          lam * h k * Real.cos (θ (k + 1)) * Real.cos (θ k) +
          lam * Real.cos (θ (k + 1)) * Real.sin (θ k))

/-- Definitional unfolding of `SatisfiesTestPruferAmp`. -/
lemma satisfiesTestPruferAmp_def (h : ℕ → ℝ) (n : ℕ) (lam : ℝ) (μ θ : ℕ → ℝ) :
    SatisfiesTestPruferAmp h n lam μ θ =
      (∀ k < n,
        deltaH h μ k =
          -μ k *
            ((h k / 2) *
              (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
                deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) -
              Real.sin (θ (k + 1)) * Real.cos (θ k) +
              lam * h k * Real.cos (θ (k + 1)) * Real.cos (θ k) +
              lam * Real.cos (θ (k + 1)) * Real.sin (θ k))) := rfl

/-- Specialization equivalence between `IsTestPruferCoords` and `IsPruferRelation` at
`r = fun _ ↦ 1`. -/
theorem isTestPruferCoords_iff_isPruferRelation (h : ℕ → ℝ) (n : ℕ) (x μ θ : ℕ → ℝ) :
    IsTestPruferCoords h n x μ θ ↔ IsPruferRelation h (fun _ ↦ 1) n x μ θ := by
  rw [isTestPruferCoords_def, isPruferRelation_def]
  simp

/-- Specialization equivalence between `SatisfiesTestPruferPhase` and `IsPruferPhaseEq` at
`r = 1, w = 1, q = 0`. -/
theorem satisfiesTestPruferPhase_iff_isPruferPhaseEq (h : ℕ → ℝ) (n : ℕ) (lam : ℝ)
    (θ : ℕ → ℝ) :
    SatisfiesTestPruferPhase h n lam θ ↔
      IsPruferPhaseEq h (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) n lam θ := by
  rw [satisfiesTestPruferPhase_def, isPruferPhaseEq_def]
  simp

/-- Specialization equivalence between `SatisfiesTestPruferAmp` and `IsPruferAmpEq` at
`r = 1, w = 1, q = 0`. -/
theorem satisfiesTestPruferAmp_iff_isPruferAmpEq (h : ℕ → ℝ) (n : ℕ) (lam : ℝ)
    (μ θ : ℕ → ℝ) :
    SatisfiesTestPruferAmp h n lam μ θ ↔
      IsPruferAmpEq h (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) n lam μ θ := by
  rw [satisfiesTestPruferAmp_def, isPruferAmpEq_def]
  refine forall₂_congr fun k _ ↦ ?_
  have hrhs :
      -μ k *
          ((h k / 2) *
            (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
              deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) -
            Real.sin (θ (k + 1)) * Real.cos (θ k) +
            lam * h k * Real.cos (θ (k + 1)) * Real.cos (θ k) +
            lam * Real.cos (θ (k + 1)) * Real.sin (θ k)) =
        -μ k *
          (h k *
              (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
                deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) / 2 -
            1 / (1 : ℝ) * Real.sin (θ (k + 1)) * Real.cos (θ k) +
            (lam * 1 - 0) * h k / 1 * Real.cos (θ (k + 1)) * Real.cos (θ k) +
            (lam * 1 - 0) * Real.cos (θ (k + 1)) * Real.sin (θ k)) := by
    ring
  rw [hrhs]

private lemma prufer_first_eq {h : ℕ → ℝ} {n : ℕ} {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) {k : ℕ} (hk : k < n) :
    Real.sin (θ (k + 1)) * deltaH h μ k +
        μ k * deltaH h (fun j ↦ Real.sin (θ j)) k =
      μ k * Real.cos (θ k) := by
  rcases hpr k hk.le with ⟨_, hxk, hdxk⟩
  rcases hpr (k + 1) hk with ⟨_, hxk1, _⟩
  have hdel : deltaH h x k = deltaH h (fun j ↦ μ j * Real.sin (θ j)) k := by
    rw [deltaH_apply, hxk, hxk1, deltaH_apply]
  rw [hdel, deltaH_mul_left] at hdxk
  exact hdxk

private lemma prufer_second_lhs {h : ℕ → ℝ} {n : ℕ} {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) {k : ℕ} (hk : k < n) :
    deltaH h (deltaH h x) k =
      Real.cos (θ (k + 1)) * deltaH h μ k +
        μ k * deltaH h (fun j ↦ Real.cos (θ j)) k := by
  rcases hpr k hk.le with ⟨_, _, hdxk⟩
  rcases hpr (k + 1) hk with ⟨_, _, hdxk1⟩
  have hddel :
      deltaH h (deltaH h x) k = deltaH h (fun j ↦ μ j * Real.cos (θ j)) k := by
    rw [deltaH_apply, hdxk, hdxk1, deltaH_apply]
  rw [hddel, deltaH_mul_left]

private lemma prufer_next_x {h : ℕ → ℝ} {n : ℕ} {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) {k : ℕ} (hk : k < n) (hk_h : h k ≠ 0) :
    x (k + 1) = h k * μ k * Real.cos (θ k) + μ k * Real.sin (θ k) := by
  rcases hpr k hk.le with ⟨_, hxk, hdxk⟩
  calc
    x (k + 1) = h k * deltaH h x k + x k := by
        rw [deltaH_apply, mul_div_cancel₀ _ hk_h]; ring
    _ = h k * μ k * Real.cos (θ k) + μ k * Real.sin (θ k) := by
        rw [hdxk, hxk]; ring

private lemma satisfiesTestDiscrete_to_prufer {h : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k < n, h k ≠ 0) (lam : ℝ) {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) (hde : SatisfiesTestDiscrete h n lam x) :
    SatisfiesTestPruferPhase h n lam θ ∧ SatisfiesTestPruferAmp h n lam μ θ := by
  have hE2 : ∀ k < n,
      Real.cos (θ (k + 1)) * deltaH h μ k + μ k * deltaH h (fun j ↦ Real.cos (θ j)) k =
        -lam * h k * μ k * Real.cos (θ k) - lam * μ k * Real.sin (θ k) := by
    intro k hk
    have hstep := hde k hk
    rw [prufer_second_lhs hpr hk, prufer_next_x hpr hk (hh k hk)] at hstep
    linarith
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk_h : h k ≠ 0 := hh k hk
    rcases hpr k hk.le with ⟨hμk, _, _⟩
    have hE1 := prufer_first_eq hpr hk
    have hE2k := hE2 k hk
    have hcomb :
        μ k *
            (Real.cos (θ (k + 1)) * deltaH h (fun j ↦ Real.sin (θ j)) k -
              Real.sin (θ (k + 1)) * deltaH h (fun j ↦ Real.cos (θ j)) k) =
          μ k *
            (Real.cos (θ k) * Real.cos (θ (k + 1)) +
              lam * h k * Real.cos (θ k) * Real.sin (θ (k + 1)) +
              lam * Real.sin (θ k) * Real.sin (θ (k + 1))) := by
      linear_combination Real.cos (θ (k + 1)) * hE1 - Real.sin (θ (k + 1)) * hE2k
    rw [cos_mul_deltaH_sin_sub_sin_mul_deltaH_cos] at hcomb
    have hdiv :
        Real.sin (h k * deltaH h θ k) / h k =
          Real.cos (θ k) * Real.cos (θ (k + 1)) +
            lam * h k * Real.cos (θ k) * Real.sin (θ (k + 1)) +
            lam * Real.sin (θ k) * Real.sin (θ (k + 1)) :=
      mul_left_cancel₀ hμk.ne' hcomb
    exact ((div_eq_iff hk_h).mp hdiv).trans (mul_comm _ _)
  · have hE1 := prufer_first_eq hpr hk
    have hE2k := hE2 k hk
    have hpyth : Real.sin (θ (k + 1)) ^ 2 + Real.cos (θ (k + 1)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ (k + 1))
    have hcomb :
        deltaH h μ k * (Real.sin (θ (k + 1)) ^ 2 + Real.cos (θ (k + 1)) ^ 2) +
            μ k *
              (Real.sin (θ (k + 1)) * deltaH h (fun j ↦ Real.sin (θ j)) k +
                Real.cos (θ (k + 1)) * deltaH h (fun j ↦ Real.cos (θ j)) k) =
          Real.sin (θ (k + 1)) * (μ k * Real.cos (θ k)) +
            Real.cos (θ (k + 1)) *
              (-lam * h k * μ k * Real.cos (θ k) - lam * μ k * Real.sin (θ k)) := by
      linear_combination Real.sin (θ (k + 1)) * hE1 + Real.cos (θ (k + 1)) * hE2k
    rw [hpyth, mul_one, sin_mul_deltaH_sin_add_cos_mul_deltaH_cos] at hcomb
    have hhalf :
        h k *
            (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
              deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) / 2 =
          (h k / 2) *
            (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
              deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) := by
      ring
    rw [hhalf] at hcomb
    linarith

private lemma satisfiesTestDiscrete_of_prufer {h : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k < n, h k ≠ 0) (lam : ℝ) {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ)
    (hprufer : SatisfiesTestPruferPhase h n lam θ ∧ SatisfiesTestPruferAmp h n lam μ θ) :
    SatisfiesTestDiscrete h n lam x := by
  rcases hprufer with ⟨hphase, hamp⟩
  intro k hk
  have hk_h : h k ≠ 0 := hh k hk
  have hhalf :
      h k *
          (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
            deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) / 2 =
        (h k / 2) *
          (deltaH h (fun j ↦ Real.sin (θ j)) k ^ 2 +
            deltaH h (fun j ↦ Real.cos (θ j)) k ^ 2) := by
    ring
  have hA :
      deltaH h μ k +
          μ k *
            (Real.sin (θ (k + 1)) * deltaH h (fun j ↦ Real.sin (θ j)) k +
              Real.cos (θ (k + 1)) * deltaH h (fun j ↦ Real.cos (θ j)) k) =
        Real.sin (θ (k + 1)) * (μ k * Real.cos (θ k)) +
          Real.cos (θ (k + 1)) *
            (-lam * h k * μ k * Real.cos (θ k) - lam * μ k * Real.sin (θ k)) := by
    rw [sin_mul_deltaH_sin_add_cos_mul_deltaH_cos, hhalf]
    linarith [hamp k hk]
  have hB :
      μ k *
          (Real.cos (θ (k + 1)) * deltaH h (fun j ↦ Real.sin (θ j)) k -
            Real.sin (θ (k + 1)) * deltaH h (fun j ↦ Real.cos (θ j)) k) =
        μ k *
          (Real.cos (θ k) * Real.cos (θ (k + 1)) +
            lam * h k * Real.cos (θ k) * Real.sin (θ (k + 1)) +
            lam * Real.sin (θ k) * Real.sin (θ (k + 1))) := by
    rw [cos_mul_deltaH_sin_sub_sin_mul_deltaH_cos]
    have hph := congrArg (· / h k) (hphase k hk)
    rw [mul_div_cancel_left₀ _ hk_h] at hph
    rw [hph]
  have hpyth : Real.sin (θ (k + 1)) ^ 2 + Real.cos (θ (k + 1)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ (k + 1))
  have hE2 :
      Real.cos (θ (k + 1)) * deltaH h μ k + μ k * deltaH h (fun j ↦ Real.cos (θ j)) k =
        -lam * h k * μ k * Real.cos (θ k) - lam * μ k * Real.sin (θ k) := by
    linear_combination Real.cos (θ (k + 1)) * hA - Real.sin (θ (k + 1)) * hB -
      (μ k * deltaH h (fun j ↦ Real.cos (θ j)) k +
        lam * h k * μ k * Real.cos (θ k) + lam * μ k * Real.sin (θ k)) * hpyth
  rw [prufer_second_lhs hpr hk, prufer_next_x hpr hk hk_h]
  linarith

/-- Equivalence between the constant-coefficient test difference equation and the specialized
Prüfer phase and amplitude equations under positive Prüfer coordinates. -/
theorem satisfiesTestDiscrete_iff_prufer {h : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k < n, h k ≠ 0) (lam : ℝ) {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) :
    SatisfiesTestDiscrete h n lam x ↔
      SatisfiesTestPruferPhase h n lam θ ∧ SatisfiesTestPruferAmp h n lam μ θ :=
  ⟨satisfiesTestDiscrete_to_prufer hh lam hpr, satisfiesTestDiscrete_of_prufer hh lam hpr⟩

/-- Equivalence between `SatisfiesSLDiffEqR` at `r = 1, w = 1, q = 0` and the specialized Prüfer
phase and amplitude equations under positive Prüfer coordinates. -/
theorem satisfiesSLDiffEqR_test_iff_prufer {h : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k < n, h k ≠ 0) (lam : ℝ) {x μ θ : ℕ → ℝ}
    (hpr : IsTestPruferCoords h n x μ θ) :
    SatisfiesSLDiffEqR h (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) n lam x ↔
      SatisfiesTestPruferPhase h n lam θ ∧ SatisfiesTestPruferAmp h n lam μ θ := by
  rw [← satisfiesTestDiscrete_iff_slDiffEqR]
  exact satisfiesTestDiscrete_iff_prufer hh lam hpr

end TestProblemPrufer

/-! ### Three Grid Families on `[0, π]` -/

section GridFamilies

/-- Uniform grid spacing $h_k = \pi / n$. -/
def uniformSpacing (n : ℕ) (_k : ℕ) : ℝ :=
  Real.pi / n

/-- Definitional unfolding of `uniformSpacing`. -/
lemma uniformSpacing_def (n k : ℕ) : uniformSpacing n k = Real.pi / n := rfl

/-- Evaluation formula for `uniformSpacing`. -/
@[simp, grind =]
lemma uniformSpacing_apply (n k : ℕ) : uniformSpacing n k = Real.pi / n := rfl

/-- Uniform grid spacing is positive when `0 < n`. -/
lemma uniformSpacing_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < uniformSpacing n k := by
  rw [uniformSpacing_apply]
  exact div_pos Real.pi_pos (Nat.cast_pos.mpr hn)

/-- Uniform grid nodes $t_k = k \pi / n$. -/
def uniformNodes (n k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi / n

/-- Definitional unfolding of `uniformNodes`. -/
lemma uniformNodes_def (n k : ℕ) : uniformNodes n k = (k : ℝ) * Real.pi / n := rfl

/-- Evaluation formula for `uniformNodes`. -/
@[simp, grind =]
lemma uniformNodes_apply (n k : ℕ) : uniformNodes n k = (k : ℝ) * Real.pi / n := rfl

/-- Left endpoint of the uniform grid: `uniformNodes n 0 = 0`. -/
lemma uniformNodes_zero (n : ℕ) : uniformNodes n 0 = 0 := by
  simp

/-- Right endpoint of the uniform grid: `uniformNodes n n = π` when `0 < n`. -/
lemma uniformNodes_last {n : ℕ} (hn : 0 < n) : uniformNodes n n = Real.pi := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [mul_div_cancel_left₀ _ hn0]

/-- Step difference of uniform grid nodes equals `uniformSpacing n k`. -/
lemma uniformNodes_sub (n k : ℕ) :
    uniformNodes n (k + 1) - uniformNodes n k = uniformSpacing n k := by
  simp only [uniformNodes_apply, uniformSpacing_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform grid nodes are strictly increasing when `0 < n`. -/
theorem uniformNodes_strictMono {n : ℕ} (hn : 0 < n) : StrictMono (uniformNodes n) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos : 0 < uniformSpacing n k := uniformSpacing_pos hn k
  linarith [uniformNodes_sub n k]

/-- Clustered grid spacing with two uniform blocks separated at index `n₁`:
$\sigma_d \pi / n_1$ for $k < n_1$ and $(1 - \sigma_d) \pi / (n - n_1)$ otherwise. -/
def clusteredSpacing (sigmaD : ℝ) (n n₁ : ℕ) (k : ℕ) : ℝ :=
  if k < n₁ then sigmaD * Real.pi / n₁ else (1 - sigmaD) * Real.pi / (n - n₁)

/-- Definitional unfolding of `clusteredSpacing`. -/
lemma clusteredSpacing_def (sigmaD : ℝ) (n n₁ k : ℕ) :
    clusteredSpacing sigmaD n n₁ k =
      if k < n₁ then sigmaD * Real.pi / n₁ else (1 - sigmaD) * Real.pi / (n - n₁) := rfl

/-- Evaluation formula for `clusteredSpacing`. -/
@[simp, grind =]
lemma clusteredSpacing_apply (sigmaD : ℝ) (n n₁ k : ℕ) :
    clusteredSpacing sigmaD n n₁ k =
      if k < n₁ then sigmaD * Real.pi / n₁ else (1 - sigmaD) * Real.pi / (n - n₁) := rfl

/-- Clustered grid spacing is positive for every index when `0 < σ_d < 1` and `0 < n₁ < n`. -/
lemma clusteredSpacing_pos {sigmaD : ℝ} {n n₁ : ℕ}
    (hσ0 : 0 < sigmaD) (hσ1 : sigmaD < 1) (hn1_pos : 0 < n₁) (hn1_lt : n₁ < n) (k : ℕ) :
    0 < clusteredSpacing sigmaD n n₁ k := by
  rw [clusteredSpacing_apply]
  split_ifs with hk
  · exact div_pos (mul_pos hσ0 Real.pi_pos) (Nat.cast_pos.mpr hn1_pos)
  · have hn2_pos : 0 < (n : ℝ) - (n₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn1_lt)
    exact div_pos (mul_pos (sub_pos.mpr hσ1) Real.pi_pos) hn2_pos

/-- Clustered grid nodes $t_k = \sum_{j=0}^{k-1} h_j$. -/
def clusteredNodes (sigmaD : ℝ) (n n₁ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, clusteredSpacing sigmaD n n₁ j

/-- Definitional unfolding of `clusteredNodes`. -/
lemma clusteredNodes_def (sigmaD : ℝ) (n n₁ k : ℕ) :
    clusteredNodes sigmaD n n₁ k = ∑ j ∈ Finset.range k, clusteredSpacing sigmaD n n₁ j := rfl

/-- Evaluation formula for `clusteredNodes`. -/
@[simp, grind =]
lemma clusteredNodes_apply (sigmaD : ℝ) (n n₁ k : ℕ) :
    clusteredNodes sigmaD n n₁ k = ∑ j ∈ Finset.range k, clusteredSpacing sigmaD n n₁ j := rfl

/-- Left endpoint of the clustered grid: `clusteredNodes sigmaD n n₁ 0 = 0`. -/
lemma clusteredNodes_zero (sigmaD : ℝ) (n n₁ : ℕ) : clusteredNodes sigmaD n n₁ 0 = 0 := by
  simp

/-- Breakpoint of the clustered grid: `clusteredNodes sigmaD n n₁ n₁ = sigmaD * π`. -/
lemma clusteredNodes_break (sigmaD : ℝ) (n : ℕ) {n₁ : ℕ} (hn1_pos : 0 < n₁) :
    clusteredNodes sigmaD n n₁ n₁ = sigmaD * Real.pi := by
  rw [clusteredNodes_apply]
  have hcongr :
      ∑ j ∈ Finset.range n₁, clusteredSpacing sigmaD n n₁ j =
        ∑ _j ∈ Finset.range n₁, (sigmaD * Real.pi / n₁) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [clusteredSpacing_apply]
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_range.mp hj) h
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1_pos.ne'
  exact mul_div_cancel₀ _ hn1_ne

/-- Right endpoint of the clustered grid: `clusteredNodes sigmaD n n₁ n = π`. -/
lemma clusteredNodes_last (sigmaD : ℝ) {n n₁ : ℕ} (hn1_pos : 0 < n₁) (hn1_lt : n₁ < n) :
    clusteredNodes sigmaD n n₁ n = Real.pi := by
  have hsplit : n = n₁ + (n - n₁) := (Nat.add_sub_of_le hn1_lt.le).symm
  rw [clusteredNodes_apply]
  conv_lhs =>
    arg 1
    rw [hsplit]
  rw [Finset.sum_range_add]
  have hfirst : ∑ j ∈ Finset.range n₁, clusteredSpacing sigmaD n n₁ j = sigmaD * Real.pi := by
    simpa [clusteredNodes_apply] using clusteredNodes_break sigmaD n hn1_pos
  have hsecond :
      ∑ j ∈ Finset.range (n - n₁), clusteredSpacing sigmaD n n₁ (n₁ + j) =
        (1 - sigmaD) * Real.pi := by
    have hcongr :
        ∑ j ∈ Finset.range (n - n₁), clusteredSpacing sigmaD n n₁ (n₁ + j) =
          ∑ _j ∈ Finset.range (n - n₁), ((1 - sigmaD) * Real.pi / (n - n₁)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [clusteredSpacing_apply]
      split_ifs with h
      · omega
      · rfl
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn2_ne : (((n - n₁ : ℕ) : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hn1_lt).ne'
    have hcast : ((n : ℝ) - (n₁ : ℝ)) = ((n - n₁ : ℕ) : ℝ) :=
      (Nat.cast_sub hn1_lt.le).symm
    rw [hcast, mul_div_cancel₀ _ hn2_ne]
  rw [hfirst, hsecond]
  ring

/-- Step difference of clustered grid nodes equals `clusteredSpacing sigmaD n n₁ k`. -/
lemma clusteredNodes_sub (sigmaD : ℝ) (n n₁ k : ℕ) :
    clusteredNodes sigmaD n n₁ (k + 1) - clusteredNodes sigmaD n n₁ k =
      clusteredSpacing sigmaD n n₁ k := by
  simp only [clusteredNodes_apply, Finset.sum_range_succ, add_sub_cancel_left]

/-- Clustered grid nodes are strictly increasing when `0 < σ_d < 1` and `0 < n₁ < n`. -/
theorem clusteredNodes_strictMono {sigmaD : ℝ} {n n₁ : ℕ}
    (hσ0 : 0 < sigmaD) (hσ1 : sigmaD < 1) (hn1_pos : 0 < n₁) (hn1_lt : n₁ < n) :
    StrictMono (clusteredNodes sigmaD n n₁) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos : 0 < clusteredSpacing sigmaD n n₁ k :=
    clusteredSpacing_pos hσ0 hσ1 hn1_pos hn1_lt k
  linarith [clusteredNodes_sub sigmaD n n₁ k]

/-- Geometrically graded grid spacing $h_k = \frac{(r - 1) r^k}{r^n - 1} \pi$. -/
def gradedSpacing (r : ℝ) (n k : ℕ) : ℝ :=
  ((r - 1) * r ^ k / (r ^ n - 1)) * Real.pi

/-- Definitional unfolding of `gradedSpacing`. -/
lemma gradedSpacing_def (r : ℝ) (n k : ℕ) :
    gradedSpacing r n k = ((r - 1) * r ^ k / (r ^ n - 1)) * Real.pi := rfl

/-- Evaluation formula for `gradedSpacing`. -/
@[simp, grind =]
lemma gradedSpacing_apply (r : ℝ) (n k : ℕ) :
    gradedSpacing r n k = ((r - 1) * r ^ k / (r ^ n - 1)) * Real.pi := rfl

/-- Graded grid spacing is positive when `1 < r` and `0 < n`. -/
lemma gradedSpacing_pos {r : ℝ} {n : ℕ} (hr : 1 < r) (hn : 0 < n) (k : ℕ) :
    0 < gradedSpacing r n k := by
  rw [gradedSpacing_apply]
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hrn_gt : 1 < r ^ n := one_lt_pow₀ hr hn.ne'
  exact mul_pos (div_pos (mul_pos (sub_pos.mpr hr) (pow_pos hr_pos k)) (sub_pos.mpr hrn_gt))
    Real.pi_pos

/-- Geometrically graded grid nodes $t_k = \sum_{j=0}^{k-1} h_j$. -/
def gradedNodes (r : ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, gradedSpacing r n j

/-- Definitional unfolding of `gradedNodes`. -/
lemma gradedNodes_def (r : ℝ) (n k : ℕ) :
    gradedNodes r n k = ∑ j ∈ Finset.range k, gradedSpacing r n j := rfl

/-- Evaluation formula for `gradedNodes`. -/
@[simp, grind =]
lemma gradedNodes_apply (r : ℝ) (n k : ℕ) :
    gradedNodes r n k = ∑ j ∈ Finset.range k, gradedSpacing r n j := rfl

/-- Left endpoint of the graded grid: `gradedNodes r n 0 = 0`. -/
lemma gradedNodes_zero (r : ℝ) (n : ℕ) : gradedNodes r n 0 = 0 := by
  simp

/-- Closed-form geometric sum formula for graded grid nodes. -/
lemma gradedNodes_eq_closed (r : ℝ) (n k : ℕ) :
    gradedNodes r n k = ((r ^ k - 1) / (r ^ n - 1)) * Real.pi := by
  rw [gradedNodes_apply]
  have hfactor :
      ∑ j ∈ Finset.range k, gradedSpacing r n j =
        (Real.pi / (r ^ n - 1)) * ∑ j ∈ Finset.range k, (r ^ (j + 1) - r ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradedSpacing_apply, pow_succ]
    ring
  rw [hfactor, Finset.sum_range_sub (fun j ↦ r ^ j) k, pow_zero]
  ring

/-- Right endpoint of the graded grid: `gradedNodes r n n = π` when `1 < r` and `0 < n`. -/
lemma gradedNodes_last {r : ℝ} {n : ℕ} (hr : 1 < r) (hn : 0 < n) :
    gradedNodes r n n = Real.pi := by
  rw [gradedNodes_eq_closed]
  have hrn_ne : r ^ n - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hr hn.ne')).ne'
  rw [div_self hrn_ne, one_mul]

/-- Step difference of graded grid nodes equals `gradedSpacing r n k`. -/
lemma gradedNodes_sub (r : ℝ) (n k : ℕ) :
    gradedNodes r n (k + 1) - gradedNodes r n k = gradedSpacing r n k := by
  simp only [gradedNodes_apply, Finset.sum_range_succ, add_sub_cancel_left]

/-- Graded grid nodes are strictly increasing when `1 < r` and `0 < n`. -/
theorem gradedNodes_strictMono {r : ℝ} {n : ℕ} (hr : 1 < r) (hn : 0 < n) :
    StrictMono (gradedNodes r n) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos : 0 < gradedSpacing r n k := gradedSpacing_pos hr hn k
  linarith [gradedNodes_sub r n k]

end GridFamilies

/-! ### Continuous Reference Spectrum on `[0, π]` -/

section ContinuousReference

/-- For every natural number `k`, `y t = sin (k * t)` satisfies `y 0 = 0`, `y π = 0`,
`y' t = k * cos (k * t)`, and `y'' t = -k ^ 2 * y t`. -/
theorem continuousTestEigenfunction_solves (k : ℕ) :
    let y : ℝ → ℝ := fun t ↦ Real.sin ((k : ℝ) * t)
    y 0 = 0 ∧ y Real.pi = 0 ∧
      (∀ t : ℝ, HasDerivAt y ((k : ℝ) * Real.cos ((k : ℝ) * t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ (k : ℝ) * Real.cos ((k : ℝ) * s))
        (-((k : ℝ) ^ 2) * y t) t) := by
  intro y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [y]
  · simp [y]
  · intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    simpa [y, mul_comm] using hlin.sin
  · intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have hcos := hlin.cos.const_mul (k : ℝ)
    convert hcos using 1
    simp [y]
    ring

/-- The continuous reference eigenfunction `t ↦ sin (k * t)` is nontrivial on `[0, π]` when
`1 ≤ k`. -/
theorem continuousTestEigenfunction_nontrivial {k : ℕ} (hk : 1 ≤ k) :
    ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, Real.sin ((k : ℝ) * t) ≠ 0 := by
  refine ⟨Real.pi / (2 * (k : ℝ)), ?_, ?_⟩
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨div_nonneg Real.pi_pos.le (by positivity), ?_⟩
    exact div_le_self Real.pi_pos.le (by linarith)
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 := by
      field_simp
    rw [harg, Real.sin_pi_div_two]
    exact one_ne_zero

private lemma continuousTestEigenvalue_pos_of_sol {lam : ℝ} {y y' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      HasDerivAt y (y' t) t ∧ HasDerivAt y' (-lam * y t) t)
    (hy0 : y 0 = 0) (hyPi : y Real.pi = 0)
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, y t ≠ 0) :
    0 < lam := by
  by_contra hlam_le
  have hlam : lam ≤ 0 := le_of_not_gt hlam_le
  have hy_cont : ContinuousOn y (Set.Icc 0 Real.pi) :=
    fun t ht ↦ (hderiv t ht).1.continuousAt.continuousWithinAt
  have hy'_cont : ContinuousOn y' (Set.Icc 0 Real.pi) :=
    fun t ht ↦ (hderiv t ht).2.continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun t ↦ y t * y' t
  let g' : ℝ → ℝ := fun t ↦ y' t ^ 2 - lam * y t ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 Real.pi) := hy_cont.mul hy'_cont
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt g (g' t) t := by
    intro t ht
    have hd := ((hderiv t ht).1).mul ((hderiv t ht).2)
    convert hd using 1
    simp only [g']
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 Real.pi) hg_cont ?_ ?_
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t _
      have hnonneg : 0 ≤ (-lam) * y t ^ 2 := mul_nonneg (neg_nonneg.mpr hlam) (sq_nonneg _)
      change 0 ≤ y' t ^ 2 - lam * y t ^ 2
      linarith [sq_nonneg (y' t)]
  have hg0 : g 0 = 0 := by simp [g, hy0]
  have hgPi : g Real.pi = 0 := by simp [g, hyPi]
  have hg_eq_zero : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, g t = 0 := by
    intro t ht
    have hle1 : g 0 ≤ g t := hg_mono (Set.left_mem_Icc.mpr Real.pi_pos.le) ht ht.1
    have hle2 : g t ≤ g Real.pi := hg_mono ht (Set.right_mem_Icc.mpr Real.pi_pos.le) ht.2
    linarith
  have hy'_eq_zero : ∀ t ∈ interior (Set.Icc (0 : ℝ) Real.pi), y' t = 0 := by
    intro t ht
    have hIcc_mem : Set.Icc (0 : ℝ) Real.pi ∈ nhds t :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds ht) interior_subset
    have hconst_deriv : HasDerivAt g 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hIcc_mem] with s hs
      exact hg_eq_zero s hs
    have hval : y' t ^ 2 - lam * y t ^ 2 = 0 :=
      (hg_deriv t (interior_subset ht)).unique hconst_deriv
    have hnonneg : 0 ≤ (-lam) * y t ^ 2 := mul_nonneg (neg_nonneg.mpr hlam) (sq_nonneg _)
    have hsq : y' t ^ 2 = 0 := by linarith [sq_nonneg (y' t)]
    exact sq_eq_zero_iff.mp hsq
  have hy_mono : MonotoneOn y (Set.Icc 0 Real.pi) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 Real.pi) hy_cont
      (fun t ht ↦ ((hderiv t (interior_subset ht)).1).hasDerivWithinAt)
      (fun t ht ↦ by rw [hy'_eq_zero t ht])
  have hy_anti : AntitoneOn y (Set.Icc 0 Real.pi) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 Real.pi) hy_cont
      (fun t ht ↦ ((hderiv t (interior_subset ht)).1).hasDerivWithinAt)
      (fun t ht ↦ by rw [hy'_eq_zero t ht])
  rcases hne with ⟨t, ht, hyt⟩
  have h1 : y 0 ≤ y t := hy_mono (Set.left_mem_Icc.mpr Real.pi_pos.le) ht ht.1
  have h2 : y t ≤ y 0 := hy_anti (Set.left_mem_Icc.mpr Real.pi_pos.le) ht ht.1
  exact hyt (by linarith)

/-- Any eigenvalue `lam` of the continuous Dirichlet problem `y'' + lam * y = 0` on `[0, π]`
equals `k ^ 2` for some positive natural number `k ≥ 1`. -/
theorem continuousTestEigenvalue_eq_sq {lam : ℝ} {y y' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      HasDerivAt y (y' t) t ∧ HasDerivAt y' (-lam * y t) t)
    (hy0 : y 0 = 0) (hyPi : y Real.pi = 0)
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, y t ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ lam = (k : ℝ) ^ 2 := by
  have hlam_pos : 0 < lam := continuousTestEigenvalue_pos_of_sol hderiv hy0 hyPi hne
  set ω : ℝ := Real.sqrt lam
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam_pos
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  let u : ℝ → ℝ := fun t ↦ y t - (y' 0 / ω) * Real.sin (ω * t)
  let v : ℝ → ℝ := fun t ↦ y' t - y' 0 * Real.cos (ω * t)
  let E : ℝ → ℝ := fun t ↦ v t ^ 2 + ω ^ 2 * u t ^ 2
  have hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt u (v t) t := by
    intro t ht
    have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      exact hlin.sin
    have hsub := ((hderiv t ht).1).sub (hsin.const_mul (y' 0 / ω))
    convert hsub using 1
    simp only [v]
    field_simp [hω_pos.ne']
  have hv_deriv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt v (-(ω ^ 2) * u t) t := by
    intro t ht
    have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      exact hlin.cos
    have hsub := ((hderiv t ht).2).sub (hcos.const_mul (y' 0))
    convert hsub using 1
    simp only [u]
    field_simp [hω_pos.ne']
    rw [← hω_sq]
    ring
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt E 0 t := by
    intro t ht
    have hv2 : HasDerivAt (fun s ↦ v s * v s) (2 * v t * (-(ω ^ 2) * u t)) t := by
      convert (hv_deriv t ht).mul (hv_deriv t ht) using 1
      ring
    have hu2 :
        HasDerivAt (fun s ↦ ω ^ 2 * (u s * u s)) (ω ^ 2 * (2 * u t * v t)) t := by
      convert ((hu_deriv t ht).mul (hu_deriv t ht)).const_mul (ω ^ 2) using 1
      ring
    have hsum : HasDerivAt (fun s ↦ v s * v s + ω ^ 2 * (u s * u s))
        (2 * v t * (-(ω ^ 2) * u t) + ω ^ 2 * (2 * u t * v t)) t := hv2.add hu2
    have hzero : 2 * v t * (-(ω ^ 2) * u t) + ω ^ 2 * (2 * u t * v t) = 0 := by ring
    rw [hzero] at hsum
    convert hsum using 1
    ext s
    simp only [E, sq]
  have hE_cont : ContinuousOn E (Set.Icc 0 Real.pi) :=
    fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt
  have hE_mono : MonotoneOn E (Set.Icc 0 Real.pi) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ ↦ 0) (convex_Icc 0 Real.pi) hE_cont
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hE_anti : AntitoneOn E (Set.Icc 0 Real.pi) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun _ ↦ 0) (convex_Icc 0 Real.pi) hE_cont
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hE0 : E 0 = 0 := by simp [E, u, v, hy0]
  have hE_zero : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, E t = 0 := by
    intro t ht
    have h1 : E 0 ≤ E t := hE_mono (Set.left_mem_Icc.mpr Real.pi_pos.le) ht ht.1
    have h2 : E t ≤ E 0 := hE_anti (Set.left_mem_Icc.mpr Real.pi_pos.le) ht ht.1
    linarith
  have hu_zero : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, u t = 0 := by
    intro t ht
    have hEt := hE_zero t ht
    have hv_nonneg : 0 ≤ v t ^ 2 := sq_nonneg _
    have hu_nonneg : 0 ≤ ω ^ 2 * u t ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hprod : ω ^ 2 * u t ^ 2 = 0 := by
      change v t ^ 2 + ω ^ 2 * u t ^ 2 = 0 at hEt
      linarith
    rcases mul_eq_zero.mp hprod with hω0 | hu0
    · exact absurd (sq_eq_zero_iff.mp hω0) hω_pos.ne'
    · exact sq_eq_zero_iff.mp hu0
  have hy'0_ne : y' 0 ≠ 0 := by
    intro h0
    rcases hne with ⟨t, ht, hyt⟩
    have hut := hu_zero t ht
    simp only [u, h0, zero_div, zero_mul, sub_zero] at hut
    exact hyt hut
  have huPi : u Real.pi = 0 := hu_zero Real.pi (Set.right_mem_Icc.mpr Real.pi_pos.le)
  simp only [u, hyPi, zero_sub, neg_eq_zero] at huPi
  have hsin_eq : Real.sin (ω * Real.pi) = 0 := by
    rcases mul_eq_zero.mp huPi with hcoef | hsin
    · exact absurd (div_eq_zero_iff.mp hcoef) (by simp [hy'0_ne, hω_pos.ne'])
    · exact hsin
  rw [Real.sin_eq_zero_iff] at hsin_eq
  rcases hsin_eq with ⟨m, hm⟩
  have hm_real : (m : ℝ) = ω := mul_right_cancel₀ Real.pi_ne_zero hm
  have hm_pos : (0 : ℤ) < m := by
    have hm_r : (0 : ℝ) < (m : ℝ) := hm_real.symm ▸ hω_pos
    exact Int.cast_pos.mp hm_r
  refine ⟨m.toNat, ?_, ?_⟩
  · omega
  · have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hm_pos.le
    rw [hcast, hm_real, hω_sq]

end ContinuousReference

/-! ### Classical RK4 Exactness on Constant Phase Equations -/

section RK4Exactness

/-- Classical 4-stage Runge--Kutta step advancing `θ` from `t` with step size `h` for the ODE
$\theta'(t) = f(t, \theta)$. -/
def rk4Step (f : ℝ → ℝ → ℝ) (t θ h : ℝ) : ℝ :=
  let k₁ := f t θ
  let k₂ := f (t + h / 2) (θ + (h / 2) * k₁)
  let k₃ := f (t + h / 2) (θ + (h / 2) * k₂)
  let k₄ := f (t + h) (θ + h * k₃)
  θ + (h / 6) * (k₁ + 2 * k₂ + 2 * k₃ + k₄)

/-- Definitional unfolding of `rk4Step`. -/
lemma rk4Step_def (f : ℝ → ℝ → ℝ) (t θ h : ℝ) :
    rk4Step f t θ h =
      let k₁ := f t θ
      let k₂ := f (t + h / 2) (θ + (h / 2) * k₁)
      let k₃ := f (t + h / 2) (θ + (h / 2) * k₂)
      let k₄ := f (t + h) (θ + h * k₃)
      θ + (h / 6) * (k₁ + 2 * k₂ + 2 * k₃ + k₄) := rfl

/-- Evaluation formula for `rk4Step`. -/
@[simp, grind =]
lemma rk4Step_apply (f : ℝ → ℝ → ℝ) (t θ h : ℝ) :
    rk4Step f t θ h =
      θ + (h / 6) *
        (f t θ + 2 * f (t + h / 2) (θ + (h / 2) * f t θ) +
          2 * f (t + h / 2) (θ + (h / 2) * f (t + h / 2) (θ + (h / 2) * f t θ)) +
          f (t + h)
            (θ + h * f (t + h / 2) (θ + (h / 2) * f (t + h / 2) (θ + (h / 2) * f t θ)))) := rfl

/-- For a constant right-hand side `f := fun _ _ ↦ c`, all four RK4 stages coincide and the
step reduces exactly to `θ + c * h`. -/
theorem rk4Step_const_rhs (c t θ h : ℝ) :
    rk4Step (fun _ _ ↦ c) t θ h = θ + c * h := by
  simp only [rk4Step_apply]
  ring

/-- Exactness of the RK4 update for the constant phase equation $\theta'(t) = \sqrt{\lambda}$. -/
theorem rk4Step_sqrt_lam (lam t θ h : ℝ) :
    rk4Step (fun _ _ ↦ Real.sqrt lam) t θ h = θ + Real.sqrt lam * h :=
  rk4Step_const_rhs (Real.sqrt lam) t θ h

end RK4Exactness

end

end Papers.arxiv_2607_15300
