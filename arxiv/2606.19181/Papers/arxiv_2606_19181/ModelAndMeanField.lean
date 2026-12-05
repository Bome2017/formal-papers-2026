module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Di Patti, Duccio Fanelli, Perla
   Rosi, "Noise seeded oscillators: on the role of demographic fluctuations in a
   multi-populations model", arXiv:2606.19181 (v1), https://arxiv.org/abs/2606.19181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Species Stochastic Model, Kramers–Moyal Expansion, and Mean-Field Limit

This module formalizes the microscopic three-species stochastic reaction model, its step-operator
master equation, first-moment evolution identities, Kramers–Moyal drift and diffusion coefficients,
and deterministic mean-field steady-state analysis from Section 2 and Appendix A of
Di Patti, Fanelli, and Rosi (`arXiv:2606.19181v1`).

## Main declarations

* `Papers.arxiv_2606_19181.sigmoid`: sigmoidal neuronal response function.
* `Papers.arxiv_2606_19181.sigmoidArgX`, `Papers.arxiv_2606_19181.sigmoidArgY`: linear
  synaptic inputs to the excitatory and inhibitory populations.
* `Papers.arxiv_2606_19181.transitionRate`, `Papers.arxiv_2606_19181.masterEquationRHS`,
  `Papers.arxiv_2606_19181.masterEquationStepOpRHS`,
  `Papers.arxiv_2606_19181.masterEquationRHS_eq_stepOpRHS`: discrete-state transition rates and
  exact step-operator representation of the master equation.
* `Papers.arxiv_2606_19181.meanDriftX_eq`, `Papers.arxiv_2606_19181.meanDriftY_eq`,
  `Papers.arxiv_2606_19181.meanDriftZ_eq`: exact first-moment evolution identities for finitely
  supported probability distributions on integer copy numbers.
* `Papers.arxiv_2606_19181.kramersMoyalDrift`, `Papers.arxiv_2606_19181.kramersMoyalDiffusion`,
  `Papers.arxiv_2606_19181.kramersMoyalNoiseScale`,
  `Papers.arxiv_2606_19181.kramersMoyalNoiseScale_mul_transpose`: Kramers–Moyal drift and
  diagonal diffusion factorization.
* `Papers.arxiv_2606_19181.meanFieldDrift`, `Papers.arxiv_2606_19181.steadyState`,
  `Papers.arxiv_2606_19181.steadyStateSteepness`,
  `Papers.arxiv_2606_19181.steadyStateSteepness_pos_iff`,
  `Papers.arxiv_2606_19181.meanFieldDrift_steadyState_eq_zero`: deterministic mean-field ODE
  vector field, equilibrium solution, steepness parameter tuning, and positivity constraint.

## Source correspondence

* `main_JComplex.tex`, Section 2 (lines 76–140): Eqs. `\eqref{eq:chem1}`–`\eqref{eq:condition_b}`.
* `main_JComplex.tex`, Appendix A (`\label{sec:KM}`, lines 382–502):
  Eqs. `\eqref{eq:transitions}`–`\eqref{eq:langevinKM}`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2606_19181

noncomputable section

/-! ### Sigmoidal response function -/

/-- Sigmoidal activation function `f(s) = 1 / (1 + b * exp (-s))` with steepness parameter `b`. -/
def sigmoid (b s : ℝ) : ℝ :=
  1 / (1 + b * Real.exp (-s))

lemma sigmoid_def (b s : ℝ) :
    sigmoid b s = 1 / (1 + b * Real.exp (-s)) := by
  simp [sigmoid]

@[simp]
lemma sigmoid_zero (b : ℝ) : sigmoid b 0 = 1 / (1 + b) := by
  simp [sigmoid]

/-- Positivity of `sigmoid b s` when `0 < b`. -/
lemma sigmoid_pos {b : ℝ} (hb : 0 < b) (s : ℝ) : 0 < sigmoid b s := by
  rw [sigmoid_def]
  have hden : 0 < 1 + b * Real.exp (-s) := by positivity
  positivity

/-- Upper bound `sigmoid b s < 1` when `0 < b`. -/
lemma sigmoid_lt_one {b : ℝ} (hb : 0 < b) (s : ℝ) : sigmoid b s < 1 := by
  rw [sigmoid_def, div_lt_one (by positivity)]
  have hterm : 0 < b * Real.exp (-s) := by positivity
  linarith

/-- Exact derivative of the sigmoid function `s ↦ 1 / (1 + b * exp (-s))`. -/
theorem hasDerivAt_sigmoid {b : ℝ} (hb : 0 < b) (s : ℝ) :
    HasDerivAt (sigmoid b) (b * Real.exp (-s) / (1 + b * Real.exp (-s)) ^ 2) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id s).neg
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-s) * -1) s :=
    (Real.hasDerivAt_exp (-s)).comp s h1
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 + b * Real.exp (-x)) (b * (Real.exp (-s) * -1)) s :=
    (h2.const_mul b).const_add 1
  have hden : 1 + b * Real.exp (-s) ≠ 0 := by positivity
  have h4 := h3.inv hden
  have hfun : (fun x : ℝ ↦ (1 + b * Real.exp (-x))⁻¹) = sigmoid b := by
    ext x
    simp [sigmoid_def, one_div]
  have h5 : HasDerivAt (sigmoid b) (-(b * (Real.exp (-s) * -1)) / (1 + b * Real.exp (-s)) ^ 2) s :=
    hfun ▸ h4
  convert h5 using 1
  ring

/-- Derivative of `sigmoid b` at `s = 0`. -/
theorem hasDerivAt_sigmoid_zero {b : ℝ} (hb : 0 < b) :
    HasDerivAt (sigmoid b) (b / (1 + b) ^ 2) 0 := by
  simpa using hasDerivAt_sigmoid hb 0

/-- Linear input `s_x = -r * (y - 1 / 2)` to the excitatory sigmoid. -/
def sigmoidArgX (r y : ℝ) : ℝ :=
  -r * (y - 1 / 2)

/-- Linear input `s_y = r * (x - 1 / 2)` to the inhibitory sigmoid. -/
def sigmoidArgY (r x : ℝ) : ℝ :=
  r * (x - 1 / 2)

lemma sigmoidArgX_def (r y : ℝ) : sigmoidArgX r y = -r * (y - 1 / 2) := by
  simp [sigmoidArgX]

lemma sigmoidArgY_def (r x : ℝ) : sigmoidArgY r x = r * (x - 1 / 2) := by
  simp [sigmoidArgY]

@[simp]
lemma sigmoidArgX_inv_two (r : ℝ) : sigmoidArgX r 2⁻¹ = 0 := by
  simp [sigmoidArgX]

lemma sigmoidArgX_half (r : ℝ) : sigmoidArgX r (1 / 2) = 0 := by
  simp [sigmoidArgX]

@[simp]
lemma sigmoidArgY_inv_two (r : ℝ) : sigmoidArgY r 2⁻¹ = 0 := by
  simp [sigmoidArgY]

lemma sigmoidArgY_half (r : ℝ) : sigmoidArgY r (1 / 2) = 0 := by
  simp [sigmoidArgY]

/-! ### Microscopic transition rates, step operators, and master equation -/

/-- Transition rate `T(n' | n)` of the three-species birth-death and cross-species decay process
on integer copy-number states `(n_x, n_y, n_z) : ℤ × ℤ × ℤ`. -/
def transitionRate (r γ α_z δ_z V V₁ b : ℝ) (n' n : ℤ × ℤ × ℤ) : ℝ :=
  let (nx, ny, nz) := n
  if n' = (nx - 1, ny, nz) then
    (nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁)
  else if n' = (nx + 1, ny, nz) then
    sigmoid b (sigmoidArgX r ((ny : ℝ) / V))
  else if n' = (nx, ny - 1, nz) then
    (ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁)
  else if n' = (nx, ny + 1, nz) then
    sigmoid b (sigmoidArgY r ((nx : ℝ) / V))
  else if n' = (nx, ny, nz - 1) then
    ((nz : ℝ) / V₁) * δ_z
  else if n' = (nx, ny, nz + 1) then
    α_z
  else
    0

@[simp]
lemma transitionRate_x_dec (r γ α_z δ_z V V₁ b : ℝ) (nx ny nz : ℤ) :
    transitionRate r γ α_z δ_z V V₁ b (nx - 1, ny, nz) (nx, ny, nz) =
      (nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) := by
  simp [transitionRate]

@[simp]
lemma transitionRate_x_inc (r γ α_z δ_z V V₁ b : ℝ) (nx ny nz : ℤ) :
    transitionRate r γ α_z δ_z V V₁ b (nx + 1, ny, nz) (nx, ny, nz) =
      sigmoid b (sigmoidArgX r ((ny : ℝ) / V)) := by
  simp only [transitionRate]
  split_ifs with h1
  · simp only [Prod.mk.injEq] at h1
    omega
  · rfl

@[simp]
lemma transitionRate_y_dec (r γ α_z δ_z V V₁ b : ℝ) (nx ny nz : ℤ) :
    transitionRate r γ α_z δ_z V V₁ b (nx, ny - 1, nz) (nx, ny, nz) =
      (ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) := by
  simp only [transitionRate]
  split_ifs with h1 h2
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h2
    omega
  · rfl

@[simp]
lemma transitionRate_y_inc (r γ α_z δ_z V V₁ b : ℝ) (nx ny nz : ℤ) :
    transitionRate r γ α_z δ_z V V₁ b (nx, ny + 1, nz) (nx, ny, nz) =
      sigmoid b (sigmoidArgY r ((nx : ℝ) / V)) := by
  simp only [transitionRate]
  split_ifs with h1 h2 h3
  · simp only [Prod.mk.injEq] at h1; omega
  · simp only [Prod.mk.injEq] at h2; omega
  · simp only [Prod.mk.injEq] at h3; omega
  · rfl

@[simp]
lemma transitionRate_z_dec (r γ α_z δ_z V V₁ b : ℝ) (nx ny nz : ℤ) :
    transitionRate r γ α_z δ_z V V₁ b (nx, ny, nz - 1) (nx, ny, nz) =
      ((nz : ℝ) / V₁) * δ_z := by
  simp only [transitionRate]
  split_ifs with h1 h2 h3 h4
  · simp only [Prod.mk.injEq] at h1; omega
  · simp only [Prod.mk.injEq] at h2; omega
  · simp only [Prod.mk.injEq] at h3; omega
  · simp only [Prod.mk.injEq] at h4; omega
  · rfl

@[simp]
lemma transitionRate_z_inc (r γ α_z δ_z V V₁ b : ℝ) (nx ny nz : ℤ) :
    transitionRate r γ α_z δ_z V V₁ b (nx, ny, nz + 1) (nx, ny, nz) = α_z := by
  simp only [transitionRate]
  split_ifs with h1 h2 h3 h4 h5
  · simp only [Prod.mk.injEq] at h1; omega
  · simp only [Prod.mk.injEq] at h2; omega
  · simp only [Prod.mk.injEq] at h3; omega
  · simp only [Prod.mk.injEq] at h4; omega
  · simp only [Prod.mk.injEq] at h5; omega
  · rfl

/-- Forward step operator `ε_x^+ g(n_x, n_y, n_z) = g(n_x + 1, n_y, n_z)`. -/
def stepOpXPlus (g : ℤ × ℤ × ℤ → ℝ) (n : ℤ × ℤ × ℤ) : ℝ :=
  g (n.1 + 1, n.2.1, n.2.2)

/-- Backward step operator `ε_x^- g(n_x, n_y, n_z) = g(n_x - 1, n_y, n_z)`. -/
def stepOpXMinus (g : ℤ × ℤ × ℤ → ℝ) (n : ℤ × ℤ × ℤ) : ℝ :=
  g (n.1 - 1, n.2.1, n.2.2)

/-- Forward step operator `ε_y^+ g(n_x, n_y, n_z) = g(n_x, n_y + 1, n_z)`. -/
def stepOpYPlus (g : ℤ × ℤ × ℤ → ℝ) (n : ℤ × ℤ × ℤ) : ℝ :=
  g (n.1, n.2.1 + 1, n.2.2)

/-- Backward step operator `ε_y^- g(n_x, n_y, n_z) = g(n_x, n_y - 1, n_z)`. -/
def stepOpYMinus (g : ℤ × ℤ × ℤ → ℝ) (n : ℤ × ℤ × ℤ) : ℝ :=
  g (n.1, n.2.1 - 1, n.2.2)

/-- Forward step operator `ε_z^+ g(n_x, n_y, n_z) = g(n_x, n_y, n_z + 1)`. -/
def stepOpZPlus (g : ℤ × ℤ × ℤ → ℝ) (n : ℤ × ℤ × ℤ) : ℝ :=
  g (n.1, n.2.1, n.2.2 + 1)

/-- Backward step operator `ε_z^- g(n_x, n_y, n_z) = g(n_x, n_y, n_z - 1)`. -/
def stepOpZMinus (g : ℤ × ℤ × ℤ → ℝ) (n : ℤ × ℤ × ℤ) : ℝ :=
  g (n.1, n.2.1, n.2.2 - 1)

/-- Expanded right-hand side of the chemical master equation for state probability `P`. -/
def masterEquationRHS (r γ α_z δ_z V V₁ b : ℝ) (P : ℤ × ℤ × ℤ → ℝ)
    (n : ℤ × ℤ × ℤ) : ℝ :=
  let (nx, ny, nz) := n
  let T := transitionRate r γ α_z δ_z V V₁ b
  T (nx, ny, nz) (nx + 1, ny, nz) * P (nx + 1, ny, nz)
    + T (nx, ny, nz) (nx, ny + 1, nz) * P (nx, ny + 1, nz)
    + T (nx, ny, nz) (nx, ny, nz + 1) * P (nx, ny, nz + 1)
    + T (nx, ny, nz) (nx - 1, ny, nz) * P (nx - 1, ny, nz)
    + T (nx, ny, nz) (nx, ny - 1, nz) * P (nx, ny - 1, nz)
    + T (nx, ny, nz) (nx, ny, nz - 1) * P (nx, ny, nz - 1)
    - T (nx + 1, ny, nz) (nx, ny, nz) * P (nx, ny, nz)
    - T (nx, ny + 1, nz) (nx, ny, nz) * P (nx, ny, nz)
    - T (nx, ny, nz + 1) (nx, ny, nz) * P (nx, ny, nz)
    - T (nx - 1, ny, nz) (nx, ny, nz) * P (nx, ny, nz)
    - T (nx, ny - 1, nz) (nx, ny, nz) * P (nx, ny, nz)
    - T (nx, ny, nz - 1) (nx, ny, nz) * P (nx, ny, nz)

/-- Step-operator representation of the master equation generator. -/
def masterEquationStepOpRHS (r γ α_z δ_z V V₁ b : ℝ) (P : ℤ × ℤ × ℤ → ℝ)
    (n : ℤ × ℤ × ℤ) : ℝ :=
  let T := transitionRate r γ α_z δ_z V V₁ b
  (stepOpXPlus (fun m ↦ T (m.1 - 1, m.2.1, m.2.2) m * P m) n
      - T (n.1 - 1, n.2.1, n.2.2) n * P n)
    + (stepOpXMinus (fun m ↦ T (m.1 + 1, m.2.1, m.2.2) m * P m) n
      - T (n.1 + 1, n.2.1, n.2.2) n * P n)
    + (stepOpYPlus (fun m ↦ T (m.1, m.2.1 - 1, m.2.2) m * P m) n
      - T (n.1, n.2.1 - 1, n.2.2) n * P n)
    + (stepOpYMinus (fun m ↦ T (m.1, m.2.1 + 1, m.2.2) m * P m) n
      - T (n.1, n.2.1 + 1, n.2.2) n * P n)
    + (stepOpZPlus (fun m ↦ T (m.1, m.2.1, m.2.2 - 1) m * P m) n
      - T (n.1, n.2.1, n.2.2 - 1) n * P n)
    + (stepOpZMinus (fun m ↦ T (m.1, m.2.1, m.2.2 + 1) m * P m) n
      - T (n.1, n.2.1, n.2.2 + 1) n * P n)

/-- Exact equivalence between the expanded master equation and its step-operator form. -/
theorem masterEquationRHS_eq_stepOpRHS (r γ α_z δ_z V V₁ b : ℝ) (P : ℤ × ℤ × ℤ → ℝ)
    (n : ℤ × ℤ × ℤ) :
    masterEquationRHS r γ α_z δ_z V V₁ b P n =
      masterEquationStepOpRHS r γ α_z δ_z V V₁ b P n := by
  rcases n with ⟨nx, ny, nz⟩
  simp only [masterEquationRHS, masterEquationStepOpRHS, stepOpXPlus, stepOpXMinus,
    stepOpYPlus, stepOpYMinus, stepOpZPlus, stepOpZMinus]
  have hx1 : nx + 1 - 1 = nx := by ring
  have hx2 : nx - 1 + 1 = nx := by ring
  have hy1 : ny + 1 - 1 = ny := by ring
  have hy2 : ny - 1 + 1 = ny := by ring
  have hz1 : nz + 1 - 1 = nz := by ring
  have hz2 : nz - 1 + 1 = nz := by ring
  rw [hx1, hx2, hy1, hy2, hz1, hz2]
  ring

private lemma sum_Icc_eq_sum_range (N : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), f k = ∑ i ∈ Finset.range (N + 1), f (i : ℤ) := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    have hIcc : Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) (n : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (0 : ℤ) (n : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ (n := n + 1)]
    ring

private lemma sum_Icc_shift_minus (N : ℕ) (g : ℤ → ℝ) (h0 : g 0 = 0)
    (hN : g ((N : ℤ) + 1) = 0) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (k : ℝ) * (g (k + 1) - g k) =
      -(∑ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), g k) := by
  simp_rw [sum_Icc_eq_sum_range]
  have htel : ∑ i ∈ Finset.range (N + 1),
      (((i + 1 : ℕ) : ℝ) * g ((i + 1 : ℕ) : ℤ) - (i : ℝ) * g (i : ℤ)) =
      (((N + 1 : ℕ) : ℝ) * g ((N + 1 : ℕ) : ℤ)) - ((0 : ℕ) : ℝ) * g ((0 : ℕ) : ℤ) :=
    Finset.sum_range_sub (fun i ↦ (i : ℝ) * g (i : ℤ)) (N + 1)
  have htel2 : ∑ i ∈ Finset.range (N + 1), (g ((i + 1 : ℕ) : ℤ) - g (i : ℤ)) =
      g ((N + 1 : ℕ) : ℤ) - g ((0 : ℕ) : ℤ) :=
    Finset.sum_range_sub (fun i ↦ g (i : ℤ)) (N + 1)
  have hsplit : ∀ i : ℕ,
      (((i + 1 : ℕ) : ℝ) * g ((i + 1 : ℕ) : ℤ) - (i : ℝ) * g (i : ℤ)) =
        (i : ℝ) * (g ((i : ℤ) + 1) - g (i : ℤ)) + (g ((i + 1 : ℕ) : ℤ) - g (i : ℤ)) +
          g (i : ℤ) := by
    intro i
    have hc1 : (((i + 1 : ℕ) : ℤ)) = (i : ℤ) + 1 := by push_cast; ring
    have hc2 : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
    rw [hc1, hc2]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib] at htel
  have htop : g ((N + 1 : ℕ) : ℤ) = 0 := by
    have hc : (((N + 1 : ℕ) : ℤ)) = (N : ℤ) + 1 := by push_cast; ring
    rw [hc, hN]
  have hbot : g ((0 : ℕ) : ℤ) = 0 := by simpa using h0
  rw [htop, hbot] at htel htel2
  push_cast at htel htel2 ⊢
  linarith

private lemma sum_Icc_shift_plus (N : ℕ) (g : ℤ → ℝ) (hN : g (N : ℤ) = 0) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (k : ℝ) * (g (k - 1) - g k) =
      ∑ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), g k := by
  simp_rw [sum_Icc_eq_sum_range]
  have htel : ∑ i ∈ Finset.range (N + 1),
      (((i + 1 : ℕ) : ℝ) * g (((i + 1 : ℕ) : ℤ) - 1) - (i : ℝ) * g ((i : ℤ) - 1)) =
      (((N + 1 : ℕ) : ℝ) * g (((N + 1 : ℕ) : ℤ) - 1)) - ((0 : ℕ) : ℝ) * g (((0 : ℕ) : ℤ) - 1) :=
    Finset.sum_range_sub (fun i ↦ (i : ℝ) * g ((i : ℤ) - 1)) (N + 1)
  have hsplit : ∀ i : ℕ,
      (((i + 1 : ℕ) : ℝ) * g (((i + 1 : ℕ) : ℤ) - 1) - (i : ℝ) * g ((i : ℤ) - 1)) =
        g (i : ℤ) - (i : ℝ) * (g ((i : ℤ) - 1) - g (i : ℤ)) := by
    intro i
    have hc1 : (((i + 1 : ℕ) : ℤ)) - 1 = (i : ℤ) := by push_cast; ring
    have hc2 : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
    rw [hc1, hc2]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib] at htel
  have htop : (((N + 1 : ℕ) : ℤ)) - 1 = (N : ℤ) := by push_cast; ring
  rw [htop, hN] at htel
  push_cast at htel ⊢
  linarith

private lemma sum_Icc_shift_zero_plus (N : ℕ) (g : ℤ → ℝ) (h0 : g 0 = 0)
    (hN1 : g ((N : ℤ) + 1) = 0) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (g (k + 1) - g k) = 0 := by
  simp_rw [sum_Icc_eq_sum_range]
  have h1 : ∀ i : ℕ, g ((i : ℤ) + 1) - g (i : ℤ) =
      g ((i + 1 : ℕ) : ℤ) - g (i : ℤ) := by
    intro i
    have hc : (((i + 1 : ℕ) : ℤ)) = (i : ℤ) + 1 := by push_cast; ring
    rw [hc]
  simp_rw [h1]
  rw [Finset.sum_range_sub (fun i ↦ g (i : ℤ)) (N + 1)]
  have hc : (((N + 1 : ℕ) : ℤ)) = (N : ℤ) + 1 := by push_cast; ring
  rw [hc, hN1]
  simpa using h0

private lemma sum_Icc_shift_zero_minus (N : ℕ) (g : ℤ → ℝ) (hneg : g (-1) = 0)
    (hN : g (N : ℤ) = 0) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (g (k - 1) - g k) = 0 := by
  simp_rw [sum_Icc_eq_sum_range]
  have h2 : ∀ i : ℕ, g ((i : ℤ) - 1) - g (i : ℤ) =
      -(g (((i + 1 : ℕ) : ℤ) - 1) - g ((i : ℤ) - 1)) := by
    intro i
    have hc : (((i + 1 : ℕ) : ℤ)) - 1 = (i : ℤ) := by push_cast; ring
    rw [hc]
    ring
  simp_rw [h2, Finset.sum_neg_distrib]
  rw [Finset.sum_range_sub (fun i ↦ g ((i : ℤ) - 1)) (N + 1)]
  have hc : (((N + 1 : ℕ) : ℤ)) - 1 = (N : ℤ) := by push_cast; ring
  rw [hc, hN]
  simpa using hneg

private def meXTerm (r γ V V₁ b : ℝ) (P : ℤ × ℤ × ℤ → ℝ) (nx ny nz : ℤ) : ℝ :=
  ((((nx + 1 : ℤ) : ℝ) / V + γ * (((nx + 1 : ℤ) : ℝ) / V) * ((nz : ℝ) / V₁)) *
      P (nx + 1, ny, nz) -
    ((nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁)) * P (nx, ny, nz)) +
  (sigmoid b (sigmoidArgX r ((ny : ℝ) / V)) * P (nx - 1, ny, nz) -
    sigmoid b (sigmoidArgX r ((ny : ℝ) / V)) * P (nx, ny, nz))

private def meYTerm (r γ V V₁ b : ℝ) (P : ℤ × ℤ × ℤ → ℝ) (nx ny nz : ℤ) : ℝ :=
  ((((ny + 1 : ℤ) : ℝ) / V + γ * (((ny + 1 : ℤ) : ℝ) / V) * ((nz : ℝ) / V₁)) *
      P (nx, ny + 1, nz) -
    ((ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁)) * P (nx, ny, nz)) +
  (sigmoid b (sigmoidArgY r ((nx : ℝ) / V)) * P (nx, ny - 1, nz) -
    sigmoid b (sigmoidArgY r ((nx : ℝ) / V)) * P (nx, ny, nz))

private def meZTerm (α_z δ_z V₁ : ℝ) (P : ℤ × ℤ × ℤ → ℝ) (nx ny nz : ℤ) : ℝ :=
  ((((nz + 1 : ℤ) : ℝ) / V₁) * δ_z * P (nx, ny, nz + 1) -
    (((nz : ℝ) / V₁) * δ_z) * P (nx, ny, nz)) +
  (α_z * P (nx, ny, nz - 1) - α_z * P (nx, ny, nz))

private lemma masterEquationRHS_eq_terms (r γ α_z δ_z V V₁ b : ℝ) (P : ℤ × ℤ × ℤ → ℝ)
    (nx ny nz : ℤ) :
    masterEquationRHS r γ α_z δ_z V V₁ b P (nx, ny, nz) =
      meXTerm r γ V V₁ b P nx ny nz + meYTerm r γ V V₁ b P nx ny nz +
        meZTerm α_z δ_z V₁ P nx ny nz := by
  simp only [masterEquationRHS_eq_stepOpRHS, masterEquationStepOpRHS, stepOpXPlus, stepOpXMinus,
    stepOpYPlus, stepOpYMinus, stepOpZPlus, stepOpZMinus, transitionRate_x_dec,
    transitionRate_x_inc, transitionRate_y_dec, transitionRate_y_inc, transitionRate_z_dec,
    transitionRate_z_inc, meXTerm, meYTerm, meZTerm]
  ring

private lemma sum_meXTerm_zero (r γ V V₁ b : ℝ) (Nx Ny Nz : ℕ) (P : ℤ × ℤ × ℤ → ℝ)
    (hSupp : ∀ nx ny nz,
      (nx < 0 ∨ (Nx : ℤ) ≤ nx ∨ ny < 0 ∨ (Ny : ℤ) ≤ ny ∨ nz < 0 ∨ (Nz : ℤ) ≤ nz) →
        P (nx, ny, nz) = 0)
    (w : ℤ → ℤ → ℝ) :
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          w ny nz * meXTerm r γ V V₁ b P nx ny nz = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ny _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun nz _ ↦ ?_
  set g1 : ℤ → ℝ := fun k ↦ ((k : ℝ) / V + γ * ((k : ℝ) / V) * ((nz : ℝ) / V₁)) * P (k, ny, nz)
  set g2 : ℤ → ℝ := fun k ↦ sigmoid b (sigmoidArgX r ((ny : ℝ) / V)) * P (k, ny, nz)
  have h10 := sum_Icc_shift_zero_plus Nx g1 (by simp [g1])
    (by simp [g1, hSupp ((Nx : ℤ) + 1) ny nz (Or.inr (Or.inl (by omega)))])
  have h20 := sum_Icc_shift_zero_minus Nx g2
    (by simp [g2, hSupp (-1) ny nz (Or.inl (by omega))])
    (by simp [g2, hSupp (Nx : ℤ) ny nz (Or.inr (Or.inl le_rfl))])
  have hsplit : ∀ nx : ℤ,
      w ny nz * meXTerm r γ V V₁ b P nx ny nz =
        w ny nz * (g1 (nx + 1) - g1 nx) + w ny nz * (g2 (nx - 1) - g2 nx) := by
    intro nx
    simp only [meXTerm, g1, g2]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h10, h20]
  ring

private lemma sum_meYTerm_zero (r γ V V₁ b : ℝ) (Nx Ny Nz : ℕ) (P : ℤ × ℤ × ℤ → ℝ)
    (hSupp : ∀ nx ny nz,
      (nx < 0 ∨ (Nx : ℤ) ≤ nx ∨ ny < 0 ∨ (Ny : ℤ) ≤ ny ∨ nz < 0 ∨ (Nz : ℤ) ≤ nz) →
        P (nx, ny, nz) = 0)
    (w : ℤ → ℤ → ℝ) :
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          w nx nz * meYTerm r γ V V₁ b P nx ny nz = 0 := by
  refine Finset.sum_eq_zero fun nx _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun nz _ ↦ ?_
  set g3 : ℤ → ℝ := fun k ↦ ((k : ℝ) / V + γ * ((k : ℝ) / V) * ((nz : ℝ) / V₁)) * P (nx, k, nz)
  set g4 : ℤ → ℝ := fun k ↦ sigmoid b (sigmoidArgY r ((nx : ℝ) / V)) * P (nx, k, nz)
  have h30 := sum_Icc_shift_zero_plus Ny g3 (by simp [g3])
    (by simp [g3, hSupp nx ((Ny : ℤ) + 1) nz (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))])
  have h40 := sum_Icc_shift_zero_minus Ny g4
    (by simp [g4, hSupp nx (-1) nz (Or.inr (Or.inr (Or.inl (by omega))))])
    (by simp [g4, hSupp nx (Ny : ℤ) nz (Or.inr (Or.inr (Or.inr (Or.inl le_rfl))))])
  have hsplit : ∀ ny : ℤ,
      w nx nz * meYTerm r γ V V₁ b P nx ny nz =
        w nx nz * (g3 (ny + 1) - g3 ny) + w nx nz * (g4 (ny - 1) - g4 ny) := by
    intro ny
    simp only [meYTerm, g3, g4]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h30, h40]
  ring

private lemma sum_meZTerm_zero (α_z δ_z V₁ : ℝ) (Nx Ny Nz : ℕ) (P : ℤ × ℤ × ℤ → ℝ)
    (hSupp : ∀ nx ny nz,
      (nx < 0 ∨ (Nx : ℤ) ≤ nx ∨ ny < 0 ∨ (Ny : ℤ) ≤ ny ∨ nz < 0 ∨ (Nz : ℤ) ≤ nz) →
        P (nx, ny, nz) = 0)
    (w : ℤ → ℤ → ℝ) :
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          w nx ny * meZTerm α_z δ_z V₁ P nx ny nz = 0 := by
  refine Finset.sum_eq_zero fun nx _ ↦ Finset.sum_eq_zero fun ny _ ↦ ?_
  set g5 : ℤ → ℝ := fun k ↦ (((k : ℝ) / V₁) * δ_z) * P (nx, ny, k)
  set g6 : ℤ → ℝ := fun k ↦ α_z * P (nx, ny, k)
  have h50 := sum_Icc_shift_zero_plus Nz g5 (by simp [g5])
    (by simp [g5, hSupp nx ny ((Nz : ℤ) + 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))])
  have h60 := sum_Icc_shift_zero_minus Nz g6
    (by simp [g6, hSupp nx ny (-1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))])
    (by simp [g6, hSupp nx ny (Nz : ℤ) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))))])
  have hsplit : ∀ nz : ℤ,
      w nx ny * meZTerm α_z δ_z V₁ P nx ny nz =
        w nx ny * (g5 (nz + 1) - g5 nz) + w nx ny * (g6 (nz - 1) - g6 nz) := by
    intro nz
    simp only [meZTerm, g5, g6]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h50, h60]
  ring

/-- Exact first-moment evolution identity for species `X` over a finite state box
`[0, Nx] × [0, Ny] × [0, Nz]` whose probability mass is supported on `[0, Nx) × [0, Ny) × [0, Nz)`.
-/
theorem meanDriftX_eq (r γ α_z δ_z V V₁ b : ℝ) (Nx Ny Nz : ℕ)
    (P : ℤ × ℤ × ℤ → ℝ)
    (hSupp : ∀ nx ny nz,
      (nx < 0 ∨ (Nx : ℤ) ≤ nx ∨ ny < 0 ∨ (Ny : ℤ) ≤ ny ∨ nz < 0 ∨ (Nz : ℤ) ≤ nz) →
        P (nx, ny, nz) = 0) :
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          (nx : ℝ) * masterEquationRHS r γ α_z δ_z V V₁ b P (nx, ny, nz) =
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          (sigmoid b (sigmoidArgX r ((ny : ℝ) / V))
            - (nx : ℝ) / V - γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁)) * P (nx, ny, nz) := by
  have hsplit : ∀ nx ny nz : ℤ,
      (nx : ℝ) * masterEquationRHS r γ α_z δ_z V V₁ b P (nx, ny, nz) =
        (nx : ℝ) * meXTerm r γ V V₁ b P nx ny nz +
          (nx : ℝ) * meYTerm r γ V V₁ b P nx ny nz +
          (nx : ℝ) * meZTerm α_z δ_z V₁ P nx ny nz := by
    intro nx ny nz
    rw [masterEquationRHS_eq_terms]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_meYTerm_zero r γ V V₁ b Nx Ny Nz P hSupp (fun nx _ ↦ (nx : ℝ)),
    sum_meZTerm_zero α_z δ_z V₁ Nx Ny Nz P hSupp (fun nx _ ↦ (nx : ℝ)), add_zero, add_zero]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc (0 : ℤ) (Nx : ℤ))]
  refine Finset.sum_congr rfl fun ny _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc (0 : ℤ) (Nx : ℤ))]
  refine Finset.sum_congr rfl fun nz _ ↦ ?_
  set g1 : ℤ → ℝ := fun k ↦ ((k : ℝ) / V + γ * ((k : ℝ) / V) * ((nz : ℝ) / V₁)) * P (k, ny, nz)
  set g2 : ℤ → ℝ := fun k ↦ sigmoid b (sigmoidArgX r ((ny : ℝ) / V)) * P (k, ny, nz)
  have hs1 := sum_Icc_shift_minus Nx g1 (by simp [g1])
    (by simp [g1, hSupp ((Nx : ℤ) + 1) ny nz (Or.inr (Or.inl (by omega)))])
  have hs2 := sum_Icc_shift_plus Nx g2
    (by simp [g2, hSupp (Nx : ℤ) ny nz (Or.inr (Or.inl le_rfl))])
  have hx1 : ∀ nx : ℤ,
      (nx : ℝ) * meXTerm r γ V V₁ b P nx ny nz =
        (nx : ℝ) * (g1 (nx + 1) - g1 nx) + (nx : ℝ) * (g2 (nx - 1) - g2 nx) := by
    intro nx
    simp only [meXTerm, g1, g2]
    ring
  simp_rw [hx1, Finset.sum_add_distrib]
  rw [hs1, hs2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun nx _ ↦ ?_
  simp only [g1, g2]
  ring

/-- Exact first-moment evolution identity for species `Y` over a finite state box
`[0, Nx] × [0, Ny] × [0, Nz]` whose probability mass is supported on `[0, Nx) × [0, Ny) × [0, Nz)`.
-/
theorem meanDriftY_eq (r γ α_z δ_z V V₁ b : ℝ) (Nx Ny Nz : ℕ)
    (P : ℤ × ℤ × ℤ → ℝ)
    (hSupp : ∀ nx ny nz,
      (nx < 0 ∨ (Nx : ℤ) ≤ nx ∨ ny < 0 ∨ (Ny : ℤ) ≤ ny ∨ nz < 0 ∨ (Nz : ℤ) ≤ nz) →
        P (nx, ny, nz) = 0) :
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          (ny : ℝ) * masterEquationRHS r γ α_z δ_z V V₁ b P (nx, ny, nz) =
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          (sigmoid b (sigmoidArgY r ((nx : ℝ) / V))
            - (ny : ℝ) / V - γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁)) * P (nx, ny, nz) := by
  have hsplit : ∀ nx ny nz : ℤ,
      (ny : ℝ) * masterEquationRHS r γ α_z δ_z V V₁ b P (nx, ny, nz) =
        (ny : ℝ) * meXTerm r γ V V₁ b P nx ny nz +
          (ny : ℝ) * meYTerm r γ V V₁ b P nx ny nz +
          (ny : ℝ) * meZTerm α_z δ_z V₁ P nx ny nz := by
    intro nx ny nz
    rw [masterEquationRHS_eq_terms]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_meXTerm_zero r γ V V₁ b Nx Ny Nz P hSupp (fun ny _ ↦ (ny : ℝ)),
    sum_meZTerm_zero α_z δ_z V₁ Nx Ny Nz P hSupp (fun _ ny ↦ (ny : ℝ)), zero_add, add_zero]
  refine Finset.sum_congr rfl fun nx _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc (0 : ℤ) (Ny : ℤ))]
  refine Finset.sum_congr rfl fun nz _ ↦ ?_
  set g3 : ℤ → ℝ := fun k ↦ ((k : ℝ) / V + γ * ((k : ℝ) / V) * ((nz : ℝ) / V₁)) * P (nx, k, nz)
  set g4 : ℤ → ℝ := fun k ↦ sigmoid b (sigmoidArgY r ((nx : ℝ) / V)) * P (nx, k, nz)
  have hs3 := sum_Icc_shift_minus Ny g3 (by simp [g3])
    (by simp [g3, hSupp nx ((Ny : ℤ) + 1) nz (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))])
  have hs4 := sum_Icc_shift_plus Ny g4
    (by simp [g4, hSupp nx (Ny : ℤ) nz (Or.inr (Or.inr (Or.inr (Or.inl le_rfl))))])
  have hy1 : ∀ ny : ℤ,
      (ny : ℝ) * meYTerm r γ V V₁ b P nx ny nz =
        (ny : ℝ) * (g3 (ny + 1) - g3 ny) + (ny : ℝ) * (g4 (ny - 1) - g4 ny) := by
    intro ny
    simp only [meYTerm, g3, g4]
    ring
  simp_rw [hy1, Finset.sum_add_distrib]
  rw [hs3, hs4, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ny _ ↦ ?_
  simp only [g3, g4]
  ring

/-- Exact first-moment evolution identity for species `Z` over a finite state box
`[0, Nx] × [0, Ny] × [0, Nz]` whose probability mass is supported on `[0, Nx) × [0, Ny) × [0, Nz)`.
-/
theorem meanDriftZ_eq (r γ α_z δ_z V V₁ b : ℝ) (Nx Ny Nz : ℕ)
    (P : ℤ × ℤ × ℤ → ℝ)
    (hSupp : ∀ nx ny nz,
      (nx < 0 ∨ (Nx : ℤ) ≤ nx ∨ ny < 0 ∨ (Ny : ℤ) ≤ ny ∨ nz < 0 ∨ (Nz : ℤ) ≤ nz) →
        P (nx, ny, nz) = 0) :
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          (nz : ℝ) * masterEquationRHS r γ α_z δ_z V V₁ b P (nx, ny, nz) =
    ∑ nx ∈ Finset.Icc (0 : ℤ) (Nx : ℤ),
      ∑ ny ∈ Finset.Icc (0 : ℤ) (Ny : ℤ),
        ∑ nz ∈ Finset.Icc (0 : ℤ) (Nz : ℤ),
          (α_z - δ_z * ((nz : ℝ) / V₁)) * P (nx, ny, nz) := by
  have hsplit : ∀ nx ny nz : ℤ,
      (nz : ℝ) * masterEquationRHS r γ α_z δ_z V V₁ b P (nx, ny, nz) =
        (nz : ℝ) * meXTerm r γ V V₁ b P nx ny nz +
          (nz : ℝ) * meYTerm r γ V V₁ b P nx ny nz +
          (nz : ℝ) * meZTerm α_z δ_z V₁ P nx ny nz := by
    intro nx ny nz
    rw [masterEquationRHS_eq_terms]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_meXTerm_zero r γ V V₁ b Nx Ny Nz P hSupp (fun _ nz ↦ (nz : ℝ)),
    sum_meYTerm_zero r γ V V₁ b Nx Ny Nz P hSupp (fun _ nz ↦ (nz : ℝ)), zero_add, zero_add]
  refine Finset.sum_congr rfl fun nx _ ↦ Finset.sum_congr rfl fun ny _ ↦ ?_
  set g5 : ℤ → ℝ := fun k ↦ (((k : ℝ) / V₁) * δ_z) * P (nx, ny, k)
  set g6 : ℤ → ℝ := fun k ↦ α_z * P (nx, ny, k)
  have hs5 := sum_Icc_shift_minus Nz g5 (by simp [g5])
    (by simp [g5, hSupp nx ny ((Nz : ℤ) + 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))])
  have hs6 := sum_Icc_shift_plus Nz g6
    (by simp [g6, hSupp nx ny (Nz : ℤ) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))))])
  have hz1 : ∀ nz : ℤ,
      (nz : ℝ) * meZTerm α_z δ_z V₁ P nx ny nz =
        (nz : ℝ) * (g5 (nz + 1) - g5 nz) + (nz : ℝ) * (g6 (nz - 1) - g6 nz) := by
    intro nz
    simp only [meZTerm, g5, g6]
    ring
  simp_rw [hz1, Finset.sum_add_distrib]
  rw [hs5, hs6, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun nz _ ↦ ?_
  simp only [g5, g6]
  ring

/-! ### Mean-field ODE vector field and Kramers–Moyal expansion -/

/-- Deterministic mean-field vector field in rescaled time `τ₁ = t / V₁` on concentrations
`(x, y, z) : Fin 3 → ℝ`. -/
def meanFieldDrift (r γ α_z δ_z V V₁ b : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => (sigmoid b (sigmoidArgX r (u 1)) - u 0 - γ * u 0 * u 2) * (V₁ / V)
  | 1 => (sigmoid b (sigmoidArgY r (u 0)) - u 1 - γ * u 1 * u 2) * (V₁ / V)
  | 2 => α_z - δ_z * u 2

@[simp]
lemma meanFieldDrift_zero (r γ α_z δ_z V V₁ b : ℝ) (u : Fin 3 → ℝ) :
    meanFieldDrift r γ α_z δ_z V V₁ b u 0 =
      (sigmoid b (sigmoidArgX r (u 1)) - u 0 - γ * u 0 * u 2) * (V₁ / V) := by
  simp [meanFieldDrift]

@[simp]
lemma meanFieldDrift_one (r γ α_z δ_z V V₁ b : ℝ) (u : Fin 3 → ℝ) :
    meanFieldDrift r γ α_z δ_z V V₁ b u 1 =
      (sigmoid b (sigmoidArgY r (u 0)) - u 1 - γ * u 1 * u 2) * (V₁ / V) := by
  simp [meanFieldDrift]

@[simp]
lemma meanFieldDrift_two (r γ α_z δ_z V V₁ b : ℝ) (u : Fin 3 → ℝ) :
    meanFieldDrift r γ α_z δ_z V V₁ b u 2 = α_z - δ_z * u 2 := by
  simp [meanFieldDrift]

/-- Kramers–Moyal drift vector `A` in rescaled time `τ₁ = t / V₁` at integer state
`n = (n_x, n_y, n_z)`. -/
def kramersMoyalDrift (r γ α_z δ_z V V₁ b : ℝ) (n : ℤ × ℤ × ℤ) : Fin 3 → ℝ
  | 0 =>
    (V₁ / V) *
      (transitionRate r γ α_z δ_z V V₁ b (n.1 + 1, n.2.1, n.2.2) n -
        transitionRate r γ α_z δ_z V V₁ b (n.1 - 1, n.2.1, n.2.2) n)
  | 1 =>
    (V₁ / V) *
      (transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1 + 1, n.2.2) n -
        transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1 - 1, n.2.2) n)
  | 2 =>
    transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1, n.2.2 + 1) n -
      transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1, n.2.2 - 1) n

/-- Exact agreement between the Kramers–Moyal drift vector `A` and the mean-field ODE vector
field evaluated at concentrations `(n_x / V, n_y / V, n_z / V₁)`. -/
theorem kramersMoyalDrift_eq_meanField (r γ α_z δ_z V V₁ b : ℝ) (nx ny nz : ℤ) :
    kramersMoyalDrift r γ α_z δ_z V V₁ b (nx, ny, nz) =
      meanFieldDrift r γ α_z δ_z V V₁ b ![(nx : ℝ) / V, (ny : ℝ) / V, (nz : ℝ) / V₁] := by
  ext i
  fin_cases i <;>
    simp [kramersMoyalDrift, meanFieldDrift] <;>
    ring

/-- Kramers–Moyal diagonal diffusion vector `B` in rescaled time `τ₁ = t / V₁`. -/
def kramersMoyalDiffusion (r γ α_z δ_z V V₁ b : ℝ) (n : ℤ × ℤ × ℤ) : Fin 3 → ℝ
  | 0 =>
    (V₁ ^ 2 / V ^ 2) *
      (transitionRate r γ α_z δ_z V V₁ b (n.1 - 1, n.2.1, n.2.2) n +
        transitionRate r γ α_z δ_z V V₁ b (n.1 + 1, n.2.1, n.2.2) n)
  | 1 =>
    (V₁ ^ 2 / V ^ 2) *
      (transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1 - 1, n.2.2) n +
        transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1 + 1, n.2.2) n)
  | 2 =>
    transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1, n.2.2 - 1) n +
      transitionRate r γ α_z δ_z V V₁ b (n.1, n.2.1, n.2.2 + 1) n

/-- Diagonal noise-amplitude matrix `G` in the nonlinear Kramers–Moyal Langevin equations. -/
def kramersMoyalNoiseScale (r γ α_z δ_z V V₁ b : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![
    (V₁ / V) * Real.sqrt (u 0 + γ * u 0 * u 2 + sigmoid b (sigmoidArgX r (u 1))),
    (V₁ / V) * Real.sqrt (u 1 + γ * u 1 * u 2 + sigmoid b (sigmoidArgY r (u 0))),
    Real.sqrt (u 2 * δ_z + α_z)
  ]

lemma kramersMoyalNoiseScale_def (r γ α_z δ_z V V₁ b : ℝ) (u : Fin 3 → ℝ) :
    kramersMoyalNoiseScale r γ α_z δ_z V V₁ b u =
      Matrix.diagonal ![
        (V₁ / V) * Real.sqrt (u 0 + γ * u 0 * u 2 + sigmoid b (sigmoidArgX r (u 1))),
        (V₁ / V) * Real.sqrt (u 1 + γ * u 1 * u 2 + sigmoid b (sigmoidArgY r (u 0))),
        Real.sqrt (u 2 * δ_z + α_z)
      ] := by
  simp [kramersMoyalNoiseScale]

/-- Factorization `G * Gᵀ = diag(B)` of the Kramers–Moyal diffusion matrix on nonnegative
concentrations. -/
theorem kramersMoyalNoiseScale_mul_transpose
    {r γ α_z δ_z V V₁ b : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 ≤ δ_z) (hb : 0 < b)
    {nx ny nz : ℤ} (hx : 0 ≤ (nx : ℝ) / V) (hy : 0 ≤ (ny : ℝ) / V)
    (hz : 0 ≤ (nz : ℝ) / V₁) :
    kramersMoyalNoiseScale r γ α_z δ_z V V₁ b ![(nx : ℝ) / V, (ny : ℝ) / V, (nz : ℝ) / V₁] *
      (kramersMoyalNoiseScale r γ α_z δ_z V V₁ b
        ![(nx : ℝ) / V, (ny : ℝ) / V, (nz : ℝ) / V₁]).transpose =
      Matrix.diagonal (kramersMoyalDiffusion r γ α_z δ_z V V₁ b (nx, ny, nz)) := by
  have hx_nonneg : 0 ≤ (nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) +
      sigmoid b (sigmoidArgX r ((ny : ℝ) / V)) := by
    have hs : 0 < sigmoid b (sigmoidArgX r ((ny : ℝ) / V)) := sigmoid_pos hb _
    have h2 : 0 ≤ γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) := mul_nonneg (mul_nonneg hγ hx) hz
    linarith
  have hy_nonneg : 0 ≤ (ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) +
      sigmoid b (sigmoidArgY r ((nx : ℝ) / V)) := by
    have hs : 0 < sigmoid b (sigmoidArgY r ((nx : ℝ) / V)) := sigmoid_pos hb _
    have h2 : 0 ≤ γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) := mul_nonneg (mul_nonneg hγ hy) hz
    linarith
  have hz_nonneg : 0 ≤ ((nz : ℝ) / V₁) * δ_z + α_z := by
    have h1 : 0 ≤ ((nz : ℝ) / V₁) * δ_z := mul_nonneg hz hδ
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [kramersMoyalNoiseScale, kramersMoyalDiffusion, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, transitionRate_x_dec,
      transitionRate_x_inc, transitionRate_y_dec, transitionRate_y_inc, transitionRate_z_dec,
      transitionRate_z_inc] <;>
    norm_num
  · calc (V₁ / V * Real.sqrt ((nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgX r ((ny : ℝ) / V)))) *
        (V₁ / V * Real.sqrt ((nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgX r ((ny : ℝ) / V))))
      _ = (V₁ / V) ^ 2 * (Real.sqrt ((nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgX r ((ny : ℝ) / V))) *
        Real.sqrt ((nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgX r ((ny : ℝ) / V)))) := by ring
      _ = V₁ ^ 2 / V ^ 2 * ((nx : ℝ) / V + γ * ((nx : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgX r ((ny : ℝ) / V))) := by
        rw [Real.mul_self_sqrt hx_nonneg]
        ring
  · calc (V₁ / V * Real.sqrt ((ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgY r ((nx : ℝ) / V)))) *
        (V₁ / V * Real.sqrt ((ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgY r ((nx : ℝ) / V))))
      _ = (V₁ / V) ^ 2 * (Real.sqrt ((ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgY r ((nx : ℝ) / V))) *
        Real.sqrt ((ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgY r ((nx : ℝ) / V)))) := by ring
      _ = V₁ ^ 2 / V ^ 2 * ((ny : ℝ) / V + γ * ((ny : ℝ) / V) * ((nz : ℝ) / V₁) +
          sigmoid b (sigmoidArgY r ((nx : ℝ) / V))) := by
        rw [Real.mul_self_sqrt hy_nonneg]
        ring
  · rw [Real.mul_self_sqrt hz_nonneg]

/-! ### Equilibrium solution and steepness constraint -/

/-- Equilibrium concentration vector `(x^*, y^*, z^*) = (1/2, 1/2, α_z / δ_z)`. -/
def steadyState (α_z δ_z : ℝ) : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, α_z / δ_z]

@[simp]
lemma steadyState_zero (α_z δ_z : ℝ) : steadyState α_z δ_z 0 = 1 / 2 := by
  simp [steadyState]

@[simp]
lemma steadyState_one (α_z δ_z : ℝ) : steadyState α_z δ_z 1 = 1 / 2 := by
  simp [steadyState]

@[simp]
lemma steadyState_two (α_z δ_z : ℝ) : steadyState α_z δ_z 2 = α_z / δ_z := by
  simp [steadyState]

/-- Tuned sigmoid steepness parameter `b = (1 - γ * (α_z / δ_z)) / (1 + γ * (α_z / δ_z))`
ensuring `x^* = y^* = 1/2` is an equilibrium. -/
def steadyStateSteepness (γ α_z δ_z : ℝ) : ℝ :=
  (1 - γ * (α_z / δ_z)) / (1 + γ * (α_z / δ_z))

lemma steadyStateSteepness_def (γ α_z δ_z : ℝ) :
    steadyStateSteepness γ α_z δ_z = (1 - γ * (α_z / δ_z)) / (1 + γ * (α_z / δ_z)) := by
  simp [steadyStateSteepness]

/-- Positivity condition `b > 0 ↔ 1 - γ * (α_z / δ_z) > 0` for nonnegative kinetic rates. -/
theorem steadyStateSteepness_pos_iff {γ α_z δ_z : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α_z)
    (hδ : 0 < δ_z) :
    0 < steadyStateSteepness γ α_z δ_z ↔ 0 < 1 - γ * (α_z / δ_z) := by
  rw [steadyStateSteepness_def]
  have hden : 0 < 1 + γ * (α_z / δ_z) := by positivity
  exact div_pos_iff_of_pos_right hden

/-- At `b = steadyStateSteepness γ α_z δ_z`, `sigmoid b 0 = (1 + γ * (α_z / δ_z)) / 2`. -/
lemma sigmoid_zero_steadyStateSteepness {γ α_z δ_z : ℝ}
    (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    sigmoid (steadyStateSteepness γ α_z δ_z) 0 = (1 + γ * (α_z / δ_z)) / 2 := by
  rw [sigmoid_zero, steadyStateSteepness_def]
  set u := γ * (α_z / δ_z)
  have hu : 1 + u ≠ 0 := hden
  have h1 : 1 + (1 - u) / (1 + u) = 2 / (1 + u) := by
    rw [one_add_div hu]
    ring
  rw [h1, one_div_div]

/-- Derivative of `sigmoid b` at `s = 0` evaluated at `b = steadyStateSteepness γ α_z δ_z`:
`f'(0) = (1 - γ^2 * (α_z / δ_z)^2) / 4`. -/
lemma deriv_sigmoid_zero_steadyStateSteepness {γ α_z δ_z : ℝ}
    (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    steadyStateSteepness γ α_z δ_z / (1 + steadyStateSteepness γ α_z δ_z) ^ 2 =
      (1 - γ ^ 2 * (α_z / δ_z) ^ 2) / 4 := by
  rw [steadyStateSteepness_def]
  set u := γ * (α_z / δ_z)
  have hu : 1 + u ≠ 0 := hden
  have h1 : 1 + (1 - u) / (1 + u) = 2 / (1 + u) := by
    rw [one_add_div hu]
    ring
  rw [h1]
  have hnum : (1 - u) / (1 + u) = (1 - u) * (1 + u)⁻¹ := div_eq_mul_inv _ _
  have hden2 : (2 / (1 + u)) ^ 2 = 4 * ((1 + u)⁻¹) ^ 2 := by ring
  rw [hnum, hden2, div_eq_mul_inv, mul_inv]
  have h2 : ((1 + u)⁻¹ ^ 2)⁻¹ = (1 + u) ^ 2 := by rw [← inv_pow, inv_inv]
  rw [h2]
  calc (1 - u) * (1 + u)⁻¹ * (4⁻¹ * (1 + u) ^ 2)
    _ = ((1 - u ^ 2) / 4) * ((1 + u) * (1 + u)⁻¹) := by ring
    _ = (1 - γ ^ 2 * (α_z / δ_z) ^ 2) / 4 := by
      rw [mul_inv_cancel₀ hu]
      simp only [u]
      ring

/-- The equilibrium `(1/2, 1/2, α_z / δ_z)` is a zero of the deterministic mean-field drift
when `b = steadyStateSteepness γ α_z δ_z`. -/
theorem meanFieldDrift_steadyState_eq_zero {r γ α_z δ_z V V₁ : ℝ}
    (hδ : δ_z ≠ 0) (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    meanFieldDrift r γ α_z δ_z V V₁ (steadyStateSteepness γ α_z δ_z)
      (steadyState α_z δ_z) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, meanFieldDrift_zero, steadyState_one, sigmoidArgX_half,
      sigmoid_zero_steadyStateSteepness hden, steadyState_zero, steadyState_two, Pi.zero_apply]
    ring
  · simp only [Fin.mk_one, meanFieldDrift_one, steadyState_zero, sigmoidArgY_half,
      sigmoid_zero_steadyStateSteepness hden, steadyState_one, steadyState_two, Pi.zero_apply]
    ring
  · simp only [Fin.reduceFinMk, meanFieldDrift_two, steadyState_two, Pi.zero_apply]
    field_simp [hδ]
    ring

end

end Papers.arxiv_2606_19181
