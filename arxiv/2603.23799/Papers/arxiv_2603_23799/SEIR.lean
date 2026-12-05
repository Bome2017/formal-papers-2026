module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nickson Golooba, Woldegebriel Assefa
   Woldegerima, "Resolving gradient pathology in physics-informed epidemiological models",
   arXiv:2603.23799 (v1), https://arxiv.org/abs/2603.23799v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Monotone

/-!
# SEIR Compartmental Dynamics, Discrete Logical Constraints, and PINN Loss Formulation

This module formalizes the susceptible-exposed-infected-removed (SEIR) compartmental ODE system,
its physics-informed residual and mean-squared ODE loss, its ReLU-based discrete logical constraint
penalty, its unified data-physics-logic training objective, and smooth feedforward neural network
trajectory realizations from Golooba and Woldegerima (`arXiv:2603.23799v1`), in Lean with standard
axioms.

## Main declarations

- **SEIR parameters and vector field**: `SEIRParams`, `paperSEIRParams`, `seirField`,
  `sum_seirField_eq_zero`, `seirField_inward`, `lipschitzOnWith_seirField_boxCube`,
  `existsUnique_seir_sol_on_Icc`, `monotoneOn_removed_of_seir_sol`.
- **SEIR differential operator, residual, and physics loss**: `seirDiffOp`,
  `seirDiffOp_apply_zero`, `seirDiffOp_apply_one`, `seirDiffOp_apply_two`,
  `seirDiffOp_apply_three`, `seirResidual`, `seirODELoss`, `seirODELoss_nonneg`,
  `seirODELoss_eq_zero_iff`.
- **Discrete logical constraint penalty**: `seirLogicTerm`, `seirLogicTerm_nonneg`,
  `seirLogicTerm_eq_zero_iff`, `seirLogicLoss`, `seirLogicLoss_nonneg`,
  `seirLogicLoss_eq_zero_of_isEmpty`, `seirLogicLoss_eq_zero_iff`,
  `seirODELoss_and_seirLogicLoss_eq_zero_of_exact`.
- **Observational data losses, total loss, and network trajectories**: `seirDataLoss`,
  `seirInfectedDataLoss`, `seirTotalLoss`, `seirTotalLoss_nonneg`,
  `isMinOn_seirTotalLoss_of_exact`, `annTrajectory`, `contDiff_annTrajectory`,
  `contDiff_annTrajectory_tanh`, `contDiff_annTrajectory_sigmoid`.
- **Non-vacuity and sharpness witnesses**: `exists_paperSEIR_exact_minimizer`,
  `exists_tanh_annTrajectory_smooth`, `exists_pos_seirLogicLoss_of_negative`.

## Source correspondence

From `Final_work.tex` (`arXiv:2603.23799v1`):

- Section 2.1, Eq. (1): `SEIRParams`, `seirField`, `seirDiffOp`, `seirResidual`, `seirODELoss`.
- Section 2.2, Eq. (2): `seirLogicTerm`, `seirLogicLoss`,
  `seirODELoss_and_seirLogicLoss_eq_zero_of_exact`.
- Section 2.3, Eq. (3): `seirDataLoss`, `seirTotalLoss`, `isMinOn_seirTotalLoss_of_exact`,
  `annTrajectory`.
- Section 5: `paperSEIRParams` (`N = 1000`, `β = 1`, `σ = 0.2`, `γ = 0.14`) and
  `seirInfectedDataLoss` (observations on the infected compartment `I = u 2`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_23799

/-! ## SEIR Parameters and Compartmental Vector Field -/

section SEIRVectorField

/-- Epidemiological parameters of the autonomous SEIR compartmental system:
total population `N`, transmission rate `β`, incubation rate `σ`, and recovery rate `γ`. -/
@[ext]
structure SEIRParams where
  /-- Total population size `N`. -/
  N : ℝ
  /-- Transmission rate `β`. -/
  β : ℝ
  /-- Incubation rate `σ`. -/
  σ : ℝ
  /-- Recovery rate `γ`. -/
  γ : ℝ

/-- Benchmark synthetic outbreak parameters from the simulation setup:
`N = 1000`, `β = 1`, `σ = 0.2`, `γ = 0.14`. -/
def paperSEIRParams : SEIRParams := ⟨1000, 1, 0.2, 0.14⟩

lemma paperSEIRParams_def : paperSEIRParams = ⟨1000, 1, 0.2, 0.14⟩ := rfl
@[simp, grind =] lemma paperSEIRParams_N : paperSEIRParams.N = 1000 := rfl
@[simp, grind =] lemma paperSEIRParams_β : paperSEIRParams.β = 1 := rfl
@[simp, grind =] lemma paperSEIRParams_σ : paperSEIRParams.σ = 0.2 := rfl
@[simp, grind =] lemma paperSEIRParams_γ : paperSEIRParams.γ = 0.14 := rfl

/-- Positivity and nonnegativity verification for `paperSEIRParams`. -/
theorem paperSEIRParams_pos :
    0 < paperSEIRParams.N ∧ 0 ≤ paperSEIRParams.β ∧
    0 ≤ paperSEIRParams.σ ∧ 0 ≤ paperSEIRParams.γ := by
  simp only [paperSEIRParams_N, paperSEIRParams_β, paperSEIRParams_σ, paperSEIRParams_γ]
  norm_num

/-- Autonomous SEIR compartmental vector field on `EuclideanSpace ℝ (Fin 4)`, with coordinates
`0 ↦ S` (susceptible), `1 ↦ E` (exposed), `2 ↦ I` (infected), `3 ↦ R` (removed). -/
noncomputable def seirField (p : SEIRParams) (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![-p.β * u 0 * u 2 / p.N,
      p.β * u 0 * u 2 / p.N - p.σ * u 1,
      p.σ * u 1 - p.γ * u 2,
      p.γ * u 2]

/-- Defining equality for `seirField`. -/
lemma seirField_def (p : SEIRParams) (u : EuclideanSpace ℝ (Fin 4)) :
    seirField p u = WithLp.toLp 2
      ![-p.β * u 0 * u 2 / p.N,
        p.β * u 0 * u 2 / p.N - p.σ * u 1,
        p.σ * u 1 - p.γ * u 2,
        p.γ * u 2] := rfl

/-- Susceptible (`S`, coordinate `0`) drift of `seirField`. -/
@[simp, grind =]
lemma seirField_apply_zero (p : SEIRParams) (u : EuclideanSpace ℝ (Fin 4)) :
    seirField p u 0 = -p.β * u 0 * u 2 / p.N := rfl

/-- Exposed (`E`, coordinate `1`) drift of `seirField`. -/
@[simp, grind =]
lemma seirField_apply_one (p : SEIRParams) (u : EuclideanSpace ℝ (Fin 4)) :
    seirField p u 1 = p.β * u 0 * u 2 / p.N - p.σ * u 1 := rfl

/-- Infected (`I`, coordinate `2`) drift of `seirField`. -/
@[simp, grind =]
lemma seirField_apply_two (p : SEIRParams) (u : EuclideanSpace ℝ (Fin 4)) :
    seirField p u 2 = p.σ * u 1 - p.γ * u 2 := rfl

/-- Removed (`R`, coordinate `3`) drift of `seirField`. -/
@[simp, grind =]
lemma seirField_apply_three (p : SEIRParams) (u : EuclideanSpace ℝ (Fin 4)) :
    seirField p u 3 = p.γ * u 2 := rfl

/-- Total-mass conservation: the coordinates of `seirField p u` sum to zero everywhere. -/
theorem sum_seirField_eq_zero (p : SEIRParams) (u : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, seirField p u i = 0 := by
  rw [Fin.sum_univ_four]
  simp only [seirField_apply_zero, seirField_apply_one, seirField_apply_two,
    seirField_apply_three]
  ring

/-- Inward-pointing (Metzler / essentially nonnegative) boundary condition on
`ODE.nonnegOrthant (Fin 4)`: whenever `0 < p.N`, `0 ≤ p.β, p.σ, p.γ`,
`u ∈ ODE.nonnegOrthant (Fin 4)`, and `u i = 0`, we have `0 ≤ seirField p u i`. -/
theorem seirField_inward {p : SEIRParams} (hN : 0 < p.N) (hβ : 0 ≤ p.β)
    (hσ : 0 ≤ p.σ) (hγ : 0 ≤ p.γ) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ ODE.nonnegOrthant (Fin 4)) (i : Fin 4) (hi : u i = 0) :
    0 ≤ seirField p u i := by
  fin_cases i
  · change 0 ≤ -p.β * u 0 * u 2 / p.N
    have hu0 : u 0 = 0 := hi
    rw [hu0, mul_zero, zero_mul, zero_div]
  · change 0 ≤ p.β * u 0 * u 2 / p.N - p.σ * u 1
    have hu1 : u 1 = 0 := hi
    rw [hu1, mul_zero, sub_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hβ (hu 0)) (hu 2)) hN.le
  · change 0 ≤ p.σ * u 1 - p.γ * u 2
    have hu2 : u 2 = 0 := hi
    rw [hu2, mul_zero, sub_zero]
    exact mul_nonneg hσ (hu 1)
  · change 0 ≤ p.γ * u 2
    exact mul_nonneg hγ (hu 2)

private lemma seir_norm_sq_bound {β σ γ d0 d1 d2 d3 dq : ℝ}
    (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ)
    (hdq : |dq| ≤ β * (|d0| + |d2|)) :
    dq ^ 2 + (dq - σ * d1) ^ 2 + (σ * d1 - γ * d2) ^ 2 + (γ * d2) ^ 2 ≤
      (3 * β + 2 * σ + 2 * γ) ^ 2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) := by
  have hdq_sq : dq ^ 2 ≤ 2 * β ^ 2 * (d0 ^ 2 + d2 ^ 2) := by
    have hsq1 : dq ^ 2 ≤ β ^ 2 * (|d0| + |d2|) ^ 2 := by
      rw [← sq_abs dq, ← mul_pow]
      exact sq_le_sq' (by linarith [abs_nonneg dq]) hdq
    have hsq2 : (|d0| + |d2|) ^ 2 ≤ 2 * (d0 ^ 2 + d2 ^ 2) := by
      have hsub : 0 ≤ (|d0| - |d2|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at hsub
      rw [add_sq, sq_abs, sq_abs]
      linarith
    calc dq ^ 2
      _ ≤ β ^ 2 * (|d0| + |d2|) ^ 2 := hsq1
      _ ≤ β ^ 2 * (2 * (d0 ^ 2 + d2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq2 (sq_nonneg β)
      _ = 2 * β ^ 2 * (d0 ^ 2 + d2 ^ 2) := by ring
  have h1_sq : (dq - σ * d1) ^ 2 ≤ 2 * dq ^ 2 + 2 * σ ^ 2 * d1 ^ 2 := by
    have hpos : 0 ≤ (dq + σ * d1) ^ 2 := sq_nonneg _
    linarith [show (dq - σ * d1) ^ 2 + (dq + σ * d1) ^ 2 =
      2 * dq ^ 2 + 2 * σ ^ 2 * d1 ^ 2 by ring]
  have h2_sq : (σ * d1 - γ * d2) ^ 2 ≤ 2 * σ ^ 2 * d1 ^ 2 + 2 * γ ^ 2 * d2 ^ 2 := by
    have hpos : 0 ≤ (σ * d1 + γ * d2) ^ 2 := sq_nonneg _
    linarith [show (σ * d1 - γ * d2) ^ 2 + (σ * d1 + γ * d2) ^ 2 =
      2 * σ ^ 2 * d1 ^ 2 + 2 * γ ^ 2 * d2 ^ 2 by ring]
  set L : ℝ := 3 * β + 2 * σ + 2 * γ
  have hcross : 0 ≤ 12 * β * σ + 12 * β * γ + 8 * σ * γ := by positivity
  have hc0 : 6 * β ^ 2 ≤ L ^ 2 := by
    have hsq : 0 ≤ 3 * β ^ 2 + 4 * σ ^ 2 + 4 * γ ^ 2 := by positivity
    linarith [show L ^ 2 =
      9 * β ^ 2 + 4 * σ ^ 2 + 4 * γ ^ 2 + (12 * β * σ + 12 * β * γ + 8 * σ * γ) by
        dsimp [L]; ring]
  have hc1 : 4 * σ ^ 2 ≤ L ^ 2 := by
    have hsq : 0 ≤ 9 * β ^ 2 + 4 * γ ^ 2 := by positivity
    linarith [show L ^ 2 =
      9 * β ^ 2 + 4 * σ ^ 2 + 4 * γ ^ 2 + (12 * β * σ + 12 * β * γ + 8 * σ * γ) by
        dsimp [L]; ring]
  have hc2 : 6 * β ^ 2 + 3 * γ ^ 2 ≤ L ^ 2 := by
    have hsq : 0 ≤ 3 * β ^ 2 + 4 * σ ^ 2 + γ ^ 2 := by positivity
    linarith [show L ^ 2 =
      9 * β ^ 2 + 4 * σ ^ 2 + 4 * γ ^ 2 + (12 * β * σ + 12 * β * γ + 8 * σ * γ) by
        dsimp [L]; ring]
  have hm0 : 6 * β ^ 2 * d0 ^ 2 ≤ L ^ 2 * d0 ^ 2 :=
    mul_le_mul_of_nonneg_right hc0 (sq_nonneg d0)
  have hm1 : 4 * σ ^ 2 * d1 ^ 2 ≤ L ^ 2 * d1 ^ 2 :=
    mul_le_mul_of_nonneg_right hc1 (sq_nonneg d1)
  have hm2 : (6 * β ^ 2 + 3 * γ ^ 2) * d2 ^ 2 ≤ L ^ 2 * d2 ^ 2 :=
    mul_le_mul_of_nonneg_right hc2 (sq_nonneg d2)
  have hm3 : 0 ≤ L ^ 2 * d3 ^ 2 := mul_nonneg (sq_nonneg L) (sq_nonneg d3)
  have hsum : dq ^ 2 + (dq - σ * d1) ^ 2 + (σ * d1 - γ * d2) ^ 2 + (γ * d2) ^ 2 ≤
      6 * β ^ 2 * d0 ^ 2 + 4 * σ ^ 2 * d1 ^ 2 + (6 * β ^ 2 + 3 * γ ^ 2) * d2 ^ 2 := by
    linarith
  linarith [show L ^ 2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) =
    L ^ 2 * d0 ^ 2 + L ^ 2 * d1 ^ 2 + L ^ 2 * d2 ^ 2 + L ^ 2 * d3 ^ 2 by ring]

/-- Local Lipschitz continuity of `seirField p` on the closed hypercube `ODE.boxCube (Fin 4) 0 p.N`
with explicit Lipschitz constant `3 * p.β + 2 * p.σ + 2 * p.γ` whenever `0 < p.N` and
`0 ≤ p.β, p.σ, p.γ`. -/
theorem lipschitzOnWith_seirField_boxCube {p : SEIRParams} (hN : 0 < p.N) (hβ : 0 ≤ p.β)
    (hσ : 0 ≤ p.σ) (hγ : 0 ≤ p.γ) :
    LipschitzOnWith ⟨3 * p.β + 2 * p.σ + 2 * p.γ, by positivity⟩
      (seirField p) (ODE.boxCube (Fin 4) 0 p.N) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  have hL : 0 ≤ 3 * p.β + 2 * p.σ + 2 * p.γ := by positivity
  rw [dist_eq_norm, dist_eq_norm]
  change ‖seirField p u - seirField p v‖ ≤ (3 * p.β + 2 * p.σ + 2 * p.γ) * ‖u - v‖
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [PiLp.sub_apply, seirField_apply_zero, seirField_apply_one,
    seirField_apply_two, seirField_apply_three]
  set d0 := u 0 - v 0
  set d1 := u 1 - v 1
  set d2 := u 2 - v 2
  set d3 := u 3 - v 3
  set dq := p.β * u 0 * u 2 / p.N - p.β * v 0 * v 2 / p.N
  have hdq_eq : dq = (p.β / p.N) * (d0 * u 2 + v 0 * d2) := by
    dsimp [dq, d0, d2]; ring
  have hprod_abs : |d0 * u 2 + v 0 * d2| ≤ p.N * (|d0| + |d2|) := by
    have hu2 : |u 2| = u 2 := abs_of_nonneg (hu 2).1
    have hv0 : |v 0| = v 0 := abs_of_nonneg (hv 0).1
    calc |d0 * u 2 + v 0 * d2|
      _ ≤ |d0 * u 2| + |v 0 * d2| := abs_add_le _ _
      _ = |d0| * u 2 + v 0 * |d2| := by rw [abs_mul, abs_mul, hu2, hv0]
      _ ≤ |d0| * p.N + p.N * |d2| :=
          add_le_add (mul_le_mul_of_nonneg_left (hu 2).2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hv 0).2 (abs_nonneg _))
      _ = p.N * (|d0| + |d2|) := by ring
  have hdq_abs : |dq| ≤ p.β * (|d0| + |d2|) := by
    rw [hdq_eq, abs_mul, abs_of_nonneg (div_nonneg hβ hN.le)]
    calc (p.β / p.N) * |d0 * u 2 + v 0 * d2|
      _ ≤ (p.β / p.N) * (p.N * (|d0| + |d2|)) :=
          mul_le_mul_of_nonneg_left hprod_abs (div_nonneg hβ hN.le)
      _ = p.β * (|d0| + |d2|) := by field_simp [hN.ne']
  have hdiff0 : (-p.β * u 0 * u 2 / p.N - -p.β * v 0 * v 2 / p.N) = -dq := by
    dsimp [dq]; ring
  have hdiff1 : (p.β * u 0 * u 2 / p.N - p.σ * u 1 - (p.β * v 0 * v 2 / p.N - p.σ * v 1)) =
      dq - p.σ * d1 := by dsimp [dq, d1]; ring
  have hdiff2 : (p.σ * u 1 - p.γ * u 2 - (p.σ * v 1 - p.γ * v 2)) =
      p.σ * d1 - p.γ * d2 := by dsimp [d1, d2]; ring
  have hdiff3 : (p.γ * u 2 - p.γ * v 2) = p.γ * d2 := by dsimp [d2]; ring
  rw [hdiff0, hdiff1, hdiff2, hdiff3, neg_sq]
  exact seir_norm_sq_bound hβ hσ hγ hdq_abs

/-- Global existence, uniqueness, and simplex invariance on `Icc a b` for the SEIR ODE:
for any `a ≤ b`, positive population `0 < p.N`, nonnegative rates `0 ≤ p.β, p.σ, p.γ`, and initial
state `u₀ ∈ ODE.massSimplex (Fin 4) p.N`, there exists a unique continuous trajectory on `Icc a b`
starting at `u₀`, remaining in `ODE.massSimplex (Fin 4) p.N`, and solving `u' = seirField p (u t)`
on `Icc a b` (and `Ioo a b`). -/
theorem existsUnique_seir_sol_on_Icc {p : SEIRParams} {a b : ℝ} (hab : a ≤ b)
    (hN : 0 < p.N) (hβ : 0 ≤ p.β) (hσ : 0 ≤ p.σ) (hγ : 0 ≤ p.γ)
    {u₀ : EuclideanSpace ℝ (Fin 4)} (hu₀ : u₀ ∈ ODE.massSimplex (Fin 4) p.N) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 4),
      ContinuousOn u (Icc a b) ∧ u a = u₀ ∧
      (∀ t ∈ Icc a b, u t ∈ ODE.massSimplex (Fin 4) p.N) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt u (seirField p (u t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt u (seirField p (u t)) t) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn v (Icc a b) → v a = u₀ →
        (∀ t ∈ Ioo a b, v t ∈ ODE.boxCube (Fin 4) 0 p.N) →
        (∀ t ∈ Ioo a b, HasDerivAt v (seirField p (v t)) t) → EqOn v u (Icc a b) :=
  ODE.existsUnique_simplex_sol_on_Icc hab hN.le hu₀ (fun _ _ ↦ continuousOn_const)
    (fun _ _ ↦ lipschitzOnWith_seirField_boxCube hN hβ hσ hγ)
    (fun _ _ x _ ↦ sum_seirField_eq_zero p x)
    (fun _ _ _ hx i hi ↦ seirField_inward hN hβ hσ hγ (fun j ↦ (hx j).1) i hi)

/-- Monotonicity of the Removed compartment `R(t) = u t 3` along any nonnegative SEIR
trajectory on `Icc a b` when `0 ≤ p.γ`. -/
theorem monotoneOn_removed_of_seir_sol {p : SEIRParams} {a b : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : 0 ≤ p.γ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_I_nonneg : ∀ t ∈ Icc a b, 0 ≤ u t 2)
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (seirField p (u t)) t) :
    MonotoneOn (fun t ↦ u t 3) (Icc a b) := by
  have hR_cont : ContinuousOn (fun t ↦ u t 3) (Icc a b) :=
    (EuclideanSpace.proj (3 : Fin 4)).continuous.comp_continuousOn hu_cont
  have hR_deriv : ∀ t ∈ interior (Icc a b),
      HasDerivWithinAt (fun s ↦ u s 3) (seirField p (u t) 3) (interior (Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun s ↦ u s 3) (seirField p (u t) 3) t := by
      change HasDerivAt (EuclideanSpace.proj (3 : Fin 4) ∘ u)
        (EuclideanSpace.proj (3 : Fin 4) (seirField p (u t))) t
      exact (EuclideanSpace.proj (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)
    exact hd.hasDerivWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hR_cont hR_deriv fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [seirField_apply_three]
  exact mul_nonneg hγ (hu_I_nonneg t (Ioo_subset_Icc_self ht))

end SEIRVectorField

/-! ## SEIR ODE Residual and Physics Loss -/

section PhysicsLoss

/-- SEIR differential operator `D u t = u'(t) - seirField p (u t)`. -/
noncomputable def seirDiffOp (p : SEIRParams) (u : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  deriv u t - seirField p (u t)

/-- Defining equality for `seirDiffOp`. -/
lemma seirDiffOp_def (p : SEIRParams) (u : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    seirDiffOp p u t = deriv u t - seirField p (u t) := rfl

private lemma deriv_coord_eq {u : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (i : Fin 4) :
    (deriv u t) i = deriv (fun s ↦ u s i) t := by
  have hd : HasDerivAt (fun s ↦ u s i) ((deriv u t) i) t := by
    change HasDerivAt (EuclideanSpace.proj i ∘ u) (EuclideanSpace.proj i (deriv u t)) t
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  exact hd.deriv.symm

/-- Susceptible residual component `S'(t) + β * S(t) * I(t) / N` of `seirDiffOp` when `u` is
differentiable at `t`. -/
theorem seirDiffOp_apply_zero (p : SEIRParams) {u : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    seirDiffOp p u t 0 = deriv (fun s ↦ u s 0) t + p.β * u t 0 * u t 2 / p.N := by
  rw [seirDiffOp_def, PiLp.sub_apply, deriv_coord_eq hu 0, seirField_apply_zero]
  ring

/-- Exposed residual component `E'(t) - β * S(t) * I(t) / N + σ * E(t)` of `seirDiffOp` when `u`
is differentiable at `t`. -/
theorem seirDiffOp_apply_one (p : SEIRParams) {u : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    seirDiffOp p u t 1 = deriv (fun s ↦ u s 1) t - p.β * u t 0 * u t 2 / p.N + p.σ * u t 1 := by
  rw [seirDiffOp_def, PiLp.sub_apply, deriv_coord_eq hu 1, seirField_apply_one]
  ring

/-- Infected residual component `I'(t) - σ * E(t) + γ * I(t)` of `seirDiffOp` when `u` is
differentiable at `t`. -/
theorem seirDiffOp_apply_two (p : SEIRParams) {u : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    seirDiffOp p u t 2 = deriv (fun s ↦ u s 2) t - p.σ * u t 1 + p.γ * u t 2 := by
  rw [seirDiffOp_def, PiLp.sub_apply, deriv_coord_eq hu 2, seirField_apply_two]
  ring

/-- Removed residual component `R'(t) - γ * I(t)` of `seirDiffOp` when `u` is differentiable at
`t`. -/
theorem seirDiffOp_apply_three (p : SEIRParams) {u : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    seirDiffOp p u t 3 = deriv (fun s ↦ u s 3) t - p.γ * u t 2 := by
  rw [seirDiffOp_def, PiLp.sub_apply, deriv_coord_eq hu 3, seirField_apply_three]

/-- Pointwise SEIR physics residual vector `F(u, t) = u'(t) - seirField p (u t)`. -/
noncomputable def seirResidual (p : SEIRParams) :
    (ℝ → EuclideanSpace ℝ (Fin 4)) → ℝ → EuclideanSpace ℝ (Fin 4) :=
  NeuralNetwork.physicsResidual (seirDiffOp p) (fun _ ↦ 0)

/-- Defining equality for `seirResidual`. -/
lemma seirResidual_def (p : SEIRParams) :
    seirResidual p = NeuralNetwork.physicsResidual (seirDiffOp p) (fun _ ↦ 0) := rfl

/-- Pointwise evaluation of `seirResidual` equals `seirDiffOp`. -/
@[simp, grind =]
lemma seirResidual_apply (p : SEIRParams) (u : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    seirResidual p u t = seirDiffOp p u t := by
  simp [seirResidual_def]

/-- Mean-squared SEIR ODE collocation loss `(∑ i, ‖F(u, pts i)‖ ^ 2) / |ι_p|`.
On an empty grid (`IsEmpty ι_p`), real division totalizes this loss to `0`. -/
noncomputable def seirODELoss (p : SEIRParams) {ι_p : Type*} [Fintype ι_p]
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  NeuralNetwork.physicsLoss (seirDiffOp p) (fun _ ↦ 0) pts u

/-- Defining equality for `seirODELoss`. -/
lemma seirODELoss_def (p : SEIRParams) {ι_p : Type*} [Fintype ι_p]
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirODELoss p pts u = NeuralNetwork.physicsLoss (seirDiffOp p) (fun _ ↦ 0) pts u := rfl

/-- Coordinatewise squared-residual expansion of `seirODELoss`. -/
theorem seirODELoss_eq_sum (p : SEIRParams) {ι_p : Type*} [Fintype ι_p]
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirODELoss p pts u =
      (∑ i : ι_p, ∑ j : Fin 4, (seirDiffOp p u (pts i) j) ^ 2) / (Fintype.card ι_p : ℝ) := by
  rw [seirODELoss_def, NeuralNetwork.physicsLoss_euclideanSpace_eq]
  simp only [PiLp.zero_apply, sub_zero]

/-- `seirODELoss` is always nonnegative. -/
theorem seirODELoss_nonneg (p : SEIRParams) {ι_p : Type*} [Fintype ι_p]
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) : 0 ≤ seirODELoss p pts u :=
  NeuralNetwork.physicsLoss_nonneg _ _ pts u

/-- Totalized-division behavior on an empty collocation grid. -/
theorem seirODELoss_eq_zero_of_isEmpty (p : SEIRParams) {ι_p : Type*} [Fintype ι_p]
    [IsEmpty ι_p] (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirODELoss p pts u = 0 :=
  NeuralNetwork.physicsLoss_eq_zero_of_isEmpty _ _ pts u

/-- On a nonempty finite collocation grid, `seirODELoss` vanishes iff
`u'(pts i) = seirField p (u (pts i))` at every collocation point `pts i`. -/
theorem seirODELoss_eq_zero_iff (p : SEIRParams) {ι_p : Type*} [Fintype ι_p] [Nonempty ι_p]
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirODELoss p pts u = 0 ↔ ∀ i, deriv u (pts i) = seirField p (u (pts i)) := by
  rw [seirODELoss_def, NeuralNetwork.physicsLoss_eq_zero_iff]
  simp only [seirDiffOp_def, sub_eq_zero]

end PhysicsLoss

/-! ## Discrete Logical Constraint Penalty -/

section LogicLoss

/-- Pointwise discrete logical constraint penalty at time `t` with step `δ`:
`∑ k : Fin 4, relu (-u t k) + relu (u t 3 - u (t + δ) 3)`. -/
noncomputable def seirLogicTerm (δ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) : ℝ :=
  (∑ k : Fin 4, NeuralNetwork.relu (-(u t k))) + NeuralNetwork.relu (u t 3 - u (t + δ) 3)

/-- Defining equality for `seirLogicTerm`. -/
lemma seirLogicTerm_def (δ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    seirLogicTerm δ u t =
      (∑ k : Fin 4, NeuralNetwork.relu (-(u t k))) +
        NeuralNetwork.relu (u t 3 - u (t + δ) 3) := rfl

/-- `seirLogicTerm` is always nonnegative. -/
theorem seirLogicTerm_nonneg (δ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    0 ≤ seirLogicTerm δ u t :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ NeuralNetwork.relu_nonneg _)
    (NeuralNetwork.relu_nonneg _)

/-- `seirLogicTerm δ u t` vanishes iff all four compartments at `t` are nonnegative and the
Removed compartment is nondecreasing over the step `[t, t + δ]`. -/
theorem seirLogicTerm_eq_zero_iff (δ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    seirLogicTerm δ u t = 0 ↔ (∀ k : Fin 4, 0 ≤ u t k) ∧ u t 3 ≤ u (t + δ) 3 := by
  rw [seirLogicTerm_def,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ NeuralNetwork.relu_nonneg _)
      (NeuralNetwork.relu_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ NeuralNetwork.relu_nonneg _]
  simp only [Finset.mem_univ, forall_const, NeuralNetwork.relu_def, max_eq_right_iff,
    neg_nonpos, sub_nonpos]

/-- Mean discrete logical constraint penalty over a finite collocation grid `pts : ι_p → ℝ`.
On an empty grid (`IsEmpty ι_p`), real division totalizes this loss to `0`. -/
noncomputable def seirLogicLoss {ι_p : Type*} [Fintype ι_p]
    (δ : ℝ) (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∑ i : ι_p, seirLogicTerm δ u (pts i)) / (Fintype.card ι_p : ℝ)

/-- Defining equality for `seirLogicLoss`. -/
lemma seirLogicLoss_def {ι_p : Type*} [Fintype ι_p]
    (δ : ℝ) (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirLogicLoss δ pts u =
      (∑ i : ι_p, seirLogicTerm δ u (pts i)) / (Fintype.card ι_p : ℝ) := rfl

/-- `seirLogicLoss` is always nonnegative. -/
theorem seirLogicLoss_nonneg {ι_p : Type*} [Fintype ι_p]
    (δ : ℝ) (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    0 ≤ seirLogicLoss δ pts u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ seirLogicTerm_nonneg δ u _) (Nat.cast_nonneg _)

/-- Totalized-division behavior on an empty collocation grid. -/
theorem seirLogicLoss_eq_zero_of_isEmpty {ι_p : Type*} [Fintype ι_p] [IsEmpty ι_p]
    (δ : ℝ) (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirLogicLoss δ pts u = 0 := by
  simp [seirLogicLoss_def]

/-- On a nonempty finite collocation grid, `seirLogicLoss` vanishes iff every collocation point
satisfies compartment nonnegativity and nondecreasing Removed counts over step `δ`. -/
theorem seirLogicLoss_eq_zero_iff {ι_p : Type*} [Fintype ι_p] [Nonempty ι_p]
    (δ : ℝ) (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirLogicLoss δ pts u = 0 ↔
      ∀ i, (∀ k : Fin 4, 0 ≤ u (pts i) k) ∧ u (pts i) 3 ≤ u (pts i + δ) 3 := by
  have hcard : (Fintype.card ι_p : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [seirLogicLoss_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ seirLogicTerm_nonneg δ u _]
  simp only [Finset.mem_univ, forall_const, seirLogicTerm_eq_zero_iff]

/-- Every exact SEIR trajectory on `Icc a b` remaining in `ODE.massSimplex (Fin 4) p.N` with
`0 ≤ p.γ` and `0 ≤ δ` achieves zero ODE loss and zero discrete logical loss whenever all
collocation points and shifted points lie in `Ioo a b`. -/
theorem seirODELoss_and_seirLogicLoss_eq_zero_of_exact {p : SEIRParams} {a b δ : ℝ}
    {ι_p : Type*} [Fintype ι_p] (pts : ι_p → ℝ) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : 0 ≤ p.γ) (hδ : 0 ≤ δ) (hu_cont : ContinuousOn u (Icc a b))
    (hu_simplex : ∀ t ∈ Icc a b, u t ∈ ODE.massSimplex (Fin 4) p.N)
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (seirField p (u t)) t)
    (hpts : ∀ i, pts i ∈ Ioo a b) (hpts_shift : ∀ i, pts i + δ ∈ Ioo a b) :
    seirODELoss p pts u = 0 ∧ seirLogicLoss δ pts u = 0 := by
  have hode : seirODELoss p pts u = 0 := by
    refine NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts fun i ↦ ?_
    rw [seirDiffOp_def, (hu_deriv (pts i) (hpts i)).deriv, sub_self]
  have hmono : MonotoneOn (fun t ↦ u t 3) (Icc a b) :=
    monotoneOn_removed_of_seir_sol hγ hu_cont (fun t ht ↦ (hu_simplex t ht).1 2) hu_deriv
  have hlogic : seirLogicLoss δ pts u = 0 := by
    rw [seirLogicLoss_def]
    have hterm : ∀ i : ι_p, seirLogicTerm δ u (pts i) = 0 := fun i ↦ by
      rw [seirLogicTerm_eq_zero_iff]
      refine ⟨(hu_simplex (pts i) (Ioo_subset_Icc_self (hpts i))).1, ?_⟩
      exact hmono (Ioo_subset_Icc_self (hpts i)) (Ioo_subset_Icc_self (hpts_shift i))
        (le_add_of_nonneg_right hδ)
    simp [hterm]
  exact ⟨hode, hlogic⟩

end LogicLoss

/-! ## Data Loss, Unified Total Loss, and Neural Network Realizations -/

section TotalLossAndANN

/-- Mean-squared full-state observational data loss over observations `(obs_t, obs_u)`.
On an empty observation index set (`IsEmpty ι_d`), real division totalizes this loss to `0`. -/
noncomputable def seirDataLoss {ι_d : Type*} [Fintype ι_d]
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4))
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  NeuralNetwork.dataLoss obs_t obs_u u

/-- Defining equality for `seirDataLoss`. -/
lemma seirDataLoss_def {ι_d : Type*} [Fintype ι_d]
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4))
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirDataLoss obs_t obs_u u = NeuralNetwork.dataLoss obs_t obs_u u := rfl

/-- `seirDataLoss` is always nonnegative. -/
theorem seirDataLoss_nonneg {ι_d : Type*} [Fintype ι_d]
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4))
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) : 0 ≤ seirDataLoss obs_t obs_u u :=
  NeuralNetwork.dataLoss_nonneg obs_t obs_u u

/-- On a nonempty finite observation set, `seirDataLoss` vanishes iff `u` matches every
observation `obs_u i` at `obs_t i`. -/
theorem seirDataLoss_eq_zero_iff {ι_d : Type*} [Fintype ι_d] [Nonempty ι_d]
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4))
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirDataLoss obs_t obs_u u = 0 ↔ ∀ i, u (obs_t i) = obs_u i :=
  NeuralNetwork.dataLoss_eq_zero_iff obs_t obs_u u

/-- Mean-squared infected-compartment data loss matching scalar infection observations `obs_I`
against the infected component `I(t) = u t 2`.
On an empty observation index set (`IsEmpty ι_d`), real division totalizes this loss to `0`. -/
noncomputable def seirInfectedDataLoss {ι_d : Type*} [Fintype ι_d]
    (obs_t : ι_d → ℝ) (obs_I : ι_d → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  NeuralNetwork.dataLoss obs_t obs_I (fun t ↦ u t 2)

/-- Defining equality for `seirInfectedDataLoss`. -/
lemma seirInfectedDataLoss_def {ι_d : Type*} [Fintype ι_d]
    (obs_t : ι_d → ℝ) (obs_I : ι_d → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirInfectedDataLoss obs_t obs_I u =
      NeuralNetwork.dataLoss obs_t obs_I (fun t ↦ u t 2) := rfl

/-- `seirInfectedDataLoss` is always nonnegative. -/
theorem seirInfectedDataLoss_nonneg {ι_d : Type*} [Fintype ι_d]
    (obs_t : ι_d → ℝ) (obs_I : ι_d → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    0 ≤ seirInfectedDataLoss obs_t obs_I u :=
  NeuralNetwork.dataLoss_nonneg obs_t obs_I (fun t ↦ u t 2)

/-- On a nonempty finite observation set, `seirInfectedDataLoss` vanishes iff `u (obs_t i) 2`
equals `obs_I i` at every observation index. -/
theorem seirInfectedDataLoss_eq_zero_iff {ι_d : Type*} [Fintype ι_d] [Nonempty ι_d]
    (obs_t : ι_d → ℝ) (obs_I : ι_d → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirInfectedDataLoss obs_t obs_I u = 0 ↔ ∀ i, u (obs_t i) 2 = obs_I i :=
  NeuralNetwork.dataLoss_eq_zero_iff obs_t obs_I (fun t ↦ u t 2)

/-- Unified SEIR physics-informed total loss combining observational data fidelity, ODE residual
penalty (`lamPhy`), and discrete logical constraint penalty (`lamLogic`). -/
noncomputable def seirTotalLoss (p : SEIRParams) (lamPhy lamLogic δ : ℝ)
    {ι_d ι_p : Type*} [Fintype ι_d] [Fintype ι_p]
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4))
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  seirDataLoss obs_t obs_u u + lamPhy * seirODELoss p pts u + lamLogic * seirLogicLoss δ pts u

/-- Defining equality for `seirTotalLoss`. -/
lemma seirTotalLoss_def (p : SEIRParams) (lamPhy lamLogic δ : ℝ)
    {ι_d ι_p : Type*} [Fintype ι_d] [Fintype ι_p]
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4))
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    seirTotalLoss p lamPhy lamLogic δ obs_t obs_u pts u =
      seirDataLoss obs_t obs_u u + lamPhy * seirODELoss p pts u +
        lamLogic * seirLogicLoss δ pts u := rfl

/-- `seirTotalLoss` is always nonnegative when `0 ≤ lamPhy` and `0 ≤ lamLogic`. -/
theorem seirTotalLoss_nonneg (p : SEIRParams) {lamPhy lamLogic : ℝ}
    (hphy : 0 ≤ lamPhy) (hlogic : 0 ≤ lamLogic) (δ : ℝ)
    {ι_d ι_p : Type*} [Fintype ι_d] [Fintype ι_p]
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4))
    (pts : ι_p → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    0 ≤ seirTotalLoss p lamPhy lamLogic δ obs_t obs_u pts u :=
  add_nonneg
    (add_nonneg (seirDataLoss_nonneg obs_t obs_u u)
      (mul_nonneg hphy (seirODELoss_nonneg p pts u)))
    (mul_nonneg hlogic (seirLogicLoss_nonneg δ pts u))

/-- Global optimality of exact SEIR trajectories for `seirTotalLoss`: when `0 ≤ lamPhy`,
`0 ≤ lamLogic`, `0 ≤ p.γ`, and `0 ≤ δ`, any exact SEIR solution `u` on `Icc a b` staying in
`ODE.massSimplex (Fin 4) p.N` and matching all clean observations `(obs_t, obs_u)` is a global
minimizer (`IsMinOn ... Set.univ`) of `seirTotalLoss` whenever `pts i, pts i + δ ∈ Ioo a b`. -/
theorem isMinOn_seirTotalLoss_of_exact {p : SEIRParams} {lamPhy lamLogic a b δ : ℝ}
    {ι_d ι_p : Type*} [Fintype ι_d] [Fintype ι_p]
    (hphy : 0 ≤ lamPhy) (hlogic : 0 ≤ lamLogic) (hγ : 0 ≤ p.γ) (hδ : 0 ≤ δ)
    (obs_t : ι_d → ℝ) (obs_u : ι_d → EuclideanSpace ℝ (Fin 4)) (pts : ι_p → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} (hu_cont : ContinuousOn u (Icc a b))
    (hu_simplex : ∀ t ∈ Icc a b, u t ∈ ODE.massSimplex (Fin 4) p.N)
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (seirField p (u t)) t)
    (hpts : ∀ i, pts i ∈ Ioo a b) (hpts_shift : ∀ i, pts i + δ ∈ Ioo a b)
    (hdata : ∀ i, u (obs_t i) = obs_u i) :
    IsMinOn (seirTotalLoss p lamPhy lamLogic δ obs_t obs_u pts) Set.univ u := by
  intro v _
  obtain ⟨hode, hlog⟩ := seirODELoss_and_seirLogicLoss_eq_zero_of_exact pts hγ hδ hu_cont
    hu_simplex hu_deriv hpts hpts_shift
  have hd : seirDataLoss obs_t obs_u u = 0 :=
    NeuralNetwork.dataLoss_eq_zero_of_exact obs_t obs_u hdata
  have hu0 : seirTotalLoss p lamPhy lamLogic δ obs_t obs_u pts u = 0 := by
    rw [seirTotalLoss_def, hd, hode, hlog, mul_zero, mul_zero, add_zero, add_zero]
  rw [hu0]
  exact seirTotalLoss_nonneg p hphy hlogic δ obs_t obs_u pts v

/-- Four-compartment neural network trajectory `t ↦ u_θ(t) ∈ EuclideanSpace ℝ (Fin 4)` realized
by a feedforward network `Φ : NeuralNetwork.ANN` with input dimension `1`, output dimension `4`,
and scalar activation `a`. -/
noncomputable def annTrajectory (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 4) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Φ.realizeAt a hin hout (fun _ ↦ t))

/-- Defining equality for `annTrajectory`. -/
lemma annTrajectory_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 4) (t : ℝ) :
    annTrajectory Φ a hin hout t = WithLp.toLp 2 (Φ.realizeAt a hin hout (fun _ ↦ t)) := rfl

/-- Coordinate evaluation of `annTrajectory`. -/
@[simp, grind =]
lemma annTrajectory_apply (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 4) (t : ℝ) (i : Fin 4) :
    annTrajectory Φ a hin hout t i = Φ.realizeAt a hin hout (fun _ ↦ t) i := rfl

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then `annTrajectory Φ a hin hout` is `ContDiff ℝ k`. -/
theorem contDiff_annTrajectory (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 4) (ha : ContDiff ℝ k a) :
    ContDiff ℝ k (annTrajectory Φ a hin hout) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- Every `Real.tanh`-activated SEIR neural trajectory is `C^k` for every regularity order `k`
(including `k = ⊤`). -/
theorem contDiff_annTrajectory_tanh (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 4) :
    ContDiff ℝ k (annTrajectory Φ Real.tanh hin hout) :=
  contDiff_annTrajectory Φ hin hout NeuralNetwork.contDiff_tanh

/-- Every `Real.sigmoid`-activated SEIR neural trajectory is `C^k` for every regularity order `k`
(including `k = ⊤`). -/
theorem contDiff_annTrajectory_sigmoid (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 4) :
    ContDiff ℝ k (annTrajectory Φ Real.sigmoid hin hout) :=
  contDiff_annTrajectory Φ hin hout NeuralNetwork.contDiff_sigmoid'

end TotalLossAndANN

/-! ## Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `paperSEIRParams`: on `[0, 10]` with initial state `(990, 5, 5, 0)`
in `ODE.massSimplex (Fin 4) 1000`, there exists a simplex-invariant SEIR trajectory achieving
zero ODE loss, zero logical loss, and global minimization of `seirTotalLoss`. -/
theorem exists_paperSEIR_exact_minimizer :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 4),
      ContinuousOn u (Icc 0 10) ∧
      (∀ t ∈ Icc 0 10, u t ∈ ODE.massSimplex (Fin 4) paperSEIRParams.N) ∧
      seirODELoss paperSEIRParams (fun _ : Fin 1 ↦ (1 : ℝ)) u = 0 ∧
      seirLogicLoss 1 (fun _ : Fin 1 ↦ (1 : ℝ)) u = 0 ∧
      IsMinOn (seirTotalLoss paperSEIRParams 1 1 1
        (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ WithLp.toLp 2 ![990, 5, 5, 0])
        (fun _ : Fin 1 ↦ (1 : ℝ))) Set.univ u := by
  let u₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![990, 5, 5, 0]
  have hu₀ : u₀ ∈ ODE.massSimplex (Fin 4) paperSEIRParams.N := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [u₀]
    · rw [Fin.sum_univ_four, paperSEIRParams_N]
      norm_num [u₀]
  obtain ⟨hN, hβ, hσ, hγ⟩ := paperSEIRParams_pos
  obtain ⟨u, hu_cont, hu_0, hu_simp, -, hu_deriv, -⟩ :=
    existsUnique_seir_sol_on_Icc (by norm_num : (0 : ℝ) ≤ 10) hN hβ hσ hγ hu₀
  obtain ⟨hode, hlog⟩ := seirODELoss_and_seirLogicLoss_eq_zero_of_exact (δ := 1)
    (fun _ : Fin 1 ↦ (1 : ℝ)) hγ (by norm_num) hu_cont hu_simp hu_deriv
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  refine ⟨u, hu_cont, hu_simp, hode, hlog, ?_⟩
  exact isMinOn_seirTotalLoss_of_exact (by norm_num) (by norm_num) hγ (by norm_num)
    (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ u₀) (fun _ : Fin 1 ↦ (1 : ℝ))
    hu_cont hu_simp hu_deriv (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ hu_0)

/-- Non-vacuity witness for smooth neural trajectories: there exists a single-layer network `Φ`
with `inDim = 1` and `outDim = 4` whose `Real.tanh` realization `annTrajectory` is `C^∞` and
everywhere differentiable on `ℝ`. -/
theorem exists_tanh_annTrajectory_smooth :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 4),
      ContDiff ℝ ⊤ (annTrajectory Φ Real.tanh hin hout) ∧
      Differentiable ℝ (annTrajectory Φ Real.tanh hin hout) := by
  let Φ : NeuralNetwork.ANN := NeuralNetwork.ANN.single ⟨(0 : Matrix (Fin 4) (Fin 1) ℝ), 0⟩
  have hc : ContDiff ℝ ⊤ (annTrajectory Φ Real.tanh rfl rfl) :=
    contDiff_annTrajectory_tanh Φ rfl rfl
  exact ⟨Φ, rfl, rfl, hc, hc.differentiable (by simp)⟩

/-- Sharpness witness for `seirLogicLoss`: a trajectory visiting a negative infected compartment
(`u t 2 = -1`) incurs strictly positive logical constraint penalty. -/
theorem exists_pos_seirLogicLoss_of_negative :
    ∃ (pts : Fin 1 → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)),
      0 < seirLogicLoss 1 pts u := by
  refine ⟨fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 ![1000, 0, -1, 1], ?_⟩
  rw [seirLogicLoss_def, seirLogicTerm_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_four,
    NeuralNetwork.relu_def]
  norm_num

end Witnesses

end Papers.arxiv_2603_23799
