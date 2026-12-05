module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Amaral, Geovani N. Grapiglia, Cassio
   M. Oishi, "Robust Sparse Identification of Nonlinear Dynamics via Least Trimmed Squares",
   arXiv:2606.28584, https://arxiv.org/abs/2606.28584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2606_28584.EvaluationMetrics
public import Papers.arxiv_2606_28584.SindyFoundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Dynamical Systems, Polynomial Libraries, and Synthetic Trajectory Corruption

Formalization of the three benchmark ODE dynamical systems, their candidate polynomial feature
libraries, ground-truth sparse SINDy coefficient matrices, qualitative conservation and symmetry
invariants, root-mean-square noise scaling, corrupted trajectory generation, and 3-point stencil
row-isolation theorems from Amaral, Grapiglia, and Oishi (`arXiv:2606.28584`), proved in Lean with
standard axioms.

## Main declarations

- **SIR epidemic model**: `Papers.arxiv_2606_28584.sirVectorField`,
  `Papers.arxiv_2606_28584.sirLibrary`, `Papers.arxiv_2606_28584.sirTrueCoeffs`, exact SINDy
  representation `Papers.arxiv_2606_28584.sindyRhs_sirLibrary_sirTrueCoeffs` and
  `Papers.arxiv_2606_28584.isSindySolution_sir_iff`, support characterization
  `Papers.arxiv_2606_28584.coeffSupport_sirTrueCoeffs` (cardinality `4`), benchmark parameters
  (`sirBenchBeta`, `sirBenchGamma`, `sirBenchDt`, `sirBenchThreshold`, `sirBenchInit`) with strict
  STLS threshold gap `Papers.arxiv_2606_28584.sirBenchThreshold_lt_abs_sirTrueCoeffs`,
  disease-free equilibria, and exact total-population conservation
  `Papers.arxiv_2606_28584.sir_total_population_conserved`.
- **Lorenz atmospheric convection model**: `Papers.arxiv_2606_28584.lorenzVectorField`,
  16-monomial cubic library `Papers.arxiv_2606_28584.lorenzLibrary`,
  `Papers.arxiv_2606_28584.lorenzTrueCoeffs`, exact SINDy representation
  `Papers.arxiv_2606_28584.sindyRhs_lorenzLibrary_lorenzTrueCoeffs` and
  `Papers.arxiv_2606_28584.isSindySolution_lorenz_iff`, support characterization
  `Papers.arxiv_2606_28584.coeffSupport_lorenzTrueCoeffs` (cardinality `7`), benchmark parameters
  with strict STLS threshold gap
  `Papers.arxiv_2606_28584.lorenzBenchThreshold_lt_abs_lorenzTrueCoeffs`, $\mathbb{Z}_2$
  reflection symmetry `Papers.arxiv_2606_28584.lorenzSymmetry` and trajectory equivariance
  `Papers.arxiv_2606_28584.IsSindySolution.lorenzSymmetry`, symmetric convective equilibria, and
  constant coordinate divergence `Papers.arxiv_2606_28584.lorenz_divergence_eq` (`-41 / 3 < 0` at
  benchmark parameters).
- **Lotka--Volterra predator--prey model**: `Papers.arxiv_2606_28584.lotkaVolterraVectorField`,
  9-monomial cubic library `Papers.arxiv_2606_28584.lvLibrary`,
  `Papers.arxiv_2606_28584.lvTrueCoeffs`, exact SINDy representation
  `Papers.arxiv_2606_28584.sindyRhs_lvLibrary_lvTrueCoeffs` and
  `Papers.arxiv_2606_28584.isSindySolution_lv_iff`, support characterization
  `Papers.arxiv_2606_28584.coeffSupport_lvTrueCoeffs` (cardinality `4`), benchmark parameters with
  strict STLS threshold gap `Papers.arxiv_2606_28584.lvBenchThreshold_lt_abs_lvTrueCoeffs`,
  positive interior coexistence equilibrium `Papers.arxiv_2606_28584.lvEquilibrium`, and
  conservation of the logarithmic Hamiltonian `Papers.arxiv_2606_28584.lvHamiltonian` along
  positive trajectories (`Papers.arxiv_2606_28584.lvHamiltonian_conserved`).
- **Synthetic trajectory corruption and 3-point stencil row isolation**:
  `Papers.arxiv_2606_28584.rmsNoiseScale`, `Papers.arxiv_2606_28584.corruptTrajectory`, and the
  uncorrupted-row isolation theorems
  `Papers.arxiv_2606_28584.corruptTrajectory_eq_of_notMem_stencilNeighborhood`,
  `Papers.arxiv_2606_28584.libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood`,
  `Papers.arxiv_2606_28584.centralFiniteDiff_corruptTrajectory_of_notMem_stencilNeighborhood`,
  and `Papers.arxiv_2606_28584.residual_corruptTrajectory_of_notMem_stencilNeighborhood`.

## Source correspondence

From `arxiv_version.tex` (Section 3.1):

- Table 1 and `\label{eq:sir}` (lines 435--451, 538--542, 576):
  `sirVectorField`, `sirLibrary`, `sirTrueCoeffs`, `sirBenchBeta`, `sirBenchGamma`, `sirBenchDt`,
  `sirBenchThreshold`, `sirBenchInit`, `sir_total_population_conserved`.
- Table 1 and `\label{eq:lorenz}` (lines 452--466, 525--530, 576):
  `lorenzVectorField`, `lorenzLibrary`, `lorenzTrueCoeffs`, `lorenzBenchSigma`, `lorenzBenchBeta`,
  `lorenzBenchRho`, `lorenzBenchDt`, `lorenzBenchThreshold`, `lorenzBenchInit`, `lorenzSymmetry`,
  `lorenz_divergence_eq`.
- Table 1 and `\label{eq:lv}` (lines 467--482, 532--536, 576):
  `lotkaVolterraVectorField`, `lvLibrary`, `lvTrueCoeffs`, `lvBenchAlpha`, `lvBenchBeta`,
  `lvBenchDt`, `lvBenchThreshold`, `lvBenchInit`, `lvHamiltonian`, `lvHamiltonian_conserved`.
- Synthetic noise scaling, trajectory corruption, and stencil contamination isolation (lines
  488--518 and 573--576): `rmsNoiseScale`, `corruptTrajectory`,
  `corruptTrajectory_eq_of_notMem_stencilNeighborhood`,
  `libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood`,
  `centralFiniteDiff_corruptTrajectory_of_notMem_stencilNeighborhood`,
  `residual_corruptTrajectory_of_notMem_stencilNeighborhood`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_28584

/-! ### 1. Susceptible--Infected--Recovered (SIR) Epidemic Model -/

section SIRModel

/-- Right-hand side vector field $(-\beta z_0 z_1,\, \beta z_0 z_1 - \gamma z_1,\, \gamma z_1)$ of
the three-compartment Susceptible--Infected--Recovered (SIR) epidemic model with transmission rate
`β` and recovery rate `γ`. -/
def sirVectorField (β γ : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-β * z 0 * z 1, β * z 0 * z 1 - γ * z 1, γ * z 1]

lemma sirVectorField_def (β γ : ℝ) (z : Fin 3 → ℝ) :
    sirVectorField β γ z = ![-β * z 0 * z 1, β * z 0 * z 1 - γ * z 1, γ * z 1] := rfl

@[simp, grind =]
lemma sirVectorField_zero (β γ : ℝ) (z : Fin 3 → ℝ) :
    sirVectorField β γ z 0 = -β * z 0 * z 1 := rfl

@[simp, grind =]
lemma sirVectorField_one (β γ : ℝ) (z : Fin 3 → ℝ) :
    sirVectorField β γ z 1 = β * z 0 * z 1 - γ * z 1 := rfl

@[simp, grind =]
lemma sirVectorField_two (β γ : ℝ) (z : Fin 3 → ℝ) :
    sirVectorField β γ z 2 = γ * z 1 := rfl

/-- Reduced 6-term quadratic polynomial candidate library without self-interactions
$(z_0, z_1, z_2, z_0 z_1, z_0 z_2, z_1 z_2)$ for the SIR epidemic model. -/
def sirLibrary : Fin 6 → (Fin 3 → ℝ) → ℝ :=
  ![fun z ↦ z 0, fun z ↦ z 1, fun z ↦ z 2,
    fun z ↦ z 0 * z 1, fun z ↦ z 0 * z 2, fun z ↦ z 1 * z 2]

lemma sirLibrary_def :
    sirLibrary = ![fun z ↦ z 0, fun z ↦ z 1, fun z ↦ z 2,
      fun z ↦ z 0 * z 1, fun z ↦ z 0 * z 2, fun z ↦ z 1 * z 2] := rfl

/-- Ground-truth sparse $3 \times 6$ SINDy coefficient matrix for the SIR epidemic model with
respect to `sirLibrary`. -/
def sirTrueCoeffs (β γ : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 3 then -β else if i = 1 ∧ j = 1 then -γ
    else if i = 1 ∧ j = 3 then β else if i = 2 ∧ j = 1 then γ else 0

lemma sirTrueCoeffs_def (β γ : ℝ) :
    sirTrueCoeffs β γ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 3 then -β else if i = 1 ∧ j = 1 then -γ
      else if i = 1 ∧ j = 3 then β else if i = 2 ∧ j = 1 then γ else 0 := rfl

lemma sirTrueCoeffs_apply (β γ : ℝ) (i : Fin 3) (j : Fin 6) :
    sirTrueCoeffs β γ i j =
      if i = 0 ∧ j = 3 then -β else if i = 1 ∧ j = 1 then -γ
      else if i = 1 ∧ j = 3 then β else if i = 2 ∧ j = 1 then γ else 0 := rfl

/-- Exact SINDy representation of the SIR epidemic vector field in `sirLibrary`. -/
theorem sindyRhs_sirLibrary_sirTrueCoeffs (β γ : ℝ) (z : Fin 3 → ℝ) :
    sindyRhs sirLibrary (sirTrueCoeffs β γ) z = sirVectorField β γ z := by
  ext i; rw [sindyRhs_apply]; fin_cases i
  · rw [← Finset.sum_subset (s₁ := ({3} : Finset (Fin 6))) (Finset.subset_univ _)]
    · simp [sirTrueCoeffs, sirLibrary]; ring
    · intro j _ hj; simp only [Finset.mem_singleton] at hj; simp [sirTrueCoeffs, hj]
  · rw [← Finset.sum_subset (s₁ := ({1, 3} : Finset (Fin 6))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by decide : (1 : Fin 6) ≠ 3)]; simp [sirTrueCoeffs, sirLibrary]; ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [sirTrueCoeffs, hj.1, hj.2]
  · rw [← Finset.sum_subset (s₁ := ({1} : Finset (Fin 6))) (Finset.subset_univ _)]
    · simp [sirTrueCoeffs, sirLibrary]
    · intro j _ hj; simp only [Finset.mem_singleton] at hj; simp [sirTrueCoeffs, hj]

/-- Equivalence between `IsSindySolution sirLibrary (sirTrueCoeffs β γ) x` and the coordinatewise
SIR ODE system. -/
theorem isSindySolution_sir_iff (β γ : ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsSindySolution sirLibrary (sirTrueCoeffs β γ) x ↔
      ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ ↦ x τ i) (sirVectorField β γ (x t) i) t := by
  rw [isSindySolution_iff]; simp_rw [sindyRhs_sirLibrary_sirTrueCoeffs]

/-- Ground-truth active coefficient support of `sirTrueCoeffs β γ` when `β ≠ 0` and `γ ≠ 0`. -/
theorem coeffSupport_sirTrueCoeffs {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    coeffSupport (sirTrueCoeffs β γ) = {(0, 3), (1, 1), (1, 3), (2, 1)} := by
  ext ⟨i, j⟩; rw [mem_coeffSupport]; fin_cases i
  · by_cases hj3 : j = 3
    · subst hj3; simp [sirTrueCoeffs, hβ]
    · simp [sirTrueCoeffs, hj3]
  · by_cases hj1 : j = 1
    · subst hj1; simp [sirTrueCoeffs, hγ]
    · by_cases hj3 : j = 3
      · subst hj3; simp [sirTrueCoeffs, hβ]
      · simp [sirTrueCoeffs, hj1, hj3]
  · by_cases hj1 : j = 1
    · subst hj1; simp [sirTrueCoeffs, hγ]
    · simp [sirTrueCoeffs, hj1]

/-- The SIR coefficient matrix has exactly `4` active library terms when `β ≠ 0` and `γ ≠ 0`. -/
theorem card_coeffSupport_sirTrueCoeffs {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    (coeffSupport (sirTrueCoeffs β γ)).card = 4 := by
  rw [coeffSupport_sirTrueCoeffs hβ hγ]; decide

/-- Row-wise active vector supports of `sirTrueCoeffs β γ` for nonzero `β` and `γ`. -/
theorem vecSupport_sirTrueCoeffs_zero {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) :
    vecSupport (sirTrueCoeffs β γ 0) = {3} := by
  ext j; rw [mem_vecSupport]
  by_cases hj3 : j = 3
  · subst hj3; simp [sirTrueCoeffs, hβ]
  · simp [sirTrueCoeffs, hj3]

theorem vecSupport_sirTrueCoeffs_one {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    vecSupport (sirTrueCoeffs β γ 1) = {1, 3} := by
  ext j; rw [mem_vecSupport]
  by_cases hj1 : j = 1
  · subst hj1; simp [sirTrueCoeffs, hγ]
  · by_cases hj3 : j = 3
    · subst hj3; simp [sirTrueCoeffs, hβ]
    · simp [sirTrueCoeffs, hj1, hj3]

theorem vecSupport_sirTrueCoeffs_two (β : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    vecSupport (sirTrueCoeffs β γ 2) = {1} := by
  ext j; rw [mem_vecSupport]
  by_cases hj1 : j = 1
  · subst hj1; simp [sirTrueCoeffs, hγ]
  · simp [sirTrueCoeffs, hj1]

/-- Benchmark transmission rate $\beta = 0.3$ for the SIR epidemic model. -/
noncomputable def sirBenchBeta : ℝ := 3 / 10

/-- Benchmark recovery rate $\gamma = 0.1$ for the SIR epidemic model. -/
noncomputable def sirBenchGamma : ℝ := 1 / 10

/-- Benchmark sampling time step $\Delta t = 0.1$ for the SIR epidemic model. -/
noncomputable def sirBenchDt : ℝ := 1 / 10

/-- Benchmark STLS hard-thresholding parameter $\lambda = 0.01$ for the SIR epidemic model. -/
noncomputable def sirBenchThreshold : ℝ := 1 / 100

/-- Benchmark initial compartment fractions $(0.99, 0.01, 0)$ for the SIR epidemic model. -/
noncomputable def sirBenchInit : Fin 3 → ℝ := ![99 / 100, 1 / 100, 0]

theorem sirBenchBeta_pos : 0 < sirBenchBeta := by norm_num [sirBenchBeta]
theorem sirBenchGamma_pos : 0 < sirBenchGamma := by norm_num [sirBenchGamma]
theorem sirBenchDt_pos : 0 < sirBenchDt := by norm_num [sirBenchDt]
theorem sirBenchThreshold_pos : 0 < sirBenchThreshold := by norm_num [sirBenchThreshold]

/-- Every nonzero entry of the benchmark SIR ground-truth coefficient matrix strictly exceeds the
benchmark STLS threshold `sirBenchThreshold = 1 / 100` in magnitude. -/
theorem sirBenchThreshold_lt_abs_sirTrueCoeffs (i : Fin 3) (j : Fin 6)
    (h : sirTrueCoeffs sirBenchBeta sirBenchGamma i j ≠ 0) :
    sirBenchThreshold < |sirTrueCoeffs sirBenchBeta sirBenchGamma i j| := by
  have hmem : (i, j) ∈ coeffSupport (sirTrueCoeffs sirBenchBeta sirBenchGamma) :=
    mem_coeffSupport.mpr h
  rw [coeffSupport_sirTrueCoeffs sirBenchBeta_pos.ne' sirBenchGamma_pos.ne'] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [sirTrueCoeffs, sirBenchBeta, sirBenchGamma, sirBenchThreshold]

/-- The benchmark SIR initial state has unit total population fraction. -/
theorem sirBenchInit_sum_eq_one : sirBenchInit 0 + sirBenchInit 1 + sirBenchInit 2 = 1 := by
  norm_num [sirBenchInit]

/-- Every compartment of `sirBenchInit` is nonnegative. -/
theorem sirBenchInit_nonneg (i : Fin 3) : 0 ≤ sirBenchInit i := by
  fin_cases i <;> norm_num [sirBenchInit]

/-- Any disease-free state `![s₀, 0, r₀]` with zero infected population is an equilibrium of
`sirVectorField`. -/
theorem sirVectorField_diseaseFree_eq_zero (β γ s₀ r₀ : ℝ) :
    sirVectorField β γ ![s₀, 0, r₀] = 0 := by
  ext i; fin_cases i <;> simp [sirVectorField]

/-- Constant trajectories at any disease-free state `![s₀, 0, r₀]` solve the SIR SINDy ODE
system. -/
theorem isSindySolution_sir_diseaseFree (β γ s₀ r₀ : ℝ) :
    IsSindySolution sirLibrary (sirTrueCoeffs β γ) (fun _ ↦ ![s₀, 0, r₀]) := by
  rw [isSindySolution_sir_iff]; intro t i
  rw [sirVectorField_diseaseFree_eq_zero]; exact hasDerivAt_const t (![s₀, 0, r₀] i)

/-- Pointwise mass-balance identity: the coordinates of `sirVectorField β γ z` sum to zero at
every state `z`. -/
theorem sirVectorField_sum_eq_zero (β γ : ℝ) (z : Fin 3 → ℝ) :
    sirVectorField β γ z 0 + sirVectorField β γ z 1 + sirVectorField β γ z 2 = 0 := by
  simp [sirVectorField]; ring

/-- Along any SIR SINDy trajectory `x`, the total population `t ↦ x t 0 + x t 1 + x t 2` has zero
time derivative everywhere. -/
theorem sir_total_population_hasDerivAt_zero {β γ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsSindySolution sirLibrary (sirTrueCoeffs β γ) x) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ 0 + x τ 1 + x τ 2) 0 t := by
  rw [isSindySolution_sir_iff] at hx
  have hsum := ((hx t 0).add (hx t 1)).add (hx t 2)
  rwa [sirVectorField_sum_eq_zero] at hsum

/-- Conservation of total population along every SIR SINDy trajectory:
`x t 0 + x t 1 + x t 2 = x 0 0 + x 0 1 + x 0 2` for all `t : ℝ`. -/
theorem sir_total_population_conserved {β γ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsSindySolution sirLibrary (sirTrueCoeffs β γ) x) (t : ℝ) :
    x t 0 + x t 1 + x t 2 = x 0 0 + x 0 1 + x 0 2 := by
  let f : ℝ → ℝ := fun τ ↦ x τ 0 + x τ 1 + x τ 2
  exact is_const_of_deriv_eq_zero
    (fun τ ↦ (sir_total_population_hasDerivAt_zero hx τ).differentiableAt)
    (fun τ ↦ (sir_total_population_hasDerivAt_zero hx τ).deriv) t 0

/-- Any SIR SINDy trajectory initialized at `sirBenchInit` preserves unit total population
`x t 0 + x t 1 + x t 2 = 1` for all `t : ℝ`. -/
theorem sir_total_population_eq_one_of_benchInit {β γ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsSindySolution sirLibrary (sirTrueCoeffs β γ) x) (h0 : x 0 = sirBenchInit) (t : ℝ) :
    x t 0 + x t 1 + x t 2 = 1 := by
  rw [sir_total_population_conserved hx t, h0, sirBenchInit_sum_eq_one]

end SIRModel

/-! ### 2. Lorenz Atmospheric Convection Model -/

section LorenzModel

/-- Right-hand side vector field
$(\sigma (z_1 - z_0),\, z_0 (\rho - z_2) - z_1,\, z_0 z_1 - \beta z_2)$ of the three-dimensional
Lorenz atmospheric convection system. -/
def lorenzVectorField (σ β ρ : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (z 1 - z 0), z 0 * (ρ - z 2) - z 1, z 0 * z 1 - β * z 2]

lemma lorenzVectorField_def (σ β ρ : ℝ) (z : Fin 3 → ℝ) :
    lorenzVectorField σ β ρ z =
      ![σ * (z 1 - z 0), z 0 * (ρ - z 2) - z 1, z 0 * z 1 - β * z 2] := rfl

@[simp, grind =]
lemma lorenzVectorField_zero (σ β ρ : ℝ) (z : Fin 3 → ℝ) :
    lorenzVectorField σ β ρ z 0 = σ * (z 1 - z 0) := rfl

@[simp, grind =]
lemma lorenzVectorField_one (σ β ρ : ℝ) (z : Fin 3 → ℝ) :
    lorenzVectorField σ β ρ z 1 = z 0 * (ρ - z 2) - z 1 := rfl

@[simp, grind =]
lemma lorenzVectorField_two (σ β ρ : ℝ) (z : Fin 3 → ℝ) :
    lorenzVectorField σ β ρ z 2 = z 0 * z 1 - β * z 2 := rfl

/-- Complete 16-term homogeneous-degree-1-to-3 polynomial candidate library
$(z_0, z_1, z_2, z_0^2, z_0 z_1, z_0 z_2, z_1^2, z_1 z_2, z_2^2, z_0^3, z_0^2 z_1, z_0^2 z_2,
z_0 z_1 z_2, z_1^3, z_1^2 z_2, z_2^3)$ on $\mathbb{R}^3$ for the Lorenz system. -/
def lorenzLibrary : Fin 16 → (Fin 3 → ℝ) → ℝ :=
  ![fun z ↦ z 0, fun z ↦ z 1, fun z ↦ z 2,
    fun z ↦ (z 0) ^ 2, fun z ↦ z 0 * z 1, fun z ↦ z 0 * z 2,
    fun z ↦ (z 1) ^ 2, fun z ↦ z 1 * z 2, fun z ↦ (z 2) ^ 2,
    fun z ↦ (z 0) ^ 3, fun z ↦ (z 0) ^ 2 * z 1, fun z ↦ (z 0) ^ 2 * z 2,
    fun z ↦ z 0 * z 1 * z 2, fun z ↦ (z 1) ^ 3, fun z ↦ (z 1) ^ 2 * z 2, fun z ↦ (z 2) ^ 3]

lemma lorenzLibrary_def :
    lorenzLibrary =
      ![fun z ↦ z 0, fun z ↦ z 1, fun z ↦ z 2,
        fun z ↦ (z 0) ^ 2, fun z ↦ z 0 * z 1, fun z ↦ z 0 * z 2,
        fun z ↦ (z 1) ^ 2, fun z ↦ z 1 * z 2, fun z ↦ (z 2) ^ 2,
        fun z ↦ (z 0) ^ 3, fun z ↦ (z 0) ^ 2 * z 1, fun z ↦ (z 0) ^ 2 * z 2,
        fun z ↦ z 0 * z 1 * z 2, fun z ↦ (z 1) ^ 3, fun z ↦ (z 1) ^ 2 * z 2,
        fun z ↦ (z 2) ^ 3] := rfl

/-- Ground-truth sparse $3 \times 16$ SINDy coefficient matrix for the Lorenz system with respect
to `lorenzLibrary`. -/
def lorenzTrueCoeffs (σ β ρ : ℝ) : Matrix (Fin 3) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -σ else if i = 0 ∧ j = 1 then σ
    else if i = 1 ∧ j = 0 then ρ else if i = 1 ∧ j = 1 then -1 else if i = 1 ∧ j = 5 then -1
    else if i = 2 ∧ j = 2 then -β else if i = 2 ∧ j = 4 then 1 else 0

lemma lorenzTrueCoeffs_def (σ β ρ : ℝ) :
    lorenzTrueCoeffs σ β ρ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -σ else if i = 0 ∧ j = 1 then σ
      else if i = 1 ∧ j = 0 then ρ else if i = 1 ∧ j = 1 then -1 else if i = 1 ∧ j = 5 then -1
      else if i = 2 ∧ j = 2 then -β else if i = 2 ∧ j = 4 then 1 else 0 := rfl

lemma lorenzTrueCoeffs_apply (σ β ρ : ℝ) (i : Fin 3) (j : Fin 16) :
    lorenzTrueCoeffs σ β ρ i j =
      if i = 0 ∧ j = 0 then -σ else if i = 0 ∧ j = 1 then σ
      else if i = 1 ∧ j = 0 then ρ else if i = 1 ∧ j = 1 then -1 else if i = 1 ∧ j = 5 then -1
      else if i = 2 ∧ j = 2 then -β else if i = 2 ∧ j = 4 then 1 else 0 := rfl

/-- Exact SINDy representation of the Lorenz vector field in the 16-term cubic library
`lorenzLibrary`. -/
theorem sindyRhs_lorenzLibrary_lorenzTrueCoeffs (σ β ρ : ℝ) (z : Fin 3 → ℝ) :
    sindyRhs lorenzLibrary (lorenzTrueCoeffs σ β ρ) z = lorenzVectorField σ β ρ z := by
  ext i; rw [sindyRhs_apply]; fin_cases i
  · rw [← Finset.sum_subset (s₁ := ({0, 1} : Finset (Fin 16))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by decide : (0 : Fin 16) ≠ 1)]; simp [lorenzTrueCoeffs, lorenzLibrary]
      ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [lorenzTrueCoeffs, hj.1, hj.2]
  · rw [← Finset.sum_subset (s₁ := ({0, 1, 5} : Finset (Fin 16))) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by decide : (0 : Fin 16) ∉ ({1, 5} : Finset (Fin 16))),
        Finset.sum_pair (by decide : (1 : Fin 16) ≠ 5)]
      simp [lorenzTrueCoeffs, lorenzLibrary]; ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [lorenzTrueCoeffs, hj.1, hj.2.1, hj.2.2]
  · rw [← Finset.sum_subset (s₁ := ({2, 4} : Finset (Fin 16))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by decide : (2 : Fin 16) ≠ 4)]; simp [lorenzTrueCoeffs, lorenzLibrary]
      ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [lorenzTrueCoeffs, hj.1, hj.2]

/-- Equivalence between `IsSindySolution lorenzLibrary (lorenzTrueCoeffs σ β ρ) x` and the
coordinatewise Lorenz ODE system. -/
theorem isSindySolution_lorenz_iff (σ β ρ : ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsSindySolution lorenzLibrary (lorenzTrueCoeffs σ β ρ) x ↔
      ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ ↦ x τ i) (lorenzVectorField σ β ρ (x t) i) t := by
  rw [isSindySolution_iff]; simp_rw [sindyRhs_lorenzLibrary_lorenzTrueCoeffs]

/-- Ground-truth active coefficient support of `lorenzTrueCoeffs σ β ρ` when `σ ≠ 0`, `β ≠ 0`,
and `ρ ≠ 0`. -/
theorem coeffSupport_lorenzTrueCoeffs {σ β ρ : ℝ} (hσ : σ ≠ 0) (hβ : β ≠ 0) (hρ : ρ ≠ 0) :
    coeffSupport (lorenzTrueCoeffs σ β ρ) =
      {(0, 0), (0, 1), (1, 0), (1, 1), (1, 5), (2, 2), (2, 4)} := by
  ext ⟨i, j⟩; rw [mem_coeffSupport]; fin_cases i
  · by_cases hj0 : j = 0
    · subst hj0; simp [lorenzTrueCoeffs, hσ]
    · by_cases hj1 : j = 1
      · subst hj1; simp [lorenzTrueCoeffs, hσ]
      · simp [lorenzTrueCoeffs, hj0, hj1]
  · by_cases hj0 : j = 0
    · subst hj0; simp [lorenzTrueCoeffs, hρ]
    · by_cases hj1 : j = 1
      · subst hj1; simp [lorenzTrueCoeffs]
      · by_cases hj5 : j = 5
        · subst hj5; simp [lorenzTrueCoeffs]
        · simp [lorenzTrueCoeffs, hj0, hj1, hj5]
  · by_cases hj2 : j = 2
    · subst hj2; simp [lorenzTrueCoeffs, hβ]
    · by_cases hj4 : j = 4
      · subst hj4; simp [lorenzTrueCoeffs]
      · simp [lorenzTrueCoeffs, hj2, hj4]

/-- The Lorenz coefficient matrix has exactly `7` active library terms among the `48` total entries
when `σ ≠ 0`, `β ≠ 0`, and `ρ ≠ 0`. -/
theorem card_coeffSupport_lorenzTrueCoeffs {σ β ρ : ℝ} (hσ : σ ≠ 0) (hβ : β ≠ 0) (hρ : ρ ≠ 0) :
    (coeffSupport (lorenzTrueCoeffs σ β ρ)).card = 7 := by
  rw [coeffSupport_lorenzTrueCoeffs hσ hβ hρ]; decide

/-- Row-wise active vector supports of `lorenzTrueCoeffs σ β ρ` for nonzero parameters. -/
theorem vecSupport_lorenzTrueCoeffs_zero {σ : ℝ} (hσ : σ ≠ 0) (β ρ : ℝ) :
    vecSupport (lorenzTrueCoeffs σ β ρ 0) = {0, 1} := by
  ext j; rw [mem_vecSupport]
  by_cases hj0 : j = 0
  · subst hj0; simp [lorenzTrueCoeffs, hσ]
  · by_cases hj1 : j = 1
    · subst hj1; simp [lorenzTrueCoeffs, hσ]
    · simp [lorenzTrueCoeffs, hj0, hj1]

theorem vecSupport_lorenzTrueCoeffs_one (σ β : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    vecSupport (lorenzTrueCoeffs σ β ρ 1) = {0, 1, 5} := by
  ext j; rw [mem_vecSupport]
  by_cases hj0 : j = 0
  · subst hj0; simp [lorenzTrueCoeffs, hρ]
  · by_cases hj1 : j = 1
    · subst hj1; simp [lorenzTrueCoeffs]
    · by_cases hj5 : j = 5
      · subst hj5; simp [lorenzTrueCoeffs]
      · simp [lorenzTrueCoeffs, hj0, hj1, hj5]

theorem vecSupport_lorenzTrueCoeffs_two (σ : ℝ) {β : ℝ} (hβ : β ≠ 0) (ρ : ℝ) :
    vecSupport (lorenzTrueCoeffs σ β ρ 2) = {2, 4} := by
  ext j; rw [mem_vecSupport]
  by_cases hj2 : j = 2
  · subst hj2; simp [lorenzTrueCoeffs, hβ]
  · by_cases hj4 : j = 4
    · subst hj4; simp [lorenzTrueCoeffs]
    · simp [lorenzTrueCoeffs, hj2, hj4]

/-- Benchmark Prandtl number $\sigma = 10$ for the Lorenz system. -/
def lorenzBenchSigma : ℝ := 10

/-- Benchmark geometric aspect parameter $\beta = 8 / 3$ for the Lorenz system. -/
noncomputable def lorenzBenchBeta : ℝ := 8 / 3

/-- Benchmark Rayleigh parameter $\rho = 28$ for the Lorenz system. -/
def lorenzBenchRho : ℝ := 28

/-- Benchmark sampling time step $\Delta t = 0.02$ for the Lorenz system. -/
noncomputable def lorenzBenchDt : ℝ := 1 / 50

/-- Benchmark STLS hard-thresholding parameter $\lambda = 0.1$ for the Lorenz system. -/
noncomputable def lorenzBenchThreshold : ℝ := 1 / 10

/-- Benchmark initial state $(-8, 7, 27)$ for the Lorenz system. -/
def lorenzBenchInit : Fin 3 → ℝ := ![-8, 7, 27]

theorem lorenzBenchSigma_pos : 0 < lorenzBenchSigma := by norm_num [lorenzBenchSigma]
theorem lorenzBenchBeta_pos : 0 < lorenzBenchBeta := by norm_num [lorenzBenchBeta]
theorem lorenzBenchRho_pos : 0 < lorenzBenchRho := by norm_num [lorenzBenchRho]
theorem lorenzBenchDt_pos : 0 < lorenzBenchDt := by norm_num [lorenzBenchDt]
theorem lorenzBenchThreshold_pos : 0 < lorenzBenchThreshold := by norm_num [lorenzBenchThreshold]

/-- Every nonzero entry of the benchmark Lorenz ground-truth coefficient matrix strictly exceeds
the benchmark STLS threshold `lorenzBenchThreshold = 1 / 10` in magnitude. -/
theorem lorenzBenchThreshold_lt_abs_lorenzTrueCoeffs (i : Fin 3) (j : Fin 16)
    (h : lorenzTrueCoeffs lorenzBenchSigma lorenzBenchBeta lorenzBenchRho i j ≠ 0) :
    lorenzBenchThreshold <
      |lorenzTrueCoeffs lorenzBenchSigma lorenzBenchBeta lorenzBenchRho i j| := by
  have hmem : (i, j) ∈ coeffSupport
      (lorenzTrueCoeffs lorenzBenchSigma lorenzBenchBeta lorenzBenchRho) := mem_coeffSupport.mpr h
  rw [coeffSupport_lorenzTrueCoeffs lorenzBenchSigma_pos.ne' lorenzBenchBeta_pos.ne'
    lorenzBenchRho_pos.ne'] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [lorenzTrueCoeffs, lorenzBenchSigma, lorenzBenchBeta, lorenzBenchRho,
      lorenzBenchThreshold]

/-- Half-turn $\mathbb{Z}_2$ reflection symmetry $(z_0, z_1, z_2) \mapsto (-z_0, -z_1, z_2)$
around the vertical $z_2$-axis of the Lorenz system. -/
def lorenzSymmetry (z : Fin 3 → ℝ) : Fin 3 → ℝ := ![-z 0, -z 1, z 2]

lemma lorenzSymmetry_def (z : Fin 3 → ℝ) : lorenzSymmetry z = ![-z 0, -z 1, z 2] := rfl

@[simp, grind =]
lemma lorenzSymmetry_zero (z : Fin 3 → ℝ) : lorenzSymmetry z 0 = -z 0 := rfl

@[simp, grind =]
lemma lorenzSymmetry_one (z : Fin 3 → ℝ) : lorenzSymmetry z 1 = -z 1 := rfl

@[simp, grind =]
lemma lorenzSymmetry_two (z : Fin 3 → ℝ) : lorenzSymmetry z 2 = z 2 := rfl

/-- `lorenzSymmetry` is an involution on $\mathbb{R}^3$. -/
theorem lorenzSymmetry_involutive : Function.Involutive lorenzSymmetry := fun z ↦ by
  ext i; fin_cases i <;> simp

@[simp]
theorem lorenzSymmetry_lorenzSymmetry (z : Fin 3 → ℝ) :
    lorenzSymmetry (lorenzSymmetry z) = z :=
  lorenzSymmetry_involutive z

/-- Equivariance of `lorenzVectorField` with respect to the $\mathbb{Z}_2$ reflection
`lorenzSymmetry`. -/
theorem lorenzVectorField_lorenzSymmetry (σ β ρ : ℝ) (z : Fin 3 → ℝ) :
    lorenzVectorField σ β ρ (lorenzSymmetry z) = lorenzSymmetry (lorenzVectorField σ β ρ z) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Trajectory symmetry: applying `lorenzSymmetry` pointwise maps any Lorenz SINDy solution
trajectory `x` to another Lorenz SINDy solution trajectory. -/
theorem IsSindySolution.lorenzSymmetry {σ β ρ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsSindySolution lorenzLibrary (lorenzTrueCoeffs σ β ρ) x) :
    IsSindySolution lorenzLibrary (lorenzTrueCoeffs σ β ρ)
      (fun t ↦ Papers.arxiv_2606_28584.lorenzSymmetry (x t)) := by
  rw [isSindySolution_lorenz_iff] at hx ⊢
  intro t i; rw [lorenzVectorField_lorenzSymmetry]
  fin_cases i
  · exact (hx t 0).neg
  · exact (hx t 1).neg
  · exact hx t 2

/-- The origin is an equilibrium of `lorenzVectorField`, and for `0 ≤ β * (ρ - 1)` the symmetric
convective states `(±√(β (ρ - 1)), ±√(β (ρ - 1)), ρ - 1)` are nontrivial equilibria. -/
theorem lorenzVectorField_zero_state (σ β ρ : ℝ) : lorenzVectorField σ β ρ 0 = 0 := by
  ext i; fin_cases i <;> simp

theorem lorenzVectorField_convectiveEquilibrium_eq_zero (σ : ℝ) {β ρ : ℝ}
    (hβρ : 0 ≤ β * (ρ - 1)) :
    lorenzVectorField σ β ρ ![Real.sqrt (β * (ρ - 1)), Real.sqrt (β * (ρ - 1)), ρ - 1] = 0 := by
  ext i; fin_cases i
  · simp
  · simp
  · change lorenzVectorField σ β ρ
        ![Real.sqrt (β * (ρ - 1)), Real.sqrt (β * (ρ - 1)), ρ - 1] 2 = 0
    simp [Real.mul_self_sqrt hβρ]

/-- Constant trajectory at the positive convective equilibrium solves the Lorenz SINDy ODE
system whenever `0 ≤ β * (ρ - 1)`. -/
theorem isSindySolution_lorenz_convectiveEquilibrium (σ : ℝ) {β ρ : ℝ}
    (hβρ : 0 ≤ β * (ρ - 1)) :
    IsSindySolution lorenzLibrary (lorenzTrueCoeffs σ β ρ)
      (fun _ ↦ ![Real.sqrt (β * (ρ - 1)), Real.sqrt (β * (ρ - 1)), ρ - 1]) := by
  rw [isSindySolution_lorenz_iff]; intro t i
  rw [lorenzVectorField_convectiveEquilibrium_eq_zero σ hβρ]; exact hasDerivAt_const t _

/-- Constant coordinate divergence of the Lorenz vector field:
$\sum_{i=0}^2 \partial_{z_i} F_i(z) = -(\sigma + 1 + \beta)$ at every state $z \in \mathbb{R}^3$. -/
theorem lorenz_divergence_eq (σ β ρ : ℝ) (z : Fin 3 → ℝ) :
    (∑ i : Fin 3, deriv (fun s ↦ lorenzVectorField σ β ρ (Function.update z i s) i) (z i)) =
      -(σ + 1 + β) := by
  rw [Fin.sum_univ_three]
  have h0_eq : (fun s ↦ lorenzVectorField σ β ρ (Function.update z 0 s) 0) =
      fun s ↦ σ * (z 1 - s) := by ext s; simp
  have h1_eq : (fun s ↦ lorenzVectorField σ β ρ (Function.update z 1 s) 1) =
      fun s ↦ z 0 * (ρ - z 2) - s := by ext s; simp
  have h2_eq : (fun s ↦ lorenzVectorField σ β ρ (Function.update z 2 s) 2) =
      fun s ↦ z 0 * z 1 - β * s := by ext s; simp
  have hd0 : deriv (fun s ↦ σ * (z 1 - s)) (z 0) = σ * (0 - 1) :=
    (((hasDerivAt_const (z 0) (z 1)).sub (hasDerivAt_id (z 0))).const_mul σ).deriv
  have hd1 : deriv (fun s ↦ z 0 * (ρ - z 2) - s) (z 1) = 0 - 1 :=
    ((hasDerivAt_const (z 1) (z 0 * (ρ - z 2))).sub (hasDerivAt_id (z 1))).deriv
  have hd2 : deriv (fun s ↦ z 0 * z 1 - β * s) (z 2) = 0 - β * 1 :=
    ((hasDerivAt_const (z 2) (z 0 * z 1)).sub ((hasDerivAt_id (z 2)).const_mul β)).deriv
  rw [h0_eq, h1_eq, h2_eq, hd0, hd1, hd2]; ring

/-- At the benchmark Lorenz parameters $(\sigma, \beta, \rho) = (10, 8/3, 28)$, the coordinate
divergence equals $-41 / 3$ everywhere. -/
theorem lorenz_divergence_bench (z : Fin 3 → ℝ) :
    (∑ i : Fin 3, deriv (fun s ↦ lorenzVectorField lorenzBenchSigma lorenzBenchBeta
        lorenzBenchRho (Function.update z i s) i) (z i)) = -41 / 3 := by
  rw [lorenz_divergence_eq]; norm_num [lorenzBenchSigma, lorenzBenchBeta]

/-- Strict phase-space volume contraction (dissipativity) of the benchmark Lorenz system. -/
theorem lorenz_divergence_bench_neg (z : Fin 3 → ℝ) :
    (∑ i : Fin 3, deriv (fun s ↦ lorenzVectorField lorenzBenchSigma lorenzBenchBeta
        lorenzBenchRho (Function.update z i s) i) (z i)) < 0 := by
  rw [lorenz_divergence_bench]; norm_num

end LorenzModel

/-! ### 3. Lotka--Volterra Predator--Prey Model -/

section LotkaVolterraModel

/-- Right-hand side vector field $(\alpha z_0 - \beta z_0 z_1,\, \beta z_0 z_1 - \alpha z_1)$ of
the two-species Lotka--Volterra predator--prey ecological model. -/
def lotkaVolterraVectorField (α β : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * z 0 - β * z 0 * z 1, β * z 0 * z 1 - α * z 1]

lemma lotkaVolterraVectorField_def (α β : ℝ) (z : Fin 2 → ℝ) :
    lotkaVolterraVectorField α β z =
      ![α * z 0 - β * z 0 * z 1, β * z 0 * z 1 - α * z 1] := rfl

@[simp, grind =]
lemma lotkaVolterraVectorField_zero (α β : ℝ) (z : Fin 2 → ℝ) :
    lotkaVolterraVectorField α β z 0 = α * z 0 - β * z 0 * z 1 := rfl

@[simp, grind =]
lemma lotkaVolterraVectorField_one (α β : ℝ) (z : Fin 2 → ℝ) :
    lotkaVolterraVectorField α β z 1 = β * z 0 * z 1 - α * z 1 := rfl

/-- Complete 9-term homogeneous-degree-1-to-3 polynomial candidate library
$(z_0, z_1, z_0^2, z_0 z_1, z_1^2, z_0^3, z_0^2 z_1, z_0 z_1^2, z_1^3)$ on $\mathbb{R}^2$ for the
Lotka--Volterra system. -/
def lvLibrary : Fin 9 → (Fin 2 → ℝ) → ℝ :=
  ![fun z ↦ z 0, fun z ↦ z 1,
    fun z ↦ (z 0) ^ 2, fun z ↦ z 0 * z 1, fun z ↦ (z 1) ^ 2,
    fun z ↦ (z 0) ^ 3, fun z ↦ (z 0) ^ 2 * z 1, fun z ↦ z 0 * (z 1) ^ 2, fun z ↦ (z 1) ^ 3]

lemma lvLibrary_def :
    lvLibrary =
      ![fun z ↦ z 0, fun z ↦ z 1,
        fun z ↦ (z 0) ^ 2, fun z ↦ z 0 * z 1, fun z ↦ (z 1) ^ 2,
        fun z ↦ (z 0) ^ 3, fun z ↦ (z 0) ^ 2 * z 1, fun z ↦ z 0 * (z 1) ^ 2,
        fun z ↦ (z 1) ^ 3] := rfl

/-- Ground-truth sparse $2 \times 9$ SINDy coefficient matrix for the Lotka--Volterra system with
respect to `lvLibrary`. -/
def lvTrueCoeffs (α β : ℝ) : Matrix (Fin 2) (Fin 9) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then α else if i = 0 ∧ j = 3 then -β
    else if i = 1 ∧ j = 1 then -α else if i = 1 ∧ j = 3 then β else 0

lemma lvTrueCoeffs_def (α β : ℝ) :
    lvTrueCoeffs α β = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then α else if i = 0 ∧ j = 3 then -β
      else if i = 1 ∧ j = 1 then -α else if i = 1 ∧ j = 3 then β else 0 := rfl

lemma lvTrueCoeffs_apply (α β : ℝ) (i : Fin 2) (j : Fin 9) :
    lvTrueCoeffs α β i j =
      if i = 0 ∧ j = 0 then α else if i = 0 ∧ j = 3 then -β
      else if i = 1 ∧ j = 1 then -α else if i = 1 ∧ j = 3 then β else 0 := rfl

/-- Exact SINDy representation of the Lotka--Volterra vector field in the 9-term cubic library
`lvLibrary`. -/
theorem sindyRhs_lvLibrary_lvTrueCoeffs (α β : ℝ) (z : Fin 2 → ℝ) :
    sindyRhs lvLibrary (lvTrueCoeffs α β) z = lotkaVolterraVectorField α β z := by
  ext i; rw [sindyRhs_apply]; fin_cases i
  · rw [← Finset.sum_subset (s₁ := ({0, 3} : Finset (Fin 9))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by decide : (0 : Fin 9) ≠ 3)]; simp [lvTrueCoeffs, lvLibrary]; ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [lvTrueCoeffs, hj.1, hj.2]
  · rw [← Finset.sum_subset (s₁ := ({1, 3} : Finset (Fin 9))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by decide : (1 : Fin 9) ≠ 3)]; simp [lvTrueCoeffs, lvLibrary]; ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [lvTrueCoeffs, hj.1, hj.2]

/-- Equivalence between `IsSindySolution lvLibrary (lvTrueCoeffs α β) x` and the coordinatewise
Lotka--Volterra ODE system. -/
theorem isSindySolution_lv_iff (α β : ℝ) (x : ℝ → Fin 2 → ℝ) :
    IsSindySolution lvLibrary (lvTrueCoeffs α β) x ↔
      ∀ t : ℝ, ∀ i : Fin 2,
        HasDerivAt (fun τ ↦ x τ i) (lotkaVolterraVectorField α β (x t) i) t := by
  rw [isSindySolution_iff]; simp_rw [sindyRhs_lvLibrary_lvTrueCoeffs]

/-- Ground-truth active coefficient support of `lvTrueCoeffs α β` when `α ≠ 0` and `β ≠ 0`. -/
theorem coeffSupport_lvTrueCoeffs {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    coeffSupport (lvTrueCoeffs α β) = {(0, 0), (0, 3), (1, 1), (1, 3)} := by
  ext ⟨i, j⟩; rw [mem_coeffSupport]; fin_cases i
  · by_cases hj0 : j = 0
    · subst hj0; simp [lvTrueCoeffs, hα]
    · by_cases hj3 : j = 3
      · subst hj3; simp [lvTrueCoeffs, hβ]
      · simp [lvTrueCoeffs, hj0, hj3]
  · by_cases hj1 : j = 1
    · subst hj1; simp [lvTrueCoeffs, hα]
    · by_cases hj3 : j = 3
      · subst hj3; simp [lvTrueCoeffs, hβ]
      · simp [lvTrueCoeffs, hj1, hj3]

/-- The Lotka--Volterra coefficient matrix has exactly `4` active library terms among the `18`
total entries when `α ≠ 0` and `β ≠ 0`. -/
theorem card_coeffSupport_lvTrueCoeffs {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (coeffSupport (lvTrueCoeffs α β)).card = 4 := by
  rw [coeffSupport_lvTrueCoeffs hα hβ]; decide

/-- Row-wise active vector supports of `lvTrueCoeffs α β` for nonzero `α` and `β`. -/
theorem vecSupport_lvTrueCoeffs_zero {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    vecSupport (lvTrueCoeffs α β 0) = {0, 3} := by
  ext j; rw [mem_vecSupport]
  by_cases hj0 : j = 0
  · subst hj0; simp [lvTrueCoeffs, hα]
  · by_cases hj3 : j = 3
    · subst hj3; simp [lvTrueCoeffs, hβ]
    · simp [lvTrueCoeffs, hj0, hj3]

theorem vecSupport_lvTrueCoeffs_one {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    vecSupport (lvTrueCoeffs α β 1) = {1, 3} := by
  ext j; rw [mem_vecSupport]
  by_cases hj1 : j = 1
  · subst hj1; simp [lvTrueCoeffs, hα]
  · by_cases hj3 : j = 3
    · subst hj3; simp [lvTrueCoeffs, hβ]
    · simp [lvTrueCoeffs, hj1, hj3]

/-- Benchmark linear growth/mortality parameter $\alpha = 1$ for the Lotka--Volterra system. -/
def lvBenchAlpha : ℝ := 1

/-- Benchmark predation interaction parameter $\beta = 0.1$ for the Lotka--Volterra system. -/
noncomputable def lvBenchBeta : ℝ := 1 / 10

/-- Benchmark sampling time step $\Delta t = 0.03$ for the Lotka--Volterra system. -/
noncomputable def lvBenchDt : ℝ := 3 / 100

/-- Benchmark STLS hard-thresholding parameter $\lambda = 0.05$ for the Lotka--Volterra system. -/
noncomputable def lvBenchThreshold : ℝ := 5 / 100

/-- Benchmark positive initial populations $(1, 2)$ for the Lotka--Volterra system. -/
def lvBenchInit : Fin 2 → ℝ := ![1, 2]

theorem lvBenchAlpha_pos : 0 < lvBenchAlpha := by norm_num [lvBenchAlpha]
theorem lvBenchBeta_pos : 0 < lvBenchBeta := by norm_num [lvBenchBeta]
theorem lvBenchDt_pos : 0 < lvBenchDt := by norm_num [lvBenchDt]
theorem lvBenchThreshold_pos : 0 < lvBenchThreshold := by norm_num [lvBenchThreshold]
theorem lvBenchInit_pos : 0 < lvBenchInit 0 ∧ 0 < lvBenchInit 1 := by norm_num [lvBenchInit]

/-- Every nonzero entry of the benchmark Lotka--Volterra ground-truth coefficient matrix strictly
exceeds the benchmark STLS threshold `lvBenchThreshold = 5 / 100` in magnitude. -/
theorem lvBenchThreshold_lt_abs_lvTrueCoeffs (i : Fin 2) (j : Fin 9)
    (h : lvTrueCoeffs lvBenchAlpha lvBenchBeta i j ≠ 0) :
    lvBenchThreshold < |lvTrueCoeffs lvBenchAlpha lvBenchBeta i j| := by
  have hmem : (i, j) ∈ coeffSupport (lvTrueCoeffs lvBenchAlpha lvBenchBeta) :=
    mem_coeffSupport.mpr h
  rw [coeffSupport_lvTrueCoeffs lvBenchAlpha_pos.ne' lvBenchBeta_pos.ne'] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [lvTrueCoeffs, lvBenchAlpha, lvBenchBeta, lvBenchThreshold]

/-- Interior coexistence equilibrium $(\alpha / \beta,\, \alpha / \beta)$ of the Lotka--Volterra
model for $\beta \ne 0$. -/
noncomputable def lvEquilibrium (α β : ℝ) : Fin 2 → ℝ := ![α / β, α / β]

lemma lvEquilibrium_def (α β : ℝ) : lvEquilibrium α β = ![α / β, α / β] := rfl

/-- When `β ≠ 0`, `lvEquilibrium α β` is a stationary point of `lotkaVolterraVectorField α β`. -/
theorem lotkaVolterraVectorField_lvEquilibrium (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    lotkaVolterraVectorField α β (lvEquilibrium α β) = 0 := by
  ext i; fin_cases i <;> (simp [lvEquilibrium]; field_simp [hβ]; ring)

/-- For `0 < α` and `0 < β`, the constant trajectory at `lvEquilibrium α β` simultaneously
satisfies `IsSindySolution lvLibrary (lvTrueCoeffs α β)` and strict positivity in both species. -/
theorem exists_pos_isSindySolution_lv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ x : ℝ → Fin 2 → ℝ,
      IsSindySolution lvLibrary (lvTrueCoeffs α β) x ∧ ∀ t : ℝ, 0 < x t 0 ∧ 0 < x t 1 := by
  refine ⟨fun _ ↦ lvEquilibrium α β, ?_, fun _ ↦ ⟨div_pos hα hβ, div_pos hα hβ⟩⟩
  rw [isSindySolution_lv_iff]; intro t i
  rw [lotkaVolterraVectorField_lvEquilibrium α hβ.ne']; exact hasDerivAt_const t _

/-- Logarithmic Hamiltonian (first integral)
$H(z_0, z_1) = \beta (z_0 + z_1) - \alpha \log z_0 - \alpha \log z_1$ of the Lotka--Volterra
predator--prey system on the positive quadrant $z_0 > 0, z_1 > 0$. -/
noncomputable def lvHamiltonian (α β : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  β * (z 0 + z 1) - α * Real.log (z 0) - α * Real.log (z 1)

lemma lvHamiltonian_def (α β : ℝ) (z : Fin 2 → ℝ) :
    lvHamiltonian α β z = β * (z 0 + z 1) - α * Real.log (z 0) - α * Real.log (z 1) := rfl

@[simp, grind =]
lemma lvHamiltonian_apply (α β : ℝ) (z : Fin 2 → ℝ) :
    lvHamiltonian α β z = β * (z 0 + z 1) - α * Real.log (z 0) - α * Real.log (z 1) := rfl

/-- Along any Lotka--Volterra SINDy trajectory `x` whose prey and predator populations are strictly
positive at time `t`, the logarithmic Hamiltonian `τ ↦ lvHamiltonian α β (x τ)` has zero derivative
at `t`. -/
theorem lvHamiltonian_hasDerivAt_zero {α β : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsSindySolution lvLibrary (lvTrueCoeffs α β) x) {t : ℝ}
    (hpos : 0 < x t 0 ∧ 0 < x t 1) :
    HasDerivAt (fun τ ↦ lvHamiltonian α β (x τ)) 0 t := by
  rw [isSindySolution_lv_iff] at hx
  have hx0 := hx t 0; simp only [lotkaVolterraVectorField_zero] at hx0
  have hx1 := hx t 1; simp only [lotkaVolterraVectorField_one] at hx1
  have hcomb := (((hx0.add hx1).const_mul β).sub ((hx0.log hpos.1.ne').const_mul α)).sub
    ((hx1.log hpos.2.ne').const_mul α)
  have hzero :
      β * ((α * x t 0 - β * x t 0 * x t 1) + (β * x t 0 * x t 1 - α * x t 1)) -
          α * ((α * x t 0 - β * x t 0 * x t 1) / x t 0) -
          α * ((β * x t 0 * x t 1 - α * x t 1) / x t 1) = 0 := by
    have h0ne : x t 0 ≠ 0 := hpos.1.ne'
    have h1ne : x t 1 ≠ 0 := hpos.2.ne'
    field_simp [h0ne, h1ne]; ring
  rwa [hzero] at hcomb

/-- Exact conservation of the logarithmic Hamiltonian `lvHamiltonian α β` along any strictly
positive Lotka--Volterra SINDy trajectory `x : ℝ → Fin 2 → ℝ`. -/
theorem lvHamiltonian_conserved {α β : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsSindySolution lvLibrary (lvTrueCoeffs α β) x)
    (hpos : ∀ t : ℝ, 0 < x t 0 ∧ 0 < x t 1) (t : ℝ) :
    lvHamiltonian α β (x t) = lvHamiltonian α β (x 0) :=
  is_const_of_deriv_eq_zero
    (fun τ ↦ (lvHamiltonian_hasDerivAt_zero hx (hpos τ)).differentiableAt)
    (fun τ ↦ (lvHamiltonian_hasDerivAt_zero hx (hpos τ)).deriv) t 0

end LotkaVolterraModel

/-! ### 4. Synthetic Noise Scaling, Trajectory Corruption, and Stencil Row Isolation -/

section TrajectoryCorruptionAndStencilIsolation

/-- Coordinatewise root-mean-square noise amplitude
$\sigma_i = \eta \sqrt{\frac{1}{m} \sum_{\ell=0}^m x_i(t_\ell)^2}$ scaling additive perturbations
along a clean sampled trajectory `x : Fin (m + 1) → Fin N → ℝ` at noise level `η`. -/
noncomputable def rmsNoiseScale {m N : ℕ} (η : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) : ℝ :=
  η * Real.sqrt ((1 / (m : ℝ)) * ∑ ℓ : Fin (m + 1), (x ℓ i) ^ 2)

lemma rmsNoiseScale_def {m N : ℕ} (η : ℝ) (x : Fin (m + 1) → Fin N → ℝ) :
    rmsNoiseScale η x =
      fun i ↦ η * Real.sqrt ((1 / (m : ℝ)) * ∑ ℓ : Fin (m + 1), (x ℓ i) ^ 2) := rfl

@[simp, grind =]
lemma rmsNoiseScale_apply {m N : ℕ} (η : ℝ) (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) :
    rmsNoiseScale η x i =
      η * Real.sqrt ((1 / (m : ℝ)) * ∑ ℓ : Fin (m + 1), (x ℓ i) ^ 2) := rfl

/-- Zero noise level `η = 0` produces zero noise amplitude in every coordinate. -/
theorem rmsNoiseScale_zero_eta {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) :
    rmsNoiseScale 0 x i = 0 := by simp [rmsNoiseScale_apply]

/-- Identically zero state trajectories have zero RMS noise scale. -/
theorem rmsNoiseScale_zero_traj {m N : ℕ} (η : ℝ) (i : Fin N) :
    rmsNoiseScale η (0 : Fin (m + 1) → Fin N → ℝ) i = 0 := by simp [rmsNoiseScale_apply]

/-- For `0 ≤ η`, the RMS noise amplitude `rmsNoiseScale η x i` is nonnegative. -/
theorem rmsNoiseScale_nonneg {m N : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) : 0 ≤ rmsNoiseScale η x i :=
  mul_nonneg hη (Real.sqrt_nonneg _)

/-- For `0 < m` and `0 < η`, `rmsNoiseScale η x i = 0` holds if and only if the `i`-th state
coordinate vanishes at every grid point `ℓ : Fin (m + 1)`. -/
theorem rmsNoiseScale_eq_zero_iff {m N : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η)
    (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) :
    rmsNoiseScale η x i = 0 ↔ ∀ ℓ : Fin (m + 1), x ℓ i = 0 := by
  rw [rmsNoiseScale_apply, mul_eq_zero]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv_ne : (1 : ℝ) / (m : ℝ) ≠ 0 := one_div_ne_zero hm_pos.ne'
  have hrad_nonneg : 0 ≤ (1 / (m : ℝ)) * ∑ ℓ : Fin (m + 1), (x ℓ i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg (x ℓ i))
  simp only [hη.ne', false_or, Real.sqrt_eq_zero hrad_nonneg, mul_eq_zero, hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ sq_nonneg (x ℓ i)), Finset.mem_univ,
    forall_true_left, sq_eq_zero_iff]

/-- Linear homogeneity of `rmsNoiseScale` with respect to the noise level `η`. -/
theorem rmsNoiseScale_mul_eta {m N : ℕ} (c η : ℝ)
    (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) :
    rmsNoiseScale (c * η) x i = c * rmsNoiseScale η x i := by simp [rmsNoiseScale_apply, mul_assoc]

/-- Positive-homogeneous scaling of `rmsNoiseScale` with respect to scalar state rescaling `c • x`
for `0 ≤ c` (and in particular for `0 < c`). -/
theorem rmsNoiseScale_smul_of_nonneg {m N : ℕ} (η : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) :
    rmsNoiseScale η (c • x) i = c * rmsNoiseScale η x i := by
  rw [rmsNoiseScale_apply, rmsNoiseScale_apply]
  have hsq : (∑ ℓ : Fin (m + 1), (c * x ℓ i) ^ 2) = c ^ 2 * ∑ ℓ : Fin (m + 1), (x ℓ i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hrad : (1 / (m : ℝ)) * ∑ ℓ : Fin (m + 1), ((c • x) ℓ i) ^ 2 =
      c ^ 2 * ((1 / (m : ℝ)) * ∑ ℓ : Fin (m + 1), (x ℓ i) ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hsq]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; ring

theorem rmsNoiseScale_smul_of_pos {m N : ℕ} (η : ℝ) {c : ℝ} (hc : 0 < c)
    (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) :
    rmsNoiseScale η (c • x) i = c * rmsNoiseScale η x i :=
  rmsNoiseScale_smul_of_nonneg η hc.le x i

/-- Sign-reflection invariance of `rmsNoiseScale` in the clean trajectory `x`. -/
theorem rmsNoiseScale_neg {m N : ℕ} (η : ℝ) (x : Fin (m + 1) → Fin N → ℝ) (i : Fin N) :
    rmsNoiseScale η (-x) i = rmsNoiseScale η x i := by simp [rmsNoiseScale_apply]

/-- Corrupted sampled trajectory $\hat{x}_i(t_\ell)$ obtained from a clean trajectory `x` by
perturbing snapshots `ℓ ∈ I` with `rmsNoiseScale η x i * ε ℓ i` while leaving snapshots `ℓ ∉ I`
untouched. -/
noncomputable def corruptTrajectory {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    (I : Finset (Fin (m + 1))) (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    (ℓ : Fin (m + 1)) (i : Fin N) : ℝ :=
  if ℓ ∈ I then x ℓ i + rmsNoiseScale η x i * ε ℓ i else x ℓ i

lemma corruptTrajectory_def {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    (I : Finset (Fin (m + 1))) (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ) :
    corruptTrajectory x I η ε =
      fun ℓ i ↦ if ℓ ∈ I then x ℓ i + rmsNoiseScale η x i * ε ℓ i else x ℓ i := rfl

@[simp, grind =]
lemma corruptTrajectory_apply {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    (I : Finset (Fin (m + 1))) (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    (ℓ : Fin (m + 1)) (i : Fin N) :
    corruptTrajectory x I η ε ℓ i =
      if ℓ ∈ I then x ℓ i + rmsNoiseScale η x i * ε ℓ i else x ℓ i := rfl

/-- At an outlier snapshot index `ℓ ∈ I`, `corruptTrajectory` adds the RMS-scaled perturbation
`rmsNoiseScale η x i * ε ℓ i`. -/
theorem corruptTrajectory_of_mem {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {ℓ : Fin (m + 1)} (hℓ : ℓ ∈ I) (i : Fin N) :
    corruptTrajectory x I η ε ℓ i = x ℓ i + rmsNoiseScale η x i * ε ℓ i := by
  simp [corruptTrajectory_apply, hℓ]

/-- At an uncorrupted snapshot index `ℓ ∉ I`, `corruptTrajectory` equals the clean state
`x ℓ i`. -/
theorem corruptTrajectory_of_notMem {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {ℓ : Fin (m + 1)} (hℓ : ℓ ∉ I) (i : Fin N) :
    corruptTrajectory x I η ε ℓ i = x ℓ i := by simp [corruptTrajectory_apply, hℓ]

/-- Snapshot-vector equality `corruptTrajectory x I η ε ℓ = x ℓ` at any `ℓ ∉ I`. -/
theorem corruptTrajectory_vec_of_notMem {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {ℓ : Fin (m + 1)} (hℓ : ℓ ∉ I) :
    corruptTrajectory x I η ε ℓ = x ℓ := by
  ext i; exact corruptTrajectory_of_notMem x η ε hℓ i

/-- With an empty outlier index set `I = ∅`, `corruptTrajectory` reproduces `x` identically. -/
theorem corruptTrajectory_empty {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ) :
    corruptTrajectory x ∅ η ε = x := by
  ext ℓ i; simp [corruptTrajectory_apply]

/-- At zero noise level `η = 0`, `corruptTrajectory` reproduces `x` identically. -/
theorem corruptTrajectory_zero_eta {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    (I : Finset (Fin (m + 1))) (ε : Fin (m + 1) → Fin N → ℝ) :
    corruptTrajectory x I 0 ε = x := by
  ext ℓ i; simp [corruptTrajectory_apply]

/-- With zero noise realization `ε = 0`, `corruptTrajectory` reproduces `x` identically. -/
theorem corruptTrajectory_zero_noise {m N : ℕ} (x : Fin (m + 1) → Fin N → ℝ)
    (I : Finset (Fin (m + 1))) (η : ℝ) :
    corruptTrajectory x I η 0 = x := by
  ext ℓ i; simp [corruptTrajectory_apply]

/-- Stencil-neighborhood snapshot isolation: if `ℓ ∉ stencilNeighborhood I`, then every grid index
`k` within unit distance of `ℓ` (`k.val ≤ ℓ.val + 1` and `ℓ.val ≤ k.val + 1`) satisfies `k ∉ I`,
and therefore `corruptTrajectory x I η ε k = x k`. -/
theorem corruptTrajectory_eq_of_notMem_stencilNeighborhood {m N : ℕ}
    (x : Fin (m + 1) → Fin N → ℝ) {I : Finset (Fin (m + 1))} (η : ℝ)
    (ε : Fin (m + 1) → Fin N → ℝ) {ℓ k : Fin (m + 1)}
    (hℓ : ℓ ∉ stencilNeighborhood I)
    (hk1 : k.val ≤ ℓ.val + 1) (hk2 : ℓ.val ≤ k.val + 1) :
    corruptTrajectory x I η ε k = x k := by
  refine corruptTrajectory_vec_of_notMem x η ε fun hk_mem ↦ hℓ ?_
  exact mem_stencilNeighborhood.mpr ⟨k, hk_mem, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- In particular, any snapshot `ℓ ∉ stencilNeighborhood I` is itself uncorrupted:
`corruptTrajectory x I η ε ℓ = x ℓ`. -/
theorem corruptTrajectory_self_of_notMem_stencilNeighborhood {m N : ℕ}
    (x : Fin (m + 1) → Fin N → ℝ) {I : Finset (Fin (m + 1))} (η : ℝ)
    (ε : Fin (m + 1) → Fin N → ℝ) {ℓ : Fin (m + 1)}
    (hℓ : ℓ ∉ stencilNeighborhood I) :
    corruptTrajectory x I η ε ℓ = x ℓ :=
  corruptTrajectory_eq_of_notMem_stencilNeighborhood x η ε hℓ (by omega) (by omega)

/-- Library-matrix row isolation: for any candidate feature library `θ` and any grid index
`ℓ ∉ stencilNeighborhood I`, the `ℓ`-th row of `libraryMatrix θ (corruptTrajectory x I η ε)`
coincides with the clean row `libraryMatrix θ x ℓ`. -/
theorem libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood {m N d : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {ℓ : Fin (m + 1)} (hℓ : ℓ ∉ stencilNeighborhood I) :
    libraryMatrix θ (corruptTrajectory x I η ε) ℓ = libraryMatrix θ x ℓ := by
  ext j
  rw [libraryMatrix_apply, libraryMatrix_apply,
    corruptTrajectory_self_of_notMem_stencilNeighborhood x η ε hℓ]

/-- Finite-difference target isolation: for any grid index `ℓ ∉ stencilNeighborhood I` and state
coordinate `i : Fin N`, the 3-point finite-difference derivative estimate on
`corruptTrajectory x I η ε` at `ℓ` coincides with `centralFiniteDiff Δt x i ℓ`. -/
theorem centralFiniteDiff_corruptTrajectory_of_notMem_stencilNeighborhood {m N : ℕ}
    (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ) {I : Finset (Fin (m + 1))} (η : ℝ)
    (ε : Fin (m + 1) → Fin N → ℝ) (i : Fin N) {ℓ : Fin (m + 1)}
    (hℓ : ℓ ∉ stencilNeighborhood I) :
    centralFiniteDiff Δt (corruptTrajectory x I η ε) i ℓ = centralFiniteDiff Δt x i ℓ :=
  centralFiniteDiff_congr_stencil Δt fun _ hk1 hk2 ↦
    congrFun (corruptTrajectory_eq_of_notMem_stencilNeighborhood x η ε hℓ hk1 hk2) i

/-- Regression residual row isolation: outside `stencilNeighborhood I`, the SINDy regression
residual on `corruptTrajectory x I η ε` equals the clean regression residual for every candidate
coefficient vector `α : Fin d → ℝ`. -/
theorem residual_corruptTrajectory_of_notMem_stencilNeighborhood {m N d : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    (α : Fin d → ℝ) (i : Fin N) {ℓ : Fin (m + 1)}
    (hℓ : ℓ ∉ stencilNeighborhood I) :
    libraryMatrix θ (corruptTrajectory x I η ε) ℓ ⬝ᵥ α -
        centralFiniteDiff Δt (corruptTrajectory x I η ε) i ℓ =
      libraryMatrix θ x ℓ ⬝ᵥ α - centralFiniteDiff Δt x i ℓ := by
  rw [libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood θ x η ε hℓ,
    centralFiniteDiff_corruptTrajectory_of_notMem_stencilNeighborhood Δt x η ε i hℓ]

/-- Combined factor-3 inlier-budget and row-isolation guarantee: whenever `|I| ≤ q (m + 1)`, the
complement `Finset.univ \ stencilNeighborhood I` contains at least `targetInlierCount m 3 q`
snapshots on which both `libraryMatrix` and `centralFiniteDiff` agree identically with the clean
trajectory `x`. -/
theorem card_ge_targetInlierCount_and_uncorrupted_outside_stencil {m N d : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (I : Finset (Fin (m + 1))) {q : ℝ} (hq : (I.card : ℝ) ≤ q * (m + 1 : ℝ))
    (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ) :
    targetInlierCount m 3 q ≤ (Finset.univ \ stencilNeighborhood I).card ∧
      ∀ ℓ ∈ Finset.univ \ stencilNeighborhood I,
        libraryMatrix θ (corruptTrajectory x I η ε) ℓ = libraryMatrix θ x ℓ ∧
          ∀ i : Fin N,
            centralFiniteDiff Δt (corruptTrajectory x I η ε) i ℓ =
              centralFiniteDiff Δt x i ℓ := by
  rw [card_sdiff_stencilNeighborhood]
  refine ⟨targetInlierCount_three_le_uncorrupted_of_card_le I hq, fun ℓ hℓ ↦ ?_⟩
  have hnot : ℓ ∉ stencilNeighborhood I := (Finset.mem_sdiff.mp hℓ).2
  exact ⟨libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood θ x η ε hnot,
    fun i ↦ centralFiniteDiff_corruptTrajectory_of_notMem_stencilNeighborhood Δt x η ε i hnot⟩

end TrajectoryCorruptionAndStencilIsolation

end Papers.arxiv_2606_28584
