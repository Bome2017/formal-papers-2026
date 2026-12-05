module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihong Feng, Ali Hassan, Shuwen Sun,
   "Surrogate modeling for convection-dominated parametric problems based on error learning",
   arXiv:2605.29769, https://arxiv.org/abs/2605.29769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Parametric Full-Order Model, Residual Error Estimator, and POD-Greedy Basis Construction

Formalization of the parametric full-order model (FOM), backward-Euler time-discretized residual,
Euclidean residual error estimator, and POD-greedy reduced-basis construction from
*Surrogate modeling for convection-dominated parametric problems based on error learning*
by Lihong Feng, Ali Hassan, and Shuwen Sun (`arXiv:2605.29769`).

## Main declarations

- **Parametric FOM & discretization**: `ParametricOde`,
  `burgersPeriodicOde`, `burgersPeriodicOde_fin4_nondegenerate`,
  `ParametricOde.residual`, `ParametricOde.IsContinuousSolution`,
  `ParametricOde.hasDerivAt_unique_of_isContinuousSolution`,
  `ParametricOde.residual_eq_zero_of_isContinuousSolution`,
  `ParametricOde.backwardEulerResidual`,
  `ParametricOde.backwardEulerResidual_eq_zero_iff`.
- **Residual estimator & inline literal residual**: `residualErrorEstimator`,
  `residualErrorEstimator_nonneg`, `residualErrorEstimator_eq_zero_iff`,
  `residualErrorEstimator_eq_qNorm`,
  `ParametricOde.sec21LiteralResidual`,
  `ParametricOde.sec21LiteralResidual_eq_residual_sub`,
  `ParametricOde.sec21LiteralResidual_of_isContinuousSolution`,
  `sec21LiteralResidual_burgers_witness`.
- **POD-greedy deflation, SVD truncation, & basis enrichment**: `podGreedyDeflate`,
  `podGreedyDeflate_eq_one_sub_qOrthProj_mul`,
  `transpose_mul_podGreedyDeflate_eq_zero`, `concatCols`,
  `qOrthProj_concatCols`, `isQOrthonormal_concatCols`,
  `IsCompactSvd`, `exists_compactSvd`,
  `exists_compactSvd_of_le`, `prefixCols`,
  `isQOrthonormal_prefixCols`, `podGreedy_newMode_orth`,
  `transpose_mul_prefixCols_eq_zero_of_isCompactSvd`,
  `isQOrthonormal_concatCols_podGreedy`, `svdTailRatio`,
  `svdTailRatio_nonneg`, `svdTailRatio_le_one`,
  `svdTailRatio_zero_of_le`, `svdTailRatio_zero_eq_one`,
  `svdTailRatio_antitone`, `exists_svdTruncationOrder_lt`,
  `exists_pos_svdTruncationOrder_lt`.
- **POD-greedy loop guard**: `podGreedyLiteralCond`,
  `podGreedyRepairedCond`,
  `podGreedyLiteralCond_continues_when_converged`,
  `podGreedyLiteralCond_continues_witness`,
  `podGreedyRepairedCond_terminates`.

## Source correspondence

- `hybrid-nonintrusive-ROMs.tex`:
  - `\label{eq:fom}`, `\label{eq:resi}`, `\label{eq:resi1}`, and `\label{sec:results}` (1D Burgers
    discretization): `ParametricOde`, `burgersPeriodicOde`,
    `ParametricOde.residual`, `ParametricOde.IsContinuousSolution`,
    `ParametricOde.hasDerivAt_unique_of_isContinuousSolution`,
    `ParametricOde.residual_eq_zero_of_isContinuousSolution`,
    `ParametricOde.backwardEulerResidual`,
    `ParametricOde.backwardEulerResidual_eq_zero_iff`.
  - Section `\label{sec:RBM}`, residual error estimator (L150–151):
    `residualErrorEstimator`, `ParametricOde.sec21LiteralResidual`,
    `ParametricOde.sec21LiteralResidual_eq_residual_sub`,
    `ParametricOde.sec21LiteralResidual_of_isContinuousSolution`,
    `sec21LiteralResidual_burgers_witness`.
  - Algorithm `\label{alg:POD-greedy}` and SVD truncation criterion (L122–150):
    `podGreedyDeflate`, `podGreedyDeflate_eq_one_sub_qOrthProj_mul`,
    `transpose_mul_podGreedyDeflate_eq_zero`, `concatCols`,
    `isQOrthonormal_concatCols`, `IsCompactSvd`,
    `exists_compactSvd`, `exists_compactSvd_of_le`,
    `prefixCols`, `isQOrthonormal_prefixCols`,
    `podGreedy_newMode_orth`, `isQOrthonormal_concatCols_podGreedy`,
    `svdTailRatio`, `svdTailRatio_nonneg`,
    `svdTailRatio_le_one`, `svdTailRatio_zero_of_le`,
    `svdTailRatio_antitone`, `exists_svdTruncationOrder_lt`,
    `exists_pos_svdTruncationOrder_lt`, `podGreedyLiteralCond`,
    `podGreedyRepairedCond`,
    `podGreedyLiteralCond_continues_when_converged`,
    `podGreedyRepairedCond_terminates`.

## Formalization notes

Two statement discrepancies in `hybrid-nonintrusive-ROMs.tex` are
isolated and proved explicitly:

1. **Inline residual definition in `\label{sec:RBM}` (L151)**: The inline definition of `r(t, μ)`
   includes a spurious `- ũ(t, μ)` term absent from `eq:fom` (L111) and `eq:resi` (L186). On any
   exact solution of the FOM (`ParametricOde.IsContinuousSolution`),
   `ParametricOde.sec21LiteralResidual` evaluates to `-u t` rather than `0`, yielding a nonzero
   estimator `2` on the constant `1` solution of `burgersPeriodicOde 4 2`
   (`sec21LiteralResidual_burgers_witness`).
2. **Loop condition in `\label{alg:POD-greedy}` (L129)**: The `while` guard joins
   `η(μ⋆) > tol_RB` and `r̃ ≤ r_max` with disjunction (`∨`) instead of conjunction (`∧`). When
   `η ≤ tol_RB` and `r̃ ≤ r_max` (witnessed by `η = 0`, `tol_RB = 0.05`, `r̃ = 1`, `r_max = 44`),
   `podGreedyLiteralCond` remains `True` even though convergence is already reached, while
   `podGreedyRepairedCond` stops and terminates within `rMax + 1` steps whenever `r̃` increases by
   at least `1` per step.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2605_29769

/-! ### 1. Parametric Full-Order Model (FOM) -/

section ParametricFom

/-- Parametric time-dependent nonlinear ODE system of dimension `n` over parameter space `P`:
$E(\mu) \frac{d}{dt} \mathbf{u}(t, \mu) = A(\mu) \mathbf{u}(t, \mu) +
\mathbf{f}(\mathbf{u}(t, \mu), \mu) + B(t, \mu)$. -/
@[ext]
structure ParametricOde (P : Type*) (n : ℕ) where
  /-- Parameter-dependent mass/descriptor matrix $E(\mu) \in \mathbb{R}^{n \times n}$. -/
  E : P → Matrix (Fin n) (Fin n) ℝ
  /-- Parameter-dependent linear operator $A(\mu) \in \mathbb{R}^{n \times n}$. -/
  A : P → Matrix (Fin n) (Fin n) ℝ
  /-- Parameter-dependent nonlinear flux/reaction operator $\mathbf{f}(\mathbf{u}, \mu)$. -/
  f : (Fin n → ℝ) → P → (Fin n → ℝ)
  /-- Time- and parameter-dependent source vector $B(t, \mu) \in \mathbb{R}^n$. -/
  B : ℝ → P → (Fin n → ℝ)

/-- Periodic backward finite-difference spatial discretization of the 1D inviscid Burgers'
equation $\partial_t u + \frac{1}{2} \partial_x (u^2) = 0$ on $[0, L]$ with `n` grid cells and
$\Delta x = L / n$. -/
noncomputable def burgersPeriodicOde (n : ℕ) (L : ℝ) : ParametricOde ℝ n where
  E := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)
  A := fun _ ↦ 0
  f := fun u _ k ↦ -(u k ^ 2 - u ⟨(k.1 + n - 1) % n, Nat.mod_lt _ k.pos⟩ ^ 2) / (2 * (L / n))
  B := fun _ _ ↦ 0

/-- Definitional expansion of `burgersPeriodicOde`. -/
theorem burgersPeriodicOde_def (n : ℕ) (L : ℝ) :
    burgersPeriodicOde n L =
      { E := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)
        A := fun _ ↦ 0
        f := fun u _ k ↦
          -(u k ^ 2 - u ⟨(k.1 + n - 1) % n, Nat.mod_lt _ k.pos⟩ ^ 2) / (2 * (L / n))
        B := fun _ _ ↦ 0 } := rfl

@[simp, grind =]
theorem burgersPeriodicOde_E (n : ℕ) (L μ : ℝ) :
    (burgersPeriodicOde n L).E μ = 1 := rfl

@[simp, grind =]
theorem burgersPeriodicOde_A (n : ℕ) (L μ : ℝ) :
    (burgersPeriodicOde n L).A μ = 0 := rfl

@[simp, grind =]
theorem burgersPeriodicOde_f (n : ℕ) (L : ℝ) (u : Fin n → ℝ) (μ : ℝ) (k : Fin n) :
    (burgersPeriodicOde n L).f u μ k =
      -(u k ^ 2 - u ⟨(k.1 + n - 1) % n, Nat.mod_lt _ k.pos⟩ ^ 2) / (2 * (L / n)) := rfl

@[simp, grind =]
theorem burgersPeriodicOde_B (n : ℕ) (L t μ : ℝ) :
    (burgersPeriodicOde n L).B t μ = 0 := rfl

/-- Non-vacuity witness for `ParametricOde` on `burgersPeriodicOde 4 2` (`n = 4 ≥ 2`): constant
states are equilibria while nonconstant profiles have nonzero nonlinear Burgers flux. -/
theorem burgersPeriodicOde_fin4_nondegenerate :
    let M : ParametricOde ℝ 4 := burgersPeriodicOde 4 2
    M.E 1 = 1 ∧ M.A 1 = 0 ∧ M.B 0 1 = 0 ∧
      M.f (fun _ ↦ 1) 1 = 0 ∧ M.f (fun i ↦ (i : ℝ)) 1 ≠ 0 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · ext k
    simp
  · intro h
    have h1 := congrFun h 1
    simp only [burgersPeriodicOde_f, Pi.zero_apply] at h1
    norm_num at h1

section OdeCalculus

variable {P : Type*} {n : ℕ}

/-- Continuous-time FOM residual vector at state trajectory `u`, time `t`, and velocity `du`:
$E(\mu)\, du - A(\mu)\, u(t) - f(u(t), \mu) - B(t, \mu)$. -/
def ParametricOde.residual (M : ParametricOde P n) (μ : P) (u : ℝ → Fin n → ℝ)
    (t : ℝ) (du : Fin n → ℝ) : Fin n → ℝ :=
  M.E μ *ᵥ du - M.A μ *ᵥ u t - M.f (u t) μ - M.B t μ

/-- Definitional expansion of `ParametricOde.residual`. -/
theorem ParametricOde.residual_def (M : ParametricOde P n) (μ : P) (u : ℝ → Fin n → ℝ)
    (t : ℝ) (du : Fin n → ℝ) :
    M.residual μ u t du = M.E μ *ᵥ du - M.A μ *ᵥ u t - M.f (u t) μ - M.B t μ := rfl

@[simp, grind =]
theorem ParametricOde.residual_apply (M : ParametricOde P n) (μ : P) (u : ℝ → Fin n → ℝ)
    (t : ℝ) (du : Fin n → ℝ) (i : Fin n) :
    M.residual μ u t du i =
      (M.E μ *ᵥ du) i - (M.A μ *ᵥ u t) i - M.f (u t) μ i - M.B t μ i := rfl

/-- Exact continuous solution predicate on `[0, T]` with initial value `u₀ μ`, formulated via
`HasDerivAt` so derivative uniqueness holds cleanly on all `[0, T]` including endpoints. -/
def ParametricOde.IsContinuousSolution (M : ParametricOde P n) (T : ℝ)
    (u₀ : P → Fin n → ℝ) (μ : P) (u : ℝ → Fin n → ℝ) : Prop :=
  u 0 = u₀ μ ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ du, HasDerivAt u du t ∧ M.E μ *ᵥ du = M.A μ *ᵥ u t + M.f (u t) μ + M.B t μ

/-- Definitional expansion of `ParametricOde.IsContinuousSolution`. -/
theorem ParametricOde.isContinuousSolution_def (M : ParametricOde P n) (T : ℝ)
    (u₀ : P → Fin n → ℝ) (μ : P) (u : ℝ → Fin n → ℝ) :
    M.IsContinuousSolution T u₀ μ u ↔
      u 0 = u₀ μ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ∃ du, HasDerivAt u du t ∧ M.E μ *ᵥ du = M.A μ *ᵥ u t + M.f (u t) μ + M.B t μ :=
  Iff.rfl

@[simp, grind =]
theorem ParametricOde.isContinuousSolution_iff (M : ParametricOde P n) (T : ℝ)
    (u₀ : P → Fin n → ℝ) (μ : P) (u : ℝ → Fin n → ℝ) :
    M.IsContinuousSolution T u₀ μ u ↔
      u 0 = u₀ μ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ∃ du, HasDerivAt u du t ∧ M.E μ *ᵥ du = M.A μ *ᵥ u t + M.f (u t) μ + M.B t μ :=
  Iff.rfl

/-- At every `t ∈ [0, T]`, a continuous solution of `M` admits a unique `HasDerivAt` derivative
vector `du` satisfying the FOM equation. -/
theorem ParametricOde.hasDerivAt_unique_of_isContinuousSolution {M : ParametricOde P n} {T : ℝ}
    {u₀ : P → Fin n → ℝ} {μ : P} {u : ℝ → Fin n → ℝ}
    (hsol : M.IsContinuousSolution T u₀ μ u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∃! du : Fin n → ℝ, HasDerivAt u du t ∧
      M.E μ *ᵥ du = M.A μ *ᵥ u t + M.f (u t) μ + M.B t μ := by
  obtain ⟨du, hdu, heq⟩ := ((M.isContinuousSolution_def T u₀ μ u).mp hsol).2 t ht
  exact ⟨du, ⟨hdu, heq⟩, fun du' ⟨hdu', _⟩ ↦ hdu'.unique hdu⟩

/-- Any `HasDerivAt` derivative of a continuous solution at `t ∈ [0, T]` annihilates
`ParametricOde.residual`. -/
theorem ParametricOde.residual_eq_zero_of_isContinuousSolution {M : ParametricOde P n} {T : ℝ}
    {u₀ : P → Fin n → ℝ} {μ : P} {u : ℝ → Fin n → ℝ}
    (hsol : M.IsContinuousSolution T u₀ μ u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {du : Fin n → ℝ} (hdu : HasDerivAt u du t) :
    M.residual μ u t du = 0 := by
  obtain ⟨du', ⟨hdu', heq⟩, _⟩ := M.hasDerivAt_unique_of_isContinuousSolution hsol ht
  have hEq : du = du' := hdu.unique hdu'
  subst hEq
  rw [M.residual_def, heq]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  ring

/-- Backward-Euler time-discretized residual at step size `dt`, current time `tCurr`, previous
state `uPrev`, and current state `uCurr`. -/
noncomputable def ParametricOde.backwardEulerResidual (M : ParametricOde P n) (dt : ℝ) (μ : P)
    (tCurr : ℝ) (uPrev uCurr : Fin n → ℝ) : Fin n → ℝ :=
  (1 / dt) • (M.E μ *ᵥ uCurr) - (1 / dt) • (M.E μ *ᵥ uPrev) -
    M.A μ *ᵥ uCurr - M.f uCurr μ - M.B tCurr μ

/-- Definitional expansion of `ParametricOde.backwardEulerResidual`. -/
theorem ParametricOde.backwardEulerResidual_def (M : ParametricOde P n) (dt : ℝ) (μ : P)
    (tCurr : ℝ) (uPrev uCurr : Fin n → ℝ) :
    M.backwardEulerResidual dt μ tCurr uPrev uCurr =
      (1 / dt) • (M.E μ *ᵥ uCurr) - (1 / dt) • (M.E μ *ᵥ uPrev) -
        M.A μ *ᵥ uCurr - M.f uCurr μ - M.B tCurr μ := rfl

@[simp, grind =]
theorem ParametricOde.backwardEulerResidual_apply (M : ParametricOde P n) (dt : ℝ) (μ : P)
    (tCurr : ℝ) (uPrev uCurr : Fin n → ℝ) (i : Fin n) :
    M.backwardEulerResidual dt μ tCurr uPrev uCurr i =
      (1 / dt) * (M.E μ *ᵥ uCurr) i - (1 / dt) * (M.E μ *ᵥ uPrev) i -
        (M.A μ *ᵥ uCurr) i - M.f uCurr μ i - M.B tCurr μ i := rfl

/-- For positive step size `0 < dt`, vanishing of `ParametricOde.backwardEulerResidual` is
equivalent to the backward-Euler step equation
$E(\mu)(u_{\mathrm{curr}} - u_{\mathrm{prev}}) =
\Delta t (A(\mu) u_{\mathrm{curr}} + f(u_{\mathrm{curr}}, \mu) + B(t_{\mathrm{curr}}, \mu))$. -/
theorem ParametricOde.backwardEulerResidual_eq_zero_iff (M : ParametricOde P n) {dt : ℝ}
    (hdt : 0 < dt) (μ : P) (tCurr : ℝ) (uPrev uCurr : Fin n → ℝ) :
    M.backwardEulerResidual dt μ tCurr uPrev uCurr = 0 ↔
      M.E μ *ᵥ uCurr - M.E μ *ᵥ uPrev =
        dt • (M.A μ *ᵥ uCurr + M.f uCurr μ + M.B tCurr μ) := by
  have hdt_ne : dt ≠ 0 := hdt.ne'
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [ParametricOde.backwardEulerResidual_apply, Pi.zero_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hfac :
      (1 / dt) * (M.E μ *ᵥ uCurr) i - (1 / dt) * (M.E μ *ᵥ uPrev) i -
        (M.A μ *ᵥ uCurr) i - M.f uCurr μ i - M.B tCurr μ i =
      (1 / dt) * (((M.E μ *ᵥ uCurr) i - (M.E μ *ᵥ uPrev) i) -
        dt * ((M.A μ *ᵥ uCurr) i + M.f uCurr μ i + M.B tCurr μ i)) := by
    field_simp [hdt_ne]
    ring
  rw [hfac, mul_eq_zero, one_div, inv_eq_zero, or_iff_right hdt_ne, sub_eq_zero]

end OdeCalculus

end ParametricFom

/-! ### 2. Residual Error Estimator & Inline Residual Discrepancy -/

section ResidualEstimator

/-- Residual-based POD-greedy error estimator $\eta(\mu) = \|r(T, \mu)\|_2$, defined via
`NumericalAnalysis.l2GridNorm`. -/
noncomputable def residualErrorEstimator {n : ℕ} (rT : Fin n → ℝ) : ℝ :=
  NumericalAnalysis.l2GridNorm rT

/-- Definitional expansion of `residualErrorEstimator`. -/
theorem residualErrorEstimator_def {n : ℕ} (rT : Fin n → ℝ) :
    residualErrorEstimator rT = NumericalAnalysis.l2GridNorm rT := rfl

@[simp, grind =]
theorem residualErrorEstimator_zero {n : ℕ} :
    residualErrorEstimator (0 : Fin n → ℝ) = 0 := by
  rw [residualErrorEstimator_def, NumericalAnalysis.l2GridNorm_zero]

@[simp, grind =]
theorem residualErrorEstimator_neg {n : ℕ} (rT : Fin n → ℝ) :
    residualErrorEstimator (-rT) = residualErrorEstimator rT := by
  rw [residualErrorEstimator_def, residualErrorEstimator_def, NumericalAnalysis.l2GridNorm_neg]

/-- Nonnegativity of `residualErrorEstimator`. -/
theorem residualErrorEstimator_nonneg {n : ℕ} (rT : Fin n → ℝ) :
    0 ≤ residualErrorEstimator rT :=
  NumericalAnalysis.l2GridNorm_nonneg rT

/-- Definiteness of `residualErrorEstimator`: it vanishes iff `rT = 0`. -/
theorem residualErrorEstimator_eq_zero_iff {n : ℕ} (rT : Fin n → ℝ) :
    residualErrorEstimator rT = 0 ↔ rT = 0 :=
  NumericalAnalysis.l2GridNorm_eq_zero_iff rT

/-- Identification of `residualErrorEstimator` with the unweighted matrix $Q$-norm
`Matrix.qNorm 1 rT`. -/
theorem residualErrorEstimator_eq_qNorm {n : ℕ} (rT : Fin n → ℝ) :
    residualErrorEstimator rT = Matrix.qNorm 1 rT := by
  rw [residualErrorEstimator_def, NumericalAnalysis.l2GridNorm_def, Matrix.qNorm_def,
    Matrix.qNormSq_one]
  congr 1
  simp only [dotProduct, sq]

variable {P : Type*} {n : ℕ}

/-- Literal inline residual formula from `\label{sec:RBM}` (`hybrid-nonintrusive-ROMs.tex:151`),
which includes a spurious `- u t` term relative to `ParametricOde.residual`. -/
def ParametricOde.sec21LiteralResidual (M : ParametricOde P n) (μ : P) (u : ℝ → Fin n → ℝ)
    (t : ℝ) (du : Fin n → ℝ) : Fin n → ℝ :=
  M.E μ *ᵥ du - u t - M.A μ *ᵥ u t - M.f (u t) μ - M.B t μ

/-- Definitional expansion of `ParametricOde.sec21LiteralResidual`. -/
theorem ParametricOde.sec21LiteralResidual_def (M : ParametricOde P n) (μ : P)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (du : Fin n → ℝ) :
    M.sec21LiteralResidual μ u t du =
      M.E μ *ᵥ du - u t - M.A μ *ᵥ u t - M.f (u t) μ - M.B t μ := rfl

@[simp, grind =]
theorem ParametricOde.sec21LiteralResidual_apply (M : ParametricOde P n) (μ : P)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (du : Fin n → ℝ) (i : Fin n) :
    M.sec21LiteralResidual μ u t du i =
      (M.E μ *ᵥ du) i - u t i - (M.A μ *ᵥ u t) i - M.f (u t) μ i - M.B t μ i := rfl

/-- Exact discrepancy identity between `ParametricOde.sec21LiteralResidual` and the true FOM
residual `ParametricOde.residual`. -/
theorem ParametricOde.sec21LiteralResidual_eq_residual_sub (M : ParametricOde P n) (μ : P)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (du : Fin n → ℝ) :
    M.sec21LiteralResidual μ u t du = M.residual μ u t du - u t := by
  ext i
  simp only [ParametricOde.sec21LiteralResidual_apply, ParametricOde.residual_apply, Pi.sub_apply]
  ring

/-- Along any exact continuous FOM solution at `t ∈ [0, T]`, `ParametricOde.sec21LiteralResidual`
evaluates to `-u t` and its residual estimator equals `NumericalAnalysis.l2GridNorm (u t)`. -/
theorem ParametricOde.sec21LiteralResidual_of_isContinuousSolution {M : ParametricOde P n}
    {T : ℝ} {u₀ : P → Fin n → ℝ} {μ : P} {u : ℝ → Fin n → ℝ}
    (hsol : M.IsContinuousSolution T u₀ μ u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {du : Fin n → ℝ} (hdu : HasDerivAt u du t) :
    M.sec21LiteralResidual μ u t du = -u t ∧
      residualErrorEstimator (M.sec21LiteralResidual μ u t du) =
        NumericalAnalysis.l2GridNorm (u t) := by
  have hres : M.residual μ u t du = 0 := M.residual_eq_zero_of_isContinuousSolution hsol ht hdu
  have hlit : M.sec21LiteralResidual μ u t du = -u t := by
    rw [M.sec21LiteralResidual_eq_residual_sub, hres, zero_sub]
  refine ⟨hlit, ?_⟩
  rw [hlit, residualErrorEstimator_def, NumericalAnalysis.l2GridNorm_neg]

/-- Concrete Burgers counterexample for the literal residual discrepancy in `\label{sec:RBM}`: on
the exact constant solution `u ≡ 1` of `burgersPeriodicOde 4 2` on `[0, 0.5]` at `μ = 1.0`, the
true residual and estimator vanish while `sec21LiteralResidual` equals `-1` with estimator
`2 ≠ 0`. -/
theorem sec21LiteralResidual_burgers_witness :
    let M : ParametricOde ℝ 4 := burgersPeriodicOde 4 2
    let u₀ : ℝ → Fin 4 → ℝ := fun _ _ ↦ 1
    let u : ℝ → Fin 4 → ℝ := fun _ _ ↦ 1
    M.IsContinuousSolution 0.5 u₀ 1.0 u ∧
      HasDerivAt u 0 0.5 ∧
      M.residual 1.0 u 0.5 0 = 0 ∧
      residualErrorEstimator (M.residual 1.0 u 0.5 0) = 0 ∧
      M.sec21LiteralResidual 1.0 u 0.5 0 = (fun _ ↦ -1) ∧
      residualErrorEstimator (M.sec21LiteralResidual 1.0 u 0.5 0) = 2 ∧
      residualErrorEstimator (M.sec21LiteralResidual 1.0 u 0.5 0) ≠ 0 := by
  let M : ParametricOde ℝ 4 := burgersPeriodicOde 4 2
  let u₀ : ℝ → Fin 4 → ℝ := fun _ _ ↦ 1
  let u : ℝ → Fin 4 → ℝ := fun _ _ ↦ 1
  have hderiv : ∀ t : ℝ, HasDerivAt u 0 t := fun t ↦ hasDerivAt_const t (fun _ : Fin 4 ↦ (1 : ℝ))
  have hsol : M.IsContinuousSolution 0.5 u₀ 1.0 u := by
    rw [M.isContinuousSolution_def]
    refine ⟨rfl, fun t _ ↦ ⟨0, hderiv t, ?_⟩⟩
    ext k
    simp [M, u]
  have ht : (0.5 : ℝ) ∈ Set.Icc (0 : ℝ) 0.5 := ⟨by norm_num, le_rfl⟩
  have hres : M.residual 1.0 u 0.5 0 = 0 :=
    M.residual_eq_zero_of_isContinuousSolution hsol ht (hderiv 0.5)
  have hlit_eval : M.sec21LiteralResidual 1.0 u 0.5 0 = fun _ ↦ -1 :=
    (M.sec21LiteralResidual_of_isContinuousSolution hsol ht (hderiv 0.5)).1
  have hest_lit : residualErrorEstimator (M.sec21LiteralResidual 1.0 u 0.5 0) = 2 := by
    rw [hlit_eval, residualErrorEstimator_def, NumericalAnalysis.l2GridNorm_def]
    have hsum : (∑ _i : Fin 4, ((-1 : ℝ)) ^ 2) = 4 := by norm_num
    rw [show (∑ i : Fin 4, (fun _ : Fin 4 ↦ (-1 : ℝ)) i ^ 2) = 4 from hsum,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hsol, hderiv 0.5, hres, ?_, hlit_eval, hest_lit, ?_⟩
  · rw [hres, residualErrorEstimator_zero]
  · rw [hest_lit]; norm_num

end ResidualEstimator

/-! ### 3. POD-Greedy Deflation, Compact SVD, and Tail Truncation -/

section PodGreedyDeflation

/-- Step 5 POD-greedy snapshot deflation $X - \tilde{V} (\tilde{V}^{\mathsf{T}} X)$ removing
the component of `X` spanned by the columns of `Vtilde`. -/
def podGreedyDeflate {n r m : ℕ} (Vtilde : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  X - Vtilde * (Vtildeᵀ * X)

/-- Definitional expansion of `podGreedyDeflate`. -/
theorem podGreedyDeflate_def {n r m : ℕ} (Vtilde : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    podGreedyDeflate Vtilde X = X - Vtilde * (Vtildeᵀ * X) := rfl

@[simp, grind =]
theorem podGreedyDeflate_apply {n r m : ℕ} (Vtilde : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    podGreedyDeflate Vtilde X i j = X i j - (Vtilde * (Vtildeᵀ * X)) i j := rfl

/-- When `Vtilde` has zero columns (`r = 0`), deflation leaves `X` unchanged (initial branch of
`\label{alg:POD-greedy}`). -/
@[simp, grind =]
theorem podGreedyDeflate_zero_cols {n m : ℕ} (Vtilde : Matrix (Fin n) (Fin 0) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    podGreedyDeflate Vtilde X = X := by
  ext i j
  simp [podGreedyDeflate_apply, Matrix.mul_apply]

/-- Projector factorization of `podGreedyDeflate`:
`podGreedyDeflate Vtilde X = (1 - Matrix.qOrthProj 1 Vtilde) * X`. -/
theorem podGreedyDeflate_eq_one_sub_qOrthProj_mul {n r m : ℕ}
    (Vtilde : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    podGreedyDeflate Vtilde X = (1 - Matrix.qOrthProj 1 Vtilde) * X := by
  rw [podGreedyDeflate_def, Matrix.qOrthProj_def, Matrix.mul_one, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc]

/-- Whenever `Vtilde` has orthonormal columns (`Matrix.IsQOrthonormal 1 Vtilde`), the deflated
snapshot matrix is orthogonal to `Vtilde`: `Vtildeᵀ * podGreedyDeflate Vtilde X = 0`. -/
theorem transpose_mul_podGreedyDeflate_eq_zero {n r m : ℕ}
    {Vtilde : Matrix (Fin n) (Fin r) ℝ} (hV : Matrix.IsQOrthonormal 1 Vtilde)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    Vtildeᵀ * podGreedyDeflate Vtilde X = 0 := by
  have hGram : Vtildeᵀ * Vtilde = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 Vtilde).mp hV
  rw [podGreedyDeflate_def, Matrix.mul_sub, ← Matrix.mul_assoc, hGram, Matrix.one_mul, sub_self]

/-- Column concatenation `[V₁, V₂]` of an `n × r₁` matrix and an `n × r₂` matrix. -/
def concatCols {n r₁ r₂ : ℕ} (V₁ : Matrix (Fin n) (Fin r₁) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) : Matrix (Fin n) (Fin (r₁ + r₂)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun k ↦ V₁ i k) (fun k ↦ V₂ i k) j

/-- Definitional expansion of `concatCols`. -/
theorem concatCols_def {n r₁ r₂ : ℕ} (V₁ : Matrix (Fin n) (Fin r₁) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    concatCols V₁ V₂ =
      Matrix.of fun i j ↦ Fin.addCases (fun k ↦ V₁ i k) (fun k ↦ V₂ i k) j := rfl

@[simp, grind =]
theorem concatCols_apply_castAdd {n r₁ r₂ : ℕ} (V₁ : Matrix (Fin n) (Fin r₁) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) (i : Fin n) (k : Fin r₁) :
    concatCols V₁ V₂ i (Fin.castAdd r₂ k) = V₁ i k := by
  simp [concatCols_def]

@[simp, grind =]
theorem concatCols_apply_natAdd {n r₁ r₂ : ℕ} (V₁ : Matrix (Fin n) (Fin r₁) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) (i : Fin n) (k : Fin r₂) :
    concatCols V₁ V₂ i (Fin.natAdd r₁ k) = V₂ i k := by
  simp [concatCols_def]

/-- Orthogonal projector additivity for `concatCols`:
`qOrthProj 1 (concatCols V₁ V₂) = qOrthProj 1 V₁ + qOrthProj 1 V₂`. -/
theorem qOrthProj_concatCols {n r₁ r₂ : ℕ} (V₁ : Matrix (Fin n) (Fin r₁) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    Matrix.qOrthProj 1 (concatCols V₁ V₂) = Matrix.qOrthProj 1 V₁ + Matrix.qOrthProj 1 V₂ := by
  rw [Matrix.qOrthProj_def, Matrix.qOrthProj_def, Matrix.qOrthProj_def,
    Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_add]
  simp only [concatCols_apply_castAdd, concatCols_apply_natAdd]

private lemma fin_castAdd_ne_natAdd {r₁ r₂ : ℕ} (a : Fin r₁) (b : Fin r₂) :
    Fin.castAdd r₂ a ≠ Fin.natAdd r₁ b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Concatenating two column-orthonormal matrices whose columns are mutually orthogonal yields a
column-orthonormal matrix whose Euclidean orthogonal projector is the sum of the projectors. -/
theorem isQOrthonormal_concatCols {n r₁ r₂ : ℕ} {V₁ : Matrix (Fin n) (Fin r₁) ℝ}
    {V₂ : Matrix (Fin n) (Fin r₂) ℝ} (h₁ : Matrix.IsQOrthonormal 1 V₁)
    (h₂ : Matrix.IsQOrthonormal 1 V₂) (horth : V₁ᵀ * V₂ = 0) :
    Matrix.IsQOrthonormal 1 (concatCols V₁ V₂) ∧
      Matrix.qOrthProj 1 (concatCols V₁ V₂) = Matrix.qOrthProj 1 V₁ + Matrix.qOrthProj 1 V₂ := by
  refine ⟨?_, qOrthProj_concatCols V₁ V₂⟩
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
  have h1' : V₁ᵀ * V₁ = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 V₁).mp h₁
  have h2' : V₂ᵀ * V₂ = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 V₂).mp h₂
  have horth' : V₂ᵀ * V₁ = 0 := by
    have ht := congrArg Matrix.transpose horth
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
  ext a b
  refine Fin.addCases (fun a₁ ↦ ?_) (fun a₂ ↦ ?_) a <;>
    refine Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b
  · have h := congrFun (congrFun h1' a₁) b₁
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, concatCols_apply_castAdd,
      Matrix.one_apply, Fin.castAdd_inj] using h
  · have h := congrFun (congrFun horth a₁) b₂
    have hne : Fin.castAdd r₂ a₁ ≠ Fin.natAdd r₁ b₂ := fin_castAdd_ne_natAdd a₁ b₂
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, concatCols_apply_castAdd,
      concatCols_apply_natAdd, Matrix.zero_apply, Matrix.one_apply_ne hne] using h
  · have h := congrFun (congrFun horth' a₂) b₁
    have hne : Fin.natAdd r₁ a₂ ≠ Fin.castAdd r₂ b₁ := (fin_castAdd_ne_natAdd b₁ a₂).symm
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, concatCols_apply_castAdd,
      concatCols_apply_natAdd, Matrix.zero_apply, Matrix.one_apply_ne hne] using h
  · have h := congrFun (congrFun h2' a₂) b₂
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, concatCols_apply_natAdd,
      Matrix.one_apply, Fin.natAdd_inj] using h

end PodGreedyDeflation

section CompactSvd

/-- Compact ordered real singular value decomposition `X = U * diagonal σ * Wᵀ` of inner
dimension `d`, with orthonormal columns `U`, `W` and nonnegative descending singular values `σ`. -/
def IsCompactSvd {n m d : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  Matrix.IsQOrthonormal 1 U ∧ Matrix.IsQOrthonormal 1 W ∧
    (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ X = U * Matrix.diagonal σ * Wᵀ

/-- Definitional expansion of `IsCompactSvd`. -/
theorem isCompactSvd_def {n m d : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    IsCompactSvd X U σ W ↔
      Matrix.IsQOrthonormal 1 U ∧ Matrix.IsQOrthonormal 1 W ∧
        (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ X = U * Matrix.diagonal σ * Wᵀ := Iff.rfl

@[simp, grind =]
theorem isCompactSvd_iff {n m d : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    IsCompactSvd X U σ W ↔
      Matrix.IsQOrthonormal 1 U ∧ Matrix.IsQOrthonormal 1 W ∧
        (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ X = U * Matrix.diagonal σ * Wᵀ := Iff.rfl

private lemma isQOrthonormal_one_of_orthonormal_euclidean {n d : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin n)} (hv : Orthonormal ℝ v) :
    Matrix.IsQOrthonormal 1 (Matrix.of fun i j ↦ v j i) := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
  ext a b
  have hinner : ⟪v a, v b⟫_ℝ = if a = b then 1 else 0 := (orthonormal_iff_ite.mp hv) a b
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hinner

/-- **Unconditional existence of a compact ordered real SVD** for any `n × m` matrix `X` with
inner dimension `min n m`. -/
theorem exists_compactSvd {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin (min n m)) ℝ) (σ : Fin (min n m) → ℝ)
      (W : Matrix (Fin m) (Fin (min n m)) ℝ), IsCompactSvd X U σ W := by
  let A := Matrix.toEuclideanLin X
  obtain ⟨v, w, hv, hw, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hdim : min (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) = min n m := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, min_comm]
  let e : Fin (min n m) ≃ Fin (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) := finCongr hdim.symm
  let U : Matrix (Fin n) (Fin (min n m)) ℝ := Matrix.of fun i k ↦ w (e k) i
  let σ : Fin (min n m) → ℝ := fun k ↦ A.singularValues (e k)
  let W : Matrix (Fin m) (Fin (min n m)) ℝ := Matrix.of fun j k ↦ v (e k) j
  refine ⟨U, σ, W, isQOrthonormal_one_of_orthonormal_euclidean (hw.comp _ e.injective),
    isQOrthonormal_one_of_orthonormal_euclidean (hv.comp _ e.injective),
    fun k ↦ A.singularValues_nonneg (e k), ?_, ?_⟩
  · intro a b hab
    exact A.singularValues_antitone hab
  · ext i j
    let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hL : (A ej) i = X i j := by
      simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, ej, WithLp.ofLp_toLp,
        Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    have hR : (A ej) i = (U * Matrix.diagonal σ * Wᵀ) i j := by
      rw [hA, LinearMap.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
        ← e.sum_comp, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.ofReal_real_eq_id, id_eq,
        Matrix.mul_diagonal, Matrix.transpose_apply, U, σ, W, Matrix.of_apply]
      have hinner : ⟪v (e k), ej⟫_ℝ = v (e k) j := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j]
        · simp [ej]
        · intro l _ hlj
          simp [ej, hlj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hinner]
      ring
    exact hL.symm.trans hR

/-- **Unconditional existence of a compact ordered real SVD** with inner dimension `m` whenever
`m ≤ n`. -/
theorem exists_compactSvd_of_le {n m : ℕ} (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin m) ℝ) (σ : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ),
      IsCompactSvd X U σ W := by
  obtain ⟨U₀, σ₀, W₀, hU₀, hW₀, hnonneg, hanti, hX⟩ := exists_compactSvd X
  let e : Fin m ≃ Fin (min n m) := finCongr (min_eq_right hmn).symm
  let U : Matrix (Fin n) (Fin m) ℝ := U₀.submatrix id e
  let σ : Fin m → ℝ := σ₀ ∘ e
  let W : Matrix (Fin m) (Fin m) ℝ := W₀.submatrix id e
  refine ⟨U, σ, W, ?_, ?_, fun j ↦ hnonneg (e j), fun _ _ hab ↦ hanti hab, ?_⟩
  · rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    have h := (Matrix.isQOrthonormal_def 1 U₀).mp hU₀
    rw [Matrix.mul_one] at h
    ext a b
    have hab := congrFun (congrFun h (e a)) (e b)
    simpa [U, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hab
  · rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    have h := (Matrix.isQOrthonormal_def 1 W₀).mp hW₀
    rw [Matrix.mul_one] at h
    ext a b
    have hab := congrFun (congrFun h (e a)) (e b)
    simpa [W, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hab
  · ext i j
    rw [hX, Matrix.mul_apply, ← e.sum_comp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [U, W, σ, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Function.comp_apply]

/-- Leading `r` columns `U(:, 1:r)` of an `n × d` matrix `U` (`r ≤ d`). -/
def prefixCols {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℝ) (r : ℕ) (hr : r ≤ d) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ U i (Fin.castLE hr j)

/-- Definitional expansion of `prefixCols`. -/
theorem prefixCols_def {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℝ) (r : ℕ) (hr : r ≤ d) :
    prefixCols U r hr = Matrix.of fun i j ↦ U i (Fin.castLE hr j) := rfl

@[simp, grind =]
theorem prefixCols_apply {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℝ) (r : ℕ) (hr : r ≤ d)
    (i : Fin n) (j : Fin r) :
    prefixCols U r hr i j = U i (Fin.castLE hr j) := rfl

/-- Selecting the leading `r ≤ d` columns preserves column orthonormality
(`Matrix.IsQOrthonormal 1`). -/
theorem isQOrthonormal_prefixCols {n d r : ℕ} {U : Matrix (Fin n) (Fin d) ℝ}
    (hU : Matrix.IsQOrthonormal 1 U) (hr : r ≤ d) :
    Matrix.IsQOrthonormal 1 (prefixCols U r hr) := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one] at hU ⊢
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hr a)) (Fin.castLE hr b)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, prefixCols_apply, Matrix.one_apply,
    (Fin.castLE_injective hr).eq_iff] using hab

/-- Any left singular vector `U(:, j)` corresponding to a strictly positive singular value
`0 < σ j` of an orthogonalized matrix `X` (`Vtildeᵀ * X = 0`) is orthogonal to `Vtilde`. -/
theorem podGreedy_newMode_orth {n r m d : ℕ} {Vtilde : Matrix (Fin n) (Fin r) ℝ}
    {X : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin n) (Fin d) ℝ} {σ : Fin d → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} (hsvd : IsCompactSvd X U σ W)
    (horth : Vtildeᵀ * X = 0) {j : Fin d} (hσ : 0 < σ j) :
    Vtildeᵀ *ᵥ (fun i ↦ U i j) = 0 := by
  obtain ⟨_, hW, _, _, hX⟩ := (isCompactSvd_def X U σ W).mp hsvd
  have hWGram : Wᵀ * W = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 W).mp hW
  let wj : Fin m → ℝ := fun k ↦ W k j
  have hW_mul : Wᵀ *ᵥ wj = Pi.single j (1 : ℝ) := by
    ext l
    have hlj := congrFun (congrFun hWGram l) j
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, wj,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hlj
  have hX_mul : X *ᵥ wj = σ j • (fun i ↦ U i j) := by
    rw [hX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW_mul]
    ext i
    simp [Matrix.mulVec_single, mul_comm]
  have hzero : σ j • (Vtildeᵀ *ᵥ (fun i ↦ U i j)) = 0 := by
    rw [← Matrix.mulVec_smul, ← hX_mul, Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]
  exact (smul_eq_zero.mp hzero).resolve_left hσ.ne'

/-- When `Vtildeᵀ * X = 0` and the first `r ≤ d` singular values of `X` are strictly positive,
`Vtildeᵀ * prefixCols U r hr = 0`. -/
theorem transpose_mul_prefixCols_eq_zero_of_isCompactSvd {n r₀ m d r : ℕ}
    {Vtilde : Matrix (Fin n) (Fin r₀) ℝ} {X : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin d) ℝ} {σ : Fin d → ℝ} {W : Matrix (Fin m) (Fin d) ℝ}
    (hsvd : IsCompactSvd X U σ W) (horth : Vtildeᵀ * X = 0) (hr : r ≤ d)
    (hpos : ∀ j : Fin r, 0 < σ (Fin.castLE hr j)) :
    Vtildeᵀ * prefixCols U r hr = 0 := by
  ext i j
  have hcol := congrFun (podGreedy_newMode_orth hsvd horth (hpos j)) i
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, prefixCols_apply, Matrix.zero_apply,
    Pi.zero_apply] using hcol

/-- End-to-end POD-greedy basis enrichment step: deflating `X₀` against column-orthonormal
`Vtilde`, taking a compact SVD of `podGreedyDeflate Vtilde X₀`, and appending `r ≤ d` leading left
singular vectors with positive singular values produces a column-orthonormal augmented basis
`concatCols Vtilde (prefixCols U r hr)` with additive orthogonal projector. -/
theorem isQOrthonormal_concatCols_podGreedy {n r₀ m d r : ℕ}
    {Vtilde : Matrix (Fin n) (Fin r₀) ℝ} (hV : Matrix.IsQOrthonormal 1 Vtilde)
    {X₀ : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin n) (Fin d) ℝ} {σ : Fin d → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} (hsvd : IsCompactSvd (podGreedyDeflate Vtilde X₀) U σ W)
    (hr : r ≤ d) (hpos : ∀ j : Fin r, 0 < σ (Fin.castLE hr j)) :
    Matrix.IsQOrthonormal 1 (concatCols Vtilde (prefixCols U r hr)) ∧
      Matrix.qOrthProj 1 (concatCols Vtilde (prefixCols U r hr)) =
        Matrix.qOrthProj 1 Vtilde + Matrix.qOrthProj 1 (prefixCols U r hr) := by
  have hU : Matrix.IsQOrthonormal 1 U := ((isCompactSvd_def _ U σ W).mp hsvd).1
  have hnew : Matrix.IsQOrthonormal 1 (prefixCols U r hr) := isQOrthonormal_prefixCols hU hr
  have horth : Vtildeᵀ * podGreedyDeflate Vtilde X₀ = 0 :=
    transpose_mul_podGreedyDeflate_eq_zero hV X₀
  have hVnew : Vtildeᵀ * prefixCols U r hr = 0 :=
    transpose_mul_prefixCols_eq_zero_of_isCompactSvd hsvd horth hr hpos
  exact isQOrthonormal_concatCols hV hnew hVnew

/-- Non-vacuity and non-tautology witness for `IsCompactSvd` on a `3 × 2` matrix: `(1, 0)`-basis
gives a compact SVD of `Matrix.of fun i j ↦ if i.1 = j.1 then if j = 0 then 2 else 1 else 0`,
whereas zero matrices fail `IsCompactSvd`. -/
theorem isCompactSvd_witness_fin32 :
    let X : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then (if j = 0 then 2 else 1) else 0
    let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let σ : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsCompactSvd X U σ W ∧ ¬ IsCompactSvd X 0 σ W := by
  dsimp only
  let X : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (if j = 0 then 2 else 1) else 0
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let σ : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.isQOrthonormal_def, Matrix.mul_one, Matrix.transpose_one, Matrix.mul_one]
  · intro j; fin_cases j <;> norm_num [σ]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]
  · have h0 := ((isCompactSvd_def X 0 σ W).mp h).1
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one, Matrix.transpose_zero, Matrix.zero_mul] at h0
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00

end CompactSvd

section SvdTailRatio

/-- SVD singular-value tail ratio from `\label{alg:POD-greedy}` (L149):
$\left(\sum_{j = r_s}^{d - 1} \sigma_j\right) / \left(\sum_{j = 0}^{d - 1} \sigma_j\right)$
(in 0-indexed `Fin d`). -/
noncomputable def svdTailRatio {d : ℕ} (σ : Fin d → ℝ) (rs : ℕ) : ℝ :=
  (∑ j : Fin d, if rs ≤ j.1 then σ j else 0) / (∑ j : Fin d, σ j)

/-- Definitional expansion of `svdTailRatio`. -/
theorem svdTailRatio_def {d : ℕ} (σ : Fin d → ℝ) (rs : ℕ) :
    svdTailRatio σ rs =
      (∑ j : Fin d, if rs ≤ j.1 then σ j else 0) / (∑ j : Fin d, σ j) := rfl

/-- When `d ≤ rs`, every `Fin d` index satisfies `j.1 < rs`, so `svdTailRatio σ rs = 0`. -/
theorem svdTailRatio_zero_of_le {d : ℕ} (σ : Fin d → ℝ) {rs : ℕ} (hrs : d ≤ rs) :
    svdTailRatio σ rs = 0 := by
  rw [svdTailRatio_def]
  have hnum : (∑ j : Fin d, if rs ≤ j.1 then σ j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hlt : ¬ rs ≤ j.1 := not_le.mpr (lt_of_lt_of_le j.isLt hrs)
      simp [hlt]
  rw [hnum, zero_div]

@[simp, grind =]
theorem svdTailRatio_self {d : ℕ} (σ : Fin d → ℝ) :
    svdTailRatio σ d = 0 :=
  svdTailRatio_zero_of_le σ le_rfl

/-- At `rs = 0` with strictly positive singular-value sum, `svdTailRatio σ 0 = 1`. -/
theorem svdTailRatio_zero_eq_one {d : ℕ} {σ : Fin d → ℝ} (hpos : 0 < ∑ j : Fin d, σ j) :
    svdTailRatio σ 0 = 1 := by
  rw [svdTailRatio_def]
  have hnum : (∑ j : Fin d, if (0 : ℕ) ≤ j.1 then σ j else 0) = ∑ j : Fin d, σ j :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hnum, div_self hpos.ne']

/-- Nonnegativity of `svdTailRatio` for nonnegative singular values. -/
theorem svdTailRatio_nonneg {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, 0 ≤ σ j) (rs : ℕ) :
    0 ≤ svdTailRatio σ rs := by
  rw [svdTailRatio_def]
  refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ hσ j)
  split_ifs
  · exact hσ j
  · exact le_rfl

/-- Unit upper bound `svdTailRatio σ rs ≤ 1` for nonnegative singular values. -/
theorem svdTailRatio_le_one {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, 0 ≤ σ j) (rs : ℕ) :
    svdTailRatio σ rs ≤ 1 := by
  rw [svdTailRatio_def]
  have hden : 0 ≤ ∑ j : Fin d, σ j := Finset.sum_nonneg fun j _ ↦ hσ j
  rcases hden.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · refine (div_le_one hpos).mpr (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · exact hσ j

/-- Antitonicity of `svdTailRatio σ` in the truncation order `rs` when `∀ j, 0 ≤ σ j`. -/
theorem svdTailRatio_antitone {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, 0 ≤ σ j) :
    Antitone (svdTailRatio σ) := by
  intro r₁ r₂ hr
  rw [svdTailRatio_def, svdTailRatio_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_)
    (Finset.sum_nonneg fun j _ ↦ hσ j)
  split_ifs with h₂ h₁ h₁
  · exact le_rfl
  · exact absurd (hr.trans h₂) h₁
  · exact hσ j
  · exact le_rfl

/-- For every `0 < tolSvd`, there exists `rs ≤ d` satisfying `svdTailRatio σ rs < tolSvd`. -/
theorem exists_svdTruncationOrder_lt {d : ℕ} (σ : Fin d → ℝ) {tolSvd : ℝ}
    (htol : 0 < tolSvd) : ∃ rs ≤ d, svdTailRatio σ rs < tolSvd :=
  ⟨d, le_rfl, by simpa only [svdTailRatio_self] using htol⟩

/-- Under nonnegative descending singular values with positive total sum and `0 < tolSvd ≤ 1`,
the least truncation order `rs` achieving `svdTailRatio σ rs < tolSvd` satisfies `1 ≤ rs ≤ d` and
every retained singular value `σ j` (`j < rs`) is strictly positive. -/
theorem exists_pos_svdTruncationOrder_lt {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, 0 ≤ σ j)
    (hanti : Antitone σ) (hsum : 0 < ∑ j : Fin d, σ j) {tolSvd : ℝ}
    (htol : 0 < tolSvd) (htol1 : tolSvd ≤ 1) :
    ∃ (rs : ℕ) (hrs : rs ≤ d), 1 ≤ rs ∧ svdTailRatio σ rs < tolSvd ∧
      ∀ j : Fin rs, 0 < σ (Fin.castLE hrs j) := by
  classical
  have hex : ∃ rs : ℕ, svdTailRatio σ rs < tolSvd := ⟨d, by simpa using htol⟩
  let rs : ℕ := Nat.find hex
  have hrs_lt : svdTailRatio σ rs < tolSvd := Nat.find_spec hex
  have hrs_le : rs ≤ d := Nat.find_le (by simpa using htol)
  have hrs_pos : 1 ≤ rs := by
    by_contra h0
    have hrs0 : rs = 0 := by omega
    have h1 : svdTailRatio σ 0 = 1 := svdTailRatio_zero_eq_one hsum
    linarith [hrs0 ▸ hrs_lt]
  have hprev : tolSvd ≤ svdTailRatio σ (rs - 1) := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (Nat.sub_lt hrs_pos zero_lt_one) hlt
  have hdiff : svdTailRatio σ rs < svdTailRatio σ (rs - 1) := lt_of_lt_of_le hrs_lt hprev
  let last : Fin d := ⟨rs - 1, by omega⟩
  have hlast_pos : 0 < σ last := by
    by_contra hle
    have hlast0 : σ last = 0 := le_antisymm (not_lt.mp hle) (hσ last)
    have heq_num :
        (∑ j : Fin d, if rs ≤ j.1 then σ j else 0) =
          ∑ j : Fin d, if rs - 1 ≤ j.1 then σ j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 = rs - 1
      · have hjeq : j = last := Fin.ext hj
        simp [hjeq, hlast0]
      · have hiff : rs ≤ j.1 ↔ rs - 1 ≤ j.1 := by omega
        simp [hiff]
    have heq_ratio : svdTailRatio σ rs = svdTailRatio σ (rs - 1) := by
      rw [svdTailRatio_def, svdTailRatio_def, heq_num]
    linarith
  refine ⟨rs, hrs_le, hrs_pos, hrs_lt, fun j ↦ ?_⟩
  have hjle : Fin.castLE hrs_le j ≤ last := by
    change j.1 ≤ rs - 1
    omega
  exact lt_of_lt_of_le hlast_pos (hanti hjle)

end SvdTailRatio

/-! ### 4. POD-Greedy Loop Guard Discrepancy -/

section LoopCondition

/-- Literal loop condition from `\label{alg:POD-greedy}` (`hybrid-nonintrusive-ROMs.tex:129`),
joining the error check and basis-size bound with logical disjunction (`∨`). -/
def podGreedyLiteralCond (η tolRB : ℝ) (rTilde rMax : ℕ) : Prop :=
  η > tolRB ∨ rTilde ≤ rMax

/-- Definitional expansion of `podGreedyLiteralCond`. -/
theorem podGreedyLiteralCond_def (η tolRB : ℝ) (rTilde rMax : ℕ) :
    podGreedyLiteralCond η tolRB rTilde rMax ↔ η > tolRB ∨ rTilde ≤ rMax := Iff.rfl

@[simp, grind =]
theorem podGreedyLiteralCond_iff (η tolRB : ℝ) (rTilde rMax : ℕ) :
    podGreedyLiteralCond η tolRB rTilde rMax ↔ η > tolRB ∨ rTilde ≤ rMax := Iff.rfl

/-- Repaired loop condition for `\label{alg:POD-greedy}`, joining the error check and basis-size
bound with logical conjunction (`∧`). -/
def podGreedyRepairedCond (η tolRB : ℝ) (rTilde rMax : ℕ) : Prop :=
  η > tolRB ∧ rTilde ≤ rMax

/-- Definitional expansion of `podGreedyRepairedCond`. -/
theorem podGreedyRepairedCond_def (η tolRB : ℝ) (rTilde rMax : ℕ) :
    podGreedyRepairedCond η tolRB rTilde rMax ↔ η > tolRB ∧ rTilde ≤ rMax := Iff.rfl

@[simp, grind =]
theorem podGreedyRepairedCond_iff (η tolRB : ℝ) (rTilde rMax : ℕ) :
    podGreedyRepairedCond η tolRB rTilde rMax ↔ η > tolRB ∧ rTilde ≤ rMax := Iff.rfl

/-- Whenever the error estimator already meets tolerance (`η ≤ tolRB`) while `rTilde ≤ rMax`, the
literal `∨` guard keeps iterating whereas the repaired `∧` guard stops. -/
theorem podGreedyLiteralCond_continues_when_converged {η tolRB : ℝ} {rTilde rMax : ℕ}
    (hconv : η ≤ tolRB) (hbudget : rTilde ≤ rMax) :
    podGreedyLiteralCond η tolRB rTilde rMax ∧ ¬ podGreedyRepairedCond η tolRB rTilde rMax := by
  refine ⟨Or.inr hbudget, fun h ↦ ?_⟩
  exact not_lt_of_ge hconv ((podGreedyRepairedCond_def η tolRB rTilde rMax).mp h).1

/-- Concrete Burgers-regime witness (`tol_RB = 0.05`, `r_max = 44`) showing that at `η = 0`,
`r̃ = 1`, `podGreedyLiteralCond` remains `True` while `podGreedyRepairedCond` is `False`. -/
theorem podGreedyLiteralCond_continues_witness :
    podGreedyLiteralCond 0 0.05 1 44 ∧ ¬ podGreedyRepairedCond 0 0.05 1 44 :=
  podGreedyLiteralCond_continues_when_converged (by norm_num) (by decide)

/-- Under the repaired conjunction guard, if every active step increases the basis dimension `r` by
at least `1`, the loop terminates at some step `k ≤ rMax + 1`. -/
theorem podGreedyRepairedCond_terminates (η : ℕ → ℝ) (tolRB : ℝ) (r : ℕ → ℕ) (rMax : ℕ)
    (hstep : ∀ step, podGreedyRepairedCond (η step) tolRB (r step) rMax →
      r step + 1 ≤ r (step + 1)) :
    ∃ k ≤ rMax + 1, ¬ podGreedyRepairedCond (η k) tolRB (r k) rMax := by
  by_contra h
  push Not at h
  have hgrow : ∀ k ≤ rMax + 1, k ≤ r k := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_le : k ≤ rMax + 1 := Nat.le_of_succ_le hk
      have ihk : k ≤ r k := ih hk_le
      have hcond : podGreedyRepairedCond (η k) tolRB (r k) rMax := h k hk_le
      exact Nat.le_trans (Nat.succ_le_succ ihk) (hstep k hcond)
  have hlast : rMax + 1 ≤ r (rMax + 1) := hgrow (rMax + 1) le_rfl
  have hbudget : r (rMax + 1) ≤ rMax :=
    ((podGreedyRepairedCond_def _ _ _ _).mp (h (rMax + 1) le_rfl)).2
  omega

end LoopCondition

end Papers.arxiv_2605_29769
