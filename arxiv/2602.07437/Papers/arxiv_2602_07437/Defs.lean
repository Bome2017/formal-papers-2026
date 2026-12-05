module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmen Scalone, Nicola Guglielmi,
   "Convergence of a Low-Rank Strang Splitting for Stiff Matrix Differential Equations",
   arXiv:2602.07437v1, https://arxiv.org/abs/2602.07437v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Rank Strang Splitting for Stiff Matrix Differential Equations: Definitions

Core definitions, operators, integrators, and standing assumptions for the low-rank Strang
splitting of stiff Sylvester-type matrix differential equations
`Ẋ(t) = A X(t) + X(t) A^* + G(t, X(t))`, `X(t₀) = X⁰` over `ℂ^{m × m}` equipped with the
canonical Frobenius norm `Matrix.matrixFrobNorm`.

## Main declarations

- `Papers.arxiv_2602_07437.sylvesterOp`: linear operator `Z ↦ A * Z + Z * Aᴴ`.
- `Papers.arxiv_2602_07437.phiA`: exact linear flow `Φ_τ^A(Z) = exp (τ • A) * Z * exp (τ • Aᴴ)`.
- `Papers.arxiv_2602_07437.IsMatrixOdeSol`: classical solution predicate for the full matrix ODE.
- `Papers.arxiv_2602_07437.IsNonlinearFlow`: exact solution-operator predicate `Φ_τ^G` for
  `Ẋ₂(t) = G(t, X₂(t))`.
- `Papers.arxiv_2602_07437.strangStep`: full-rank Strang splitting step
  `S_τ = Φ_{τ/2}^A ∘ Φ_τ^G ∘ Φ_{τ/2}^A` (and time-indexed variant `strangStepAt`).
- `Papers.arxiv_2602_07437.lowRankManifold`: fixed-rank manifold
  `M_r = {Y ∈ ℂ^{m × m} | Y.rank = r}`.
- `Papers.arxiv_2602_07437.IsProjectedLowRankSol`: mild/variation-of-constants projected
  evolution `Y(t)` using `Matrix.lowRankTangentProj`.
- `Papers.arxiv_2602_07437.IsColOrthBasis`, `Papers.arxiv_2602_07437.IsRankTrunc`,
  `Papers.arxiv_2602_07437.IsAdaptiveRankTrunc`: canonical column-orthonormalization (`orth`),
  best rank-`r`, and adaptive SVD truncation specs.
- `Papers.arxiv_2602_07437.IsAugBugCoreStep`, `Papers.arxiv_2602_07437.IsMidpointBugStep`:
  the augmented BUG and second-order midpoint BUG (`BUG2`) integrators `Φ̃_τ^G`.
- `Papers.arxiv_2602_07437.lowRankStrangStepAt`: low-rank Strang splitting step `S̃_τ`.
- `Papers.arxiv_2602_07437.StandingHypotheses`, `Papers.arxiv_2602_07437.Assumption1`:
  standing setup and Assumption 1 (`(a)`–`(d)`) of `arXiv:2602.07437v1`.
- `Papers.arxiv_2602_07437.errSp`, `Papers.arxiv_2602_07437.errDelta`,
  `Papers.arxiv_2602_07437.errLr`: global error decomposition `E^n_sp`, `E^n_δ`, `E^n_lr`.

## Source correspondence

- `ultima_versione.tex` (`arXiv:2602.07437v1`):
  - Eq. `\label{eq}` (L109-111): `IsMatrixOdeSol`.
  - Section `\label{split}` (L138-174), Eq. `\label{strang}` (L156): `phiA`, `IsNonlinearFlow`,
    `strangStep`, `strangStepAt`.
  - Section `\label{lrsol}` (L178-226), Eqs. `\label{approx_strang}`, `\label{method}`:
    `lowRankManifold`, `lowRankStrangStepAt`, `lowRankStrangIterate`.
  - Section `\label{sec:aug-BUG}` & `\label{sec:midpoint-bug}` (L246-341), Eq.
    `\label{adaptive_formula}` (L335): `IsColOrthBasis`, `IsRankTrunc`, `IsAugBugCoreStep`,
    `IsMidpointBugStep`.
  - Section `\label{conv_theorem}` (L359-453), Eq. `\label{delta}` (L363),
    `Assumption \ref{hp_split}` (L379-425): `StandingHypotheses`, `Assumption1`, `errSp`,
    `errDelta`, `errLr`.

## Formalization notes

- In `ultima_versione.tex:388`, Assumption 1(a) writes `A Z + Z Aᵀ` while Eq. (1) (`L110`),
  Assumption 1(d) (`L421`), and the proofs (`L611`, `L676`, `L699`, `L783`, `L798`) use `Aᴴ`;
  `Assumption1.parabolicSmoothing` uses `sylvesterOp A Z = A * Z + Z * Aᴴ`, and our
  `Counterexamples.lean` refutations satisfy both forms because the counterexample matrices `A`
  are real symmetric (`Aᵀ = Aᴴ`).
- In `ultima_versione.tex:153-163`, `Φ_τ^G` is written without an explicit start time `t_{k-1}`
  even though subproblem (3) is non-autonomous (`G(t, X₂(t))`); we provide both autonomous
  `strangStep` and time-indexed `strangStepAt` for full fidelity.
-/

@[expose] public section

namespace Papers.arxiv_2602_07437

open Filter MeasureTheory Set
open scoped Matrix

/-! ### 1. Matrix Frobenius Norm Setup and Sylvester Linear Flow -/

section LinearFlow

variable {m : ℕ}

/-- Linear Sylvester operator `Z ↦ A * Z + Z * Aᴴ` on `Matrix (Fin m) (Fin m) ℂ`. -/
def sylvesterOp (A Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  A * Z + Z * Aᴴ

/-- Definitional expansion of `sylvesterOp`. -/
theorem sylvesterOp_def (A Z : Matrix (Fin m) (Fin m) ℂ) :
    sylvesterOp A Z = A * Z + Z * Aᴴ := rfl

@[simp]
theorem sylvesterOp_zero (A : Matrix (Fin m) (Fin m) ℂ) : sylvesterOp A 0 = 0 := by
  simp [sylvesterOp_def]

@[simp]
theorem sylvesterOp_add (A Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ) :
    sylvesterOp A (Z₁ + Z₂) = sylvesterOp A Z₁ + sylvesterOp A Z₂ := by
  simp only [sylvesterOp_def, Matrix.mul_add, Matrix.add_mul]
  abel

@[simp]
theorem sylvesterOp_smul (A : Matrix (Fin m) (Fin m) ℂ) (c : ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    sylvesterOp A (c • Z) = c • sylvesterOp A Z := by
  simp [sylvesterOp_def, smul_add]

/-- Exact solution operator `Φ_τ^A(Z) = exp (τ • A) * Z * exp (τ • Aᴴ)` of the linear
Sylvester subproblems `Ẋ₁ = A X₁ + X₁ Aᴴ`.

Here `NormedSpace.exp` is evaluated in the `L2Operator` normed algebra on
`Matrix (Fin m) (Fin m) ℂ` (its series agrees with the entrywise/Frobenius matrix exponential
since all norms on a finite-dimensional complex matrix algebra are equivalent). -/
noncomputable def phiA (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  open scoped Matrix.Norms.L2Operator in
  NormedSpace.exp ((τ : ℂ) • A) * Z * NormedSpace.exp ((τ : ℂ) • Aᴴ)

/-- Definitional expansion of `phiA`. -/
theorem phiA_def (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    phiA A τ Z =
      (open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp ((τ : ℂ) • A) * Z * NormedSpace.exp ((τ : ℂ) • Aᴴ)) := rfl

@[simp]
theorem phiA_zero_time (A Z : Matrix (Fin m) (Fin m) ℂ) : phiA A 0 Z = Z := by
  open scoped Matrix.Norms.L2Operator in
  simp [phiA_def]

@[simp]
theorem phiA_zero_mat (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) : phiA A τ 0 = 0 := by
  simp [phiA_def]

@[simp]
theorem phiA_add_mat (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    (Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ) :
    phiA A τ (Z₁ + Z₂) = phiA A τ Z₁ + phiA A τ Z₂ := by
  simp only [phiA_def, Matrix.mul_add, Matrix.add_mul]

@[simp]
theorem phiA_sub_mat (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    (Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ) :
    phiA A τ (Z₁ - Z₂) = phiA A τ Z₁ - phiA A τ Z₂ := by
  simp only [phiA_def, Matrix.mul_sub, Matrix.sub_mul]

@[simp]
theorem phiA_smul_mat (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (c : ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    phiA A τ (c • Z) = c • phiA A τ Z := by
  simp [phiA_def]

/-- Semigroup property `Φ_{t₁}^A (Φ_{t₂}^A Z) = Φ_{t₁ + t₂}^A Z`. -/
theorem phiA_phiA (A : Matrix (Fin m) (Fin m) ℂ) (t₁ t₂ : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    phiA A t₁ (phiA A t₂ Z) = phiA A (t₁ + t₂) Z := by
  open scoped Matrix.Norms.L2Operator in
  simp only [phiA_def]
  have hcomm (M : Matrix (Fin m) (Fin m) ℂ) (s t : ℂ) : Commute (s • M) (t • M) :=
    (Commute.refl M).smul_left s |>.smul_right t
  have h1 : NormedSpace.exp ((t₁ : ℂ) • A) * NormedSpace.exp ((t₂ : ℂ) • A) =
      NormedSpace.exp (((t₁ + t₂ : ℝ) : ℂ) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (hcomm A (t₁ : ℂ) (t₂ : ℂ))]
    push_cast; rw [add_smul]
  have h2 : NormedSpace.exp ((t₂ : ℂ) • Aᴴ) * NormedSpace.exp ((t₁ : ℂ) • Aᴴ) =
      NormedSpace.exp (((t₁ + t₂ : ℝ) : ℂ) • Aᴴ) := by
    rw [← Matrix.exp_add_of_commute _ _ (hcomm Aᴴ (t₂ : ℂ) (t₁ : ℂ))]
    push_cast; rw [add_comm ((t₂ : ℂ) • Aᴴ), ← add_smul]
  calc
    NormedSpace.exp ((t₁ : ℂ) • A) *
        (NormedSpace.exp ((t₂ : ℂ) • A) * Z * NormedSpace.exp ((t₂ : ℂ) • Aᴴ)) *
        NormedSpace.exp ((t₁ : ℂ) • Aᴴ)
      = (NormedSpace.exp ((t₁ : ℂ) • A) * NormedSpace.exp ((t₂ : ℂ) • A)) * Z *
          (NormedSpace.exp ((t₂ : ℂ) • Aᴴ) * NormedSpace.exp ((t₁ : ℂ) • Aᴴ)) := by
          simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (((t₁ + t₂ : ℝ) : ℂ) • A) * Z *
          NormedSpace.exp (((t₁ + t₂ : ℝ) : ℂ) • Aᴴ) := by
          rw [h1, h2]

end LinearFlow

/-! ### 2. Full Matrix ODE, Nonlinear Subproblem, and Full-Rank Strang Splitting -/

section MatrixODE

variable {m : ℕ}

/-- Classical solution predicate for Eq. (1) of `arXiv:2602.07437`:
`Ẋ(t) = A X(t) + X(t) Aᴴ + G(t, X(t))` on `[t₀, T]` with `X(t₀) = X⁰`.
Here derivatives are taken with respect to the Frobenius normed vector space structure on
`Matrix (Fin m) (Fin m) ℂ`. -/
def IsMatrixOdeSol (A : Matrix (Fin m) (Fin m) ℂ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ T : ℝ) (X0 : Matrix (Fin m) (Fin m) ℂ)
    (X : ℝ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  X t₀ = X0 ∧
    open scoped Matrix.Norms.Frobenius in
    ContinuousOn X (Icc t₀ T) ∧
      ∀ t ∈ Icc t₀ T,
        HasDerivWithinAt X (sylvesterOp A (X t) + G t (X t)) (Icc t₀ T) t

/-- Definitional expansion of `IsMatrixOdeSol`. -/
theorem isMatrixOdeSol_def (A : Matrix (Fin m) (Fin m) ℂ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ T : ℝ) (X0 : Matrix (Fin m) (Fin m) ℂ)
    (X : ℝ → Matrix (Fin m) (Fin m) ℂ) :
    IsMatrixOdeSol A G t₀ T X0 X =
      (X t₀ = X0 ∧
        open scoped Matrix.Norms.Frobenius in
        ContinuousOn X (Icc t₀ T) ∧
          ∀ t ∈ Icc t₀ T,
            HasDerivWithinAt X (sylvesterOp A (X t) + G t (X t)) (Icc t₀ T) t) := rfl

/-- Exact solution operator predicate for subproblem (3): given initial state `Z` at time `t_start`,
`Φ_τ^G(t_start, Z)` equals `X₂(t_start + τ)` for a classical solution `X₂` of
`Ẋ₂(t) = G(t, X₂(t))` on `[t_start, t_start + τ]` with `X₂(t_start) = Z`. -/
def IsNonlinearFlow
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (t_start τ : ℝ), 0 ≤ τ → ∀ (Z : Matrix (Fin m) (Fin m) ℂ),
    ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      X₂ t_start = Z ∧
      X₂ (t_start + τ) = phiG t_start τ Z ∧
      open scoped Matrix.Norms.Frobenius in
      ContinuousOn X₂ (Icc t_start (t_start + τ)) ∧
        ∀ t ∈ Icc t_start (t_start + τ),
          HasDerivWithinAt X₂ (G t (X₂ t)) (Icc t_start (t_start + τ)) t

/-- Definitional expansion of `IsNonlinearFlow`. -/
theorem isNonlinearFlow_def
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) :
    IsNonlinearFlow G phiG =
      (∀ (t_start τ : ℝ), 0 ≤ τ → ∀ (Z : Matrix (Fin m) (Fin m) ℂ),
        ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
          X₂ t_start = Z ∧
          X₂ (t_start + τ) = phiG t_start τ Z ∧
          open scoped Matrix.Norms.Frobenius in
          ContinuousOn X₂ (Icc t_start (t_start + τ)) ∧
            ∀ t ∈ Icc t_start (t_start + τ),
              HasDerivWithinAt X₂ (G t (X₂ t)) (Icc t_start (t_start + τ)) t) := rfl

/-- Time-independent full-rank Strang splitting step (Eq. (5)):
`S_τ(Z) = Φ_{τ/2}^A (φ_τ^G (Φ_{τ/2}^A Z))`. -/
noncomputable def strangStep (A : Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  phiA A (τ / 2) (phiG τ (phiA A (τ / 2) Z))

/-- Definitional expansion of `strangStep`. -/
theorem strangStep_def (A : Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    strangStep A phiG τ Z = phiA A (τ / 2) (phiG τ (phiA A (τ / 2) Z)) := rfl

/-- Time-indexed full-rank Strang splitting step for non-autonomous `G`:
advances from time `t` by step size `τ`. -/
noncomputable def strangStepAt (A : Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  phiA A (τ / 2) (phiG t τ (phiA A (τ / 2) Z))

/-- Definitional expansion of `strangStepAt`. -/
theorem strangStepAt_def (A : Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    strangStepAt A phiG t τ Z = phiA A (τ / 2) (phiG t τ (phiA A (τ / 2) Z)) := rfl

/-- `n`-step iterate of the time-indexed Strang splitting starting at `t₀` with step `τ`. -/
noncomputable def strangIterate (A : Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) : ℕ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ
  | 0, Z => Z
  | n + 1, Z => strangStepAt A phiG (t₀ + (n : ℝ) * τ) τ (strangIterate A phiG t₀ τ n Z)

@[simp]
theorem strangIterate_zero (A : Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    strangIterate A phiG t₀ τ 0 Z = Z := rfl

@[simp]
theorem strangIterate_succ (A : Matrix (Fin m) (Fin m) ℂ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) (n : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    strangIterate A phiG t₀ τ (n + 1) Z =
      strangStepAt A phiG (t₀ + (n : ℝ) * τ) τ (strangIterate A phiG t₀ τ n Z) := rfl

/-- When `phiG` is independent of start time, `strangIterate` agrees with
`(strangStep A ψ τ)^[n]`. -/
theorem strangIterate_eq_iterate_of_autonomous (A : Matrix (Fin m) (Fin m) ℂ)
    (ψ : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) (n : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    strangIterate A (fun _ ↦ ψ) t₀ τ n Z = (strangStep A ψ τ)^[n] Z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [strangIterate_succ, Function.iterate_succ_apply', ih, strangStepAt_def, strangStep_def]

end MatrixODE

/-! ### 3. Low-Rank Manifold, Tangent Projection, and Projected Evolution -/

section LowRankManifold

variable {m : ℕ}

/-- Smooth manifold `M_r = {Y ∈ ℂ^{m × m} | rank(Y) = r}` of rank-`r` square matrices. -/
def lowRankManifold (m r : ℕ) : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {Y | Y.rank = r}

/-- Definitional expansion of `lowRankManifold`. -/
theorem lowRankManifold_def (m r : ℕ) :
    lowRankManifold m r = {Y : Matrix (Fin m) (Fin m) ℂ | Y.rank = r} := rfl

@[simp]
theorem mem_lowRankManifold_iff {m r : ℕ} {Y : Matrix (Fin m) (Fin m) ℂ} :
    Y ∈ lowRankManifold m r ↔ Y.rank = r := Iff.rfl

/-- Mild/variation-of-constants projected evolution `Y(t)` (Sec. 3.1, display at L371):
`Y(t) ∈ M_r` for all `t ∈ [t₀, T]` and
`Y(t) = Φ_{t - t₀}^A (Y⁰) + ∫ s in t₀..t, Φ_{t - s}^A (P(Y(s)) G(s, Y(s)))`. -/
def IsProjectedLowRankSol (A : Matrix (Fin m) (Fin m) ℂ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ T : ℝ) (r : ℕ) (Y0 : Matrix (Fin m) (Fin m) ℂ)
    (Y : ℝ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  Y t₀ = Y0 ∧
    (∀ t ∈ Icc t₀ T, Y t ∈ lowRankManifold m r) ∧
    open scoped Matrix.Norms.Frobenius in
    ContinuousOn Y (Icc t₀ T) ∧
      ∀ t ∈ Icc t₀ T,
        let _ : ENormedAddMonoid (Matrix (Fin m) (Fin m) ℂ) :=
          NormedAddCommGroup.toENormedAddCommMonoid.toENormedAddMonoid
        IntervalIntegrable
          (fun s ↦ phiA A (t - s) (Matrix.lowRankTangentProj (Y s) (G s (Y s))))
          volume t₀ t ∧
        Y t = phiA A (t - t₀) Y0 +
          ∫ s in t₀..t, phiA A (t - s) (Matrix.lowRankTangentProj (Y s) (G s (Y s)))

/-- Definitional expansion of `IsProjectedLowRankSol`. -/
theorem isProjectedLowRankSol_def (A : Matrix (Fin m) (Fin m) ℂ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ T : ℝ) (r : ℕ) (Y0 : Matrix (Fin m) (Fin m) ℂ)
    (Y : ℝ → Matrix (Fin m) (Fin m) ℂ) :
    IsProjectedLowRankSol A G t₀ T r Y0 Y =
      (Y t₀ = Y0 ∧
        (∀ t ∈ Icc t₀ T, Y t ∈ lowRankManifold m r) ∧
        open scoped Matrix.Norms.Frobenius in
        ContinuousOn Y (Icc t₀ T) ∧
          ∀ t ∈ Icc t₀ T,
            let _ : ENormedAddMonoid (Matrix (Fin m) (Fin m) ℂ) :=
              NormedAddCommGroup.toENormedAddCommMonoid.toENormedAddMonoid
            IntervalIntegrable
              (fun s ↦ phiA A (t - s) (Matrix.lowRankTangentProj (Y s) (G s (Y s))))
              volume t₀ t ∧
            Y t = phiA A (t - t₀) Y0 +
              ∫ s in t₀..t, phiA A (t - s) (Matrix.lowRankTangentProj (Y s) (G s (Y s)))) := rfl

end LowRankManifold

/-! ### 4. Augmented BUG, Midpoint BUG2, and Low-Rank Strang Splitting -/

section BugIntegrators

/-- Predicate expressing that `Q : Matrix (Fin m) (Fin k) ℂ` is a column-orthonormal basis
spanning the column space of `M : Matrix (Fin m) p ℂ` (`orth(M)` in Sections 2.3.1–2.3.2).
Equivalently `Qᴴ * Q = 1` and `Q * Qᴴ = Matrix.colProj M`. -/
def IsColOrthBasis {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p] {k : ℕ}
    (M : Matrix (Fin m) p ℂ) (Q : Matrix (Fin m) (Fin k) ℂ) : Prop :=
  Qᴴ * Q = 1 ∧ Q * Qᴴ = Matrix.colProj M

/-- Definitional expansion of `IsColOrthBasis`. -/
theorem isColOrthBasis_def {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p] {k : ℕ}
    (M : Matrix (Fin m) p ℂ) (Q : Matrix (Fin m) (Fin k) ℂ) :
    IsColOrthBasis M Q = (Qᴴ * Q = 1 ∧ Q * Qᴴ = Matrix.colProj M) := rfl

/-- Predicate expressing SVD truncation of `Y_bar` to rank `r` (exact rank-`r` best Frobenius
approximation) or adaptive rank `r₁ ≤ r_bar` satisfying the singular-value tail criterion
`(∑_{j = r₁ + 1}^{r_bar} σ_j^2)^{1/2} ≤ θ` (Eq. (2), `adaptive_formula`). -/
def IsRankTrunc {m : ℕ} (r : ℕ) (Ybar Y1 : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  Y1.rank ≤ r ∧
    ∀ W : Matrix (Fin m) (Fin m) ℂ, W.rank ≤ r →
      Matrix.matrixFrobNorm (Ybar - Y1) ≤ Matrix.matrixFrobNorm (Ybar - W)

/-- Definitional expansion of `IsRankTrunc`. -/
theorem isRankTrunc_def {m : ℕ} (r : ℕ) (Ybar Y1 : Matrix (Fin m) (Fin m) ℂ) :
    IsRankTrunc r Ybar Y1 =
      (Y1.rank ≤ r ∧
        ∀ W : Matrix (Fin m) (Fin m) ℂ, W.rank ≤ r →
          Matrix.matrixFrobNorm (Ybar - Y1) ≤ Matrix.matrixFrobNorm (Ybar - W)) := rfl

/-- Canonical `Matrix.bestRankApprox` from `PaperLib.Analysis.Matrix.LowRankTangent`
satisfies `IsRankTrunc`. -/
theorem isRankTrunc_bestRankApprox {m : ℕ} (r : ℕ) (Ybar : Matrix (Fin m) (Fin m) ℂ) :
    IsRankTrunc r Ybar (Matrix.bestRankApprox r Ybar) :=
  ⟨Matrix.rank_bestRankApprox_le r Ybar,
    fun _ hW ↦ by
      rw [← neg_sub (Matrix.bestRankApprox r Ybar) Ybar, Matrix.matrixFrobNorm_neg,
        ← neg_sub _ Ybar, Matrix.matrixFrobNorm_neg]
      exact Matrix.matrixFrobNorm_bestRankApprox_sub_le Ybar hW⟩

/-- Adaptive SVD rank-truncation criterion (Eq. `\eqref{adaptive_formula}`):
`(∑_{j = r₁ + 1}^{r̄} σ_j^2)^{1/2} ≤ θ` for the singular values `σ_j` of `S̄(t₁)`. -/
def IsAdaptiveRankTrunc {rBarU rBarV : ℕ} (θ : ℝ) (r₁ : ℕ)
    (Sbar1 : Matrix (Fin rBarU) (Fin rBarV) ℂ) : Prop :=
  r₁ ≤ min rBarV rBarU ∧
    Real.sqrt
      (∑ j ∈ Finset.univ.filter (fun j : Fin (min rBarV rBarU) ↦ r₁ ≤ (j : ℕ)),
        (Sbar1.toEuclideanLin.singularValues j) ^ 2) ≤ θ

/-- Definitional expansion of `IsAdaptiveRankTrunc`. -/
theorem isAdaptiveRankTrunc_def {rBarU rBarV : ℕ} (θ : ℝ) (r₁ : ℕ)
    (Sbar1 : Matrix (Fin rBarU) (Fin rBarV) ℂ) :
    IsAdaptiveRankTrunc θ r₁ Sbar1 =
      (r₁ ≤ min rBarV rBarU ∧
        Real.sqrt
          (∑ j ∈ Finset.univ.filter (fun j : Fin (min rBarV rBarU) ↦ r₁ ≤ (j : ℕ)),
            (Sbar1.toEuclideanLin.singularValues j) ^ 2) ≤ θ) := rfl

/-- Under the adaptive truncation criterion `IsAdaptiveRankTrunc θ r₁ Sbar1`, rank-`r₁`
SVD truncation of `Sbar1` incurs Frobenius error at most `θ`. -/
theorem matrixFrobNorm_sub_bestRankApprox_le_of_isAdaptiveRankTrunc
    {rBarU rBarV : ℕ} {θ : ℝ} {r₁ : ℕ}
    {Sbar1 : Matrix (Fin rBarU) (Fin rBarV) ℂ}
    (hadapt : IsAdaptiveRankTrunc θ r₁ Sbar1) :
    Matrix.matrixFrobNorm (Sbar1 - Matrix.bestRankApprox r₁ Sbar1) ≤ θ := by
  rw [← Matrix.matrixFrobNorm_neg, neg_sub]
  have hsq : Matrix.matrixFrobNorm (Matrix.bestRankApprox r₁ Sbar1 - Sbar1) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min rBarV rBarU) ↦ r₁ ≤ (j : ℕ)),
        (Sbar1.toEuclideanLin.singularValues j) ^ 2 := by
    rw [Matrix.matrixFrobNorm_bestRankApprox_sub_sq, Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv (finCongr (by simp only [Fintype.card_fin])) _ _ fun _ ↦ rfl
  rw [← Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg _), hsq]
  exact hadapt.2

/-- One step `[t₀, t₁]` (`t₁ = t₀ + τ`) of the augmented BUG integrator of Section 2.3.1
(`sec:aug-BUG`, producing the un-truncated rank-`r̂` matrix `Yhat1 = Uhat * Shat(t₁) * Vhatᴴ`). -/
def IsAugBugCoreStep {m r rHatU rHatV : ℕ}
    (F : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ)
    (U0 V0 : Matrix (Fin m) (Fin r) ℂ) (S0 : Matrix (Fin r) (Fin r) ℂ)
    (Uhat : Matrix (Fin m) (Fin rHatU) ℂ) (Vhat : Matrix (Fin m) (Fin rHatV) ℂ)
    (Shat1 : Matrix (Fin rHatU) (Fin rHatV) ℂ) : Prop :=
  ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℂ) (L : ℝ → Matrix (Fin m) (Fin r) ℂ)
    (Shat : ℝ → Matrix (Fin rHatU) (Fin rHatV) ℂ),
    open scoped Matrix.Norms.Frobenius in
    (K t₀ = U0 * S0 ∧
      ContinuousOn K (Icc t₀ (t₀ + τ)) ∧
      ∀ t ∈ Icc t₀ (t₀ + τ),
        HasDerivWithinAt K (F t (K t * V0ᴴ) * V0) (Icc t₀ (t₀ + τ)) t) ∧
    (L t₀ = V0 * S0ᴴ ∧
      ContinuousOn L (Icc t₀ (t₀ + τ)) ∧
      ∀ t ∈ Icc t₀ (t₀ + τ),
        HasDerivWithinAt L ((F t (U0 * (L t)ᴴ))ᴴ * U0) (Icc t₀ (t₀ + τ)) t) ∧
    IsColOrthBasis (Matrix.fromCols U0 (K (t₀ + τ))) Uhat ∧
    IsColOrthBasis (Matrix.fromCols V0 (L (t₀ + τ))) Vhat ∧
    (let Mhat := Uhatᴴ * U0
     let Nhat := Vhatᴴ * V0
     Shat t₀ = Mhat * S0 * Nhatᴴ ∧
       Shat (t₀ + τ) = Shat1 ∧
       ContinuousOn Shat (Icc t₀ (t₀ + τ)) ∧
       ∀ t ∈ Icc t₀ (t₀ + τ),
         HasDerivWithinAt Shat (Uhatᴴ * F t (Uhat * Shat t * Vhatᴴ) * Vhat)
           (Icc t₀ (t₀ + τ)) t)

/-- Definitional expansion of `IsAugBugCoreStep`. -/
theorem isAugBugCoreStep_def {m r rHatU rHatV : ℕ}
    (F : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ)
    (U0 V0 : Matrix (Fin m) (Fin r) ℂ) (S0 : Matrix (Fin r) (Fin r) ℂ)
    (Uhat : Matrix (Fin m) (Fin rHatU) ℂ) (Vhat : Matrix (Fin m) (Fin rHatV) ℂ)
    (Shat1 : Matrix (Fin rHatU) (Fin rHatV) ℂ) :
    IsAugBugCoreStep F t₀ τ U0 V0 S0 Uhat Vhat Shat1 =
      (∃ (K : ℝ → Matrix (Fin m) (Fin r) ℂ) (L : ℝ → Matrix (Fin m) (Fin r) ℂ)
        (Shat : ℝ → Matrix (Fin rHatU) (Fin rHatV) ℂ),
        open scoped Matrix.Norms.Frobenius in
        (K t₀ = U0 * S0 ∧
          ContinuousOn K (Icc t₀ (t₀ + τ)) ∧
          ∀ t ∈ Icc t₀ (t₀ + τ),
            HasDerivWithinAt K (F t (K t * V0ᴴ) * V0) (Icc t₀ (t₀ + τ)) t) ∧
        (L t₀ = V0 * S0ᴴ ∧
          ContinuousOn L (Icc t₀ (t₀ + τ)) ∧
          ∀ t ∈ Icc t₀ (t₀ + τ),
            HasDerivWithinAt L ((F t (U0 * (L t)ᴴ))ᴴ * U0) (Icc t₀ (t₀ + τ)) t) ∧
        IsColOrthBasis (Matrix.fromCols U0 (K (t₀ + τ))) Uhat ∧
        IsColOrthBasis (Matrix.fromCols V0 (L (t₀ + τ))) Vhat ∧
        (let Mhat := Uhatᴴ * U0
         let Nhat := Vhatᴴ * V0
         Shat t₀ = Mhat * S0 * Nhatᴴ ∧
           Shat (t₀ + τ) = Shat1 ∧
           ContinuousOn Shat (Icc t₀ (t₀ + τ)) ∧
           ∀ t ∈ Icc t₀ (t₀ + τ),
             HasDerivWithinAt Shat (Uhatᴴ * F t (Uhat * Shat t * Vhatᴴ) * Vhat)
               (Icc t₀ (t₀ + τ)) t)) := rfl

/-- One step `[t₀, t₀ + τ]` of the second-order midpoint BUG (`BUG2`) integrator
(Section 2.3.2, `sec:midpoint-bug`):
1. Midpoint prediction: augmented BUG step of size `τ / 2` producing
   `Yhat_half = Uhat * Shat_half * Vhatᴴ`.
2. Galerkin update: construct augmented bases `Ubar, Vbar` (`rBarU, rBarV ≤ 4 * r`) from
   `[Uhat, τ • F(t_{1/2}, Yhat_half) * Vhat]` and `[Vhat, τ • F(t_{1/2}, Yhat_half)ᴴ * Uhat]`.
3. Final integration: integrate `Ṡbar = Ubarᴴ F(t, Ubar Sbar Vbarᴴ) Vbar` from `t₀` to `t₀ + τ`
   with `Sbar(t₀) = (Ubarᴴ U₀) S₀ (Vbarᴴ V₀)ᴴ`, obtaining `Ybar1 = Ubar * Sbar(t₁) * Vbarᴴ`.
4. Truncation: SVD truncation `IsRankTrunc r Ybar1 Y1` to rank `≤ r`. -/
def IsMidpointBugStep {m : ℕ} (r : ℕ)
    (F : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) (Y0 Y1 : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ (U0 V0 : Matrix (Fin m) (Fin r) ℂ) (S0 : Matrix (Fin r) (Fin r) ℂ)
    (rHatU rHatV rBarU rBarV : ℕ)
    (Uhat : Matrix (Fin m) (Fin rHatU) ℂ) (Vhat : Matrix (Fin m) (Fin rHatV) ℂ)
    (ShatHalf : Matrix (Fin rHatU) (Fin rHatV) ℂ)
    (Ubar : Matrix (Fin m) (Fin rBarU) ℂ) (Vbar : Matrix (Fin m) (Fin rBarV) ℂ)
    (Sbar : ℝ → Matrix (Fin rBarU) (Fin rBarV) ℂ),
    U0ᴴ * U0 = 1 ∧ V0ᴴ * V0 = 1 ∧ Y0 = U0 * S0 * V0ᴴ ∧
    IsAugBugCoreStep F t₀ (τ / 2) U0 V0 S0 Uhat Vhat ShatHalf ∧
    let YhatHalf := Uhat * ShatHalf * Vhatᴴ
    let tHalf := t₀ + τ / 2
    rBarU ≤ 4 * r ∧ rBarV ≤ 4 * r ∧
    IsColOrthBasis (Matrix.fromCols Uhat (τ • (F tHalf YhatHalf * Vhat))) Ubar ∧
    IsColOrthBasis (Matrix.fromCols Vhat (τ • ((F tHalf YhatHalf)ᴴ * Uhat))) Vbar ∧
    (let Mbar := Ubarᴴ * U0
     let Nbar := Vbarᴴ * V0
     open scoped Matrix.Norms.Frobenius in
     Sbar t₀ = Mbar * S0 * Nbarᴴ ∧
       ContinuousOn Sbar (Icc t₀ (t₀ + τ)) ∧
       (∀ t ∈ Icc t₀ (t₀ + τ),
         HasDerivWithinAt Sbar (Ubarᴴ * F t (Ubar * Sbar t * Vbarᴴ) * Vbar)
           (Icc t₀ (t₀ + τ)) t) ∧
       IsRankTrunc r (Ubar * Sbar (t₀ + τ) * Vbarᴴ) Y1)

/-- Definitional expansion of `IsMidpointBugStep`. -/
theorem isMidpointBugStep_def {m : ℕ} (r : ℕ)
    (F : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) (Y0 Y1 : Matrix (Fin m) (Fin m) ℂ) :
    IsMidpointBugStep r F t₀ τ Y0 Y1 =
      (∃ (U0 V0 : Matrix (Fin m) (Fin r) ℂ) (S0 : Matrix (Fin r) (Fin r) ℂ)
        (rHatU rHatV rBarU rBarV : ℕ)
        (Uhat : Matrix (Fin m) (Fin rHatU) ℂ) (Vhat : Matrix (Fin m) (Fin rHatV) ℂ)
        (ShatHalf : Matrix (Fin rHatU) (Fin rHatV) ℂ)
        (Ubar : Matrix (Fin m) (Fin rBarU) ℂ) (Vbar : Matrix (Fin m) (Fin rBarV) ℂ)
        (Sbar : ℝ → Matrix (Fin rBarU) (Fin rBarV) ℂ),
        U0ᴴ * U0 = 1 ∧ V0ᴴ * V0 = 1 ∧ Y0 = U0 * S0 * V0ᴴ ∧
        IsAugBugCoreStep F t₀ (τ / 2) U0 V0 S0 Uhat Vhat ShatHalf ∧
        let YhatHalf := Uhat * ShatHalf * Vhatᴴ
        let tHalf := t₀ + τ / 2
        rBarU ≤ 4 * r ∧ rBarV ≤ 4 * r ∧
        IsColOrthBasis (Matrix.fromCols Uhat (τ • (F tHalf YhatHalf * Vhat))) Ubar ∧
        IsColOrthBasis (Matrix.fromCols Vhat (τ • ((F tHalf YhatHalf)ᴴ * Uhat))) Vbar ∧
        (let Mbar := Ubarᴴ * U0
         let Nbar := Vbarᴴ * V0
         open scoped Matrix.Norms.Frobenius in
         Sbar t₀ = Mbar * S0 * Nbarᴴ ∧
           ContinuousOn Sbar (Icc t₀ (t₀ + τ)) ∧
           (∀ t ∈ Icc t₀ (t₀ + τ),
             HasDerivWithinAt Sbar (Ubarᴴ * F t (Ubar * Sbar t * Vbarᴴ) * Vbar)
               (Icc t₀ (t₀ + τ)) t) ∧
           IsRankTrunc r (Ubar * Sbar (t₀ + τ) * Vbarᴴ) Y1)) := rfl

/-- Predicate expressing that `phiTildeG` implements the midpoint BUG2 operator on `[t₀, t₀ + τ]`
for rank-`r` inputs. -/
def IsMidpointBugOperator {m : ℕ} (r : ℕ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (t₀ τ : ℝ), 0 ≤ τ → ∀ Y0 ∈ lowRankManifold m r,
    IsMidpointBugStep r G t₀ τ Y0 (phiTildeG t₀ τ Y0)

/-- Definitional expansion of `IsMidpointBugOperator`. -/
theorem isMidpointBugOperator_def {m : ℕ} (r : ℕ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) :
    IsMidpointBugOperator r G phiTildeG =
      (∀ (t₀ τ : ℝ), 0 ≤ τ → ∀ Y0 ∈ lowRankManifold m r,
        IsMidpointBugStep r G t₀ τ Y0 (phiTildeG t₀ τ Y0)) := rfl

/-- Low-rank Strang splitting step `S̃_τ = Φ_{τ/2}^A ∘ Φ̃_τ^G ∘ Φ_{τ/2}^A` (Eq. (6)). -/
noncomputable def lowRankStrangStepAt {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  phiA A (τ / 2) (phiTildeG t τ (phiA A (τ / 2) Z))

/-- Definitional expansion of `lowRankStrangStepAt`. -/
theorem lowRankStrangStepAt_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    lowRankStrangStepAt A phiTildeG t τ Z =
      phiA A (τ / 2) (phiTildeG t τ (phiA A (τ / 2) Z)) := rfl

/-- `n`-step iterate `S̃_τ^n(Y⁰)` (Eq. (7), `L225`). -/
noncomputable def lowRankStrangIterate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) : ℕ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ
  | 0, Z => Z
  | n + 1, Z =>
      lowRankStrangStepAt A phiTildeG (t₀ + (n : ℝ) * τ) τ
        (lowRankStrangIterate A phiTildeG t₀ τ n Z)

@[simp]
theorem lowRankStrangIterate_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    lowRankStrangIterate A phiTildeG t₀ τ 0 Z = Z := rfl

@[simp]
theorem lowRankStrangIterate_succ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ τ : ℝ) (n : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    lowRankStrangIterate A phiTildeG t₀ τ (n + 1) Z =
      lowRankStrangStepAt A phiTildeG (t₀ + (n : ℝ) * τ) τ
        (lowRankStrangIterate A phiTildeG t₀ τ n Z) := rfl

end BugIntegrators

/-! ### 5. Standing Setup, Assumption 1 (`hp_split`), and Global Error Decomposition -/

section AssumptionsAndErrors

/-- Standing problem setup for Section 3 (`conv_theorem`, L359-375):
fixed matrix `A ∈ ℂ^{m × m}`, time interval `[t₀, T]` (`t₀ < T`), smooth nonlinearity `G`,
initial data `X⁰` and rank-`r` approximation `Y⁰` with `‖X⁰ - Y⁰‖_F ≤ δ`, exact solution `X(t)`
to Eq. (1), and projected rank-`r` evolution `Y(t)` on `[t₀, T]`. -/
structure StandingHypotheses (m r : ℕ) where
  /-- Stiff linear matrix `A ∈ ℂ^{m × m}`. -/
  A : Matrix (Fin m) (Fin m) ℂ
  /-- Non-stiff nonlinear map `G : ℝ × ℂ^{m × m} → ℂ^{m × m}`. -/
  G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ
  /-- Initial time `t₀`. -/
  t₀ : ℝ
  /-- Final time `T`. -/
  T : ℝ
  /-- Non-degenerate time horizon `t₀ < T`. -/
  ht₀T : t₀ < T
  /-- Exact initial condition `X⁰`. -/
  X0 : Matrix (Fin m) (Fin m) ℂ
  /-- Low-rank initial approximation `Y⁰`. -/
  Y0 : Matrix (Fin m) (Fin m) ℂ
  /-- Target rank bound `Y⁰ ∈ M_r`. -/
  hY0_rank : Y0 ∈ lowRankManifold m r
  /-- Initial approximation error bound `δ ≥ 0`. -/
  delta : ℝ
  /-- Nonnegativity of `δ`. -/
  hdelta_nonneg : 0 ≤ delta
  /-- Initial error `‖X⁰ - Y⁰‖_F ≤ δ` (Eq. `\label{delta}`). -/
  hdelta : Matrix.matrixFrobNorm (X0 - Y0) ≤ delta
  /-- Exact solution `X(t)` to Eq. (1). -/
  X : ℝ → Matrix (Fin m) (Fin m) ℂ
  /-- `X` satisfies Eq. (1) on `[t₀, T]` with `X(t₀) = X⁰`. -/
  hX_sol : IsMatrixOdeSol A G t₀ T X0 X
  /-- Exact projected rank-`r` evolution `Y(t)`. -/
  Y : ℝ → Matrix (Fin m) (Fin m) ℂ
  /-- `Y` satisfies the mild projected evolution on `[t₀, T]` with `Y(t₀) = Y⁰`. -/
  hY_sol : IsProjectedLowRankSol A G t₀ T r Y0 Y

/-- Assumption 1 (`\label{hp_split}`, L379-425) of `arXiv:2602.07437` relative to
`S : StandingHypotheses m r`. -/
structure Assumption1 {m r : ℕ} (S : StandingHypotheses m r) where
  /-- Growth bound exponent `ω ∈ ℝ` (Assumption 1(a)). -/
  ω : ℝ
  /-- Parabolic smoothing constant `C_s > 0` (Assumption 1(a)). -/
  Cs : ℝ
  /-- Positivity of `C_s`. -/
  hCs_pos : 0 < Cs
  /-- Semigroup stability bound `‖e^{tA} Z e^{tAᴴ}‖_F ≤ e^{ω t} ‖Z‖_F` for `t > 0`
  (Eq. `\label{bound}`). -/
  stabilityBound : ∀ (t : ℝ), 0 < t → ∀ Z : Matrix (Fin m) (Fin m) ℂ,
    Matrix.matrixFrobNorm (phiA S.A t Z) ≤ Real.exp (ω * t) * Matrix.matrixFrobNorm Z
  /-- Parabolic smoothing bound `‖e^{tA} (A Z + Z Aᴴ) e^{tAᴴ}‖_F ≤ (C_s / t) e^{ω t} ‖Z‖_F`
  for `t > 0` (Eq. `\label{smooth_pr}`, corrected from `Aᵀ` to `Aᴴ`). -/
  parabolicSmoothing : ∀ (t : ℝ), 0 < t → ∀ Z : Matrix (Fin m) (Fin m) ℂ,
    Matrix.matrixFrobNorm (phiA S.A t (sylvesterOp S.A Z)) ≤
      (Cs / t) * Real.exp (ω * t) * Matrix.matrixFrobNorm Z
  /-- Neighborhood radius `γ > 0` around the exact solution (Assumption 1(b)). -/
  γ : ℝ
  /-- Positivity of `γ`. -/
  hγ_pos : 0 < γ
  /-- Local Lipschitz constant `L ≥ 0` on the `γ`-neighborhood (Assumption 1(b)). -/
  L : ℝ
  /-- Nonnegativity of `L`. -/
  hL_nonneg : 0 ≤ L
  /-- Uniform bound `B ≥ 0` for `G` on the `γ`-neighborhood (Assumption 1(b)). -/
  B : ℝ
  /-- Nonnegativity of `B`. -/
  hB_nonneg : 0 ≤ B
  /-- Smoothness (`C^2`) of `G` on the `γ`-neighborhood of `{(t, X(t)) | t ∈ [t₀, T]}`. -/
  gSmooth :
    open scoped Matrix.Norms.Frobenius in
    ContDiffOn ℝ 2 (Function.uncurry S.G)
      {p : ℝ × Matrix (Fin m) (Fin m) ℂ |
        p.1 ∈ Icc S.t₀ S.T ∧ Matrix.matrixFrobNorm (p.2 - S.X p.1) ≤ γ}
  /-- Local Lipschitz estimate on the `γ`-tube (Eq. `\label{LB}`). -/
  gLipschitz : ∀ t ∈ Icc S.t₀ S.T, ∀ X₁ X₂ : Matrix (Fin m) (Fin m) ℂ,
    Matrix.matrixFrobNorm (X₁ - S.X t) ≤ γ →
    Matrix.matrixFrobNorm (X₂ - S.X t) ≤ γ →
    Matrix.matrixFrobNorm (S.G t X₁ - S.G t X₂) ≤ L * Matrix.matrixFrobNorm (X₁ - X₂)
  /-- Uniform bound on `G` on the `γ`-tube (Eq. `\label{LB}`). -/
  gBound : ∀ t ∈ Icc S.t₀ S.T, ∀ X₁ : Matrix (Fin m) (Fin m) ℂ,
    Matrix.matrixFrobNorm (X₁ - S.X t) ≤ γ →
    Matrix.matrixFrobNorm (S.G t X₁) ≤ B
  /-- Tangent-projection residual bound `ε > 0` (Assumption 1(c)). -/
  ε : ℝ
  /-- Positivity of `ε`. -/
  hε_pos : 0 < ε
  /-- Tangent part `M(t, Y(t)) ∈ T_{Y(t)} M_r`. -/
  M : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ
  /-- Normal remainder `R(t, Y(t))`. -/
  R : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ
  /-- Decomposition `G(t, Y(t)) = M(t, Y(t)) + R(t, Y(t))` along `Y(t)`. -/
  gDecomp : ∀ t ∈ Icc S.t₀ S.T, S.G t (S.Y t) = M t (S.Y t) + R t (S.Y t)
  /-- `M(t, Y(t))` belongs to the tangent space `T_{Y(t)} M_r`. -/
  mTangent : ∀ t ∈ Icc S.t₀ S.T, M t (S.Y t) ∈ Matrix.lowRankTangentSubspace (S.Y t)
  /-- `‖R(t, Y(t))‖_F ≤ ε` uniformly on `[t₀, T]`. -/
  rBound : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (R t (S.Y t)) ≤ ε
  /-- Boundary/compatibility constant `C_comp > 0`
  (Assumption 1(d)). -/
  Ccomp : ℝ
  /-- Positivity of `C_comp`. -/
  hCcomp_pos : 0 < Ccomp
  /-- Compatibility bound `‖A G(t, X(t)) + G(t, X(t)) Aᴴ‖_F ≤ C_comp` on `[t₀, T]`. -/
  compatibility : ∀ t ∈ Icc S.t₀ S.T,
    Matrix.matrixFrobNorm (sylvesterOp S.A (S.G t (S.X t))) ≤ Ccomp

section ErrorDecomposition

variable {m r : ℕ}

/-- Full-rank Strang splitting global error `E^n_sp := X(t₀ + nτ) - S_τ^n(X⁰)` (L438). -/
noncomputable def errSp (S : StandingHypotheses m r)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  S.X (S.t₀ + (n : ℝ) * τ) - strangIterate S.A phiG S.t₀ τ n S.X0

/-- Definitional expansion of `errSp`. -/
theorem errSp_def (S : StandingHypotheses m r)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) :
    errSp S phiG τ n =
      S.X (S.t₀ + (n : ℝ) * τ) - strangIterate S.A phiG S.t₀ τ n S.X0 := rfl

/-- Initial low-rank approximation error propagation `E^n_δ := S_τ^n(X⁰) - S_τ^n(Y⁰)` (L442). -/
noncomputable def errDelta (S : StandingHypotheses m r)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  strangIterate S.A phiG S.t₀ τ n S.X0 - strangIterate S.A phiG S.t₀ τ n S.Y0

/-- Definitional expansion of `errDelta`. -/
theorem errDelta_def (S : StandingHypotheses m r)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) :
    errDelta S phiG τ n =
      strangIterate S.A phiG S.t₀ τ n S.X0 - strangIterate S.A phiG S.t₀ τ n S.Y0 := rfl

/-- Low-rank approximation error `E^n_lr := S_τ^n(Y⁰) - S̃_τ^n(Y⁰)` (L446). -/
noncomputable def errLr (S : StandingHypotheses m r)
    (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  strangIterate S.A phiG S.t₀ τ n S.Y0 - lowRankStrangIterate S.A phiTildeG S.t₀ τ n S.Y0

/-- Definitional expansion of `errLr`. -/
theorem errLr_def (S : StandingHypotheses m r)
    (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) :
    errLr S phiG phiTildeG τ n =
      strangIterate S.A phiG S.t₀ τ n S.Y0 -
        lowRankStrangIterate S.A phiTildeG S.t₀ τ n S.Y0 := rfl

/-- Exact algebraic decomposition of the total global error (L452):
`X(t₀ + nτ) - S̃_τ^n(Y⁰) = E^n_sp + E^n_δ + E^n_lr`. -/
theorem total_error_eq_add (S : StandingHypotheses m r)
    (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) :
    S.X (S.t₀ + (n : ℝ) * τ) - lowRankStrangIterate S.A phiTildeG S.t₀ τ n S.Y0 =
      errSp S phiG τ n + errDelta S phiG τ n + errLr S phiG phiTildeG τ n := by
  simp only [errSp_def, errDelta_def, errLr_def]
  rw [sub_add_sub_cancel, sub_add_sub_cancel]

/-- Triangle-inequality global error split:
`‖X(t₀ + nτ) - S̃_τ^n(Y⁰)‖_F ≤ ‖E^n_sp‖_F + ‖E^n_δ‖_F + ‖E^n_lr‖_F`. -/
theorem matrixFrobNorm_total_error_le (S : StandingHypotheses m r)
    (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (n : ℕ) :
    Matrix.matrixFrobNorm
        (S.X (S.t₀ + (n : ℝ) * τ) - lowRankStrangIterate S.A phiTildeG S.t₀ τ n S.Y0) ≤
      Matrix.matrixFrobNorm (errSp S phiG τ n) +
        Matrix.matrixFrobNorm (errDelta S phiG τ n) +
        Matrix.matrixFrobNorm (errLr S phiG phiTildeG τ n) := by
  have hEq := congrArg Matrix.matrixFrobNorm (total_error_eq_add S phiG phiTildeG τ n)
  have h1 := Matrix.matrixFrobNorm_add_le (errSp S phiG τ n) (errDelta S phiG τ n)
  have h2 := Matrix.matrixFrobNorm_add_le
    (errSp S phiG τ n + errDelta S phiG τ n) (errLr S phiG phiTildeG τ n)
  exact hEq.le.trans (h2.trans (add_le_add_left h1 _))

end ErrorDecomposition

end AssumptionsAndErrors

end Papers.arxiv_2602_07437
