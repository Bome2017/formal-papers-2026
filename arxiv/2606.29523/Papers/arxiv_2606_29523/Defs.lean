module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pezzella Mario, "Stable Positive Integral
   Deferred Correction Methods for Positive Dynamical Systems", arXiv:2606.29523,
   https://arxiv.org/abs/2606.29523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeanoDissipative
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.RadauCollocationExt
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Definitions for Stable Positive Integral Deferred Correction (SPIDeC) Methods

Shared carriers, operators, and structural predicates for the SPIDeC time-integration framework on
positive dynamical systems (`arXiv:2606.29523v1`).

## Main declarations

* `Papers.arxiv_2606_29523.strictPosOrthant`, `vecLog`, `vecExp`, `growthRate`,
  `logVectorField`, `IsODESolutionOn`, `IsPositiveInvariant`: positive orthant
  `ℝ₊^N ⊆ EuclideanSpace ℝ (Fin N)`, component-wise logarithmic/exponential coordinate maps,
  per-capita growth rate `f_i(y) / y_i`, log-transformed vector field `G(u)`, and positive ODE
  flow invariance.
* `Papers.arxiv_2606_29523.IsSPIDeCNodes`, `quadMatrix`, `quadRowNorm`, `spidecPredictor`,
  `spidecSweepStep`, `spidecStage`, `spidecStep`, `spidecTrajectory`, `decLowOp`, `decHighOp`:
  admissible SPIDeC quadrature abscissae `0 ≤ τ_0 < ⋯ < τ_M = 1`, spectral Volterra quadrature
  matrix `Q_{m,j} = ∫_0^{τ_m} ℓ_j(τ) dτ` (reusing `ButcherTableau.collocation`), multiplicative
  predictor and deferred-correction sweeps, and low/high-order DeC operators `ℒ¹`, `ℒ²`.
* `Papers.arxiv_2606_29523.equilibriumSet`, `spidecFixedPointSet`, `IsPositiveStageFamily`,
  `HasGlobalCollocationSolvability`, `collocationStages`, `collocationMap`,
  `collocationFixedPointSet`: continuous equilibria `ℰ`, discrete SPIDeC fixed points `ℱ^{h,N_k}`,
  global collocation solvability, collocation map `Ψ^h`, and collocation fixed points `𝒞^h`.
* `Papers.arxiv_2606_29523.IsLogDissipative`, `IsStrictlyLogDissipative`, `logMetric`:
  logarithmic dissipativity (`ODE.IsOneSidedLipschitzOn` for `G`) and the log-Euclidean metric
  `d(y, z) = ‖Log y - Log z‖` on `ℝ₊^N`.

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`):
  - `\label{eq:ODE_system}`, `\label{ass:Positivity}`: `strictPosOrthant`, `IsODESolutionOn`,
    `IsPositiveInvariant`.
  - `\label{eq:nodi_quad}`,
    `\label{eq:forma_pesi}`: `IsSPIDeCNodes`, `quadMatrix`, `spidecPredictor`, `spidecSweepStep`,
    `spidecStage`, `spidecStep`, `spidecTrajectory`, `decLowOp`, `decHighOp`.
  - `\label{eq:Phi}`, `\label{eq:CollocationMap}`:
    `equilibriumSet`, `spidecFixedPointSet`, `HasGlobalCollocationSolvability`,
    `collocationStages`, `collocationMap`, `collocationFixedPointSet`.
  - `\label{eq:LogSystem}`, `\label{eq:distance}`:
    `vecLog`, `vecExp`, `logVectorField`, `IsLogDissipative`, `IsStrictlyLogDissipative`,
    `logMetric`.

## Formalization Notes

None in definitions.
-/

public section

namespace Papers.arxiv_2606_29523

open Finset

/-! ### Positive Orthant, Coordinate Log/Exp Maps, and Positive ODE Systems -/

/-- The strictly positive orthant `ℝ₊^N = {y ∈ EuclideanSpace ℝ (Fin N) | ∀ i, 0 < y i}`. -/
def strictPosOrthant (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | ∀ i : Fin N, 0 < y i}

theorem strictPosOrthant_def (N : ℕ) :
    strictPosOrthant N = {y : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, 0 < y i} := by rfl

@[simp, grind =]
theorem mem_strictPosOrthant_iff {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ strictPosOrthant N ↔ ∀ i : Fin N, 0 < y i := by rfl

/-- The strictly positive orthant `strictPosOrthant N` is open in `EuclideanSpace ℝ (Fin N)`. -/
theorem isOpen_strictPosOrthant (N : ℕ) : IsOpen (strictPosOrthant N) := by
  have heq : strictPosOrthant N = ⋂ i : Fin N, {y : EuclideanSpace ℝ (Fin N) | 0 < y i} := by
    ext y; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

/-- The strictly positive orthant `strictPosOrthant N` is convex. -/
theorem convex_strictPosOrthant (N : ℕ) : Convex ℝ (strictPosOrthant N) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_strictPosOrthant_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- The strictly positive orthant `strictPosOrthant N` is nonempty (witnessed by the all-ones
vector). -/
theorem nonempty_strictPosOrthant (N : ℕ) : (strictPosOrthant N).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun _ ↦ zero_lt_one⟩

/-- Component-wise natural logarithm `Log(y) = [log(y_1), …, log(y_N)]ᵀ` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def vecLog {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ Real.log (y i))

theorem vecLog_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    vecLog y = WithLp.toLp 2 (fun i ↦ Real.log (y i)) := by rfl

@[simp, grind =]
theorem vecLog_apply {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    vecLog y i = Real.log (y i) := by rfl

/-- Component-wise exponential `Exp(u) = [exp(u_1), …, exp(u_N)]ᵀ` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def vecExp {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ Real.exp (u i))

theorem vecExp_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    vecExp u = WithLp.toLp 2 (fun i ↦ Real.exp (u i)) := by rfl

@[simp, grind =]
theorem vecExp_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    vecExp u i = Real.exp (u i) := by rfl

/-- For every `u : EuclideanSpace ℝ (Fin N)`, `vecExp u` lies in `strictPosOrthant N`. -/
theorem vecExp_mem_strictPosOrthant {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    vecExp u ∈ strictPosOrthant N :=
  fun i ↦ Real.exp_pos (u i)

@[simp, grind =]
theorem vecLog_vecExp {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    vecLog (vecExp u) = u := by
  ext i; simp

/-- For `y ∈ strictPosOrthant N`, `vecExp (vecLog y) = y`. -/
theorem vecExp_vecLog {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) :
    vecExp (vecLog y) = y := by
  ext i; simp [Real.exp_log (hy i)]

/-- `vecExp` is injective on `EuclideanSpace ℝ (Fin N)`. -/
theorem vecExp_injective (N : ℕ) : Function.Injective (vecExp (N := N)) := by
  intro u v huv
  rw [← vecLog_vecExp u, huv, vecLog_vecExp]

/-- `vecLog` is injective on `strictPosOrthant N`. -/
theorem vecLog_injOn (N : ℕ) : Set.InjOn (vecLog (N := N)) (strictPosOrthant N) := by
  intro y hy z hz hlog
  rw [← vecExp_vecLog hy, hlog, vecExp_vecLog hz]

/-- `vecExp` is smooth of arbitrary order `n` on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_vecExp {N : ℕ} (n : WithTop ℕ∞) : ContDiff ℝ n (vecExp (N := N)) := by
  have heq : (vecExp (N := N)) =
      fun u ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ Real.exp ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) u)) := by
    ext u i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦
      Real.contDiff_exp.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff)

/-- `vecExp` is continuous on `EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_vecExp (N : ℕ) : Continuous (vecExp (N := N)) :=
  (contDiff_vecExp 0).continuous

/-- `vecLog` is smooth of arbitrary order `n` at every `y ∈ strictPosOrthant N`. -/
theorem contDiffAt_vecLog {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (vecLog (N := N)) y := by
  have heq : (vecLog (N := N)) =
      fun z ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ Real.log ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) z)) := by
    ext z i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.contDiffAt.comp y
    (contDiffAt_pi.mpr fun i ↦
      (Real.contDiffAt_log.mpr (hy i).ne').comp y
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt)

/-- `vecLog` is continuous on `strictPosOrthant N`. -/
theorem continuousOn_vecLog (N : ℕ) : ContinuousOn (vecLog (N := N)) (strictPosOrthant N) :=
  fun _ hy ↦ (contDiffAt_vecLog hy 0).continuousAt.continuousWithinAt

/-- Component-wise per-capita growth rate `f_i(y) / y_i`. -/
noncomputable def growthRate {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  f y i / y i

theorem growthRate_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    growthRate f y i = f y i / y i := by rfl

@[simp, grind =]
theorem growthRate_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    growthRate f y i = f y i / y i := by rfl

/-- On `strictPosOrthant N`, `growthRate f y i = 0` holds if and only if `f y i = 0`. -/
theorem growthRate_eq_zero_iff {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) (i : Fin N) :
    growthRate f y i = 0 ↔ f y i = 0 := by
  rw [growthRate_apply, div_eq_zero_iff]
  exact or_iff_left (hy i).ne'

/-- The log-transformed vector field `G(u)_i = f_i(Exp(u)) / exp(u_i)` governing `u = Log(y)`. -/
noncomputable def logVectorField {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ f (vecExp u) i / Real.exp (u i))

theorem logVectorField_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N)) :
    logVectorField f u = WithLp.toLp 2 (fun i ↦ f (vecExp u) i / Real.exp (u i)) := by rfl

@[simp, grind =]
theorem logVectorField_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    logVectorField f u i = f (vecExp u) i / Real.exp (u i) := by rfl

/-- Evaluating `logVectorField f` at `vecLog y` for `y ∈ strictPosOrthant N` recovers
`growthRate f y`. -/
theorem logVectorField_vecLog {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) (i : Fin N) :
    logVectorField f (vecLog y) i = growthRate f y i := by
  rw [logVectorField_apply, vecExp_vecLog hy, vecLog_apply, Real.exp_log (hy i), growthRate_apply]

/-- `y : ℝ → EuclideanSpace ℝ (Fin N)` solves the autonomous ODE `y'(t) = f(y(t))` on `[0, T]`. -/
def IsODESolutionOn {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) : Prop :=
  ContinuousOn y (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t

theorem isODESolutionOn_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    IsODESolutionOn f y T =
      (ContinuousOn y (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t) := by rfl

@[simp, grind =]
theorem isODESolutionOn_iff {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} :
    IsODESolutionOn f y T ↔
      ContinuousOn y (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t := by rfl

/-- Forward invariance of `strictPosOrthant N` on `[0, T]` for the autonomous ODE `y' = f(y)`. -/
def IsPositiveInvariant {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (T : ℝ) : Prop :=
  ∀ y₀ ∈ strictPosOrthant N, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
    y 0 = y₀ → IsODESolutionOn f y T → ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N

theorem isPositiveInvariant_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (T : ℝ) :
    IsPositiveInvariant f T =
      (∀ y₀ ∈ strictPosOrthant N, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
        y 0 = y₀ → IsODESolutionOn f y T → ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N) := by rfl

/-! ### SPIDeC Quadrature Nodes, Weights, Sweeps, and DeC Operators -/

/-- Admissible SPIDeC quadrature nodes on `[0, 1]`: `0 ≤ τ_0 < τ_1 < ⋯ < τ_M = 1`. -/
def IsSPIDeCNodes {M : ℕ} (τ : Fin (M + 1) → ℝ) : Prop :=
  StrictMono τ ∧ 0 ≤ τ 0 ∧ τ (Fin.last M) = 1

theorem isSPIDeCNodes_def {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    IsSPIDeCNodes τ = (StrictMono τ ∧ 0 ≤ τ 0 ∧ τ (Fin.last M) = 1) := by rfl

@[simp, grind =]
theorem isSPIDeCNodes_iff {M : ℕ} {τ : Fin (M + 1) → ℝ} :
    IsSPIDeCNodes τ ↔ StrictMono τ ∧ 0 ≤ τ 0 ∧ τ (Fin.last M) = 1 := by rfl

/-- Every admissible SPIDeC node tuple is injective. -/
theorem IsSPIDeCNodes.injective {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : IsSPIDeCNodes τ) :
    Function.Injective τ :=
  hτ.1.injective

/-- Every admissible SPIDeC node lies in `[0, 1]`. -/
theorem IsSPIDeCNodes.mem_Icc {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : IsSPIDeCNodes τ)
    (m : Fin (M + 1)) : τ m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hτ.2.1.trans (hτ.1.monotone (Fin.zero_le m)),
   (hτ.1.monotone (Fin.le_last m)).trans hτ.2.2.le⟩

/-- Right Legendre–Gauss–Radau unit nodes `Quadrature.radauRightUnitNodes M` satisfy
`IsSPIDeCNodes` for every `M : ℕ`. -/
theorem isSPIDeCNodes_radauRightUnitNodes (M : ℕ) :
    IsSPIDeCNodes (Quadrature.radauRightUnitNodes M) :=
  ⟨Quadrature.strictMono_radauRightUnitNodes M,
   (Quadrature.radauRightUnitNodes_pos M 0).le,
   Quadrature.radauRightUnitNodes_last M⟩

/-- Gauss–Lobatto–Legendre unit nodes `Quadrature.gaussLobattoUnitNodes M` satisfy
`IsSPIDeCNodes` for every `M ≥ 1`. -/
theorem isSPIDeCNodes_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) :
    IsSPIDeCNodes (Quadrature.gaussLobattoUnitNodes M) :=
  ⟨Quadrature.strictMono_gaussLobattoUnitNodes hM,
   (Quadrature.gaussLobattoUnitNodes_zero M).ge,
   Quadrature.gaussLobattoUnitNodes_last hM⟩

/-- The spectral Volterra quadrature matrix `Q_{m,j} = ∫_0^{τ_m} ℓ_j(τ) dτ`, defined as the
coefficient matrix of `ButcherTableau.collocation τ`. -/
noncomputable def quadMatrix {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (ButcherTableau.collocation τ).matrix

theorem quadMatrix_def {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    quadMatrix τ = (ButcherTableau.collocation τ).matrix := by rfl

@[simp, grind =]
theorem quadMatrix_apply {M : ℕ} (τ : Fin (M + 1) → ℝ) (m j : Fin (M + 1)) :
    quadMatrix τ m j =
      ∫ s in (0 : ℝ)..τ m, (Lagrange.basis Finset.univ τ j).eval s := by rfl

/-- Row-sum consistency `∑ j, Q_{m,j} = τ_m` for pairwise distinct nodes `τ`. -/
theorem sum_quadMatrix_eq_node {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (m : Fin (M + 1)) :
    ∑ j : Fin (M + 1), quadMatrix τ m j = τ m := by
  simpa [quadMatrix_def] using (ButcherTableau.collocation_isNodeConsistent hτ m).symm

/-- When `τ_0 = 0`, the first row of `quadMatrix τ` vanishes identically. -/
theorem quadMatrix_zero_of_node_zero {M : ℕ} {τ : Fin (M + 1) → ℝ} (h0 : τ 0 = 0)
    (j : Fin (M + 1)) : quadMatrix τ 0 j = 0 :=
  ButcherTableau.collocation_matrix_of_node_zero h0 j

/-- When `τ_M = 1`, the final row of `quadMatrix τ` coincides with the quadrature weights of
`ButcherTableau.collocation τ`. -/
theorem quadMatrix_last_eq_weights {M : ℕ} {τ : Fin (M + 1) → ℝ} (hM : τ (Fin.last M) = 1)
    (j : Fin (M + 1)) :
    quadMatrix τ (Fin.last M) j = (ButcherTableau.collocation τ).weights j :=
  ButcherTableau.collocation_matrix_eq_weights_of_node_one hM j

/-- Maximum row `ℓ¹` norm `C_Q = max_m ∑_j |Q_{m,j}|` of `quadMatrix τ`. -/
noncomputable def quadRowNorm {M : ℕ} (τ : Fin (M + 1) → ℝ) : ℝ :=
  (ButcherTableau.collocation τ).rowSumNorm

theorem quadRowNorm_def {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    quadRowNorm τ = (ButcherTableau.collocation τ).rowSumNorm := by rfl

/-- Every row `ℓ¹` sum of `quadMatrix τ` is bounded by `quadRowNorm τ`. -/
theorem sum_abs_quadMatrix_le_quadRowNorm {M : ℕ} (τ : Fin (M + 1) → ℝ) (m : Fin (M + 1)) :
    ∑ j : Fin (M + 1), |quadMatrix τ m j| ≤ quadRowNorm τ :=
  (ButcherTableau.collocation τ).sum_abs_matrix_le_rowSumNorm m

/-- For admissible SPIDeC nodes `IsSPIDeCNodes τ`, `1 ≤ quadRowNorm τ`. -/
theorem one_le_quadRowNorm {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : IsSPIDeCNodes τ) :
    1 ≤ quadRowNorm τ := by
  calc (1 : ℝ) = |τ (Fin.last M)| := by rw [hτ.2.2, abs_one]
    _ = |∑ j : Fin (M + 1), quadMatrix τ (Fin.last M) j| := by
          rw [sum_quadMatrix_eq_node hτ.injective]
    _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ (Fin.last M) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ quadRowNorm τ := sum_abs_quadMatrix_le_quadRowNorm τ (Fin.last M)

/-- SPIDeC predictor stage `y_{i(0)}^{n,m} = y_i^n * exp(h * τ_m * f_i(y^n) / y_i^n)`. -/
noncomputable def spidecPredictor {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ y i * Real.exp (h * τ m * growthRate f y i))

theorem spidecPredictor_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N)) (m : Fin (M + 1)) :
    spidecPredictor f τ h y m =
      WithLp.toLp 2 (fun i ↦ y i * Real.exp (h * τ m * growthRate f y i)) := by rfl

@[simp, grind =]
theorem spidecPredictor_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (m : Fin (M + 1)) (i : Fin N) :
    spidecPredictor f τ h y m i = y i * Real.exp (h * τ m * growthRate f y i) := by rfl

/-- One SPIDeC deferred-correction sweep operator
`y_{i(k)}^{n,m} = y_i^n * exp(h * ∑_{j=0}^M Q_{m,j} * f_i(Y^j) / Y_i^j)`. -/
noncomputable def spidecSweepStep {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N))
    (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2
    (fun i ↦ y i * Real.exp (h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (Y j) i))

theorem spidecSweepStep_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) (m : Fin (M + 1)) :
    spidecSweepStep f τ h y Y m =
      WithLp.toLp 2 (fun i ↦
        y i * Real.exp (h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (Y j) i)) := by rfl

@[simp, grind =]
theorem spidecSweepStep_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N))
    (m : Fin (M + 1)) (i : Fin N) :
    spidecSweepStep f τ h y Y m i =
      y i * Real.exp (h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (Y j) i) := by rfl

/-- Stage approximation `y_{(k)}^{n,m}` at correction sweep `k : ℕ`. -/
noncomputable def spidecStage {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin N) → Fin (M + 1) → EuclideanSpace ℝ (Fin N)
  | 0, y => spidecPredictor f τ h y
  | k + 1, y => spidecSweepStep f τ h y (spidecStage f τ h k y)

@[simp, grind =]
theorem spidecStage_zero {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    spidecStage f τ h 0 y = spidecPredictor f τ h y := by rfl

@[simp, grind =]
theorem spidecStage_succ {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (k : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    spidecStage f τ h (k + 1) y = spidecSweepStep f τ h y (spidecStage f τ h k y) := by rfl

/-- One-step SPIDeC numerical flow map `Φ^{h,N_k}(y) = y_{(N_k)}^{n,M}`. -/
noncomputable def spidecStep {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  spidecStage f τ h Nk y (Fin.last M)

theorem spidecStep_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    spidecStep f τ h Nk y = spidecStage f τ h Nk y (Fin.last M) := by rfl

@[simp, grind =]
theorem spidecStep_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    spidecStep f τ h Nk y i = spidecStage f τ h Nk y (Fin.last M) i := by rfl

/-- Multi-step SPIDeC grid trajectory `y^n` generated from initial value `y₀`. -/
noncomputable def spidecTrajectory {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y₀ : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => y₀
  | n + 1 => spidecStep f τ h Nk (spidecTrajectory f τ h Nk y₀ n)

@[simp, grind =]
theorem spidecTrajectory_zero {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y₀ : EuclideanSpace ℝ (Fin N)) :
    spidecTrajectory f τ h Nk y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem spidecTrajectory_succ {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    spidecTrajectory f τ h Nk y₀ (n + 1) =
      spidecStep f τ h Nk (spidecTrajectory f τ h Nk y₀ n) := by rfl

/-- Low-order left-rectangle exponential Volterra DeC operator `ℒ¹`. -/
noncomputable def decLowOp {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    Fin (M + 1) → EuclideanSpace ℝ (Fin N) :=
  fun m ↦ Y m - spidecPredictor f τ h y m

theorem decLowOp_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    decLowOp f τ h y Y = fun m ↦ Y m - spidecPredictor f τ h y m := by rfl

@[simp, grind =]
theorem decLowOp_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) (m : Fin (M + 1)) :
    decLowOp f τ h y Y m = Y m - spidecPredictor f τ h y m := by rfl

/-- High-order spectral Volterra collocation DeC operator `ℒ²`. -/
noncomputable def decHighOp {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    Fin (M + 1) → EuclideanSpace ℝ (Fin N) :=
  fun m ↦ Y m - spidecSweepStep f τ h y Y m

theorem decHighOp_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    decHighOp f τ h y Y = fun m ↦ Y m - spidecSweepStep f τ h y Y m := by rfl

@[simp, grind =]
theorem decHighOp_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) (m : Fin (M + 1)) :
    decHighOp f τ h y Y m = Y m - spidecSweepStep f τ h y Y m := by rfl

/-! ### Equilibria, Collocation Solvability, Collocation Map, and Logarithmic Stability -/

/-- Set of positive equilibria `ℰ = {y* ∈ ℝ₊^N | f(y*) = 0}`. -/
def equilibriumSet {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {y ∈ strictPosOrthant N | f y = 0}

theorem equilibriumSet_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    equilibriumSet f = {y ∈ strictPosOrthant N | f y = 0} := by rfl

@[simp, grind =]
theorem mem_equilibriumSet_iff {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ equilibriumSet f ↔ y ∈ strictPosOrthant N ∧ f y = 0 := by rfl

/-- Set of positive fixed points `ℱ^{h,N_k} = {y* ∈ ℝ₊^N | Φ^{h,N_k}(y*) = y*}` of SPIDeC. -/
def spidecFixedPointSet {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y ∈ strictPosOrthant N | spidecStep f τ h Nk y = y}

theorem spidecFixedPointSet_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) :
    spidecFixedPointSet f τ h Nk = {y ∈ strictPosOrthant N | spidecStep f τ h Nk y = y} := by rfl

@[simp, grind =]
theorem mem_spidecFixedPointSet_iff {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {h : ℝ} {Nk : ℕ} {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ spidecFixedPointSet f τ h Nk ↔ y ∈ strictPosOrthant N ∧ spidecStep f τ h Nk y = y := by
  rfl

/-- Strict component-wise positivity across all `M + 1` stages of `Y`. -/
def IsPositiveStageFamily {N M : ℕ}
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ m : Fin (M + 1), Y m ∈ strictPosOrthant N

theorem isPositiveStageFamily_def {N M : ℕ}
    (Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    IsPositiveStageFamily Y = (∀ m : Fin (M + 1), Y m ∈ strictPosOrthant N) := by rfl

@[simp, grind =]
theorem isPositiveStageFamily_iff {N M : ℕ}
    {Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)} :
    IsPositiveStageFamily Y ↔ ∀ m : Fin (M + 1), Y m ∈ strictPosOrthant N := by rfl

/-- Global unique positive solvability of the nonlinear Volterra collocation system `ℒ²(Y) = 0`
for every step size `h > 0` and every initial datum `y ∈ ℝ₊^N`. -/
def HasGlobalCollocationSolvability {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ y ∈ strictPosOrthant N,
    ∃! Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N),
      IsPositiveStageFamily Y ∧ decHighOp f τ h y Y = 0

theorem hasGlobalCollocationSolvability_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) :
    HasGlobalCollocationSolvability f τ =
      (∀ h : ℝ, 0 < h → ∀ y ∈ strictPosOrthant N,
        ∃! Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N),
          IsPositiveStageFamily Y ∧ decHighOp f τ h y Y = 0) := by rfl

/-- Unique positive collocation stage vector `Ỹ^n` under `HasGlobalCollocationSolvability`
(totalized to the constant stage `fun _ ↦ y` outside `0 < h` and `y ∈ strictPosOrthant N`). -/
noncomputable def collocationStages {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ)
    (h : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    Fin (M + 1) → EuclideanSpace ℝ (Fin N) := by
  classical
  exact if hhy : 0 < h ∧ y ∈ strictPosOrthant N then
    (hSol h hhy.1 y hhy.2).choose
  else
    fun _ ↦ y

/-- Specification of `collocationStages`: for `0 < h` and `y ∈ strictPosOrthant N`,
`collocationStages hSol h y` is positive and solves `decHighOp f τ h y Y = 0`. -/
theorem collocationStages_spec {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ)
    {h : ℝ} (hh : 0 < h) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) :
    IsPositiveStageFamily (collocationStages hSol h y) ∧
      decHighOp f τ h y (collocationStages hSol h y) = 0 := by
  have hhy : 0 < h ∧ y ∈ strictPosOrthant N := ⟨hh, hy⟩
  simpa [collocationStages, hhy] using (hSol h hh y hy).choose_spec.1

/-- Uniqueness of `collocationStages`: any positive stage family solving `decHighOp f τ h y Y = 0`
for `0 < h` and `y ∈ strictPosOrthant N` coincides with `collocationStages hSol h y`. -/
theorem eq_collocationStages_of_sol {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ)
    {h : ℝ} (hh : 0 < h) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    {Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)}
    (hY_pos : IsPositiveStageFamily Y) (hY_eq : decHighOp f τ h y Y = 0) :
    Y = collocationStages hSol h y := by
  have hhy : 0 < h ∧ y ∈ strictPosOrthant N := ⟨hh, hy⟩
  simpa [collocationStages, hhy] using (hSol h hh y hy).choose_spec.2 Y ⟨hY_pos, hY_eq⟩

/-- The SPIDeC collocation one-step map `Ψ^h(y) = Ỹ^{n,M}` under
`HasGlobalCollocationSolvability`. -/
noncomputable def collocationMap {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ)
    (h : ℝ) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  collocationStages hSol h y (Fin.last M)

theorem collocationMap_def {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ)
    (h : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    collocationMap hSol h y = collocationStages hSol h y (Fin.last M) := by rfl

@[simp, grind =]
theorem collocationMap_apply {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ)
    (h : ℝ) (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    collocationMap hSol h y i = collocationStages hSol h y (Fin.last M) i := by rfl

/-- For `0 < h` and `y ∈ strictPosOrthant N`, `collocationMap hSol h y ∈ strictPosOrthant N`. -/
theorem collocationMap_mem_strictPosOrthant {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ)
    {h : ℝ} (hh : 0 < h) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) :
    collocationMap hSol h y ∈ strictPosOrthant N :=
  (collocationStages_spec hSol hh hy).1 (Fin.last M)

/-- Set of collocation fixed points `𝒞^h = {y* ∈ ℝ₊^N | Ψ^h(y*) = y*}`. -/
def collocationFixedPointSet {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {y ∈ strictPosOrthant N | collocationMap hSol h y = y}

theorem collocationFixedPointSet_def {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} (hSol : HasGlobalCollocationSolvability f τ) (h : ℝ) :
    collocationFixedPointSet hSol h =
      {y ∈ strictPosOrthant N | collocationMap hSol h y = y} := by rfl

@[simp, grind =]
theorem mem_collocationFixedPointSet_iff {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {hSol : HasGlobalCollocationSolvability f τ} {h : ℝ}
    {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ collocationFixedPointSet hSol h ↔
      y ∈ strictPosOrthant N ∧ collocationMap hSol h y = y := by rfl

/-- Logarithmic dissipativity of `y' = f(y)` with constant `ν ∈ ℝ`: `logVectorField f` satisfies
the global one-sided Lipschitz condition `⟪G u - G v, u - v⟫_ℝ ≤ ν * ‖u - v‖^2` on `ℝ^N`. -/
def IsLogDissipative {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ν : ℝ) : Prop :=
  ODE.IsOneSidedLipschitzOn (logVectorField f) ν Set.univ

theorem isLogDissipative_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ν : ℝ) :
    IsLogDissipative f ν = ODE.IsOneSidedLipschitzOn (logVectorField f) ν Set.univ := by rfl

theorem isLogDissipative_iff {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ν : ℝ} :
    IsLogDissipative f ν ↔
      ∀ u v : EuclideanSpace ℝ (Fin N),
        inner ℝ (logVectorField f u - logVectorField f v) (u - v) ≤ ν * ‖u - v‖ ^ 2 := by
  simp [IsLogDissipative, ODE.isOneSidedLipschitzOn_iff]

/-- Strict logarithmic dissipativity with constant `ν < 0`. -/
def IsStrictlyLogDissipative {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ν : ℝ) : Prop :=
  ν < 0 ∧ IsLogDissipative f ν

theorem isStrictlyLogDissipative_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ν : ℝ) :
    IsStrictlyLogDissipative f ν = (ν < 0 ∧ IsLogDissipative f ν) := by rfl

@[simp, grind =]
theorem isStrictlyLogDissipative_iff {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ν : ℝ} :
    IsStrictlyLogDissipative f ν ↔ ν < 0 ∧ IsLogDissipative f ν := by rfl

/-- The log-Euclidean distance `d(y, z) = ‖Log y - Log z‖` on `strictPosOrthant N`. -/
noncomputable def logMetric {N : ℕ} (y z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖vecLog y - vecLog z‖

theorem logMetric_def {N : ℕ} (y z : EuclideanSpace ℝ (Fin N)) :
    logMetric y z = ‖vecLog y - vecLog z‖ := by rfl

@[simp, grind =]
theorem logMetric_self {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    logMetric y y = 0 := by
  simp [logMetric_def]

theorem logMetric_nonneg {N : ℕ} (y z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ logMetric y z :=
  norm_nonneg _

theorem logMetric_comm {N : ℕ} (y z : EuclideanSpace ℝ (Fin N)) :
    logMetric y z = logMetric z y :=
  norm_sub_rev (vecLog y) (vecLog z)

theorem logMetric_triangle {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    logMetric x z ≤ logMetric x y + logMetric y z :=
  norm_sub_le_norm_sub_add_norm_sub (vecLog x) (vecLog y) (vecLog z)

end Papers.arxiv_2606_29523
