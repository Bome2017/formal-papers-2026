module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Cattafesta, Scott T. M. Dawson, Ankit
   Srivastava, "Correlation-induced suppression of Granger causality and Gaussian transfer
   entropy", arXiv:2610.32867 (v1), https://arxiv.org/abs/2610.32867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Moments.Covariance

/-!
# Linear Operator Causality Analysis (LOCA)

Formalizes the continuous-time and discrete-time foundations of Linear Operator Causality Analysis
(LOCA) from Cattafesta, Dawson, and Srivastava (`arXiv:2610.32867v1`), Section "Operator theoretic
measure of causality" and Appendices A–B (`\label{si:continuous}`, `\label{si:group_loca}`).

## Main declarations

- `continuousLocaTraj`: solution trajectory `t ↦ exp (t • A_c) *ᵥ x₀` of `dx/dt = A_c x`, with
  `hasDerivAt_continuousLocaTraj` and `hasDerivAt_continuousLocaTraj_perturbation` showing
  `∂x_i(τ)/∂x_j(0) = [exp (τ • A_c)]_{ij}`.
- `var1Trajectory`, `var1Trajectory_eq_sum`, `hasDerivAt_var1Trajectory_perturbation`: unrolled
  discrete-time VAR(1) state and exact `k`-step sensitivity `[A ^ k]_{ij}`.
- `var1_covMatrix_succ`, `var1_stationary_covMatrix_eq_steinSeries`: covariance recursion
  `Σ_{k+1} = A Σ_k Aᵀ + Q` and stationary Lyapunov solution `Σ = steinSeries Aᵀ Q`.
- `integral_sq_norm_toEuclideanLin_eq_trace`: quadratic response energy identity
  `𝔼[‖A_rs δx_s‖²] = tr(A_rs Σ_s A_rsᵀ)`.
- `scalarLoca`, `groupLoca`: scalar and block-matrix operator causality measures `F^{op}_{j→i}` and
  `F^{op}_{s→r}`, with `groupLoca_nonneg`, `groupLoca_eq_expectation_ratio`, and
  `groupLoca_finOne_eq_scalarLoca`.

## Source correspondence

- `main.tex` lines 45–75 (`\label{eq:discrete_system}`, `\label{eq:OpF}`, `\label{eq:Fop_group}`).
- `main.tex` lines 269–301 (`\label{si:continuous}`, `\label{si:group_loca}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2610_32867

section ContinuousTimeLOCA

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-time linear dynamical system trajectory `x(t) = exp (t • A_c) *ᵥ x₀` solving
`dx/dt = A_c x` from initial state `x₀`. -/
def continuousLocaTraj (A_c : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • A_c) *ᵥ x₀

/-- Definitional unfolding of `continuousLocaTraj`. -/
theorem continuousLocaTraj_def (A_c : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    continuousLocaTraj A_c x₀ t = NormedSpace.exp (t • A_c) *ᵥ x₀ := by
  rw [continuousLocaTraj.eq_1]

/-- At `t = 0`, the continuous-time LOCA trajectory equals the initial state `x₀`. -/
@[simp]
theorem continuousLocaTraj_zero (A_c : Matrix n n ℝ) (x₀ : n → ℝ) :
    continuousLocaTraj A_c x₀ 0 = x₀ := by
  simp [continuousLocaTraj_def]

/-- The trajectory `t ↦ continuousLocaTraj A_c x₀ t` solves the linear ODE `dx/dt = A_c x`. -/
theorem hasDerivAt_continuousLocaTraj (A_c : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (continuousLocaTraj A_c x₀) (A_c *ᵥ continuousLocaTraj A_c x₀ t) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hM : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A_c))
      (A_c * NormedSpace.exp (t • A_c)) t := hasDerivAt_exp_smul_const' A_c t
  let evalCLM : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun M : Matrix n n ℝ ↦ M *ᵥ x₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
        map_smul' := fun r M ↦ Matrix.smul_mulVec r M x₀ })
  have h := evalCLM.hasFDerivAt.comp_hasDerivAt t hM
  refine h.congr_deriv ?_
  simp [evalCLM, continuousLocaTraj_def, Matrix.mulVec_mulVec]

/-- Directional sensitivity of mode `i` at lag `τ` with respect to initial perturbation of mode
`j` equals the matrix exponential entry `[exp (τ • A_c)]_{ij}`. -/
theorem hasDerivAt_continuousLocaTraj_perturbation (A_c : Matrix n n ℝ) (x₀ : n → ℝ)
    (τ : ℝ) (i j : n) :
    HasDerivAt (fun h : ℝ ↦ continuousLocaTraj A_c (x₀ + h • Pi.single j (1 : ℝ)) τ i)
      ((NormedSpace.exp (τ • A_c)) i j) 0 := by
  have hlin : (fun h : ℝ ↦ continuousLocaTraj A_c (x₀ + h • Pi.single j (1 : ℝ)) τ i) =
      (fun h : ℝ ↦ continuousLocaTraj A_c x₀ τ i + h * (NormedSpace.exp (τ • A_c)) i j) := by
    ext h
    simp [continuousLocaTraj_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single]
  rw [hlin]
  exact ((hasDerivAt_const (0 : ℝ) (continuousLocaTraj A_c x₀ τ i)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const ((NormedSpace.exp (τ • A_c)) i j))).congr_deriv
    (by simp)

/-- Zero matrix-exponential entry `[exp (τ • A_c)]_{ij} = 0` implies mode `j` exerts no causal
influence on mode `i` at lag `τ`. -/
theorem continuousLocaTraj_eq_of_exp_entry_zero (A_c : Matrix n n ℝ) (x₀ : n → ℝ) (τ : ℝ)
    {i j : n} (hzero : (NormedSpace.exp (τ • A_c)) i j = 0) (δ : ℝ) :
    continuousLocaTraj A_c (x₀ + δ • Pi.single j (1 : ℝ)) τ i =
      continuousLocaTraj A_c x₀ τ i := by
  simp [continuousLocaTraj_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_single, hzero]

end ContinuousTimeLOCA

section DiscreteVAR1

variable {n : Type*} [Fintype n]

/-- Deterministic (or sample-path) `k`-step discrete VAR(1) trajectory generated from initial state
`x₀` and forcing sequence `ε` by `x_{k+1} = A x_k + ε_k`. -/
def var1Trajectory (A : Matrix n n ℝ) (x₀ : n → ℝ) (ε : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => A *ᵥ var1Trajectory A x₀ ε k + ε k

/-- At `k = 0`, `var1Trajectory` returns the initial state `x₀`. -/
@[simp]
theorem var1Trajectory_zero (A : Matrix n n ℝ) (x₀ : n → ℝ) (ε : ℕ → n → ℝ) :
    var1Trajectory A x₀ ε 0 = x₀ := by
  rw [var1Trajectory.eq_1]

/-- Step recurrence for `var1Trajectory`. -/
@[simp]
theorem var1Trajectory_succ (A : Matrix n n ℝ) (x₀ : n → ℝ) (ε : ℕ → n → ℝ) (k : ℕ) :
    var1Trajectory A x₀ ε (k + 1) = A *ᵥ var1Trajectory A x₀ ε k + ε k := by
  rw [var1Trajectory.eq_2]

/-- Explicit unrolling of a VAR(1) trajectory: `x_k = A^k x₀ + ∑_{l < k} A^{k-1-l} ε_l`. -/
theorem var1Trajectory_eq_sum [DecidableEq n] (A : Matrix n n ℝ) (x₀ : n → ℝ)
    (ε : ℕ → n → ℝ) :
    ∀ k : ℕ, var1Trajectory A x₀ ε k =
      (A ^ k) *ᵥ x₀ + ∑ l ∈ Finset.range k, (A ^ (k - 1 - l)) *ᵥ ε l
  | 0 => by simp
  | k + 1 => by
    rw [var1Trajectory_succ, var1Trajectory_eq_sum A x₀ ε k, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ]
    have hsum : ∑ l ∈ Finset.range k, A *ᵥ (A ^ (k - 1 - l) *ᵥ ε l) =
        ∑ l ∈ Finset.range k, A ^ (k - l) *ᵥ ε l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l < k := Finset.mem_range.mp hl
      have hexp : k - l = k - 1 - l + 1 := by omega
      rw [Matrix.mulVec_mulVec, hexp, pow_succ']
    have hsum2 : ∑ l ∈ Finset.range k, A ^ (k - l) *ᵥ ε l =
        ∑ l ∈ Finset.range k, A ^ (k + 1 - 1 - l) *ᵥ ε l := by
      refine Finset.sum_congr rfl fun l _ ↦ by
        have h : k + 1 - 1 - l = k - l := by omega
        rw [h]
    rw [hsum, hsum2]
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hlast, pow_zero, Matrix.one_mulVec]
    abel

/-- Sensitivity of discrete state `x_{i,k}` to initial perturbation in variable `j` equals
`[A ^ k]_{ij}`. -/
theorem hasDerivAt_var1Trajectory_perturbation [DecidableEq n] (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (ε : ℕ → n → ℝ) (k : ℕ) (i j : n) :
    HasDerivAt (fun h : ℝ ↦ var1Trajectory A (x₀ + h • Pi.single j (1 : ℝ)) ε k i)
      ((A ^ k) i j) 0 := by
  have hlin : (fun h : ℝ ↦ var1Trajectory A (x₀ + h • Pi.single j (1 : ℝ)) ε k i) =
      (fun h : ℝ ↦ var1Trajectory A x₀ ε k i + h * (A ^ k) i j) := by
    ext h
    rw [var1Trajectory_eq_sum, var1Trajectory_eq_sum]
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single,
      Pi.smul_apply, Matrix.col_apply, smul_eq_mul, op_smul_eq_mul]
    ring
  rw [hlin]
  exact ((hasDerivAt_const (0 : ℝ) (var1Trajectory A x₀ ε k i)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const ((A ^ k) i j))).congr_deriv (by simp)

end DiscreteVAR1

section CovarianceAndExpectation

/-- Entry `(i, j)` of `TauCeti.covMatrix (P.map X)` equals `cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]`
for square-integrable `X : Ω → EuclideanSpace ℝ ι`. -/
theorem covMatrix_map_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (i j : ι) :
    TauCeti.covMatrix (P.map X) i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  rw [TauCeti.covMatrix_apply]
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hcoord : ∀ k : ι, AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z k) (P.map X) :=
    fun k ↦ (EuclideanSpace.proj k).continuous.aestronglyMeasurable
  simpa [Function.comp_def] using covariance_map (hcoord i) (hcoord j) hXm

/-- For a zero-mean square-integrable vector `δx : Ω → EuclideanSpace ℝ s`, the expected squared
Euclidean norm of `A_rs δx` equals `tr(A_rs Σ_s A_rsᵀ)`. -/
theorem integral_sq_norm_toEuclideanLin_eq_trace {Ω s r : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {δx : Ω → EuclideanSpace ℝ s} (hδ : MemLp δx 2 P) (hmean : ∀ j : s, ∫ ω, δx ω j ∂P = 0)
    (A_rs : Matrix r s ℝ) :
    ∫ ω, ‖A_rs.toEuclideanLin (δx ω)‖ ^ 2 ∂P =
      (A_rs * TauCeti.covMatrix (P.map δx) * A_rsᵀ).trace := by
  have hcoord : ∀ j : s, MemLp (fun ω ↦ δx ω j) 2 P := fun j ↦ by
    simpa [EuclideanSpace.coe_proj] using
      hδ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hint_prod : ∀ j k : s, Integrable (fun ω ↦ δx ω j * δx ω k) P :=
    fun j k ↦ (hcoord j).integrable_mul (hcoord k)
  have hcov_eq : ∀ j k : s,
      ∫ ω, δx ω j * δx ω k ∂P = TauCeti.covMatrix (P.map δx) j k := fun j k ↦ by
    rw [covMatrix_map_apply hδ j k, covariance_eq_sub (hcoord j) (hcoord k),
      hmean j, hmean k]
    simp
  have hpt : ∀ ω : Ω, ‖A_rs.toEuclideanLin (δx ω)‖ ^ 2 =
      ∑ i : r, ∑ j : s, ∑ k : s, A_rs i j * A_rs i k * (δx ω j * δx ω k) := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (hint_prod j k).const_mul _]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (hint_prod j k).const_mul _]
  calc ∑ j : s, ∫ ω, ∑ k : s, A_rs i j * A_rs i k * (δx ω j * δx ω k) ∂P
      = ∑ j : s, ∑ k : s, A_rs i j * A_rs i k * TauCeti.covMatrix (P.map δx) j k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦ (hint_prod j k).const_mul _]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, hcov_eq j k]
    _ = ∑ k : s, (∑ j : s, A_rs i j * TauCeti.covMatrix (P.map δx) j k) * A_rs i k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Discrete Lyapunov recursion for the state covariance matrix of a stochastic VAR(1) process
`X_{k+1} = A X_k + ε_k` when `ε_k` is uncorrelated with `X_k`. -/
theorem var1_covMatrix_succ {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix n n ℝ}
    {X_cur X_next ε : Ω → EuclideanSpace ℝ n}
    (hX : MemLp X_cur 2 P) (hε : MemLp ε 2 P)
    (hrec : ∀ᵐ ω ∂P, X_next ω = A.toEuclideanLin (X_cur ω) + ε ω)
    (huncorr : ∀ i j : n, cov[fun ω ↦ X_cur ω i, fun ω ↦ ε ω j; P] = 0) :
    TauCeti.covMatrix (P.map X_next) =
      A * TauCeti.covMatrix (P.map X_cur) * Aᵀ + TauCeti.covMatrix (P.map ε) := by
  have hX_coord : ∀ k : n, MemLp (fun ω ↦ X_cur ω k) 2 P := fun k ↦ by
    simpa [EuclideanSpace.coe_proj] using
      hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hε_coord : ∀ k : n, MemLp (fun ω ↦ ε ω k) 2 P := fun k ↦ by
    simpa [EuclideanSpace.coe_proj] using
      hε.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hAx_mem : MemLp (fun ω ↦ A.toEuclideanLin (X_cur ω)) 2 P :=
    hX.continuousLinearMap_comp (𝕜 := ℝ) (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
  have hNext : MemLp X_next 2 P := (hAx_mem.add hε).ae_eq (by
    filter_upwards [hrec] with ω hω
    exact hω.symm)
  have hAX_coord : ∀ i : n, MemLp (fun ω ↦ ∑ k : n, A i k * X_cur ω k) 2 P := fun i ↦ by
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      hAx_mem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  ext i j
  rw [covMatrix_map_apply hNext i j, Matrix.add_apply, covMatrix_map_apply hε i j]
  have hcoord_i : (fun ω ↦ X_next ω i) =ᵐ[P]
      (fun ω ↦ (∑ k : n, A i k * X_cur ω k) + ε ω i) := by
    filter_upwards [hrec] with ω hω
    simp [hω, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcoord_j : (fun ω ↦ X_next ω j) =ᵐ[P]
      (fun ω ↦ (∑ l : n, A j l * X_cur ω l) + ε ω j) := by
    filter_upwards [hrec] with ω hω
    simp [hω, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [TauCeti.covariance_congr_ae hcoord_i hcoord_j]
  change cov[(fun ω ↦ ∑ k : n, A i k * X_cur ω k) + (fun ω ↦ ε ω i),
      (fun ω ↦ ∑ l : n, A j l * X_cur ω l) + (fun ω ↦ ε ω j); P] = _
  rw [covariance_add_left (hAX_coord i) (hε_coord i) ((hAX_coord j).add (hε_coord j)),
    covariance_add_right (hAX_coord i) (hAX_coord j) (hε_coord j),
    covariance_add_right (hε_coord i) (hAX_coord j) (hε_coord j)]
  have hc1 : cov[fun ω ↦ ∑ k : n, A i k * X_cur ω k, fun ω ↦ ε ω j; P] = 0 := by
    rw [covariance_fun_sum_left (fun k ↦ (hX_coord k).const_mul (A i k)) (hε_coord j)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [covariance_const_mul_left, huncorr k j, mul_zero]
  have hc2 : cov[fun ω ↦ ε ω i, fun ω ↦ ∑ l : n, A j l * X_cur ω l; P] = 0 := by
    rw [covariance_fun_sum_right (fun l ↦ (hX_coord l).const_mul (A j l)) (hε_coord i)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [covariance_const_mul_right, covariance_comm, huncorr l i, mul_zero]
  have hc0 : cov[fun ω ↦ ∑ k : n, A i k * X_cur ω k,
      fun ω ↦ ∑ l : n, A j l * X_cur ω l; P] =
      (A * TauCeti.covMatrix (P.map X_cur) * Aᵀ) i j := by
    rw [covariance_fun_sum_left (fun k ↦ (hX_coord k).const_mul (A i k)) (hAX_coord j)]
    have hinner : ∀ k : n,
        cov[fun ω ↦ A i k * X_cur ω k, fun ω ↦ ∑ l : n, A j l * X_cur ω l; P] =
          ∑ l : n, A i k * TauCeti.covMatrix (P.map X_cur) k l * A j l := fun k ↦ by
      rw [covariance_fun_sum_right (fun l ↦ (hX_coord l).const_mul (A j l))
        ((hX_coord k).const_mul (A i k))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, covMatrix_map_apply hX k l]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hc0, hc1, hc2, add_zero, zero_add]

/-- A stationary VAR(1) state covariance satisfies `steinLinearMap Aᵀ covX = Q`
(`covX = A covX Aᵀ + Q`), and therefore equals `Matrix.steinSeries Aᵀ Q` whenever `A` is
Schur-stable. -/
theorem var1_stationary_covMatrix_eq_steinSeries {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) {X_cur X_next ε : Ω → EuclideanSpace ℝ n}
    (hX : MemLp X_cur 2 P) (hε : MemLp ε 2 P)
    (hrec : ∀ᵐ ω ∂P, X_next ω = A.toEuclideanLin (X_cur ω) + ε ω)
    (huncorr : ∀ i j : n, cov[fun ω ↦ X_cur ω i, fun ω ↦ ε ω j; P] = 0)
    (hstat : TauCeti.covMatrix (P.map X_next) = TauCeti.covMatrix (P.map X_cur)) :
    TauCeti.covMatrix (P.map X_cur) = Matrix.steinSeries Aᵀ (TauCeti.covMatrix (P.map ε)) := by
  have hlyap := var1_covMatrix_succ hX hε hrec huncorr
  rw [hstat] at hlyap
  have hstein : Matrix.steinLinearMap Aᵀ (TauCeti.covMatrix (P.map X_cur)) =
      TauCeti.covMatrix (P.map ε) := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    exact sub_eq_of_eq_add' hlyap
  exact hA.transpose.eq_steinSeries_of_steinLinearMap_eq hstein

end CovarianceAndExpectation

section LOCADefinitions

/-- **Scalar operator-theoretic causality measure** `F^{op}_{j → i} = A_{ij}² σ_{x_j}² / σ_{ε_i}²`
measuring the one-step variance response in receiver `i` to fluctuations of source `j`,
normalized by the receiver noise variance (`\label{eq:OpF}`). -/
def scalarLoca (a_ij σ_xj_sq σ_εi_sq : ℝ) : ℝ :=
  a_ij ^ 2 * σ_xj_sq / σ_εi_sq

/-- Definitional unfolding of `scalarLoca`. -/
theorem scalarLoca_def (a_ij σ_xj_sq σ_εi_sq : ℝ) :
    scalarLoca a_ij σ_xj_sq σ_εi_sq = a_ij ^ 2 * σ_xj_sq / σ_εi_sq := by
  rw [scalarLoca.eq_1]

/-- Nonnegativity of `scalarLoca` for nonnegative variances. -/
theorem scalarLoca_nonneg (a_ij : ℝ) {σ_xj_sq σ_εi_sq : ℝ}
    (hx : 0 ≤ σ_xj_sq) (hε : 0 ≤ σ_εi_sq) :
    0 ≤ scalarLoca a_ij σ_xj_sq σ_εi_sq :=
  div_nonneg (mul_nonneg (sq_nonneg a_ij) hx) hε

/-- **Group-to-group operator-theoretic causality measure**
`F^{op}_{s → r} = tr(A_{rs} Σ_s A_{rs}ᵀ) / tr(Σ_{ε_r})` (`\label{eq:Fop_group}`). -/
def groupLoca {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS : Matrix s s ℝ) (covEpsR : Matrix r r ℝ) : ℝ :=
  (A_rs * covS * A_rsᵀ).trace / covEpsR.trace

/-- Definitional unfolding of `groupLoca`. -/
theorem groupLoca_def {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS : Matrix s s ℝ) (covEpsR : Matrix r r ℝ) :
    groupLoca A_rs covS covEpsR = (A_rs * covS * A_rsᵀ).trace / covEpsR.trace := by
  rw [groupLoca.eq_1]

/-- For any positive-semidefinite matrix `M` and coupling matrix `B`, the quadratic trace
`tr(B M Bᵀ)` is nonnegative. -/
theorem trace_mul_mul_transpose_nonneg {s r : Type*} [Fintype s] [Fintype r]
    (B : Matrix r s ℝ) {M : Matrix s s ℝ} (hM : M.PosSemidef) :
    0 ≤ (B * M * Bᵀ).trace := by
  classical
  have hpsd : (B * M * Bᵀ).PosSemidef := hM.mul_mul_conjTranspose_same B
  simpa [Matrix.trace] using Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg

/-- Nonnegativity of `groupLoca` when the source covariance `covS` is positive semidefinite and
the noise trace `tr(covEpsR)` is nonnegative. -/
theorem groupLoca_nonneg {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) {covS : Matrix s s ℝ} (hcovS : covS.PosSemidef)
    {covEpsR : Matrix r r ℝ} (hε : 0 ≤ covEpsR.trace) :
    0 ≤ groupLoca A_rs covS covEpsR :=
  div_nonneg (trace_mul_mul_transpose_nonneg A_rs hcovS) hε

/-- Stochastic response-energy characterization of `groupLoca` (`\label{si:group_loca}`):
for zero-mean square-integrable perturbations `δx_s` and receiver innovations `ε_r`,
`F^{op}_{s → r} = 𝔼[‖A_{rs} δx_s‖²] / 𝔼[‖ε_r‖²]`. -/
theorem groupLoca_eq_expectation_ratio {Ω s r : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r]
    {P : Measure Ω} [IsProbabilityMeasure P] (A_rs : Matrix r s ℝ)
    {δx : Ω → EuclideanSpace ℝ s} (hδ : MemLp δx 2 P) (hδ_mean : ∀ j : s, ∫ ω, δx ω j ∂P = 0)
    {εr : Ω → EuclideanSpace ℝ r} (hε : MemLp εr 2 P) (hε_mean : ∀ i : r, ∫ ω, εr ω i ∂P = 0) :
    groupLoca A_rs (TauCeti.covMatrix (P.map δx)) (TauCeti.covMatrix (P.map εr)) =
      (∫ ω, ‖A_rs.toEuclideanLin (δx ω)‖ ^ 2 ∂P) / (∫ ω, ‖εr ω‖ ^ 2 ∂P) := by
  classical
  rw [groupLoca_def, integral_sq_norm_toEuclideanLin_eq_trace hδ hδ_mean A_rs]
  have h1 : ∫ ω, ‖(1 : Matrix r r ℝ).toEuclideanLin (εr ω)‖ ^ 2 ∂P =
      ((1 : Matrix r r ℝ) * TauCeti.covMatrix (P.map εr) * (1 : Matrix r r ℝ)ᵀ).trace :=
    integral_sq_norm_toEuclideanLin_eq_trace hε hε_mean (1 : Matrix r r ℝ)
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one] at h1
  rw [h1]

/-- Reduction of `groupLoca` to `scalarLoca` when both source and receiver blocks are 1D
(`Fin 1`). -/
theorem groupLoca_finOne_eq_scalarLoca (A_rs : Matrix (Fin 1) (Fin 1) ℝ)
    (covS covEpsR : Matrix (Fin 1) (Fin 1) ℝ) :
    groupLoca A_rs covS covEpsR = scalarLoca (A_rs 0 0) (covS 0 0) (covEpsR 0 0) := by
  simp only [groupLoca_def, scalarLoca_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- Non-vacuous intended-domain witness for stationary VAR(1) LOCA: a 2×2 upper-triangular
propagator `A = [[1/2, 1/4], [0, 1/2]]` is Schur-stable, yields a unique positive-definite
stationary covariance `covX = A covX Aᵀ + 1`, and gives positive scalar/group LOCA
`F^{op}_{1→0} > 0`. -/
theorem exists_var1_stationary_loca_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![0, 1 / 2]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let covX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.steinSeries Aᵀ Q
    A.IsSchurStable ∧ covX.PosDef ∧ covX = A * covX * Aᵀ + Q ∧
      0 < scalarLoca (A 0 1) (covX 1 1) (Q 0 0) := by
  intro A Q covX
  have hQ' : (Matrix.steinLinearMap A (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · exact Matrix.isSymm_steinLinearMap A Matrix.isSymm_one
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
      have hquad : star x ⬝ᵥ (Matrix.steinLinearMap A (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x =
          (3 / 4 : ℝ) * x 0 ^ 2 - (1 / 4 : ℝ) * (x 0 * x 1) + (11 / 16 : ℝ) * x 1 ^ 2 := by
        simp only [Matrix.steinLinearMap_apply, Matrix.mul_one, dotProduct, Fin.sum_univ_two,
          Matrix.mulVec, star_trivial, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
          Matrix.transpose_apply, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]
        norm_num
        ring
      rw [hquad]
      rcases hne with h0 | h1
      · have h0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
      · have h1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
  have hA : A.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨1, Matrix.steinLinearMap A 1, Matrix.PosDef.one, hQ', rfl⟩
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hcovX_pd : covX.PosDef := hA.transpose.posDef_steinSeries hQ
  have hstein := hA.transpose.steinLinearMap_steinSeries Q
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hstein
  have hlyap : covX = A * covX * Aᵀ + Q := eq_add_of_sub_eq' hstein
  have hloca : 0 < scalarLoca (A 0 1) (covX 1 1) (Q 0 0) := by
    have hA01 : A 0 1 = 1 / 4 := by simp [A]
    have hQ00 : Q 0 0 = 1 := by simp [Q]
    have hcovX11 : 0 < covX 1 1 := hcovX_pd.diag_pos
    rw [scalarLoca_def, hA01, hQ00, div_one]
    positivity
  exact ⟨hA, hcovX_pd, hlyap, hloca⟩

end LOCADefinitions

end Papers.arxiv_2610_32867
