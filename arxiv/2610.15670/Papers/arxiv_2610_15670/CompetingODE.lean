module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2610_15670.Asymptotics
public import Papers.arxiv_2610_15670.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Order.IntermediateValue

/-!
# Competing Spectral Families: Block-Diagonal Fast ODE, System Bundle, and Exit Point

Core definitions and ODE/analytic setup for competing-branch slow-fast systems with block-diagonal
nilpotent fast linearizations, formalized under standard Lean axioms.

## Main declarations

* `blockDiagFastCLM`, `piLpCurry_toEuclideanCLM_blockDiagonal'`, `blockDiagFastCLM_eq_piLpCurry`:
  block-diagonal fast linearization operator `⊕_{j=1}^r (λ_j(y, ε) I_{n_j} + N_j)` and its
  `LinearIsometryEquiv.piLpCurry` intertwining with `Matrix.blockDiagonal'`.
* `competingFastProfile`, `IsCompetingSlowFastODESol`,
  `isCompetingSlowFastODESol_eq_competingFastProfile`, `existsUnique_isCompetingSlowFastODESol`:
  blockwise profile and unique slow-fast ODE solution on `[0, T]`.
* `CompetingNilpotentSystem`: canonical bundle with `activeBlocks`, `minMu`, `phiMax`,
  `phiMax_pos_Y`, `blockNorm_asymptotic`, `tendsto_asympNormCoeff_zero`, and
  `totalNormSq_asymptotic`.
* `CompetingNilpotentSystem.exitPoint`, `CompetingNilpotentSystem.dominantBlocks`,
  `CompetingNilpotentSystem.exitShiftCoeff`: multibranch zero-balance exit point `y_E`, dominant
  block set `M`, and leading exit-shift coefficient.

## Source correspondence

Corresponds to the beginning of Section 3 of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`:
* `blockDiagFastCLM`, `IsCompetingSlowFastODESol`: `\eqref{eq:system_nilpotent_general}`.
* `CompetingNilpotentSystem.blockNorm_asymptotic`, `tendsto_asympNormCoeff_zero`:
  `\eqref{eq:norm_as}`.
* `CompetingNilpotentSystem.totalNormSq_asymptotic`, `exitPoint`, `dominantBlocks`,
  `exitShiftCoeff`: `\eqref{eq:exit_point_multiple}`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_15670

/-! ## Block-diagonal fast operator, solution profile, and ODE bridge -/

section CompetingODE

/-- The block-diagonal fast linearization operator `⊕_{j=1}^r (λ_j(y, ε) I_{n_j} + N_j)` on
`PiLp 2 (fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j)))`. -/
noncomputable def blockDiagFastCLM {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (y ε : ℝ) :
    (PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) →L[ℝ]
      (PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) :=
  let E : Fin r → Type := fun j ↦ EuclideanSpace ℝ (Fin (n j))
  (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦
      (lam j y ε • ContinuousLinearMap.id ℝ (E j) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (N j)).comp (PiLp.proj 2 E j))

/-- Definitional unfolding of `blockDiagFastCLM`. -/
theorem blockDiagFastCLM_def {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (y ε : ℝ) :
    blockDiagFastCLM lam N y ε =
      let E : Fin r → Type := fun j ↦ EuclideanSpace ℝ (Fin (n j))
      (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦
          (lam j y ε • ContinuousLinearMap.id ℝ (E j) +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (N j)).comp (PiLp.proj 2 E j)) := by rfl

/-- Coordinate evaluation of `blockDiagFastCLM` on block `j : Fin r`. -/
@[simp, grind =]
theorem blockDiagFastCLM_apply {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (y ε : ℝ)
    (x : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (j : Fin r) :
    blockDiagFastCLM lam N y ε x j =
      lam j y ε • x j + Matrix.toEuclideanCLM (𝕜 := ℝ) (N j) (x j) := by
  simp [blockDiagFastCLM]

/-- Under `LinearIsometryEquiv.piLpCurry`, `Matrix.blockDiagonal'` intertwines with
`blockDiagFastCLM`. -/
theorem piLpCurry_toEuclideanCLM_blockDiagonal' {r : ℕ} {n : Fin r → ℕ}
    (lam : Fin r → ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (y ε : ℝ) (z : EuclideanSpace ℝ (Σ j : Fin r, Fin (n j))) :
    LinearIsometryEquiv.piLpCurry ℝ 2 (fun j (_ : Fin (n j)) ↦ ℝ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.blockDiagonal' fun j ↦
            lam j y ε • (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ) + N j) z) =
      blockDiagFastCLM lam N y ε
        (LinearIsometryEquiv.piLpCurry ℝ 2 (fun j (_ : Fin (n j)) ↦ ℝ) z) := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro k
  rw [blockDiagFastCLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toEuclideanCLM_apply_apply, LinearIsometryEquiv.piLpCurry_apply,
    LinearIsometryEquiv.piLpCurry_apply]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.blockDiagonal' fun j ↦ lam j y ε • (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ) + N j)
      z) ⟨j, k⟩ =
    lam j y ε * z ⟨j, k⟩ + ∑ x, N j k x * z ⟨j, x⟩
  rw [Matrix.toEuclideanCLM_apply_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1; simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun k' _ ↦ by
      rw [Matrix.blockDiagonal'_apply, dite_eq_right hj'.symm, zero_mul]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Expression of `blockDiagFastCLM` via conjugation by `LinearIsometryEquiv.piLpCurry` of
`Matrix.blockDiagonal'`. -/
theorem blockDiagFastCLM_eq_piLpCurry {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (y ε : ℝ)
    (x : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) :
    blockDiagFastCLM lam N y ε x =
      LinearIsometryEquiv.piLpCurry ℝ 2 (fun j (_ : Fin (n j)) ↦ ℝ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.blockDiagonal' fun j ↦
            lam j y ε • (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ) + N j)
          ((LinearIsometryEquiv.piLpCurry ℝ 2 (fun j (_ : Fin (n j)) ↦ ℝ)).symm x)) := by
  have h := piLpCurry_toEuclideanCLM_blockDiagonal' lam N y ε
    ((LinearIsometryEquiv.piLpCurry ℝ 2 (fun j (_ : Fin (n j)) ↦ ℝ)).symm x)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

/-- The blockwise slow-fast profile `x(y)` along `y` with initial value `x₀` at `y₀`. -/
noncomputable def competingFastProfile {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (y₀ y ε : ℝ) (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) :
    PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j)) :=
  WithLp.toLp 2 fun j ↦ nilpotentFastProfile (lam j) g (N j) y₀ y ε (x₀ j)

/-- Definitional unfolding of `competingFastProfile`. -/
theorem competingFastProfile_def {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (y₀ y ε : ℝ) (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) :
    competingFastProfile lam g N y₀ y ε x₀ =
      WithLp.toLp 2 fun j ↦ nilpotentFastProfile (lam j) g (N j) y₀ y ε (x₀ j) := by rfl

/-- Evaluation of `competingFastProfile` on block `j : Fin r`. -/
@[simp, grind =]
theorem competingFastProfile_apply {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (y₀ y ε : ℝ) (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (j : Fin r) :
    competingFastProfile lam g N y₀ y ε x₀ j =
      nilpotentFastProfile (lam j) g (N j) y₀ y ε (x₀ j) := by rfl

/-- At `y = y₀`, `competingFastProfile` returns `x₀`. -/
@[simp, grind =]
theorem competingFastProfile_self {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (y₀ ε : ℝ) (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) :
    competingFastProfile lam g N y₀ y₀ ε x₀ = x₀ :=
  PiLp.ext fun j ↦ by simp [competingFastProfile_apply]

/-- Squared Euclidean norm decomposition of `competingFastProfile` across blocks. -/
theorem norm_sq_competingFastProfile {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (y₀ y ε : ℝ) (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) :
    ‖competingFastProfile lam g N y₀ y ε x₀‖ ^ 2 =
      ∑ j : Fin r, ‖nilpotentFastProfile (lam j) g (N j) y₀ y ε (x₀ j)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [competingFastProfile_apply]

/-- `competingFastProfile` is nonzero whenever `x₀ ≠ 0`. -/
theorem competingFastProfile_ne_zero {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (y₀ y ε : ℝ) {x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))}
    (hx₀ : x₀ ≠ 0) : competingFastProfile lam g N y₀ y ε x₀ ≠ 0 := by
  have hne : ∃ j : Fin r, x₀ j ≠ 0 := by
    by_contra h; push Not at h; exact hx₀ (PiLp.ext fun j ↦ by simpa using h j)
  obtain ⟨j, hj⟩ := hne; intro hzero
  have hcoord : competingFastProfile lam g N y₀ y ε x₀ j = 0 := by
    simpa using congrArg (fun v ↦ v j) hzero
  rw [competingFastProfile_apply] at hcoord
  exact nilpotentFastProfile_ne_zero (lam j) g (N j) y₀ y ε hj hcoord

/-- Squared norm of a single nilpotent block profile expressed via `logNormRatio`. -/
theorem norm_nilpotentFastProfile_sq_eq {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ y ε : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ ^ 2 =
      ‖x₀‖ ^ 2 * Real.exp (2 * logNormRatio lam g N y₀ y ε x₀) := by
  have hx₀_pos := norm_pos_iff.mpr hx₀
  have hprof_pos := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero lam g N y₀ y ε hx₀)
  rw [logNormRatio_def, mul_comm 2, Real.exp_mul, Real.exp_log (div_pos hprof_pos hx₀_pos),
    Real.rpow_two, div_pow]; field_simp [hx₀_pos.ne']

private theorem hasDerivWithinAt_piLp {r : ℕ} {E : Fin r → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → PiLp 2 E} {f' : PiLp 2 E} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ ∀ i, HasDerivWithinAt (fun u ↦ f u i) (f' i) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_piLp]
  refine forall_congr' fun i ↦ ?_; rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hcomp : PiLp.proj (𝕜 := ℝ) 2 E i ∘L ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by ext; simp
  rw [hcomp]

/-- Predicate that `(x, y)` solves the block-diagonal competing-branch slow-fast ODE system
on `[0, T]` with initial condition `(x₀, y₀)`. -/
def IsCompetingSlowFastODESol {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (ε T : ℝ)
    (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y₀ : ℝ)
    (x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (blockDiagFastCLM lam N (y t) ε (x t)) (Icc 0 T) t ∧
      HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t

/-- Definitional unfolding of `IsCompetingSlowFastODESol`. -/
theorem isCompetingSlowFastODESol_def {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (ε T : ℝ)
    (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y₀ : ℝ)
    (x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y : ℝ → ℝ) :
    IsCompetingSlowFastODESol lam g N ε T x₀ y₀ x y =
      (0 ≤ T ∧ x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt x (blockDiagFastCLM lam N (y t) ε (x t)) (Icc 0 T) t ∧
        HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t) := by rfl

/-- Characterization of `IsCompetingSlowFastODESol`. -/
theorem isCompetingSlowFastODESol_iff {r : ℕ} {n : Fin r → ℕ} (lam : Fin r → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (ε T : ℝ)
    (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y₀ : ℝ)
    (x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y : ℝ → ℝ) :
    IsCompetingSlowFastODESol lam g N ε T x₀ y₀ x y ↔
      0 ≤ T ∧ x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt x (blockDiagFastCLM lam N (y t) ε (x t)) (Icc 0 T) t ∧
        HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t := Iff.rfl

/-- Blockwise equivalence between `IsCompetingSlowFastODESol` and `IsSlowFastNilpotentODESol`. -/
theorem isCompetingSlowFastODESol_iff_blockwise {r : ℕ} {n : Fin r → ℕ}
    (lam : Fin r → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) (ε T : ℝ)
    (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y₀ : ℝ)
    (x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))) (y : ℝ → ℝ) :
    IsCompetingSlowFastODESol lam g N ε T x₀ y₀ x y ↔
      0 ≤ T ∧ y 0 = y₀ ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t) ∧
        (∀ j : Fin r, IsSlowFastNilpotentODESol (lam j) g (N j) ε T (x₀ j) y₀
          (fun t ↦ x t j) y) := by
  rw [isCompetingSlowFastODESol_iff]; constructor
  · rintro ⟨hT, hx0, hy0, hderiv⟩
    refine ⟨hT, hy0, fun t ht ↦ (hderiv t ht).2, fun j ↦ ?_⟩
    rw [isSlowFastNilpotentODESol_iff]
    refine ⟨hT, congrArg (fun v ↦ v j) hx0, hy0, fun t ht ↦ ?_⟩
    have hdx := (hasDerivWithinAt_piLp.mp (hderiv t ht).1) j; rw [blockDiagFastCLM_apply] at hdx
    exact ⟨hdx, (hderiv t ht).2⟩
  · rintro ⟨hT, hy0, hyderiv, hblocks⟩
    refine ⟨hT, PiLp.ext fun j ↦ ((isSlowFastNilpotentODESol_iff _ _ _ _ _ _ _ _ _).mp
      (hblocks j)).2.1, hy0, fun t ht ↦ ⟨hasDerivWithinAt_piLp.mpr fun j ↦ ?_, hyderiv t ht⟩⟩
    rw [blockDiagFastCLM_apply]
    exact (((isSlowFastNilpotentODESol_iff _ _ _ _ _ _ _ _ _).mp (hblocks j)).2.2.2 t ht).1

/-- Every competing slow-fast ODE solution remaining in `[y₀, Y]` coincides with
`competingFastProfile` along `y t` and satisfies `psiInt g y₀ (y t) ε / ε = t` on `[0, T]`. -/
theorem isCompetingSlowFastODESol_eq_competingFastProfile {r : ℕ} {n : Fin r → ℕ}
    {lam : Fin r → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    {N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ} {ε T : ℝ}
    {x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))} {y₀ Y : ℝ}
    {x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))} {y : ℝ → ℝ}
    (hε : 0 < ε) (hy₀Y : y₀ ≤ Y)
    (hlam : ∀ j : Fin r, ContinuousOn (fun s ↦ lam j s ε) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s ε)
    (hsol : IsCompetingSlowFastODESol lam g N ε T x₀ y₀ x y)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Icc y₀ Y) :
    ∀ t ∈ Icc 0 T,
      psiInt g y₀ (y t) ε / ε = t ∧ x t = competingFastProfile lam g N y₀ (y t) ε x₀ := by
  rcases (isCompetingSlowFastODESol_iff_blockwise ..).mp hsol with ⟨hT, hy0, hyderiv, hblocks⟩
  have hscalar : IsSlowFastNilpotentODESol (n := 0) (fun _ _ ↦ 0) g 0 ε T 0 y₀ (fun _ ↦ 0) y :=
    (isSlowFastNilpotentODESol_iff _ _ _ _ _ _ _ _ _).mpr ⟨hT, rfl, hy0, fun t ht ↦
      ⟨by simpa using hasDerivWithinAt_const t (Icc 0 T) (0 : EuclideanSpace ℝ (Fin 0)),
        hyderiv t ht⟩⟩
  have hpsi := isSlowFastNilpotentODESol_eq_nilpotentFastProfile
    hε hy₀Y continuousOn_const hg hg_pos hscalar hy_mem
  intro t ht; exact ⟨(hpsi t ht).1, PiLp.ext fun j ↦ by
    rw [competingFastProfile_apply]
    exact (isSlowFastNilpotentODESol_eq_nilpotentFastProfile
      hε hy₀Y (hlam j) hg hg_pos (hblocks j) hy_mem t ht).2⟩

/-- Unique existence of the competing-branch slow-fast ODE solution `(x, y)` on `[0, T]`
with `T = psiInt g y₀ Y ε / ε`, reaching `y T = Y`, strictly increasing onto `[y₀, Y]`, and given
by `competingFastProfile`. -/
theorem existsUnique_isCompetingSlowFastODESol {r : ℕ} {n : Fin r → ℕ}
    (lam : Fin r → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ) {ε y₀ Y : ℝ}
    (x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j)))
    (hε : 0 < ε) (hy₀Y : y₀ < Y)
    (hlam : ∀ j : Fin r, ContinuousOn (fun s ↦ lam j s ε) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s ε) :
    let T := psiInt g y₀ Y ε / ε
    ∃ x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j)), ∃ y : ℝ → ℝ,
      IsCompetingSlowFastODESol lam g N ε T x₀ y₀ x y ∧
      y T = Y ∧ StrictMonoOn y (Icc 0 T) ∧ InjOn y (Icc 0 T) ∧ y '' Icc 0 T = Icc y₀ Y ∧
      (∀ t ∈ Icc 0 T, x t = competingFastProfile lam g N y₀ (y t) ε x₀) ∧
      (∀ x' y', IsCompetingSlowFastODESol lam g N ε T x₀ y₀ x' y' →
        (∀ t ∈ Icc 0 T, y' t ∈ Icc y₀ Y) → EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) := by
  intro T
  obtain ⟨_, y, hbase, hyT, hy_mono, hy_inj, hy_img, _, hbase_uniq⟩ :=
    existsUnique_isSlowFastNilpotentODESol (n := 0) (fun _ _ ↦ 0) g 0
      (0 : EuclideanSpace ℝ (Fin 0)) hε hy₀Y continuousOn_const hg hg_pos
  rcases (isSlowFastNilpotentODESol_iff _ _ _ _ _ _ _ _ _).mp hbase with ⟨hT, _, hy0, hyderiv⟩
  let x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j)) :=
    fun t ↦ competingFastProfile lam g N y₀ (y t) ε x₀
  have hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Icc y₀ Y := fun t ht ↦ hy_img ▸ mem_image_of_mem y ht
  have hg₀ : ∀ s ∈ Icc y₀ Y, g s ε ≠ 0 := fun s hs ↦ (hg_pos s hs).ne'
  have hx_blocks : ∀ j : Fin r,
      IsSlowFastNilpotentODESol (lam j) g (N j) ε T (x₀ j) y₀ (fun t ↦ x t j) y := by
    intro j; rw [isSlowFastNilpotentODESol_iff]
    refine ⟨hT, by simp [x, hy0], hy0, fun t ht ↦ ⟨?_, (hyderiv t ht).2⟩⟩
    have hprof := hasDerivWithinAt_nilpotentFastProfile (lam j) g (N j) (x₀ j)
      (left_mem_Icc.mpr hy₀Y.le) (hy_mem t ht) (hlam j) hg hg₀
    refine (hprof.scomp t (hyderiv t ht).2 hy_mem).congr_deriv ?_
    have hmul_ne : ε * g (y t) ε ≠ 0 := mul_ne_zero hε.ne' (hg₀ (y t) (hy_mem t ht))
    change (ε * g (y t) ε) • ((ε * g (y t) ε)⁻¹ •
      (lam j (y t) ε • x t j + Matrix.toEuclideanCLM (𝕜 := ℝ) (N j) (x t j))) =
      lam j (y t) ε • x t j + Matrix.toEuclideanCLM (𝕜 := ℝ) (N j) (x t j)
    rw [smul_smul, mul_inv_cancel₀ hmul_ne, one_smul]
  refine ⟨x, y, (isCompetingSlowFastODESol_iff_blockwise ..).mpr
      ⟨hT, hy0, fun t ht ↦ (hyderiv t ht).2, hx_blocks⟩,
    hyT, hy_mono, hy_inj, hy_img, fun _ _ ↦ rfl, fun x' y' hsol' hy'_mem ↦ ?_⟩
  rcases (isCompetingSlowFastODESol_iff_blockwise ..).mp hsol' with ⟨hT', hy0', hyderiv', _⟩
  have hscalar' : IsSlowFastNilpotentODESol (n := 0) (fun _ _ ↦ 0) g 0 ε T 0 y₀ (fun _ ↦ 0) y' :=
    (isSlowFastNilpotentODESol_iff _ _ _ _ _ _ _ _ _).mpr ⟨hT', rfl, hy0', fun t ht ↦
      ⟨by simpa using hasDerivWithinAt_const t (Icc 0 T) (0 : EuclideanSpace ℝ (Fin 0)),
        hyderiv' t ht⟩⟩
  have hy'_eq : EqOn y' y (Icc 0 T) := (hbase_uniq _ y' hscalar' hy'_mem).2
  have hbridge := isCompetingSlowFastODESol_eq_competingFastProfile
    hε hy₀Y.le hlam hg hg_pos hsol' hy'_mem
  exact ⟨fun t ht ↦ by rw [(hbridge t ht).2, hy'_eq ht], hy'_eq⟩

end CompetingODE

/-! ## Canonical bundle for competing-branch nilpotent systems -/

section CompetingBundle

/-- Canonical data and standing hypotheses for a competing-branch slow-fast system with
block-diagonal nilpotent fast linearization. -/
@[ext]
structure CompetingNilpotentSystem (r : ℕ) (n : Fin r → ℕ) where
  /-- Spectral growth functions `λ_j(y, ε)`. -/
  lam : Fin r → ℝ → ℝ → ℝ
  /-- Slow speed function `g(y, ε)`. -/
  g : ℝ → ℝ → ℝ
  /-- Nilpotent coupling matrices `N_j`. -/
  N : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) ℝ
  /-- Turning points `μ_j`. -/
  μ : Fin r → ℝ
  /-- Initial slow coordinate `y₀`. -/
  y₀ : ℝ
  /-- Upper endpoint `Y` of `[y₀, Y]`. -/
  Y : ℝ
  /-- Initial fast state `x₀`. -/
  x₀ : PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j))
  /-- Open neighborhood of `[y₀, Y] × {0}`. -/
  U : Set (ℝ × ℝ)
  /-- `U` is open in `ℝ × ℝ`. -/
  isOpen_U : IsOpen U
  /-- `[y₀, Y] × {0} ⊆ U`. -/
  Icc_prod_zero_subset_U : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U
  /-- Each `λ_j` is `C¹` on `U`. -/
  contDiffOn_lam : ∀ j : Fin r, ContDiffOn ℝ 1 (Function.uncurry (lam j)) U
  /-- `g` is `C¹` on `U`. -/
  contDiffOn_g : ContDiffOn ℝ 1 (Function.uncurry g) U
  /-- Every turning point satisfies `y₀ < μ_j`. -/
  y₀_lt_μ : ∀ j : Fin r, y₀ < μ j
  /-- Spatial interval satisfies `y₀ < Y`. -/
  y₀_lt_Y : y₀ < Y
  /-- Slow speed `g(y, 0)` is positive on `[y₀, Y]`. -/
  g_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0
  /-- Each `λ_j(y, 0)` matches `sign (y - μ_j)` on `[y₀, Y]`. -/
  sign_lam : ∀ j : Fin r, ∀ y ∈ Icc y₀ Y, Real.sign (lam j y 0) = Real.sign (y - μ j)
  /-- Each coupling matrix `N_j` is nilpotent. -/
  isNilpotent_N : ∀ j : Fin r, IsNilpotent (N j)
  /-- Initial fast vector `x₀` is nonzero. -/
  x₀_ne_zero : x₀ ≠ 0
  /-- At least one active block has strictly positive spectral integral at `Y`. -/
  exists_phiInt_pos_Y : ∃ j : Fin r, x₀ j ≠ 0 ∧ 0 < phiInt (lam j) g y₀ Y 0

namespace CompetingNilpotentSystem

/-- The finite set of active blocks `J = {j : Fin r | x₀ j ≠ 0}`. -/
noncomputable def activeBlocks {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun j ↦ sys.x₀ j ≠ 0

/-- Membership characterization of `activeBlocks`. -/
@[simp, grind =]
theorem mem_activeBlocks {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    (j : Fin r) : j ∈ sys.activeBlocks ↔ sys.x₀ j ≠ 0 := by
  classical
  simp [activeBlocks]

/-- The active block index set is nonempty because `sys.x₀ ≠ 0`. -/
theorem activeBlocks_nonempty {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.activeBlocks.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  apply sys.x₀_ne_zero; apply PiLp.ext; intro j; by_contra hj
  have hmem : j ∈ sys.activeBlocks := (sys.mem_activeBlocks j).mpr hj
  rw [h] at hmem; exact Finset.notMem_empty j hmem

/-- The number of spectral blocks `r` is strictly positive. -/
theorem numBlocks_pos {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) : 0 < r :=
  Fin.pos sys.activeBlocks_nonempty.choose

/-- Every active block has strictly positive dimension `n j`. -/
theorem dim_pos_of_mem_activeBlocks {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j : Fin r} (hj : j ∈ sys.activeBlocks) : 0 < n j := by
  by_contra h
  have hx : sys.x₀ j = 0 := by
    have : Subsingleton (EuclideanSpace ℝ (Fin (n j))) := by
      rw [Nat.eq_zero_of_not_pos h]; infer_instance
    exact Subsingleton.elim _ _
  exact ((sys.mem_activeBlocks j).mp hj) hx

/-- Continuity of `y ↦ sys.lam j y 0` on `[sys.y₀, sys.Y]`. -/
theorem continuousOn_lam_zero {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (j : Fin r) :
    ContinuousOn (fun y ↦ sys.lam j y 0) (Icc sys.y₀ sys.Y) :=
  (sys.contDiffOn_lam j).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun _ hy ↦ sys.Icc_prod_zero_subset_U ⟨hy, mem_singleton 0⟩

/-- Continuity of `y ↦ sys.g y 0` on `[sys.y₀, sys.Y]`. -/
theorem continuousOn_g_zero {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    ContinuousOn (fun y ↦ sys.g y 0) (Icc sys.y₀ sys.Y) :=
  sys.contDiffOn_g.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun _ hy ↦ sys.Icc_prod_zero_subset_U ⟨hy, mem_singleton 0⟩

/-- Continuity of `y ↦ phiInt (sys.lam j) sys.g sys.y₀ y 0` on `[sys.y₀, sys.Y]`. -/
theorem continuousOn_phiInt_zero {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (j : Fin r) :
    ContinuousOn (fun y ↦ phiInt (sys.lam j) sys.g sys.y₀ y 0) (Icc sys.y₀ sys.Y) :=
  fun _ hy ↦ (hasDerivWithinAt_phiInt (left_mem_Icc.mpr sys.y₀_lt_Y.le) hy
    (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero
    fun s hs ↦ (sys.g_pos s hs).ne').continuousWithinAt

/-- Squared Euclidean norm sum of `competingFastProfile` restricted to `sys.activeBlocks`. -/
theorem norm_sq_competingFastProfile_activeBlocks {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (y ε : ℝ) :
    ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ ^ 2 =
      ∑ j ∈ sys.activeBlocks,
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2 := by
  rw [norm_sq_competingFastProfile]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hx0 : sys.x₀ j = 0 := by by_contra hne; exact hj ((sys.mem_activeBlocks j).mpr hne)
  rw [hx0, nilpotentFastProfile_def, nilpotentExpAction_def, map_zero, smul_zero, norm_zero, sq,
    zero_mul]

/-- Squared initial norm sum over `sys.activeBlocks`. -/
theorem norm_sq_x₀_activeBlocks {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    ‖sys.x₀‖ ^ 2 = ∑ j ∈ sys.activeBlocks, ‖sys.x₀ j‖ ^ 2 := by
  have h := sys.norm_sq_competingFastProfile_activeBlocks sys.y₀ 1
  simpa only [competingFastProfile_self, nilpotentFastProfile_self] using h

/-- Spatial derivative of `‖competingFastProfile ... u ε sys.x₀‖ ^ 2` within `[sys.y₀, sys.Y]`. -/
theorem hasDerivWithinAt_norm_sq_competingFastProfile {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y ε : ℝ} (hy : y ∈ Icc sys.y₀ sys.Y)
    (hlam : ∀ j : Fin r, ContinuousOn (fun s ↦ sys.lam j s ε) (Icc sys.y₀ sys.Y))
    (hg : ContinuousOn (fun s ↦ sys.g s ε) (Icc sys.y₀ sys.Y))
    (hg₀ : ∀ s ∈ Icc sys.y₀ sys.Y, sys.g s ε ≠ 0) :
    HasDerivWithinAt (fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ ^ 2)
      (∑ j ∈ sys.activeBlocks, 2 * ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε
          (sys.x₀ j)‖ ^ 2 * (sys.lam j y ε / (ε * sys.g y ε) +
            nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)))
      (Icc sys.y₀ sys.Y) y := by
  have hy₀_mem : sys.y₀ ∈ Icc sys.y₀ sys.Y := left_mem_Icc.mpr sys.y₀_lt_Y.le
  rw [show (fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ ^ 2) =
      fun u ↦ ∑ j ∈ sys.activeBlocks,
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ u ε (sys.x₀ j)‖ ^ 2 from
      funext fun u ↦ sys.norm_sq_competingFastProfile_activeBlocks u ε]
  refine HasDerivWithinAt.fun_sum fun j hj ↦ ?_
  have hj_ne := (sys.mem_activeBlocks j).mp hj
  rw [show (fun u ↦ ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ u ε (sys.x₀ j)‖ ^ 2) =
      fun u ↦ ‖sys.x₀ j‖ ^ 2 *
        Real.exp (2 * logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ u ε (sys.x₀ j)) from
      funext fun u ↦ norm_nilpotentFastProfile_sq_eq _ _ _ _ _ _ hj_ne]
  have hL := hasDerivWithinAt_logNormRatio_remainder (sys.lam j) sys.g (sys.N j)
    hj_ne hy₀_mem hy (hlam j) hg hg₀
  refine (((Real.hasDerivAt_exp _).comp_hasDerivWithinAt y (hL.const_mul 2)).const_mul
    (‖sys.x₀ j‖ ^ 2)).congr_deriv ?_
  have hnorm_sq := norm_nilpotentFastProfile_sq_eq (sys.lam j) sys.g (sys.N j) sys.y₀ y ε hj_ne
  change ‖sys.x₀ j‖ ^ 2 * (Real.exp (2 * logNormRatio _ _ _ _ y _ _) * (2 * _)) = _
  rw [← mul_assoc, ← hnorm_sq]; ring

/-- The minimum active turning point `min_{j ∈ activeBlocks} μ_j`. -/
noncomputable def minMu {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) : ℝ :=
  sys.activeBlocks.inf' sys.activeBlocks_nonempty sys.μ

/-- Definitional unfolding of `minMu`. -/
theorem minMu_def {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.minMu = sys.activeBlocks.inf' sys.activeBlocks_nonempty sys.μ := by rfl

/-- Every active turning point satisfies `sys.minMu ≤ sys.μ j`. -/
theorem minMu_le {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) {j : Fin r}
    (hj : j ∈ sys.activeBlocks) : sys.minMu ≤ sys.μ j := Finset.inf'_le sys.μ hj

/-- Some active block attains `sys.μ j = sys.minMu`. -/
theorem exists_mem_activeBlocks_minMu {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    ∃ j ∈ sys.activeBlocks, sys.μ j = sys.minMu := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' sys.activeBlocks_nonempty sys.μ
  exact ⟨j, hj, h.symm⟩

/-- Strict lower bound `sys.y₀ < sys.minMu`. -/
theorem y₀_lt_minMu {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.y₀ < sys.minMu :=
  (Finset.lt_inf'_iff sys.activeBlocks_nonempty).mpr fun j _ ↦ sys.y₀_lt_μ j

/-- Strict upper bound `sys.minMu < sys.Y`. -/
theorem minMu_lt_Y {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.minMu < sys.Y := by
  obtain ⟨j, hj_ne, hj_pos⟩ := sys.exists_phiInt_pos_Y
  have hlt : sys.μ j < sys.Y := by
    by_contra hle; rw [not_lt] at hle
    linarith [phiInt_neg_of_sign (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero
      sys.g_pos (sys.sign_lam j) ⟨sys.y₀_lt_Y, le_min hle le_rfl⟩]
  exact (sys.minMu_le ((sys.mem_activeBlocks j).mpr hj_ne)).trans_lt hlt

/-- Pointwise maximum spectral balance `max_{j ∈ activeBlocks} Φ_j(y, 0; y₀)`. -/
noncomputable def phiMax {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    (y : ℝ) : ℝ :=
  sys.activeBlocks.sup' sys.activeBlocks_nonempty fun j ↦ phiInt (sys.lam j) sys.g sys.y₀ y 0

/-- Definitional unfolding of `phiMax`. -/
theorem phiMax_def {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) (y : ℝ) :
    sys.phiMax y =
      sys.activeBlocks.sup' sys.activeBlocks_nonempty
        fun j ↦ phiInt (sys.lam j) sys.g sys.y₀ y 0 := by rfl

/-- Each active block's `ε = 0` spectral balance is bounded above by `sys.phiMax y`. -/
theorem le_phiMax {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) {j : Fin r}
    (hj : j ∈ sys.activeBlocks) (y : ℝ) :
    phiInt (sys.lam j) sys.g sys.y₀ y 0 ≤ sys.phiMax y :=
  Finset.le_sup' (fun j ↦ phiInt (sys.lam j) sys.g sys.y₀ y 0) hj

/-- For each `y`, some active block attains `sys.phiMax y`. -/
theorem exists_mem_activeBlocks_phiMax {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (y : ℝ) :
    ∃ j ∈ sys.activeBlocks, phiInt (sys.lam j) sys.g sys.y₀ y 0 = sys.phiMax y := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup' sys.activeBlocks_nonempty
    fun j ↦ phiInt (sys.lam j) sys.g sys.y₀ y 0
  exact ⟨j, hj, h.symm⟩

/-- Positivity of `sys.phiMax sys.Y`. -/
theorem phiMax_pos_Y {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    0 < sys.phiMax sys.Y := by
  obtain ⟨j, hj_ne, hj_pos⟩ := sys.exists_phiInt_pos_Y
  exact hj_pos.trans_le (sys.le_phiMax ((sys.mem_activeBlocks j).mpr hj_ne) sys.Y)

/-- Continuity of `sys.phiMax` on `[sys.y₀, sys.Y]`. -/
theorem continuousOn_phiMax {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    ContinuousOn sys.phiMax (Icc sys.y₀ sys.Y) :=
  ContinuousOn.finset_sup'_apply sys.activeBlocks_nonempty
    fun j _ ↦ sys.continuousOn_phiInt_zero j

/-- Fixed-`y` leading norm asymptotic for each active block `j ∈ sys.activeBlocks` at
`y ∈ (sys.y₀, sys.Y]` as `ε → 0⁺`. -/
theorem blockNorm_asymptotic {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    {j : Fin r} (hj : j ∈ sys.activeBlocks) {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y) :
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ /
        (asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j) *
          Real.exp (phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε) *
          ε ^ (-(nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ))))
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_norm_nilpotentFastProfile_div_asymp sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
    (sys.contDiffOn_lam j) sys.contDiffOn_g sys.g_pos (sys.isNilpotent_N j)
    ((sys.mem_activeBlocks j).mp hj) hy

/-- When `0 < nilpotentOrder (sys.N j) (sys.x₀ j)`, the leading coefficient `C_j(y)` vanishes as
`y → sys.y₀⁺`. -/
theorem tendsto_asympNormCoeff_zero {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    (j : Fin r) (hd : 0 < nilpotentOrder (sys.N j) (sys.x₀ j)) :
    Tendsto (fun y ↦ asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j))
      (𝓝[>] sys.y₀) (𝓝 0) := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, _, _, C_Φ, _, _, _, _, hg_bounds, _, hg_cont, hphi_bound, _⟩ :=
    exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      (sys.contDiffOn_lam j) sys.contDiffOn_g sys.g_pos
  have h0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
  have hphi_deriv_le :
      ∀ y ∈ Icc sys.y₀ sys.Y, phiEpsDerivZero (sys.lam j) sys.g sys.y₀ y ≤ C_Φ := by
    intro y hy
    have ht := tendsto_phiInt_sub_zero_div_eps sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      (sys.contDiffOn_lam j) sys.contDiffOn_g sys.g_pos hy
    have hmem : Metric.ball (0 : ℝ) ε₀ \ {(0 : ℝ)} ∈ 𝓝[≠] (0 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Metric.ball 0 ε₀, Metric.ball_mem_nhds 0 hε₀, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    refine le_of_tendsto ht (mem_of_superset hmem fun ε hε ↦ ?_)
    have hε_abs : |ε| < ε₀ := by simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hε.1
    have hε_icc : ε ∈ Icc (-ε₀) ε₀ := abs_le.mp hε_abs.le
    have hq_le : |(phiInt (sys.lam j) sys.g sys.y₀ y ε -
        phiInt (sys.lam j) sys.g sys.y₀ y 0) / ε| ≤ C_Φ := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hε.2)]
      exact hphi_bound y hy ε hε_icc
    exact (abs_le.mp hq_le).2
  let d := nilpotentOrder (sys.N j) (sys.x₀ j)
  let K : ℝ := Real.exp C_Φ *
    (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (sys.N j ^ d) (sys.x₀ j)‖ / (d.factorial : ℝ))
  have hK_tend : Tendsto (fun y : ℝ ↦ K * ((y - sys.y₀) / m_g) ^ d) (𝓝[>] sys.y₀) (𝓝 0) := by
    have hsub : Tendsto (fun y : ℝ ↦ (y - sys.y₀) / m_g) (𝓝[>] sys.y₀) (𝓝 0) := by
      simpa only [id_eq, sub_self, zero_div] using
        (((tendsto_id : Tendsto id (𝓝 sys.y₀) (𝓝 sys.y₀)).mono_left nhdsWithin_le_nhds).sub_const
          sys.y₀).div_const m_g
    have hpow : Tendsto (fun y : ℝ ↦ ((y - sys.y₀) / m_g) ^ d) (𝓝[>] sys.y₀) (𝓝 0) := by
      have hp := hsub.pow d
      rwa [zero_pow hd.ne'] at hp
    simpa only [mul_zero] using hpow.const_mul K
  refine squeeze_zero' ?_ ?_ hK_tend
  · filter_upwards [Ioc_mem_nhdsGT sys.y₀_lt_Y] with y hy
    rw [asympNormCoeff_def]
    have hpsi_nn : 0 ≤ psiInt sys.g sys.y₀ y 0 :=
      psiInt_nonneg sys.continuousOn_g_zero sys.g_pos (Ioc_subset_Icc_self hy)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg hpsi_nn _) (Nat.cast_nonneg _))) (norm_nonneg _)
  · filter_upwards [Ioc_mem_nhdsGT sys.y₀_lt_Y] with y hy
    have hy_icc := Ioc_subset_Icc_self hy
    have hpsi_nn : 0 ≤ psiInt sys.g sys.y₀ y 0 :=
      psiInt_nonneg sys.continuousOn_g_zero sys.g_pos hy_icc
    have hpsi_le : psiInt sys.g sys.y₀ y 0 ≤ (y - sys.y₀) / m_g :=
      (psiInt_bounds_on_Icc hm_g (hg_cont 0 h0_mem) (fun s hs ↦ hg_bounds s hs 0 h0_mem)
        hy_icc).2
    have hexp_le : Real.exp (phiEpsDerivZero (sys.lam j) sys.g sys.y₀ y) ≤ Real.exp C_Φ :=
      Real.exp_le_exp.mpr (hphi_deriv_le y hy_icc)
    have hpow_le : (psiInt sys.g sys.y₀ y 0) ^ d ≤ ((y - sys.y₀) / m_g) ^ d :=
      pow_le_pow_left₀ hpsi_nn hpsi_le d
    rw [asympNormCoeff_def]
    calc Real.exp (phiEpsDerivZero (sys.lam j) sys.g sys.y₀ y) *
          ((psiInt sys.g sys.y₀ y 0) ^ d / (d.factorial : ℝ)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (sys.N j ^ d) (sys.x₀ j)‖
        = Real.exp (phiEpsDerivZero (sys.lam j) sys.g sys.y₀ y) * (psiInt sys.g sys.y₀ y 0) ^ d *
            (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (sys.N j ^ d) (sys.x₀ j)‖ / (d.factorial : ℝ)) := by
          ring
      _ ≤ Real.exp C_Φ * ((y - sys.y₀) / m_g) ^ d *
            (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (sys.N j ^ d) (sys.x₀ j)‖ / (d.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_le hpow_le (pow_nonneg hpsi_nn d) (Real.exp_pos _).le)
            (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      _ = K * ((y - sys.y₀) / m_g) ^ d := by dsimp only [K]; ring

/-- Fixed-`y` leading asymptotic expansion of the total squared fast norm `‖x(y)‖ ^ 2` across all
active blocks at any `y ∈ (sys.y₀, sys.Y]` as `ε → 0⁺`. -/
theorem totalNormSq_asymptotic {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y) :
    Tendsto
      (fun ε ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ ^ 2 /
        ∑ j ∈ sys.activeBlocks,
          (asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j)) ^ 2 *
            Real.exp (2 * phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε) *
            ε ^ (-(2 * (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ))))
      (𝓝[>] 0) (𝓝 1) := by
  let a (j : Fin r) (ε : ℝ) : ℝ :=
    ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2
  let b (j : Fin r) (ε : ℝ) : ℝ :=
    (asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j)) ^ 2 *
      Real.exp (2 * phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε) *
      ε ^ (-(2 * (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)))
  have hb_pos : ∀ j ∈ sys.activeBlocks, ∀ {ε : ℝ}, 0 < ε → 0 < b j ε := by
    intro j hj ε hε
    have hC := asympNormCoeff_pos (sys.lam j) (sys.N j) sys.continuousOn_g_zero sys.g_pos hy
      ((sys.mem_activeBlocks j).mp hj)
    exact mul_pos (mul_pos (sq_pos_of_pos hC) (Real.exp_pos _)) (zpow_pos hε _)
  have ht_sq : ∀ j ∈ sys.activeBlocks, Tendsto (fun ε ↦ a j ε / b j ε) (𝓝[>] 0) (𝓝 1) := by
    intro j hj
    have hsq := (sys.blockNorm_asymptotic hj hy).pow 2
    rw [one_pow] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hexp_sq : Real.exp (phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε) ^ 2 =
        Real.exp (2 * phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hzpow_sq : (ε ^ (-(nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ))) ^ 2 =
        ε ^ (-(2 * (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ))) := by
      rw [← zpow_natCast (ε ^ _), ← zpow_mul]; congr 1; ring
    dsimp only [a, b]
    rw [div_pow, mul_pow, mul_pow, hexp_sq, hzpow_sq]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ sys.activeBlocks, |a j ε / b j ε - 1| < δ := by
    have hfin : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ j : Fin r, j ∈ sys.activeBlocks → |a j ε / b j ε - 1| < δ := by
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hj : j ∈ sys.activeBlocks
      · exact (Metric.tendsto_nhds.mp (ht_sq j hj) δ hδ).mono fun ε hε _ ↦ by
          simpa only [Real.dist_eq] using hε
      · exact Eventually.of_forall fun _ h ↦ False.elim (hj h)
    exact hfin
  filter_upwards [hall, self_mem_nhdsWithin] with ε hj_bd (hε : 0 < ε)
  have hsum_b_pos : 0 < ∑ j ∈ sys.activeBlocks, b j ε :=
    Finset.sum_pos (fun j hj ↦ hb_pos j hj hε) sys.activeBlocks_nonempty
  have hlt_lo : (1 - δ) * ∑ j ∈ sys.activeBlocks, b j ε < ∑ j ∈ sys.activeBlocks, a j ε := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty sys.activeBlocks_nonempty fun j hj ↦ ?_
    have hb := hb_pos j hj hε
    have h1 := (abs_lt.mp (hj_bd j hj)).1
    have h2 : 1 - δ < a j ε / b j ε := by linarith
    exact (lt_div_iff₀ hb).mp h2
  have hlt_hi : ∑ j ∈ sys.activeBlocks, a j ε < (1 + δ) * ∑ j ∈ sys.activeBlocks, b j ε := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty sys.activeBlocks_nonempty fun j hj ↦ ?_
    have hb := hb_pos j hj hε
    have h1 := (abs_lt.mp (hj_bd j hj)).2
    have h2 : a j ε / b j ε < 1 + δ := by linarith
    exact (div_lt_iff₀ hb).mp h2
  rw [sys.norm_sq_competingFastProfile_activeBlocks y ε, Real.dist_eq, abs_lt]
  change -δ < (∑ j ∈ sys.activeBlocks, a j ε) / (∑ j ∈ sys.activeBlocks, b j ε) - 1 ∧
    (∑ j ∈ sys.activeBlocks, a j ε) / (∑ j ∈ sys.activeBlocks, b j ε) - 1 < δ
  constructor
  · linarith [(lt_div_iff₀ hsum_b_pos).mpr hlt_lo]
  · linarith [(div_lt_iff₀ hsum_b_pos).mpr hlt_hi]

/-! ## Multibranch `ε = 0` exit point, dominant blocks, and shift coefficient -/

/-- On `(sys.y₀, sys.minMu]`, `sys.phiMax` is strictly negative. -/
theorem phiMax_neg_on_Ioc_minMu {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.minMu) :
    sys.phiMax y < 0 := by
  obtain ⟨j, hj, hj_eq⟩ := sys.exists_mem_activeBlocks_phiMax y; rw [← hj_eq]
  exact phiInt_neg_of_sign (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero
    sys.g_pos (sys.sign_lam j)
    ⟨hy.1, le_min (hy.2.trans (sys.minMu_le hj)) (hy.2.trans sys.minMu_lt_Y.le)⟩

/-- Whenever `0 ≤ sys.phiMax y₁` for `y₁ ∈ (sys.y₀, sys.Y]`, `sys.phiMax` is strictly larger at
every `y₂ ∈ (y₁, sys.Y]`. -/
theorem phiMax_lt_of_nonneg_of_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioc sys.y₀ sys.Y)
    (hy₂ : y₂ ∈ Ioc sys.y₀ sys.Y) (h12 : y₁ < y₂) (hnonneg : 0 ≤ sys.phiMax y₁) :
    sys.phiMax y₁ < sys.phiMax y₂ := by
  obtain ⟨j, hj, hj_eq⟩ := sys.exists_mem_activeBlocks_phiMax y₁
  have hj_nonneg : 0 ≤ phiInt (sys.lam j) sys.g sys.y₀ y₁ 0 := by rwa [hj_eq]
  have hμj : sys.μ j < y₁ := by
    by_contra hle; rw [not_lt] at hle
    linarith [phiInt_neg_of_sign (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero
      sys.g_pos (sys.sign_lam j) ⟨hy₁.1, le_min hle hy₁.2⟩]
  have hmono := phiInt_strictMonoOn_of_sign (sys.y₀_lt_μ j) (sys.continuousOn_lam_zero j)
    sys.continuousOn_g_zero sys.g_pos (sys.sign_lam j)
  rw [← hj_eq]
  exact (hmono ⟨hμj.le, hy₁.2⟩ ⟨(hμj.trans h12).le, hy₂.2⟩ h12).trans_le (sys.le_phiMax hj y₂)

/-- Unique existence of the zero-balance exit point `y_E ∈ (sys.y₀, sys.Y)`. -/
theorem existsUnique_exitPoint_Ioo_y₀ {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    ∃! y_E, y_E ∈ Ioo sys.y₀ sys.Y ∧ sys.phiMax y_E = 0 := by
  have hcont := sys.continuousOn_phiMax.mono (Icc_subset_Icc_left sys.y₀_lt_minMu.le)
  have hmin_neg := sys.phiMax_neg_on_Ioc_minMu ⟨sys.y₀_lt_minMu, le_rfl⟩
  obtain ⟨y_E, hy_E_mem, hy_E_eq⟩ :=
    intermediate_value_Icc sys.minMu_lt_Y.le hcont ⟨hmin_neg.le, sys.phiMax_pos_Y.le⟩
  have hy_E_Ioo : y_E ∈ Ioo sys.y₀ sys.Y := by
    refine ⟨sys.y₀_lt_minMu.trans_le hy_E_mem.1, lt_of_le_of_ne hy_E_mem.2 fun heq ↦ ?_⟩
    rw [heq] at hy_E_eq; linarith [sys.phiMax_pos_Y]
  refine ⟨y_E, ⟨hy_E_Ioo, hy_E_eq⟩, fun y' ⟨hy'_Ioo, hy'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y' y_E with hlt | rfl | hgt
  · linarith [sys.phiMax_lt_of_nonneg_of_lt (Ioo_subset_Ioc_self hy'_Ioo)
      (Ioo_subset_Ioc_self hy_E_Ioo) hlt hy'_eq.ge]
  · rfl
  · linarith [sys.phiMax_lt_of_nonneg_of_lt (Ioo_subset_Ioc_self hy_E_Ioo)
      (Ioo_subset_Ioc_self hy'_Ioo) hgt hy_E_eq.ge]

/-- Unique existence of the multibranch exit point `y_E ∈ (sys.minMu, sys.Y)`. -/
theorem existsUnique_exitPoint {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    ∃! y_E, y_E ∈ Ioo sys.minMu sys.Y ∧ sys.phiMax y_E = 0 := by
  obtain ⟨y_E, ⟨hy_E_Ioo, hy_E_eq⟩, huniq⟩ := sys.existsUnique_exitPoint_Ioo_y₀
  have hgt : sys.minMu < y_E := by
    by_contra hle; rw [not_lt] at hle
    linarith [sys.phiMax_neg_on_Ioc_minMu ⟨hy_E_Ioo.1, hle⟩]
  exact ⟨y_E, ⟨⟨hgt, hy_E_Ioo.2⟩, hy_E_eq⟩, fun y' ⟨hy'_mem, hy'_eq⟩ ↦
    huniq y' ⟨⟨sys.y₀_lt_minMu.trans hy'_mem.1, hy'_mem.2⟩, hy'_eq⟩⟩

/-- The canonical multibranch `ε = 0` exit point `y_E ∈ (sys.minMu, sys.Y)`. -/
noncomputable def exitPoint {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) : ℝ :=
  Classical.choose sys.existsUnique_exitPoint.exists

/-- Specification of `sys.exitPoint`. -/
theorem exitPoint_spec {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.exitPoint ∈ Ioo sys.minMu sys.Y ∧ sys.phiMax sys.exitPoint = 0 :=
  Classical.choose_spec sys.existsUnique_exitPoint.exists

/-- Membership `sys.exitPoint ∈ (sys.minMu, sys.Y)`. -/
theorem exitPoint_mem_Ioo_minMu {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.exitPoint ∈ Ioo sys.minMu sys.Y := sys.exitPoint_spec.1

/-- Membership `sys.exitPoint ∈ (sys.y₀, sys.Y)`. -/
theorem exitPoint_mem_Ioo_y₀ {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.exitPoint ∈ Ioo sys.y₀ sys.Y :=
  ⟨sys.y₀_lt_minMu.trans sys.exitPoint_mem_Ioo_minMu.1, sys.exitPoint_mem_Ioo_minMu.2⟩

/-- Canonical interior reference point `(sys.y₀ + sys.minMu) / 2 ∈ (sys.y₀, sys.exitPoint)`. -/
theorem canonicalRef_mem_Ioo {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    (sys.y₀ + sys.minMu) / 2 ∈ Ioo sys.y₀ sys.exitPoint :=
  ⟨by linarith [sys.y₀_lt_minMu], by linarith [sys.y₀_lt_minMu, sys.exitPoint_mem_Ioo_minMu.1]⟩

/-- Zero spectral balance `sys.phiMax sys.exitPoint = 0`. -/
@[simp, grind =]
theorem phiMax_exitPoint {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.phiMax sys.exitPoint = 0 := sys.exitPoint_spec.2

/-- Uniqueness characterization of `sys.exitPoint` on `(sys.y₀, sys.Y)`. -/
theorem exitPoint_eq {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) {y : ℝ}
    (hy : y ∈ Ioo sys.y₀ sys.Y) (hzero : sys.phiMax y = 0) : y = sys.exitPoint :=
  sys.existsUnique_exitPoint_Ioo_y₀.unique ⟨hy, hzero⟩
    ⟨sys.exitPoint_mem_Ioo_y₀, sys.phiMax_exitPoint⟩

/-- Strictly before `sys.exitPoint`, `sys.phiMax` is negative on `(sys.y₀, sys.exitPoint)`. -/
theorem phiMax_neg_of_lt_exitPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y : ℝ} (hy_gt : sys.y₀ < y)
    (hy_lt : y < sys.exitPoint) : sys.phiMax y < 0 := by
  by_contra hge; rw [not_lt] at hge
  linarith [sys.phiMax_lt_of_nonneg_of_lt ⟨hy_gt, (hy_lt.trans sys.exitPoint_mem_Ioo_y₀.2).le⟩
    (Ioo_subset_Ioc_self sys.exitPoint_mem_Ioo_y₀) hy_lt hge, sys.phiMax_exitPoint]

/-- Strictly past `sys.exitPoint`, `sys.phiMax` is positive on `(sys.exitPoint, sys.Y]`. -/
theorem phiMax_pos_of_exitPoint_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y : ℝ} (hy_gt : sys.exitPoint < y)
    (hy_le : y ≤ sys.Y) : 0 < sys.phiMax y := by
  linarith [sys.phiMax_lt_of_nonneg_of_lt (Ioo_subset_Ioc_self sys.exitPoint_mem_Ioo_y₀)
    ⟨sys.exitPoint_mem_Ioo_y₀.1.trans hy_gt, hy_le⟩ hy_gt sys.phiMax_exitPoint.ge,
    sys.phiMax_exitPoint]

/-- Active blocks attaining `Φ_j(y_E, 0; y₀) = 0` at `y_E = sys.exitPoint`. -/
noncomputable def dominantBlocks {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) : Finset (Fin r) := by
  classical
  exact sys.activeBlocks.filter fun j ↦ phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 = 0

/-- Definitional unfolding of `dominantBlocks`. -/
theorem dominantBlocks_def {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    sys.dominantBlocks = by
      classical
      exact sys.activeBlocks.filter fun j ↦
        phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 = 0 := by rfl

/-- Membership characterization of `dominantBlocks`. -/
@[simp, grind =]
theorem mem_dominantBlocks {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    (j : Fin r) : j ∈ sys.dominantBlocks ↔
      j ∈ sys.activeBlocks ∧ phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 = 0 := by
  classical
  simp [dominantBlocks]

/-- `sys.dominantBlocks` is nonempty. -/
theorem dominantBlocks_nonempty {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.dominantBlocks.Nonempty := by
  obtain ⟨j, hj, hj_eq⟩ := sys.exists_mem_activeBlocks_phiMax sys.exitPoint
  rw [sys.phiMax_exitPoint] at hj_eq
  exact ⟨j, (sys.mem_dominantBlocks j).mpr ⟨hj, hj_eq⟩⟩

/-- Every dominant block at `y_E` has `y_E ∈ (μ_j, Y)` and `0 < lam_j(y_E, 0)`. -/
theorem exitPoint_mem_Ioo_mu_of_mem_dominantBlocks {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j : Fin r} (hj : j ∈ sys.dominantBlocks) :
    sys.exitPoint ∈ Ioo (sys.μ j) sys.Y ∧ 0 < sys.lam j sys.exitPoint 0 :=
  phiInt_eq_zero_mem_Ioo_of_sign (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero
    sys.g_pos (sys.sign_lam j) sys.exitPoint_mem_Ioo_y₀ ((sys.mem_dominantBlocks j).mp hj).2

/-- The leading exit-shift coefficient `max_{j ∈ M} d_j * g(y_E, 0) / λ_j(y_E, 0)`. -/
noncomputable def exitShiftCoeff {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) : ℝ :=
  sys.dominantBlocks.sup' sys.dominantBlocks_nonempty fun j ↦
    (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * sys.g sys.exitPoint 0 / sys.lam j sys.exitPoint 0

/-- Definitional unfolding of `exitShiftCoeff`. -/
theorem exitShiftCoeff_def {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    sys.exitShiftCoeff =
      sys.dominantBlocks.sup' sys.dominantBlocks_nonempty fun j ↦
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * sys.g sys.exitPoint 0 /
          sys.lam j sys.exitPoint 0 := by rfl

/-- Nonnegativity of `sys.exitShiftCoeff`. -/
theorem exitShiftCoeff_nonneg {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    0 ≤ sys.exitShiftCoeff := by
  obtain ⟨j, hj⟩ := sys.dominantBlocks_nonempty
  have hlam := (sys.exitPoint_mem_Ioo_mu_of_mem_dominantBlocks hj).2
  have hg := sys.g_pos sys.exitPoint (Ioo_subset_Icc_self sys.exitPoint_mem_Ioo_y₀)
  rw [exitShiftCoeff_def]
  exact (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hg.le) hlam.le).trans
    (Finset.le_sup' (fun k ↦ (nilpotentOrder (sys.N k) (sys.x₀ k) : ℝ) *
      sys.g sys.exitPoint 0 / sys.lam k sys.exitPoint 0) hj)

/-- `sys.exitShiftCoeff = 0` iff every dominant branch at `y_E` has nilpotent order `0`. -/
theorem exitShiftCoeff_eq_zero_iff {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    sys.exitShiftCoeff = 0 ↔
      ∀ j ∈ sys.dominantBlocks, nilpotentOrder (sys.N j) (sys.x₀ j) = 0 := by
  have hg := sys.g_pos sys.exitPoint (Ioo_subset_Icc_self sys.exitPoint_mem_Ioo_y₀)
  constructor
  · intro hzero j hj
    have hle : (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * sys.g sys.exitPoint 0 /
        sys.lam j sys.exitPoint 0 ≤ 0 := calc
      _ ≤ sys.exitShiftCoeff := by
        rw [exitShiftCoeff_def]
        exact Finset.le_sup' (fun k ↦ (nilpotentOrder (sys.N k) (sys.x₀ k) : ℝ) *
          sys.g sys.exitPoint 0 / sys.lam k sys.exitPoint 0) hj
      _ = 0 := hzero
    have hlam := (sys.exitPoint_mem_Ioo_mu_of_mem_dominantBlocks hj).2
    have heq := le_antisymm hle (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hg.le) hlam.le)
    rw [div_eq_zero_iff, or_iff_left hlam.ne', mul_eq_zero] at heq
    exact heq.elim Nat.cast_eq_zero.mp (fun h ↦ absurd h hg.ne')
  · intro hd; apply le_antisymm _ sys.exitShiftCoeff_nonneg; rw [exitShiftCoeff_def]
    exact Finset.sup'_le sys.dominantBlocks_nonempty _ fun j hj ↦ by simp [hd j hj]

/-- `0 < sys.exitShiftCoeff` iff some dominant branch at `y_E` has positive nilpotent order. -/
theorem exitShiftCoeff_pos_iff {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    0 < sys.exitShiftCoeff ↔
      ∃ j ∈ sys.dominantBlocks, 0 < nilpotentOrder (sys.N j) (sys.x₀ j) := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [sys.exitShiftCoeff_nonneg, true_and, ne_eq, sys.exitShiftCoeff_eq_zero_iff]
  push Not; simp [Nat.pos_iff_ne_zero]

end CompetingNilpotentSystem

end CompetingBundle

end Papers.arxiv_2610_15670
