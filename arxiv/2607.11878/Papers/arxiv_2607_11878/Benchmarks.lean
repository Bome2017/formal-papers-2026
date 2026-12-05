module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Jiang, Ke Tang, Zhe Zhang, "Optimal
   Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and
   Smoothness", arXiv:2607.11878, https://arxiv.org/abs/2607.11878. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Papers.arxiv_2607_11878.NonsmoothBLW
public import Papers.arxiv_2607_11878.UniversalGrowth

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Convex Optimization Benchmarks and Multi-Regime Instantiations

This module formalizes the three constrained convex optimization benchmark families from Section 5
of `arXiv:2607.11878` on canonical `EuclideanSpace ℝ (Fin d)` carriers (`Optimization.stdSimplex`
and `ProperCone.nonnegOrthant`), together with concrete intended-domain instantiations across
nonsmooth, weakly smooth, smooth quadratic-growth, and higher-order growth regimes, under standard
Lean axioms.

## Main declarations

- **Matrix games and saddle-to-primal reduction (`Optimization.stdSimplex`)**:
  - `Papers.«arxiv-2607.11878».matrixGameCol`, `Papers.«arxiv-2607.11878».matrixGamePrimal`,
    `Papers.«arxiv-2607.11878».matrixGameSubgrad`
  - `Papers.«arxiv-2607.11878».matrixGame_inner_sSup_eq_primal`,
    `Papers.«arxiv-2607.11878».matrixGamePrimal_optSet_nonempty`,
    `Papers.«arxiv-2607.11878».matrixGame_saddle_eq_optVal`,
    `Papers.«arxiv-2607.11878».matrixGame_saddle_primal_equiv`,
    `Papers.«arxiv-2607.11878».matrixGameSubgrad_mem_hilbertSubdiff`,
    `Papers.«arxiv-2607.11878».matrixGame_isLipschitzModelErrorOn`,
    `Papers.«arxiv-2607.11878».matrixGame_ablw_convex_instantiation`
- **Constrained geometric median on `ProperCone.nonnegOrthant`**:
  - `Papers.«arxiv-2607.11878».geomMedianObj`, `Papers.«arxiv-2607.11878».geomMedianSubgrad`
  - `Papers.«arxiv-2607.11878».geomMedianSubgrad_mem_hilbertSubdiff`,
    `Papers.«arxiv-2607.11878».geomMedian_isLipschitzModelErrorOn`,
    `Papers.«arxiv-2607.11878».geomMedian_optSet_nonempty`,
    `Papers.«arxiv-2607.11878».geomMedian_scaleNormalized_product`
- **Simplex-constrained quadratics, closed-form KKT solution, and end-to-end instantiations**:
  - `Papers.«arxiv-2607.11878».simplexQuadObj`, `Papers.«arxiv-2607.11878».simplexQuadGrad`,
    `Papers.«arxiv-2607.11878».simplexQuadOptPt`, `Papers.«arxiv-2607.11878».simplexQuadOptVal`
  - `Papers.«arxiv-2607.11878».simplexQuad_closed_form_solution`,
    `Papers.«arxiv-2607.11878».simplexQuad_isHolderSmoothOn`,
    `Papers.«arxiv-2607.11878».simplexQuad_isLipschitzModelErrorOn`,
    `Papers.«arxiv-2607.11878».simplexQuad_hasQuadraticGrowthOn`,
    `Papers.«arxiv-2607.11878».simplexQuad_blw_and_ablw_instantiation`
- **Higher-order growth (`ρ = 1, α = 4`) and weakly smooth (`ρ = 1 / 2, α = 2`) witnesses**:
  - `Papers.«arxiv-2607.11878».quarticBallObj`, `Papers.«arxiv-2607.11878».quarticBallGrad`,
    `Papers.«arxiv-2607.11878».quarticBall_joint_witness`,
    `Papers.«arxiv-2607.11878».quarticBall_ablw_universal_instantiation`
  - `Papers.«arxiv-2607.11878».weaklySmoothBallObj`,
    `Papers.«arxiv-2607.11878».weaklySmoothBallGrad`,
    `Papers.«arxiv-2607.11878».weaklySmoothBall_ablw_instantiation`

## Source correspondence

- Section 5.1 (`subsec:matrix-games`, `eq:matrix-game-saddle`, `eq:matrix-game-primal`,
  lines 1556–1625): `matrixGameCol`, `matrixGamePrimal`, `matrixGameSubgrad`,
  `matrixGame_saddle_primal_equiv`, `matrixGame_isLipschitzModelErrorOn`, and
  `matrixGame_ablw_convex_instantiation` over `Optimization.stdSimplex`.
- Section 5.2 (`subsec:geometric-median`, `eq:geometric-median`, lines 1626–1687):
  `geomMedianObj`, `geomMedianSubgrad`, `geomMedian_isLipschitzModelErrorOn`,
  `geomMedian_optSet_nonempty`, and `geomMedian_scaleNormalized_product` over
  `ProperCone.nonnegOrthant`.
- Section 5.3 (`subsec:simplex-quadratics`, `eq:simplex-quadratic`,
  `eq:simplex-quadratic-solution`, lines 1688–1753): `simplexQuadObj`, `simplexQuadGrad`,
  `simplexQuadOptPt`, `simplexQuadOptVal`, `simplexQuad_closed_form_solution`, and
  `simplexQuad_blw_and_ablw_instantiation` over `Optimization.stdSimplex`.
- Sections 4.1.1, 4.2, and Appendix A.2 (`thm:ablw-complexity`, `subsec:other-growth-conditions`,
  `cor:higher-order-mu-lower-bound`, lines 1184–1539, 1983–2051): `quarticBall_joint_witness`,
  `quarticBall_ablw_universal_instantiation`, and `weaklySmoothBall_ablw_instantiation`.
-/

public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_11878

/-! ### Section 1 — Auxiliary Simplex Geometry Helpers -/

private lemma euclideanSpace_norm_sq_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  change x i * x i = (x i) ^ 2
  ring

private lemma single_one_mem_stdSimplex {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ Optimization.stdSimplex (Fin d) := by
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num
  · simp [EuclideanSpace.single, PiLp.single_apply]

private lemma coord_le_one_of_mem_stdSimplex {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Optimization.stdSimplex (Fin d)) (i : Fin d) : x i ≤ 1 := by
  rw [Optimization.mem_stdSimplex_iff] at hx
  calc
    x i ≤ ∑ j : Fin d, x j := Finset.single_le_sum (fun j _hj ↦ hx.1 j) (Finset.mem_univ i)
    _ = 1 := hx.2

private lemma stdSimplex_subset_closedBall (d : ℕ) :
    Optimization.stdSimplex (Fin d) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [euclideanSpace_norm_sq_eq_sum]
    calc
      ∑ i : Fin d, (x i) ^ 2 ≤ ∑ i : Fin d, x i := by
        refine Finset.sum_le_sum fun i _hi ↦ ?_
        have h0 : 0 ≤ x i := (Optimization.mem_stdSimplex_iff.mp hx).1 i
        have h1 : x i ≤ 1 := coord_le_one_of_mem_stdSimplex hx i
        nlinarith
      _ = 1 := (Optimization.mem_stdSimplex_iff.mp hx).2
  nlinarith [norm_nonneg x]

private lemma norm_sub_le_two_of_mem_stdSimplex {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Optimization.stdSimplex (Fin d)) (hy : y ∈ Optimization.stdSimplex (Fin d)) :
    ‖x - y‖ ≤ 2 := by
  have hx1 : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using stdSimplex_subset_closedBall d hx
  have hy1 : ‖y‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using stdSimplex_subset_closedBall d hy
  linarith [norm_sub_le x y]

/-! ### Section 2 — Matrix Games (`eq:matrix-game-saddle` and `eq:matrix-game-primal`) -/

section MatrixGames

/-- The `j`-th column `a_j = A e_j` of a payoff matrix `A : Matrix (Fin n) (Fin m) ℝ`, viewed in
`EuclideanSpace ℝ (Fin n)`. -/
def matrixGameCol {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ A i j)

/-- Definitional unfolding of `matrixGameCol`. -/
theorem matrixGameCol_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    matrixGameCol A j = WithLp.toLp 2 (fun i ↦ A i j) := by rfl

/-- Coordinate evaluation of `matrixGameCol`. -/
@[simp, grind =]
theorem matrixGameCol_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    matrixGameCol A j i = A i j := by rfl

/-- Primal matrix-game objective `f_A(x) = max_{1 ≤ j ≤ m} ⟪a_j, x⟫_ℝ` on
`EuclideanSpace ℝ (Fin n)`. -/
def matrixGamePrimal {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪matrixGameCol A j, x⟫_ℝ)

/-- Definitional unfolding of `matrixGamePrimal`. -/
theorem matrixGamePrimal_def {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixGamePrimal A x =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪matrixGameCol A j, x⟫_ℝ) := by rfl

/-- Bilinear expansion of the payoff `⟪x, A y⟫_ℝ` in terms of column inner products
`∑ j, y j * ⟪a_j, x⟫_ℝ`. -/
theorem inner_toEuclideanLin_eq_sum_matrixGameCol {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, Matrix.toEuclideanLin A y⟫_ℝ = ∑ j : Fin m, y j * ⟪matrixGameCol A j, x⟫_ℝ := by
  rw [PiLp.inner_apply]
  have hlhs : ∑ i : Fin n, ⟪x i, (Matrix.toEuclideanLin A y) i⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin m, y j * (x i * A i j) := by
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    change (∑ j : Fin m, A i j * y j) * x i = ∑ j : Fin m, y j * (x i * A i j)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _hj ↦ by ring
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [← Finset.mul_sum, PiLp.inner_apply]
  congr 1

/-- Inner simplex maximization identity: for every `x : EuclideanSpace ℝ (Fin n)`, the supremum of
`y ↦ ⟪x, A y⟫_ℝ` over `y ∈ Optimization.stdSimplex (Fin m)` equals `matrixGamePrimal A x`. -/
theorem matrixGame_inner_sSup_eq_primal {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) ''
      Optimization.stdSimplex (Fin m)) = matrixGamePrimal A x := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨jStar, _hjStar_mem, hjStar_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ⟪matrixGameCol A j, x⟫_ℝ)
    refine ⟨EuclideanSpace.single jStar (1 : ℝ), single_one_mem_stdSimplex jStar, ?_⟩
    dsimp only
    rw [inner_toEuclideanLin_eq_sum_matrixGameCol, matrixGamePrimal_def, hjStar_eq]
    simp [EuclideanSpace.single, PiLp.single_apply]
  · rintro _val ⟨y, hy, rfl⟩
    dsimp only
    rw [Optimization.mem_stdSimplex_iff] at hy
    rw [inner_toEuclideanLin_eq_sum_matrixGameCol]
    calc
      ∑ j : Fin m, y j * ⟪matrixGameCol A j, x⟫_ℝ ≤
          ∑ j : Fin m, y j * matrixGamePrimal A x := by
        refine Finset.sum_le_sum fun j _hj ↦ mul_le_mul_of_nonneg_left ?_ (hy.1 j)
        rw [matrixGamePrimal_def]
        exact Finset.le_sup' (fun k ↦ ⟪matrixGameCol A k, x⟫_ℝ) (Finset.mem_univ j)
      _ = (∑ j : Fin m, y j) * matrixGamePrimal A x := (Finset.sum_mul _ _ _).symm
      _ = matrixGamePrimal A x := by rw [hy.2, one_mul]

/-- The primal matrix-game objective `matrixGamePrimal A` is globally continuous. -/
theorem continuous_matrixGamePrimal {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (matrixGamePrimal A) := by
  have hfun : matrixGamePrimal A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j (x : EuclideanSpace ℝ (Fin n)) ↦ ⟪matrixGameCol A j, x⟫_ℝ) := by
    ext x; rw [matrixGamePrimal_def, Finset.sup'_apply]
  rw [hfun]
  exact Continuous.finset_sup' Finset.univ_nonempty fun j _hj ↦
    continuous_const.inner continuous_id

/-- Existence of a primal optimal strategy in `Optimization.stdSimplex (Fin n)` for any matrix
game. -/
theorem matrixGamePrimal_optSet_nonempty {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℝ) :
    (optSet (Optimization.stdSimplex (Fin n)) (matrixGamePrimal A)).Nonempty := by
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    Optimization.isCompact_stdSimplex.exists_isMinOn Optimization.stdSimplex_nonempty
      (continuous_matrixGamePrimal A).continuousOn
  exact ⟨xStar, mem_optSet_iff.mpr ⟨hxStar_mem, hxStar_min⟩⟩

/-- Saddle-point value equivalence: the outer infimum over `x ∈ Optimization.stdSimplex (Fin n)` of
the inner simplex supremum `sup_{y ∈ Δ_m} ⟪x, A y⟫_ℝ` equals
`optVal (Optimization.stdSimplex (Fin n)) (matrixGamePrimal A)`. -/
theorem matrixGame_saddle_eq_optVal {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ) :
    sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) ''
        Optimization.stdSimplex (Fin m))) '' Optimization.stdSimplex (Fin n)) =
      optVal (Optimization.stdSimplex (Fin n)) (matrixGamePrimal A) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) ''
        Optimization.stdSimplex (Fin m))) = matrixGamePrimal A :=
    funext (matrixGame_inner_sSup_eq_primal A)
  rw [hfun, optVal_def]

/-- Combined saddle-to-primal equivalence for matrix games over Euclidean simplices. -/
theorem matrixGame_saddle_primal_equiv {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      sSup ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) ''
        Optimization.stdSimplex (Fin m)) = matrixGamePrimal A x) ∧
      (optSet (Optimization.stdSimplex (Fin n)) (matrixGamePrimal A)).Nonempty ∧
      sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦
        sSup ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) ''
          Optimization.stdSimplex (Fin m))) '' Optimization.stdSimplex (Fin n)) =
        optVal (Optimization.stdSimplex (Fin n)) (matrixGamePrimal A) :=
  ⟨matrixGame_inner_sSup_eq_primal A, matrixGamePrimal_optSet_nonempty A,
    matrixGame_saddle_eq_optVal A⟩

private def matrixGameActiveIdx {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m :=
  Classical.choose <|
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ⟪matrixGameCol A j, x⟫_ℝ)

private lemma matrixGameActiveIdx_spec {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪matrixGameCol A (matrixGameActiveIdx A x), x⟫_ℝ = matrixGamePrimal A x :=
  (Classical.choose_spec <|
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ⟪matrixGameCol A j, x⟫_ℝ)).2.symm

/-- Active-column subgradient oracle for `matrixGamePrimal A`, returning a maximizing column
`a_{j*(x)}` at each `x`. -/
def matrixGameSubgrad {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matrixGameCol A (matrixGameActiveIdx A x)

/-- Definitional unfolding of `matrixGameSubgrad` as an active column of `A`. -/
theorem matrixGameSubgrad_eq_col {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ j : Fin m, matrixGameSubgrad A x = matrixGameCol A j ∧
      ⟪matrixGameCol A j, x⟫_ℝ = matrixGamePrimal A x :=
  ⟨matrixGameActiveIdx A x, rfl, matrixGameActiveIdx_spec A x⟩

/-- Global subdifferential membership of `matrixGameSubgrad A x` for every `x`. -/
theorem matrixGameSubgrad_mem_hilbertSubdiff {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixGameSubgrad A x ∈ Optimization.hilbertSubdiff (matrixGamePrimal A) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  obtain ⟨j, hj_eq, hj_val⟩ := matrixGameSubgrad_eq_col A x
  rw [hj_eq, ← hj_val, inner_sub_right, add_sub_cancel, matrixGamePrimal_def]
  exact Finset.le_sup' (fun k ↦ ⟪matrixGameCol A k, y⟫_ℝ) (Finset.mem_univ j)

/-- Nonsmooth Lipschitz linear-model error bound for `(matrixGamePrimal A, matrixGameSubgrad A)` on
`Optimization.stdSimplex (Fin n)` with explicit constant `2 * (sup_j ‖a_j‖ + 1)`. -/
theorem matrixGame_isLipschitzModelErrorOn {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ) :
    IsLipschitzModelErrorOn
      (2 * (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖matrixGameCol A j‖) + 1))
      (matrixGamePrimal A) (matrixGameSubgrad A) (Optimization.stdSimplex (Fin n)) := by
  let g : Fin m → ℝ := fun j ↦ ‖matrixGameCol A j‖
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  have hle_L : ∀ j : Fin m, ‖matrixGameCol A j‖ ≤ L := fun j ↦
    Finset.le_sup' (s := Finset.univ) g (Finset.mem_univ j)
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hle_L ⟨0, NeZero.pos m⟩)
  change IsLipschitzModelErrorOn (2 * (L + 1)) (matrixGamePrimal A) (matrixGameSubgrad A)
    (Optimization.stdSimplex (Fin n))
  rw [isLipschitzModelErrorOn_iff]
  refine ⟨by linarith, fun x _hx y _hy ↦ ⟨?_, ?_⟩⟩
  · rw [linearModel_apply]
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (matrixGameSubgrad_mem_hilbertSubdiff A y) x
    linarith
  · rw [linearModel_apply]
    obtain ⟨ix, _hix_col, hix_val⟩ := matrixGameSubgrad_eq_col A x
    obtain ⟨jy, hjy_col, _hjy_val⟩ := matrixGameSubgrad_eq_col A y
    have hfy_ge : ⟪matrixGameCol A ix, y⟫_ℝ ≤ matrixGamePrimal A y := by
      rw [matrixGamePrimal_def]
      exact Finset.le_sup' (fun k ↦ ⟪matrixGameCol A k, y⟫_ℝ) (Finset.mem_univ ix)
    have hdiff_le : matrixGamePrimal A x - matrixGamePrimal A y ≤ L * ‖x - y‖ := by
      calc
        matrixGamePrimal A x - matrixGamePrimal A y
          ≤ ⟪matrixGameCol A ix, x⟫_ℝ - ⟪matrixGameCol A ix, y⟫_ℝ := by linarith
        _ = ⟪matrixGameCol A ix, x - y⟫_ℝ := (inner_sub_right _ _ _).symm
        _ ≤ ‖matrixGameCol A ix‖ * ‖x - y‖ := real_inner_le_norm _ _
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (hle_L ix) (norm_nonneg _)
    have hgrad_le : -⟪matrixGameSubgrad A y, x - y⟫_ℝ ≤ L * ‖x - y‖ := by
      rw [hjy_col]
      calc
        -⟪matrixGameCol A jy, x - y⟫_ℝ ≤ |⟪matrixGameCol A jy, x - y⟫_ℝ| := neg_le_abs _
        _ ≤ ‖matrixGameCol A jy‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (hle_L jy) (norm_nonneg _)
    nlinarith [norm_nonneg (x - y)]

/-- End-to-end concrete instantiation of `ablw_convex_holder_complexity` in the nonsmooth convex
regime (`ρ = 0`) on the `2 × 2` matrix game `Matrix.diagonal ![1, 2]` over
`Optimization.stdSimplex (Fin 2)` using automatic two-point initialization at vertices `e_0, e_1`.
-/
theorem matrixGame_ablw_convex_instantiation {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 2]
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Optimization.stdSimplex (Fin 2)
    let f := matrixGamePrimal A
    let f' := matrixGameSubgrad A
    let M₀ := 2 * (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖matrixGameCol A j‖) + 1)
    let xhat₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let xhat₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let R₀ := Metric.infDist xbar₀ (optSet X f)
    let st := ablw X f f' xbar₀ μ₀ m
    let S_cvx := blwStopIter μ₀ (st 0).delta (2 * ε / R₀ ^ 2) ε
    f xhat₁ ≠ f xhat₂ ∧ 0 < R₀ ∧
      ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_cvx ∧
        f (st t).xbar - optVal X f ≤ ε ∧
        ((st t).cumOracleCalls : ℝ) ≤
          ablwUniversalConst * holderStepFactor 0 S_cvx *
            (M₀ ^ 2 * R₀ ^ (2 * (1 + (0 : ℝ))) / ε ^ 2) ^ (1 / (1 + 3 * (0 : ℝ))) +
            10 * (S_cvx : ℝ) + 2 * max 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε)) + 1 := by
  intro A X f f' M₀ xhat₁ xhat₂ xbar₀ μ₀ R₀ st S_cvx
  have hx₁ : xhat₁ ∈ X := single_one_mem_stdSimplex 0
  have hx₂ : xhat₂ ∈ X := single_one_mem_stdSimplex 1
  have hf₁ : f xhat₁ = 1 := by
    dsimp only [f]; rw [matrixGamePrimal_def]
    refine le_antisymm (Finset.sup'_le _ _ fun j _hj ↦ ?_)
      ((le_of_eq ?_).trans (Finset.le_sup' (fun j ↦ ⟪matrixGameCol A j, xhat₁⟫_ℝ)
        (Finset.mem_univ (0 : Fin 2))))
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases j <;> simp [xhat₁, A, EuclideanSpace.single]
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [xhat₁, A, EuclideanSpace.single]
  have hf₂ : f xhat₂ = 2 := by
    dsimp only [f]; rw [matrixGamePrimal_def]
    refine le_antisymm (Finset.sup'_le _ _ fun j _hj ↦ ?_)
      ((le_of_eq ?_).trans (Finset.le_sup' (fun j ↦ ⟪matrixGameCol A j, xhat₂⟫_ℝ)
        (Finset.mem_univ (1 : Fin 2))))
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases j <;> simp [xhat₂, A, EuclideanSpace.single]
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [xhat₂, A, EuclideanSpace.single]
  have hne : f xhat₁ ≠ f xhat₂ := by rw [hf₁, hf₂]; norm_num
  have hSmooth : IsHolderSmoothOracleOn 0 M₀ f f' X :=
    isHolderSmoothOracleOn_zero_iff_isLipschitzModelErrorOn.mpr
      (matrixGame_isLipschitzModelErrorOn A)
  obtain ⟨hR₀, hcomp⟩ := ablw_convex_holder_complexity Optimization.isClosed_stdSimplex
    Optimization.convex_stdSimplex (matrixGamePrimal_optSet_nonempty A) hSmooth hx₁ hx₂ hne hm hε
  exact ⟨hne, hR₀, hcomp⟩

end MatrixGames

/-! ### Section 3 — Geometric Median (`eq:geometric-median`) -/

section GeometricMedian

/-- Geometric median objective `F(x) = ∑_{i=1}^M ‖x - b_i‖` for centers `b : Fin M → ℝ^d`. -/
def geomMedianObj {d M : ℕ} (b : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin M, ‖x - b i‖

/-- Definitional unfolding of `geomMedianObj`. -/
theorem geomMedianObj_def {d M : ℕ} (b : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    geomMedianObj b x = ∑ i : Fin M, ‖x - b i‖ := by rfl

/-- Explicit subgradient oracle for `geomMedianObj b`, assigning `0` to active centers `x = b i`
and unit-direction vectors `‖x - b i‖⁻¹ • (x - b i)` to inactive centers `x ≠ b i`. -/
def geomMedianSubgrad {d M : ℕ} (b : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin M, if x = b i then 0 else ‖x - b i‖⁻¹ • (x - b i)

/-- Definitional unfolding of `geomMedianSubgrad`. -/
theorem geomMedianSubgrad_def {d M : ℕ} (b : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    geomMedianSubgrad b x = ∑ i : Fin M, if x = b i then 0 else ‖x - b i‖⁻¹ • (x - b i) := by rfl

/-- Global subdifferential membership `geomMedianSubgrad b x ∈ hilbertSubdiff (geomMedianObj b) x`
at every point `x : EuclideanSpace ℝ (Fin d)`. -/
theorem geomMedianSubgrad_mem_hilbertSubdiff {d M : ℕ} (b : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    geomMedianSubgrad b x ∈ Optimization.hilbertSubdiff (geomMedianObj b) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [geomMedianObj_def, geomMedianObj_def, geomMedianSubgrad_def, sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _hi ↦ ?_
  by_cases hxb : x = b i
  · rw [ite_eq_left hxb, hxb, sub_self, norm_zero, inner_zero_left, add_zero]
    exact norm_nonneg _
  · rw [ite_eq_right hxb]
    have hpos : 0 < ‖x - b i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxb)
    have hsub : y - x = (y - b i) - (x - b i) := by abel
    rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪x - b i, y - b i⟫_ℝ ≤ ‖x - b i‖ * ‖y - b i‖ := real_inner_le_norm _ _
    have hmul : ‖x - b i‖⁻¹ * ⟪x - b i, y - b i⟫_ℝ ≤ ‖y - b i‖ := by
      calc
        ‖x - b i‖⁻¹ * ⟪x - b i, y - b i⟫_ℝ ≤ ‖x - b i‖⁻¹ * (‖x - b i‖ * ‖y - b i‖) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos.le)
        _ = ‖y - b i‖ := inv_mul_cancel_left₀ hpos.ne' _
    have hsq : ‖x - b i‖⁻¹ * ‖x - b i‖ ^ 2 = ‖x - b i‖ := by
      rw [sq, inv_mul_cancel_left₀ hpos.ne']
    linarith

/-- Uniform norm bound `‖geomMedianSubgrad b y‖ ≤ M` on the geometric median subgradient oracle. -/
theorem norm_geomMedianSubgrad_le {d M : ℕ} (b : Fin M → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ‖geomMedianSubgrad b y‖ ≤ (M : ℝ) := by
  rw [geomMedianSubgrad_def]
  calc
    ‖∑ i : Fin M, if y = b i then (0 : EuclideanSpace ℝ (Fin d))
        else ‖y - b i‖⁻¹ • (y - b i)‖
      ≤ ∑ i : Fin M, ‖if y = b i then (0 : EuclideanSpace ℝ (Fin d))
          else ‖y - b i‖⁻¹ • (y - b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin M, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _hi ↦ ?_
      split_ifs with hyb
      · simp
      · have hpos : 0 < ‖y - b i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyb)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    _ = (M : ℝ) := by simp

/-- Nonsmooth Lipschitz linear-model error bound `IsLipschitzModelErrorOn (2 * M)` for the geometric
median objective and subgradient oracle over `ProperCone.nonnegOrthant (Fin d)`. -/
theorem geomMedian_isLipschitzModelErrorOn {d M : ℕ} [NeZero M]
    (b : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsLipschitzModelErrorOn (2 * (M : ℝ)) (geomMedianObj b) (geomMedianSubgrad b)
      (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [isLipschitzModelErrorOn_iff]
  refine ⟨by positivity, fun x _hx y _hy ↦ ⟨?_, ?_⟩⟩
  · rw [linearModel_apply]
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (geomMedianSubgrad_mem_hilbertSubdiff b y) x
    linarith
  · rw [linearModel_apply]
    have hdiff : geomMedianObj b x - geomMedianObj b y ≤ (M : ℝ) * ‖x - y‖ := by
      rw [geomMedianObj_def, geomMedianObj_def, ← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin M, (‖x - b i‖ - ‖y - b i‖) ≤ ∑ _i : Fin M, ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _hi ↦ ?_
          have htri := norm_sub_norm_le (x - b i) (y - b i)
          rwa [sub_sub_sub_cancel_right] at htri
        _ = (M : ℝ) * ‖x - y‖ := by simp
    have hgrad : -⟪geomMedianSubgrad b y, x - y⟫_ℝ ≤ (M : ℝ) * ‖x - y‖ := by
      calc
        -⟪geomMedianSubgrad b y, x - y⟫_ℝ ≤ |⟪geomMedianSubgrad b y, x - y⟫_ℝ| := neg_le_abs _
        _ ≤ ‖geomMedianSubgrad b y‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
        _ ≤ (M : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (norm_geomMedianSubgrad_le b y) (norm_nonneg _)
    linarith

/-- Coercivity-based existence of a constrained minimizer for `geomMedianObj b` over
`ProperCone.nonnegOrthant (Fin d)` whenever `M ≠ 0`. -/
theorem geomMedian_optSet_nonempty {d M : ℕ} [NeZero M] (b : Fin M → EuclideanSpace ℝ (Fin d)) :
    (optSet (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))
      (geomMedianObj b)).Nonempty := by
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos M)
  set R : ℝ := geomMedianObj b 0 + ∑ i : Fin M, ‖b i‖
  have hR_nn : 0 ≤ R := by
    dsimp [R]
    rw [geomMedianObj_def]
    exact add_nonneg (Finset.sum_nonneg fun i _hi ↦ norm_nonneg _)
      (Finset.sum_nonneg fun i _hi ↦ norm_nonneg _)
  set K : Set (EuclideanSpace ℝ (Fin d)) :=
    (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).inter_left
      (ProperCone.nonnegOrthant (Fin d)).isClosed
  have h0_K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K :=
    ⟨zero_mem (ProperCone.nonnegOrthant (Fin d)), Metric.mem_closedBall_self hR_nn⟩
  have hcont : Continuous (geomMedianObj b) := by
    have hfun : geomMedianObj b = fun x ↦ ∑ i : Fin M, ‖x - b i‖ := rfl
    rw [hfun]; fun_prop
  obtain ⟨xStar, hxStar_K, hxStar_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_K⟩ hcont.continuousOn
  refine ⟨xStar, mem_optSet_iff.mpr ⟨hxStar_K.1, fun y hy ↦ ?_⟩⟩
  by_cases hy_ball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · exact hxStar_min ⟨hy, hy_ball⟩
  · have hlt : R < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball
    have hcoercive : ‖y‖ - ∑ i : Fin M, ‖b i‖ ≤ geomMedianObj b y := by
      rw [geomMedianObj_def]
      have hsum : (M : ℝ) * ‖y‖ - ∑ i : Fin M, ‖b i‖ ≤ ∑ i : Fin M, ‖y - b i‖ := by
        calc
          (M : ℝ) * ‖y‖ - ∑ i : Fin M, ‖b i‖ = ∑ i : Fin M, (‖y‖ - ‖b i‖) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
          _ ≤ ∑ i : Fin M, ‖y - b i‖ :=
            Finset.sum_le_sum fun i _hi ↦ norm_sub_norm_le y (b i)
      have hy_le : ‖y‖ ≤ (M : ℝ) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg y) hM_ge
      linarith
    have h0_le_y : geomMedianObj b 0 ≤ geomMedianObj b y := by
      dsimp [R] at hlt
      linarith
    exact (hxStar_min h0_K).trans h0_le_y

/-- Exact geometric contraction of the scale-normalized diagnostic product `μ_k * Δ_k / ‖g(xbar₀)‖`
along `ablw` on the geometric median problem over `ProperCone.nonnegOrthant (Fin d)` whenever
`geomMedianSubgrad b xbar₀ ≠ 0`. -/
theorem geomMedian_scaleNormalized_product {d M : ℕ} [NeZero M]
    (b : Fin M → EuclideanSpace ℝ (Fin d)) {xbar₀ : EuclideanSpace ℝ (Fin d)}
    (hxbar₀ : xbar₀ ∈ (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))))
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) (hg₀ : geomMedianSubgrad b xbar₀ ≠ 0) (k : ℕ) :
    let st := ablw (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))
      (geomMedianObj b) (geomMedianSubgrad b) xbar₀ μ₀ m
    let ω₀ := ‖geomMedianSubgrad b xbar₀‖
    (st k).mu * (st k).delta / ω₀ = (3 / 4 : ℝ) ^ k * (2 * ω₀) := by
  intro st ω₀
  have hSmooth : IsHolderSmoothOracleOn 0 (2 * (M : ℝ)) (geomMedianObj b) (geomMedianSubgrad b)
      (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) :=
    isHolderSmoothOracleOn_zero_iff_isLipschitzModelErrorOn.mpr
      (geomMedian_isLipschitzModelErrorOn b)
  have hprod := ablw_product_eq (ProperCone.nonnegOrthant (Fin d)).isClosed
    (ProperCone.nonnegOrthant (Fin d)).convex (geomMedian_optSet_nonempty b) hSmooth hxbar₀ hμ₀ hm k
  have hω₀ : ω₀ ≠ 0 := (norm_pos_iff.mpr hg₀).ne'
  dsimp only [st] at hprod ⊢
  rw [hprod, ablw_zero]
  dsimp only [ω₀] at hω₀ ⊢
  field_simp [hμ₀.ne', hω₀]

end GeometricMedian

/-! ### Section 4 — Simplex-Constrained Quadratics and Closed-Form KKT Solution -/

section SimplexQuadratics

/-- Diagonal quadratic objective `q(x) = (1 / 2) * ∑ i, λ_i * x_i^2` on
`EuclideanSpace ℝ (Fin d)`. -/
def simplexQuadObj {d : ℕ} (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (x i) ^ 2

/-- Definitional unfolding of `simplexQuadObj`. -/
theorem simplexQuadObj_def {d : ℕ} (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexQuadObj lam x = (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (x i) ^ 2 := by rfl

/-- Gradient `∇q(x)_i = λ_i * x_i` of `simplexQuadObj lam` in `EuclideanSpace ℝ (Fin d)`. -/
def simplexQuadGrad {d : ℕ} (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ lam i * x i)

/-- Definitional unfolding of `simplexQuadGrad`. -/
theorem simplexQuadGrad_def {d : ℕ} (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexQuadGrad lam x = WithLp.toLp 2 (fun i ↦ lam i * x i) := by rfl

/-- Coordinate evaluation of `simplexQuadGrad`. -/
@[simp, grind =]
theorem simplexQuadGrad_apply {d : ℕ} (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : simplexQuadGrad lam x i = lam i * x i := by rfl

/-- Closed-form KKT minimizer `x*_i = λ_i⁻¹ / ∑ j, λ_j⁻¹` of `simplexQuadObj lam` over
`Optimization.stdSimplex (Fin d)`. -/
def simplexQuadOptPt {d : ℕ} (lam : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (lam i)⁻¹ / ∑ j : Fin d, (lam j)⁻¹)

/-- Definitional unfolding of `simplexQuadOptPt`. -/
theorem simplexQuadOptPt_def {d : ℕ} (lam : Fin d → ℝ) :
    simplexQuadOptPt lam = WithLp.toLp 2 (fun i ↦ (lam i)⁻¹ / ∑ j : Fin d, (lam j)⁻¹) := by rfl

/-- Coordinate evaluation of `simplexQuadOptPt`. -/
@[simp, grind =]
theorem simplexQuadOptPt_apply {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) :
    simplexQuadOptPt lam i = (lam i)⁻¹ / ∑ j : Fin d, (lam j)⁻¹ := by rfl

/-- Closed-form optimal objective value `q* = 1 / (2 * ∑ j, λ_j⁻¹)` of `simplexQuadObj lam` over
`Optimization.stdSimplex (Fin d)`. -/
def simplexQuadOptVal {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  1 / (2 * ∑ j : Fin d, (lam j)⁻¹)

/-- Definitional unfolding of `simplexQuadOptVal`. -/
theorem simplexQuadOptVal_def {d : ℕ} (lam : Fin d → ℝ) :
    simplexQuadOptVal lam = 1 / (2 * ∑ j : Fin d, (lam j)⁻¹) := by rfl

private lemma sum_inv_lam_pos {d : ℕ} [NeZero d] {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    0 < ∑ j : Fin d, (lam j)⁻¹ :=
  Finset.sum_pos (fun j _hj ↦ inv_pos.mpr (hlam j)) Finset.univ_nonempty

/-- Exact hyperplane completion-of-squares identity: for every `x` satisfying `∑ i, x i = 1`,
`simplexQuadObj lam x - simplexQuadOptVal lam = (1 / 2) * ∑ i, lam i * (x i - x*_i) ^ 2`. -/
theorem simplexQuadObj_sub_optVal_eq {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {x : EuclideanSpace ℝ (Fin d)} (hx_sum : ∑ i : Fin d, x i = 1) :
    simplexQuadObj lam x - simplexQuadOptVal lam =
      (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (x i - simplexQuadOptPt lam i) ^ 2 := by
  set S : ℝ := ∑ j : Fin d, (lam j)⁻¹
  have hS_pos : 0 < S := sum_inv_lam_pos hlam
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hterm : ∀ i : Fin d,
      lam i * (x i - simplexQuadOptPt lam i) ^ 2 =
        lam i * (x i) ^ 2 - (2 / S) * x i + (lam i)⁻¹ / S ^ 2 := fun i ↦ by
    have hli : lam i ≠ 0 := (hlam i).ne'
    rw [simplexQuadOptPt_apply]
    change lam i * (x i - (lam i)⁻¹ / S) ^ 2 =
      lam i * (x i) ^ 2 - (2 / S) * x i + (lam i)⁻¹ / S ^ 2
    field_simp [hli, hS_ne]
    ring
  have hsum_eq : ∑ i : Fin d, lam i * (x i - simplexQuadOptPt lam i) ^ 2 =
      (∑ i : Fin d, lam i * (x i) ^ 2) - (2 / S) * (∑ i : Fin d, x i) + S / S ^ 2 := by
    calc
      ∑ i : Fin d, lam i * (x i - simplexQuadOptPt lam i) ^ 2
        = ∑ i : Fin d, (lam i * (x i) ^ 2 - (2 / S) * x i + (lam i)⁻¹ / S ^ 2) :=
          Finset.sum_congr rfl fun i _hi ↦ hterm i
      _ = (∑ i : Fin d, lam i * (x i) ^ 2) - (∑ i : Fin d, (2 / S) * x i) +
            (∑ i : Fin d, (lam i)⁻¹ / S ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : Fin d, lam i * (x i) ^ 2) - (2 / S) * (∑ i : Fin d, x i) + S / S ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [hsum_eq, hx_sum, simplexQuadObj_def, simplexQuadOptVal_def]
  change (1 / 2 : ℝ) * (∑ i : Fin d, lam i * (x i) ^ 2) - 1 / (2 * S) = _
  field_simp [hS_ne]
  ring

/-- Closed-form KKT characterization for `simplexQuadObj lam` over
`Optimization.stdSimplex (Fin d)`: `simplexQuadOptPt lam` lies in the relative interior of
`Optimization.stdSimplex (Fin d)` (all coordinates strictly positive), is the unique constrained
minimizer, and attains optimal value `simplexQuadOptVal lam`. -/
theorem simplexQuad_closed_form_solution {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    simplexQuadOptPt lam ∈ Optimization.stdSimplex (Fin d) ∧
      (∀ i : Fin d, 0 < simplexQuadOptPt lam i) ∧
      optSet (Optimization.stdSimplex (Fin d)) (simplexQuadObj lam) = {simplexQuadOptPt lam} ∧
      optVal (Optimization.stdSimplex (Fin d)) (simplexQuadObj lam) = simplexQuadOptVal lam := by
  have hS_pos : 0 < ∑ j : Fin d, (lam j)⁻¹ := sum_inv_lam_pos hlam
  have hpos : ∀ i : Fin d, 0 < simplexQuadOptPt lam i := fun i ↦ by
    rw [simplexQuadOptPt_apply]
    exact div_pos (inv_pos.mpr (hlam i)) hS_pos
  have hsum_opt : ∑ i : Fin d, simplexQuadOptPt lam i = 1 := by
    calc
      ∑ i : Fin d, simplexQuadOptPt lam i
        = ∑ i : Fin d, (lam i)⁻¹ / ∑ j : Fin d, (lam j)⁻¹ := rfl
      _ = (∑ i : Fin d, (lam i)⁻¹) / ∑ j : Fin d, (lam j)⁻¹ := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hS_pos.ne'
  have hmem : simplexQuadOptPt lam ∈ Optimization.stdSimplex (Fin d) :=
    Optimization.mem_stdSimplex_iff.mpr ⟨fun i ↦ (hpos i).le, hsum_opt⟩
  have hval_at_opt : simplexQuadObj lam (simplexQuadOptPt lam) = simplexQuadOptVal lam := by
    have hid := simplexQuadObj_sub_optVal_eq hlam hsum_opt
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero] at hid
    linarith
  have hoptSet :
      optSet (Optimization.stdSimplex (Fin d)) (simplexQuadObj lam) = {simplexQuadOptPt lam} := by
    ext x
    rw [mem_optSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx_mem, hx_min⟩ ↦ ?_, fun hx_eq ↦ ?_⟩
    · have hle : simplexQuadObj lam x ≤ simplexQuadOptVal lam :=
        hval_at_opt ▸ hx_min _ hmem
      have hid := simplexQuadObj_sub_optVal_eq hlam (Optimization.mem_stdSimplex_iff.mp hx_mem).2
      have hsum_le : ∑ i : Fin d, lam i * (x i - simplexQuadOptPt lam i) ^ 2 ≤ 0 := by linarith
      have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ lam i * (x i - simplexQuadOptPt lam i) ^ 2 :=
        fun i _hi ↦ mul_nonneg (hlam i).le (sq_nonneg _)
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
        (le_antisymm hsum_le (Finset.sum_nonneg hterm_nn))
      ext i
      have hi0 := hall_zero i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with hli | hsq0
      · exact absurd hli (hlam i).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · subst hx_eq
      refine ⟨hmem, fun y hy ↦ ?_⟩
      have hid := simplexQuadObj_sub_optVal_eq hlam (Optimization.mem_stdSimplex_iff.mp hy).2
      have hnn : 0 ≤ ∑ i : Fin d, lam i * (y i - simplexQuadOptPt lam i) ^ 2 :=
        Finset.sum_nonneg fun i _hi ↦ mul_nonneg (hlam i).le (sq_nonneg _)
      rw [hval_at_opt]
      linarith
  have hoptVal :
      optVal (Optimization.stdSimplex (Fin d)) (simplexQuadObj lam) = simplexQuadOptVal lam := by
    have hmem_opt :
        simplexQuadOptPt lam ∈ optSet (Optimization.stdSimplex (Fin d)) (simplexQuadObj lam) := by
      rw [hoptSet]
      exact Set.mem_singleton _
    rw [optVal_eq_apply hmem_opt, hval_at_opt]
  exact ⟨hmem, hpos, hoptSet, hoptVal⟩

/-- Exact quadratic Bregman identity for `simplexQuadObj lam` and `simplexQuadGrad lam`. -/
theorem simplexQuadObj_bregman_eq {d : ℕ} (lam : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    simplexQuadObj lam y - simplexQuadObj lam x - ⟪simplexQuadGrad lam x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (y i - x i) ^ 2 := by
  rw [simplexQuadObj_def, simplexQuadObj_def, PiLp.inner_apply]
  have Dinner : ∑ i : Fin d, ⟪simplexQuadGrad lam x i, (y - x) i⟫_ℝ =
      ∑ i : Fin d, (y i - x i) * (lam i * x i) := rfl
  rw [Dinner]
  calc
    (1 / 2 : ℝ) * (∑ i : Fin d, lam i * (y i) ^ 2) -
        (1 / 2 : ℝ) * (∑ i : Fin d, lam i * (x i) ^ 2) -
        ∑ i : Fin d, (y i - x i) * (lam i * x i)
      = ∑ i : Fin d, ((1 / 2 : ℝ) * (lam i * (y i) ^ 2) -
          (1 / 2 : ℝ) * (lam i * (x i) ^ 2) - (y i - x i) * (lam i * x i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ i : Fin d, (1 / 2 : ℝ) * (lam i * (y i - x i) ^ 2) :=
        Finset.sum_congr rfl fun i _hi ↦ by ring
    _ = (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (y i - x i) ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Global subdifferential membership `simplexQuadGrad lam x ∈ hilbertSubdiff` for `simplexQuadObj`
when all `lam i` are nonnegative. -/
theorem simplexQuadGrad_mem_hilbertSubdiff {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (x : EuclideanSpace ℝ (Fin d)) :
    simplexQuadGrad lam x ∈ Optimization.hilbertSubdiff (simplexQuadObj lam) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  have hbreg := simplexQuadObj_bregman_eq lam x y
  have hnn : 0 ≤ ∑ i : Fin d, lam i * (y i - x i) ^ 2 :=
    Finset.sum_nonneg fun i _hi ↦ mul_nonneg (hlam i) (sq_nonneg _)
  linarith

private lemma hasFDerivAt_simplexQuadObj {d : ℕ} (lam : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (simplexQuadObj lam) (innerSL ℝ (simplexQuadGrad lam x)) x := by
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, lam i * (z i) ^ 2)
      (∑ i : Fin d, lam i • ((2 * (x i) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
    have heach : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ lam i * (z i) ^ 2)
          (lam i • ((2 * (x i) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i)) x := fun i _hi ↦ by
      have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2)
          ((2 * (x i) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.pow 2
      simpa using hp.const_mul (lam i)
    have h := HasFDerivAt.sum heach
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, lam i * (z i) ^ 2) =
        ∑ i ∈ (Finset.univ : Finset (Fin d)), fun z : EuclideanSpace ℝ (Fin d) ↦
          lam i * (z i) ^ 2 := by
      ext z
      simp
    rwa [← hfun] at h
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  have hobj : ((fun z : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (z i) ^ 2)) = simplexQuadObj lam := rfl
  rw [hobj] at hhalf
  refine hhalf.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  change (1 / 2 : ℝ) * (lam i * (2 * (x i) ^ 1 * v i)) = v i * (lam i * x i)
  ring

/-- Global Lipschitz-gradient smoothness `HasLipschitzGrad (sup_i lam_i)` for `simplexQuadObj lam`
when `[NeZero d]` and `∀ i, 0 < lam i`. -/
theorem simplexQuad_hasLipschitzGrad {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    TauCeti.HasLipschitzGrad (Finset.univ.sup' Finset.univ_nonempty lam)
      (simplexQuadObj lam) (simplexQuadGrad lam) := by
  set L : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hL_pos : 0 < L :=
    (hlam ⟨0, NeZero.pos d⟩).trans_le (Finset.le_sup' lam (Finset.mem_univ ⟨0, NeZero.pos d⟩))
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL_pos.le, hasFDerivAt_simplexQuadObj lam, fun x y ↦ ?_⟩
  have hsq : ‖simplexQuadGrad lam x - simplexQuadGrad lam y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [euclideanSpace_norm_sq_eq_sum, mul_pow, euclideanSpace_norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _hi ↦ ?_
    have hi_le : lam i ≤ L := Finset.le_sup' lam (Finset.mem_univ i)
    have hli_sq : (lam i) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (hlam i).le hi_le 2
    calc
      ((simplexQuadGrad lam x - simplexQuadGrad lam y) i) ^ 2
        = (lam i) ^ 2 * ((x - y) i) ^ 2 := by
          change (lam i * x i - lam i * y i) ^ 2 = (lam i) ^ 2 * (x i - y i) ^ 2
          ring
      _ ≤ L ^ 2 * ((x - y) i) ^ 2 := mul_le_mul_of_nonneg_right hli_sq (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hL_pos.le (norm_nonneg _)) hsq

/-- `(1, sup_i lam_i)`-Hölder smoothness of `simplexQuadObj lam` on
`Optimization.stdSimplex (Fin d)`. -/
theorem simplexQuad_isHolderSmoothOn {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    IsHolderSmoothOn 1 (Finset.univ.sup' Finset.univ_nonempty lam)
      (simplexQuadObj lam) (Optimization.stdSimplex (Fin d)) := by
  have hL_pos : 0 < Finset.univ.sup' Finset.univ_nonempty lam :=
    (hlam ⟨0, NeZero.pos d⟩).trans_le (Finset.le_sup' lam (Finset.mem_univ ⟨0, NeZero.pos d⟩))
  exact IsHolderSmoothOn.of_hasHolderCurvatureOn
    (Optimization.HasHolderCurvatureOn.of_hasLipschitzGrad (simplexQuad_hasLipschitzGrad hlam))
    hL_pos

/-- Nonsmooth Lipschitz linear-model error bound `IsLipschitzModelErrorOn (2 * sup_i lam_i)` for
`(simplexQuadObj lam, simplexQuadGrad lam)` on `Optimization.stdSimplex (Fin d)`. -/
theorem simplexQuad_isLipschitzModelErrorOn {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    IsLipschitzModelErrorOn (2 * Finset.univ.sup' Finset.univ_nonempty lam)
      (simplexQuadObj lam) (simplexQuadGrad lam) (Optimization.stdSimplex (Fin d)) := by
  set L : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hL_pos : 0 < L :=
    (hlam ⟨0, NeZero.pos d⟩).trans_le (Finset.le_sup' lam (Finset.mem_univ ⟨0, NeZero.pos d⟩))
  rw [isLipschitzModelErrorOn_iff]
  refine ⟨by positivity, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · rw [linearModel_apply]
    have hbreg := simplexQuadObj_bregman_eq lam y x
    have hnn : 0 ≤ ∑ i : Fin d, lam i * (x i - y i) ^ 2 :=
      Finset.sum_nonneg fun i _hi ↦ mul_nonneg (hlam i).le (sq_nonneg _)
    linarith
  · rw [linearModel_apply]
    have hbreg := simplexQuadObj_bregman_eq lam y x
    have hsum_le : ∑ i : Fin d, lam i * (x i - y i) ^ 2 ≤ L * ‖x - y‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _hi ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i)) (sq_nonneg _)
    have hdiam : ‖x - y‖ ≤ 2 := norm_sub_le_two_of_mem_stdSimplex hx hy
    have hsq_le : ‖x - y‖ ^ 2 ≤ 2 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
    nlinarith [mul_le_mul_of_nonneg_left hsq_le hL_pos.le]

/-- Quadratic growth `HasQuadraticGrowthOn` of `simplexQuadObj lam` on
`Optimization.stdSimplex (Fin d)` with modulus `inf_i lam_i` from any starting reference point
`xbar₀`. -/
theorem simplexQuad_hasQuadraticGrowthOn {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (xbar₀ : EuclideanSpace ℝ (Fin d)) :
    HasQuadraticGrowthOn (Optimization.stdSimplex (Fin d)) (simplexQuadObj lam) xbar₀
      (Finset.univ.inf' Finset.univ_nonempty lam) := by
  set μStar : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  have hμ_pos : 0 < μStar :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _hi ↦ hlam i
  obtain ⟨_hopt_mem, _hopt_pos, hoptSet, hoptVal⟩ := simplexQuad_closed_form_solution hlam
  rw [hasQuadraticGrowthOn_iff]
  refine ⟨hμ_pos, fun x hx ↦ ?_⟩
  rw [hasPointwiseQG_iff, hoptSet, hoptVal, Metric.infDist_singleton, dist_eq_norm,
    euclideanSpace_norm_sq_eq_sum]
  have hx_sum : ∑ i : Fin d, x i = 1 :=
    (Optimization.mem_stdSimplex_iff.mp (mem_initSublevelSet_iff.mp hx).1).2
  rw [simplexQuadObj_sub_optVal_eq hlam hx_sum]
  have hsum_le : μStar * ∑ i : Fin d, ((x - simplexQuadOptPt lam) i) ^ 2 ≤
      ∑ i : Fin d, lam i * (x i - simplexQuadOptPt lam i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _hi ↦ ?_
    change μStar * (x i - simplexQuadOptPt lam i) ^ 2 ≤ lam i * (x i - simplexQuadOptPt lam i) ^ 2
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)
  linarith

/-- Evaluation of `simplexQuadObj lam` at any coordinate basis vector `EuclideanSpace.single i 1`.
-/
@[simp]
theorem simplexQuadObj_single_one {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) :
    simplexQuadObj lam (EuclideanSpace.single i (1 : ℝ)) = lam i / 2 := by
  rw [simplexQuadObj_def]
  have hsum : ∑ j : Fin d, lam j * (EuclideanSpace.single i (1 : ℝ) j) ^ 2 = lam i := by
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _hj hji
      simp [EuclideanSpace.single, hji]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs
  rw [hsum]
  ring

/-- End-to-end concrete constrained instantiation on `Optimization.stdSimplex (Fin 2)` with
spectrum `lam = ![1, 4]` and automatic two-point initialization at the vertices `e_0, e_1`:
verifies distinct vertex values, valid upper-modulus initialization `μStar ≤ μ₀`, and simultaneous
anytime complexity guarantees for both `blw` and `ablw`. -/
theorem simplexQuad_blw_and_ablw_instantiation {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let lam : Fin 2 → ℝ := ![(1 : ℝ), 4]
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Optimization.stdSimplex (Fin 2)
    let f := simplexQuadObj lam
    let f' := simplexQuadGrad lam
    let xhat₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let xhat₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let μStar : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
    let stBLW := blw X f f' xbar₀ μ₀ m
    let S_BLW := blwStopIter μ₀ (stBLW 0).delta μStar ε
    let stABLW := ablw X f f' xbar₀ μ₀ m
    let S_ABLW := blwStopIter μ₀ (stABLW 0).delta μStar ε
    f xhat₁ ≠ f xhat₂ ∧
      0 < μ₀ ∧ μStar ≤ μ₀ ∧
      optSet X f = {simplexQuadOptPt lam} ∧
      optVal X f = 2 / 5 ∧
      (f (stBLW S_BLW).xbar - optVal X f ≤ ε ∧
        ((stBLW S_BLW).cumOracleCalls : ℝ) ≤
          3500 * (2 * L) ^ 2 / (μStar * ε) + 6 * (S_BLW : ℝ) +
            2 * Real.logb 2 (4 * μ₀ / μStar) + 1) ∧
      (f (stABLW S_ABLW).xbar - optVal X f ≤ ε ∧
        ((stABLW S_ABLW).cumOracleCalls : ℝ) ≤
          ablwUniversalConst * holderStepFactor 1 S_ABLW * holderComplexityScale 1 L μStar ε +
            10 * (S_ABLW : ℝ) + 2 * Real.logb 2 (4 * μ₀ / μStar) + 1) := by
  intro lam X f f' xhat₁ xhat₂ xbar₀ μ₀ μStar L stBLW S_BLW stABLW S_ABLW
  have hlam : ∀ i : Fin 2, 0 < lam i := fun i ↦ by
    fin_cases i <;> simp [lam]
  have hx₁ : xhat₁ ∈ X := single_one_mem_stdSimplex 0
  have hx₂ : xhat₂ ∈ X := single_one_mem_stdSimplex 1
  have hne : f xhat₁ ≠ f xhat₂ := by
    simp only [f, xhat₁, xhat₂, simplexQuadObj_single_one, lam]
    norm_num
  obtain ⟨hopt_mem, _hopt_pos, hoptSet, hoptVal⟩ := simplexQuad_closed_form_solution hlam
  have hXstar : (optSet X f).Nonempty := ⟨simplexQuadOptPt lam, hoptSet ▸ Set.mem_singleton _⟩
  have hLip : IsLipschitzModelErrorOn (2 * L) f f' X := simplexQuad_isLipschitzModelErrorOn hlam
  have hSmooth : IsHolderSmoothOn 1 L f X := simplexQuad_isHolderSmoothOn hlam
  have hf'_sub : ∀ x ∈ X, f' x ∈ Optimization.hilbertSubdiff f x :=
    fun x _hx ↦ simplexQuadGrad_mem_hilbertSubdiff (fun i ↦ (hlam i).le) x
  have hqg : HasQuadraticGrowthOn X f xbar₀ μStar := simplexQuad_hasQuadraticGrowthOn hlam xbar₀
  obtain ⟨hμ₀_pos, _hnorm_pos, hμ_le⟩ :=
    muStar_le_twoPointMu0 hXstar hLip.isSubgradOracleOn hx₁ hx₂ hne hqg
  have hxbar₀ : xbar₀ ∈ X := by
    rcases twoPointCenter_mem_pair f xhat₁ xhat₂ with h | h <;>
      (change twoPointCenter f xhat₁ xhat₂ = _ at h; rwa [show xbar₀ = _ from h])
  have hblw := blw_anytime_complexity Optimization.isClosed_stdSimplex
    Optimization.convex_stdSimplex hXstar hLip hxbar₀ hqg hμ_le hm hε
  have hablw := ablw_anytime_complexity_explicit Optimization.isClosed_stdSimplex
    Optimization.convex_stdSimplex hXstar (hSmooth.isHolderSmoothOracleOn hf'_sub)
    hxbar₀ hqg hμ_le hm hε
  have hval_num : simplexQuadOptVal lam = 2 / 5 := by
    rw [simplexQuadOptVal_def, Fin.sum_univ_two]
    simp only [lam]
    norm_num
  exact ⟨hne, hμ₀_pos, hμ_le, hoptSet, hoptVal.trans hval_num,
    ⟨hblw.2.1, hblw.2.2.2⟩, ⟨hablw.2.1, hablw.2.2.2⟩⟩

end SimplexQuadratics

/-! ### Section 5 — Multi-Regime Witnesses (`α = 4 > 2` and `ρ = 1 / 2 ∈ (0, 1)`) -/

section MultiRegimeWitnesses

/-- Smooth quartic potential `(1 / 4) * ‖x‖ ^ 4` on `EuclideanSpace ℝ (Fin 2)` inhabiting the
strictly higher-order growth regime `ρ = 1, α = 4 > 2` on `Metric.closedBall 0 1`. -/
def quarticBallObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 4

/-- Definitional unfolding of `quarticBallObj`. -/
theorem quarticBallObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticBallObj x = (1 / 4 : ℝ) * ‖x‖ ^ 4 := by rfl

/-- Gradient `(‖x‖ ^ 2) • x` of `quarticBallObj` on `EuclideanSpace ℝ (Fin 2)`. -/
def quarticBallGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2) • x

/-- Definitional unfolding of `quarticBallGrad`. -/
theorem quarticBallGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticBallGrad x = (‖x‖ ^ 2) • x := by rfl

/-- Unique constrained minimizer `{0}` and zero optimal value of `quarticBallObj` on
`Metric.closedBall 0 1`. -/
theorem quarticBallObj_optSet_and_optVal :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    optSet X quarticBallObj = {0} ∧ optVal X quarticBallObj = 0 := by
  intro X
  have h0_X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := Metric.mem_closedBall_self zero_le_one
  have hoptSet : optSet X quarticBallObj = {0} := by
    ext x
    rw [mem_optSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_hx_mem, hx_min⟩ ↦ ?_, fun hx_eq ↦ ?_⟩
    · have hle : quarticBallObj x ≤ quarticBallObj 0 := hx_min _ h0_X
      rw [quarticBallObj_def, quarticBallObj_def, norm_zero, zero_pow (by omega), mul_zero] at hle
      have hpow0 : ‖x‖ ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
    · subst hx_eq
      refine ⟨h0_X, fun y _hy ↦ ?_⟩
      rw [quarticBallObj_def, quarticBallObj_def, norm_zero, zero_pow (by omega), mul_zero]
      positivity
  have hoptVal : optVal X quarticBallObj = 0 := by
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ optSet X quarticBallObj := by
      rw [hoptSet]
      exact Set.mem_singleton 0
    rw [optVal_eq_apply hmem, quarticBallObj_def, norm_zero, zero_pow (by omega), mul_zero]
  exact ⟨hoptSet, hoptVal⟩

/-- Global subdifferential membership `quarticBallGrad x ∈ hilbertSubdiff quarticBallObj x`. -/
theorem quarticBallGrad_mem_hilbertSubdiff (x : EuclideanSpace ℝ (Fin 2)) :
    quarticBallGrad x ∈ Optimization.hilbertSubdiff quarticBallObj x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [quarticBallObj_def, quarticBallObj_def, quarticBallGrad_def, real_inner_smul_left,
    inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ‖x‖ ^ 2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 3 * ‖y‖ := by
    calc
      ‖x‖ ^ 2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (sq_nonneg ‖x‖)
      _ = ‖x‖ ^ 3 * ‖y‖ := by ring
  have hpoly : 0 ≤ (1 / 4 : ℝ) * ‖y‖ ^ 4 -
      ((1 / 4 : ℝ) * ‖x‖ ^ 4 + (‖x‖ ^ 3 * ‖y‖ - ‖x‖ ^ 2 * ‖x‖ ^ 2)) := by
    calc
      (0 : ℝ) ≤ (1 / 4 : ℝ) * (‖y‖ - ‖x‖) ^ 2 * ((‖y‖ + ‖x‖) ^ 2 + 2 * ‖x‖ ^ 2) := by positivity
      _ = (1 / 4 : ℝ) * ‖y‖ ^ 4 -
          ((1 / 4 : ℝ) * ‖x‖ ^ 4 + (‖x‖ ^ 3 * ‖y‖ - ‖x‖ ^ 2 * ‖x‖ ^ 2)) := by ring
  linarith

private lemma hasHolderGradOn_quarticBall :
    Optimization.HasHolderGradOn 1 3 quarticBallObj quarticBallGrad
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [Optimization.hasHolderGradOn_iff]
  refine ⟨zero_le_one, le_rfl, by norm_num, fun x _hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).pow 2
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 / 2) ^ 2) = quarticBallObj := by
      ext z
      rw [quarticBallObj_def]
      ring
    rw [hfun] at hhalf
    refine hhalf.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, id_eq,
      quarticBallGrad_def, real_inner_smul_left]
    ring
  · rw [Real.rpow_one, quarticBallGrad_def, quarticBallGrad_def]
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hsq : ‖(‖y‖ ^ 2) • y - (‖x‖ ^ 2) • x‖ ^ 2 ≤ (3 * ‖y - x‖) ^ 2 := by
      have hexp := norm_sub_sq_real ((‖y‖ ^ 2) • y) ((‖x‖ ^ 2) • x)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖y‖),
        Real.norm_of_nonneg (sq_nonneg ‖x‖), real_inner_smul_left, real_inner_smul_right] at hexp
      have hdiff_sq := norm_sub_sq_real y x
      have hcomm : ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm y x
      have hid : (‖y‖ ^ 2 * ‖y‖) ^ 2 - 2 * (‖y‖ ^ 2 * (‖x‖ ^ 2 * ⟪y, x⟫_ℝ)) +
          (‖x‖ ^ 2 * ‖x‖) ^ 2 =
          (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) +
            ‖x‖ ^ 2 * ‖y‖ ^ 2 * (‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2) := by ring
      rw [hexp, hid, ← hdiff_sq]
      have hnorm_diff : (‖y‖ - ‖x‖) ^ 2 ≤ ‖y - x‖ ^ 2 := by
        have habs : |‖y‖ - ‖x‖| ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hb2a2 : (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2 ≤ ‖y - x‖ ^ 2 * (‖y‖ + ‖x‖) ^ 2 := by
        calc
          (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2 = (‖y‖ - ‖x‖) ^ 2 * (‖y‖ + ‖x‖) ^ 2 := by ring
          _ ≤ ‖y - x‖ ^ 2 * (‖y‖ + ‖x‖) ^ 2 :=
            mul_le_mul_of_nonneg_right hnorm_diff (sq_nonneg _)
      have hsum_le4 : (‖y‖ + ‖x‖) ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg x, norm_nonneg y]
      have hsq_sum_le2 : ‖y‖ ^ 2 + ‖x‖ ^ 2 ≤ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg y]
      have hprod_le1 : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ 1 := by
        have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      have hfac_le8 : (‖y‖ + ‖x‖) ^ 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) ≤ 8 := by
        nlinarith [sq_nonneg (‖y‖ + ‖x‖), sq_nonneg ‖y‖, sq_nonneg ‖x‖]
      calc
        (‖y‖ ^ 2 - ‖x‖ ^ 2) ^ 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) + ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖y - x‖ ^ 2
          ≤ (‖y - x‖ ^ 2 * (‖y‖ + ‖x‖) ^ 2) * (‖y‖ ^ 2 + ‖x‖ ^ 2) + 1 * ‖y - x‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hb2a2 (by positivity))
              (mul_le_mul_of_nonneg_right hprod_le1 (sq_nonneg _))
        _ = ((‖y‖ + ‖x‖) ^ 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) + 1) * ‖y - x‖ ^ 2 := by ring
        _ ≤ (8 + 1) * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (3 * ‖y - x‖) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg _)) hsq

/-- `(1, 3)`-Hölder smoothness of `quarticBallObj` on `Metric.closedBall 0 1`. -/
theorem quarticBall_isHolderSmoothOn :
    IsHolderSmoothOn 1 3 quarticBallObj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  IsHolderSmoothOn.of_hasHolderCurvatureOn
    (hasHolderGradOn_quarticBall.hasHolderCurvatureOn (convex_closedBall 0 1)) (by norm_num)

/-- Strict higher-order growth `HasHolderGrowthOn` (`α = 4 > 2`, `μα = 1 / 4`) of `quarticBallObj`
on `Metric.closedBall 0 1` from every starting center `xbar₀`. -/
theorem quarticBall_hasHolderGrowthOn (xbar₀ : EuclideanSpace ℝ (Fin 2)) :
    HasHolderGrowthOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      quarticBallObj xbar₀ 4 (1 / 4) := by
  obtain ⟨hoptSet, hoptVal⟩ := quarticBallObj_optSet_and_optVal
  rw [hasHolderGrowthOn_iff]
  refine ⟨by norm_num, by norm_num, fun x _hx ↦ ?_⟩
  rw [hoptSet, hoptVal, Metric.infDist_singleton, dist_zero_right, sub_zero, quarticBallObj_def]
  have hrpow : ‖x‖ ^ (4 : ℝ) = ‖x‖ ^ (4 : ℕ) := Real.rpow_natCast ‖x‖ 4
  rw [hrpow]

/-- Joint intended-domain witness for the smooth higher-order growth regime (`ρ = 1, α = 4 > 2`) on
`X = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem quarticBall_joint_witness (xbar₀ : EuclideanSpace ℝ (Fin 2)) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let xhat₁ : EuclideanSpace ℝ (Fin 2) := 0
    let xhat₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsClosed X ∧ Convex ℝ X ∧
      optSet X quarticBallObj = {0} ∧ optVal X quarticBallObj = 0 ∧
      (∀ x, quarticBallGrad x ∈ Optimization.hilbertSubdiff quarticBallObj x) ∧
      IsHolderSmoothOn 1 3 quarticBallObj X ∧
      (2 : ℝ) < 4 ∧ HasHolderGrowthOn X quarticBallObj xbar₀ 4 (1 / 4) ∧
      xhat₁ ∈ X ∧ xhat₂ ∈ X ∧ quarticBallObj xhat₁ ≠ quarticBallObj xhat₂ := by
  intro X xhat₁ xhat₂
  obtain ⟨hoptSet, hoptVal⟩ := quarticBallObj_optSet_and_optVal
  have hx₁ : xhat₁ ∈ X := Metric.mem_closedBall_self zero_le_one
  have he₀_norm : ‖xhat₂‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one (0 : Fin 2)
  have hx₂ : xhat₂ ∈ X := by simp [X, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hne : quarticBallObj xhat₁ ≠ quarticBallObj xhat₂ := by
    rw [quarticBallObj_def, quarticBallObj_def, show ‖xhat₁‖ = 0 from norm_zero, he₀_norm]
    norm_num
  exact ⟨Metric.isClosed_closedBall, convex_closedBall 0 1, hoptSet, hoptVal,
    quarticBallGrad_mem_hilbertSubdiff, quarticBall_isHolderSmoothOn, by norm_num,
    quarticBall_hasHolderGrowthOn xbar₀, hx₁, hx₂, hne⟩

/-- End-to-end concrete instantiation of `ablw_higher_order_smooth_complexity` (`ρ = 1, α = 4 > 2`)
and `ablw_convex_smooth_complexity` (`ρ = 1`) on `quarticBallObj` over
`Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` using automatic two-point initialization. -/
theorem quarticBall_ablw_universal_instantiation {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f := quarticBallObj
    let f' := quarticBallGrad
    let xbar₀ := twoPointCenter f 0 e₀
    let μ₀ := twoPointMu0 f f' 0 e₀
    let R₀ := Metric.infDist xbar₀ (optSet X f)
    let st := ablw X f f' xbar₀ μ₀ m
    let μLB := 2 * (1 / 4 : ℝ) ^ (2 / (4 : ℝ)) * ε ^ (((4 : ℝ) - 2) / 4)
    let S_hg := blwStopIter μ₀ (st 0).delta μLB ε
    let S_cvx := blwStopIter μ₀ (st 0).delta (2 * ε / R₀ ^ 2) ε
    0 < R₀ ∧
      (∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_hg ∧
        f (st t).xbar - optVal X f ≤ ε ∧
        ((st t).cumOracleCalls : ℝ) ≤
          higherOrderSmoothConst 4 *
              (Real.sqrt 3 / ((1 / 4 : ℝ) ^ (1 / (4 : ℝ)) * ε ^ (((4 : ℝ) - 2) / (2 * 4)))) +
            10 * (S_hg : ℝ) +
            2 * max 0
              (Real.logb 2 (2 * μ₀ / ((1 / 4 : ℝ) ^ (2 / (4 : ℝ)) * ε ^ (((4 : ℝ) - 2) / 4)))) +
            1) ∧
      (∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_cvx ∧
        f (st t).xbar - optVal X f ≤ ε ∧
        ((st t).cumOracleCalls : ℝ) ≤
          92800 * (Real.sqrt 3 * R₀ / Real.sqrt ε) +
            10 * (S_cvx : ℝ) + 2 * max 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε)) + 1) := by
  intro X e₀ f f' xbar₀ μ₀ R₀ st μLB S_hg S_cvx
  obtain ⟨hX_cl, hX_cv, hoptSet, _hoptVal, hsub, hSm, hα, hgrow, hx₁, hx₂, hne⟩ :=
    quarticBall_joint_witness xbar₀
  have hXstar : (optSet X f).Nonempty := ⟨0, hoptSet ▸ Set.mem_singleton 0⟩
  have hOracle : IsHolderSmoothOracleOn 1 3 f f' X :=
    hSm.isHolderSmoothOracleOn fun x _hx ↦ hsub x
  have hhg := ablw_higher_order_smooth_complexity hX_cl hX_cv hXstar hOracle hx₁ hx₂ hne hm hα
    hgrow hε
  obtain ⟨hR₀, hcvx⟩ := ablw_convex_smooth_complexity hX_cl hX_cv hXstar hOracle hx₁ hx₂ hne hm hε
  exact ⟨hR₀, hhg, hcvx⟩

/-- Weakly smooth strongly convex objective
`f(x) = (2 / 3) * (max 0 ⟪e_0, x⟫_ℝ) ^ (3 / 2) + (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`,
inhabiting the strictly intermediate regime `ρ = 1 / 2 ∈ (0, 1)` with quadratic growth. -/
def weaklySmoothBallObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 / 3 : ℝ) * (max 0 ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ) ^ (3 / 2 : ℝ) +
    (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `weaklySmoothBallObj`. -/
theorem weaklySmoothBallObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    weaklySmoothBallObj x =
      (2 / 3 : ℝ) * (max 0 ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ) ^ (3 / 2 : ℝ) +
        (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Gradient `((max 0 ⟪e_0, x⟫_ℝ) ^ (1 / 2)) • e_0 + x` of `weaklySmoothBallObj`. -/
def weaklySmoothBallGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((max 0 ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ) ^ (1 / 2 : ℝ)) •
      EuclideanSpace.single 0 (1 : ℝ) + x

/-- Definitional unfolding of `weaklySmoothBallGrad`. -/
theorem weaklySmoothBallGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    weaklySmoothBallGrad x =
      ((max 0 ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ) ^ (1 / 2 : ℝ)) •
          EuclideanSpace.single 0 (1 : ℝ) + x := by rfl

private lemma hasHolderGradOn_weaklySmoothBall :
    Optimization.HasHolderGradOn (1 / 2) 3 weaklySmoothBallObj weaklySmoothBallGrad
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  set X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one (0 : Fin 2)
  have hg₁_univ := Optimization.hasHolderGradOn_max_inner_rpow (ν := 1 / 2) (M := 1) (u := e₀)
    (by norm_num) (by norm_num) (by norm_num) he₀
  have hg₁ : Optimization.HasHolderGradOn (1 / 2) 1
      (fun x ↦ (2 / 3 : ℝ) * (max 0 ⟪e₀, x⟫_ℝ) ^ (3 / 2 : ℝ))
      (fun x ↦ ((max 0 ⟪e₀, x⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀) X := by
    have hf₁_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((1 : ℝ) / (1 + 1 / 2)) * (max 0 ⟪e₀, x⟫_ℝ) ^ (1 + (1 / 2 : ℝ))) =
        fun x ↦ (2 / 3 : ℝ) * (max 0 ⟪e₀, x⟫_ℝ) ^ (3 / 2 : ℝ) := by
      ext x
      norm_num
    have hg₁_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((1 : ℝ) * (max 0 ⟪e₀, x⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀) =
        fun x ↦ ((max 0 ⟪e₀, x⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀ := by
      ext x
      simp only [one_mul]
    rw [hf₁_eq, hg₁_eq] at hg₁_univ
    exact hg₁_univ.subset (Set.subset_univ X)
  have hg₂ : Optimization.HasHolderGradOn (1 / 2) 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id X := by
    have hquad := Optimization.hasHolderGradOn_half_norm_sq X
    rw [Optimization.hasHolderGradOn_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun x hx ↦ hquad.hasFDerivAt hx,
      fun x hx y hy ↦ ?_⟩
    simp only [id_eq]
    have hx1 : ‖x‖ ≤ 1 := by simpa [X, Metric.mem_closedBall, dist_zero_right] using hx
    have hy1 : ‖y‖ ≤ 1 := by simpa [X, Metric.mem_closedBall, dist_zero_right] using hy
    have hr2 : ‖y - x‖ ≤ 2 := by linarith [norm_sub_le y x]
    rcases (norm_nonneg (y - x)).eq_or_lt with h0 | hr_pos
    · rw [← h0, Real.zero_rpow (by norm_num), mul_zero]
    · have hsplit : ‖y - x‖ = ‖y - x‖ ^ (1 / 2 : ℝ) * ‖y - x‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hr_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hhalf_le : ‖y - x‖ ^ (1 / 2 : ℝ) ≤ 2 := by
        calc
          ‖y - x‖ ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hr_pos.le hr2 (by norm_num)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_right hhalf_le (Real.rpow_nonneg hr_pos.le _)
  have hsum := hg₁.add hg₂
  have hM : (1 : ℝ) + 2 = 3 := by norm_num
  have hobj_eq : ((fun x : EuclideanSpace ℝ (Fin 2) ↦
      (2 / 3 : ℝ) * (max 0 ⟪e₀, x⟫_ℝ) ^ (3 / 2 : ℝ)) +
      fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = weaklySmoothBallObj := rfl
  have hgrad_eq : ((fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((max 0 ⟪e₀, x⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀) + id) = weaklySmoothBallGrad := rfl
  rwa [hM, hobj_eq, hgrad_eq] at hsum

/-- Global subdifferential membership `weaklySmoothBallGrad x ∈ hilbertSubdiff weaklySmoothBallObj`
with strong convexity remainder `≥ (1 / 2) * ‖y - x‖ ^ 2`. -/
theorem weaklySmoothBallGrad_mem_hilbertSubdiff (x : EuclideanSpace ℝ (Fin 2)) :
    weaklySmoothBallGrad x ∈ Optimization.hilbertSubdiff weaklySmoothBallObj x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  rw [weaklySmoothBallObj_def, weaklySmoothBallObj_def, weaklySmoothBallGrad_def,
    inner_add_left, real_inner_smul_left, inner_sub_right]
  have hquad : (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y - x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
    have hlin : ⟪x, y - x⟫_ℝ = ⟪x, y⟫_ℝ - ‖x‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hrect : (2 / 3 : ℝ) * (max 0 ⟪e₀, x⟫_ℝ) ^ (3 / 2 : ℝ) +
      (max 0 ⟪e₀, x⟫_ℝ) ^ (1 / 2 : ℝ) * (⟪e₀, y⟫_ℝ - ⟪e₀, x⟫_ℝ) ≤
      (2 / 3 : ℝ) * (max 0 ⟪e₀, y⟫_ℝ) ^ (3 / 2 : ℝ) := by
    set b : ℝ := max 0 ⟪e₀, y⟫_ℝ
    have hb_nn : 0 ≤ b := le_max_left 0 _
    rcases le_or_gt ⟪e₀, x⟫_ℝ 0 with hx_le | hx_pos
    · rw [max_eq_left hx_le, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
        mul_zero, zero_mul, add_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hb_nn _)
    · rw [max_eq_right hx_pos.le]
      set u : ℝ := ⟪e₀, x⟫_ℝ ^ (1 / 2 : ℝ)
      set v : ℝ := b ^ (1 / 2 : ℝ)
      have hu_nn : 0 ≤ u := Real.rpow_nonneg hx_pos.le _
      have hv_nn : 0 ≤ v := Real.rpow_nonneg hb_nn _
      have hu2 : u ^ 2 = ⟪e₀, x⟫_ℝ := by
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      have hv2 : v ^ 2 = b := by
        dsimp [v]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb_nn,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      have hu3 : ⟪e₀, x⟫_ℝ ^ (3 / 2 : ℝ) = u ^ 3 := by
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      have hv3 : b ^ (3 / 2 : ℝ) = v ^ 3 := by
        dsimp [v]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb_nn]
        norm_num
      have hy_le_b : ⟪e₀, y⟫_ℝ ≤ b := le_max_right 0 _
      have hlin_le : u * (⟪e₀, y⟫_ℝ - ⟪e₀, x⟫_ℝ) ≤ u * (v ^ 2 - u ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hu_nn
      have hcubic : 0 ≤ (2 / 3 : ℝ) * v ^ 3 - ((2 / 3 : ℝ) * u ^ 3 + u * (v ^ 2 - u ^ 2)) := by
        calc
          (0 : ℝ) ≤ (1 / 3 : ℝ) * (v - u) ^ 2 * (2 * v + u) := by positivity
          _ = (2 / 3 : ℝ) * v ^ 3 - ((2 / 3 : ℝ) * u ^ 3 + u * (v ^ 2 - u ^ 2)) := by ring
      rw [hu3, hv3]
      linarith
  linarith

/-- `(1 / 2, 3)`-Hölder smoothness of `weaklySmoothBallObj` on `Metric.closedBall 0 1`. -/
theorem weaklySmoothBall_isHolderSmoothOn :
    IsHolderSmoothOn (1 / 2) 3 weaklySmoothBallObj
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  IsHolderSmoothOn.of_hasHolderCurvatureOn
    (hasHolderGradOn_weaklySmoothBall.hasHolderCurvatureOn (convex_closedBall 0 1)) (by norm_num)

/-- Unique constrained minimizer `{0}`, optimal value `0`, and quadratic growth with modulus `1` of
`weaklySmoothBallObj` on `Metric.closedBall 0 1`. -/
theorem weaklySmoothBall_optSet_and_qg (xbar₀ : EuclideanSpace ℝ (Fin 2)) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    optSet X weaklySmoothBallObj = {0} ∧
      optVal X weaklySmoothBallObj = 0 ∧
      HasQuadraticGrowthOn X weaklySmoothBallObj xbar₀ 1 := by
  intro X
  have h0_X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := Metric.mem_closedBall_self zero_le_one
  have hf0 : weaklySmoothBallObj 0 = 0 := by
    rw [weaklySmoothBallObj_def, inner_zero_right, max_self, Real.zero_rpow (by norm_num),
      norm_zero, zero_pow two_ne_zero]
    ring
  have hlb : ∀ x : EuclideanSpace ℝ (Fin 2), (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ weaklySmoothBallObj x := by
    intro x
    rw [weaklySmoothBallObj_def]
    have hrect_nn : 0 ≤ (2 / 3 : ℝ) *
        (max 0 ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ) ^ (3 / 2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_left 0 _) _)
    linarith
  have hoptSet : optSet X weaklySmoothBallObj = {0} := by
    ext x
    rw [mem_optSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_hx_mem, hx_min⟩ ↦ ?_, fun hx_eq ↦ ?_⟩
    · have hle : weaklySmoothBallObj x ≤ 0 := hf0 ▸ hx_min _ h0_X
      have hsq0 : ‖x‖ ^ 2 = 0 := le_antisymm (by linarith [hlb x]) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · subst hx_eq
      exact ⟨h0_X, fun y _hy ↦ by linarith [hlb y, sq_nonneg ‖y‖]⟩
  have hoptVal : optVal X weaklySmoothBallObj = 0 := by
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ optSet X weaklySmoothBallObj := by
      rw [hoptSet]
      exact Set.mem_singleton 0
    rw [optVal_eq_apply hmem, hf0]
  have hqg : HasQuadraticGrowthOn X weaklySmoothBallObj xbar₀ 1 := by
    rw [hasQuadraticGrowthOn_iff]
    refine ⟨by norm_num, fun x _hx ↦ ?_⟩
    rw [hasPointwiseQG_iff, hoptSet, hoptVal, Metric.infDist_singleton, dist_zero_right, sub_zero]
    exact hlb x
  exact ⟨hoptSet, hoptVal, hqg⟩

/-- End-to-end concrete instantiation of `ablw_anytime_complexity_explicit` in the strictly
intermediate weakly smooth regime `ρ = 1 / 2 ∈ (0, 1)` with quadratic growth (`μStar = 1`) on
`X = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` using automatic two-point initialization. -/
theorem weaklySmoothBall_ablw_instantiation {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f := weaklySmoothBallObj
    let f' := weaklySmoothBallGrad
    let xbar₀ := twoPointCenter f 0 e₀
    let μ₀ := twoPointMu0 f f' 0 e₀
    let st := ablw X f f' xbar₀ μ₀ m
    let S_ε := blwStopIter μ₀ (st 0).delta 1 ε
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      IsHolderSmoothOn (1 / 2) 3 f X ∧
      HasQuadraticGrowthOn X f xbar₀ 1 ∧
      optSet X f = {0} ∧
      f 0 ≠ f e₀ ∧
      1 ≤ μ₀ ∧
      holderStepFactor (1 / 2) S_ε ≤ 2 ∧
      f (st S_ε).xbar - optVal X f ≤ ε ∧
      ((st S_ε).cumOracleCalls : ℝ) ≤
        ablwUniversalConst * holderStepFactor (1 / 2) S_ε *
          holderComplexityScale (1 / 2) 3 1 ε +
          10 * (S_ε : ℝ) + 2 * Real.logb 2 (4 * μ₀ / 1) + 1 := by
  intro X e₀ f f' xbar₀ μ₀ st S_ε
  obtain ⟨hoptSet, _hoptVal, hqg⟩ := weaklySmoothBall_optSet_and_qg xbar₀
  have hXstar : (optSet X f).Nonempty := ⟨0, hoptSet ▸ Set.mem_singleton 0⟩
  have h0_X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := Metric.mem_closedBall_self zero_le_one
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one (0 : Fin 2)
  have he₀_X : e₀ ∈ X := by simp [X, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [weaklySmoothBallObj_def, inner_zero_right, max_self, Real.zero_rpow (by norm_num),
      norm_zero, zero_pow two_ne_zero]
    ring
  have hfe₀ : f e₀ = 7 / 6 := by
    dsimp [f, e₀]
    rw [weaklySmoothBallObj_def, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
      max_eq_right zero_le_one, Real.one_rpow]
    norm_num
  have hne : f 0 ≠ f e₀ := by
    rw [hf0, hfe₀]
    norm_num
  have hSmooth : IsHolderSmoothOn (1 / 2) 3 f X := weaklySmoothBall_isHolderSmoothOn
  have hf'_sub : ∀ x ∈ X, f' x ∈ Optimization.hilbertSubdiff f x :=
    fun x _hx ↦ weaklySmoothBallGrad_mem_hilbertSubdiff x
  have hOracle : IsHolderSmoothOracleOn (1 / 2) 3 f f' X :=
    hSmooth.isHolderSmoothOracleOn hf'_sub
  obtain ⟨_hμ₀_pos, _hnorm_pos, hμ_le⟩ :=
    muStar_le_twoPointMu0 hXstar (isHolderSmoothOracleOn_iff.mp hOracle).2.2.2.1 h0_X he₀_X hne hqg
  have hxbar₀ : xbar₀ ∈ X := by
    rcases twoPointCenter_mem_pair f 0 e₀ with h | h <;>
      (change twoPointCenter f 0 e₀ = _ at h; rwa [show xbar₀ = _ from h])
  have hablw := ablw_anytime_complexity_explicit Metric.isClosed_closedBall (convex_closedBall 0 1)
    hXstar hOracle hxbar₀ hqg hμ_le hm hε
  have hstep_le : holderStepFactor (1 / 2) S_ε ≤ 2 := by
    rw [holderStepFactor_of_ne_one (by norm_num)]
    exact (min_le_left _ _).trans_eq (by norm_num)
  exact ⟨by norm_num, by norm_num, hSmooth, hqg, hoptSet, hne, hμ_le, hstep_le,
    hablw.2.1, hablw.2.2.2⟩

end MultiRegimeWitnesses

end Papers.arxiv_2607_11878
