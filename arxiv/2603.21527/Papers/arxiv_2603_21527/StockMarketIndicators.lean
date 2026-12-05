module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21527.LocalElimination

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Application to Stock-Market Indicators

Formalization of Section 5 of Umpei Miyamoto, *A linear-algebraic formulation of dimensional
analysis with constraints* (`arXiv:2603.21527v2`), verified using only standard Lean axioms. The
section treats `n = 10` stock-market quantities `(PPS, EPS, BPS, DPS, PER, PBR, EY, ROE, DY, PR)`
with `m = 3` dimensions `(C, S, T)`, omitting the empirical S&P 500 regression tables in §5.3 except
the algebraic log-power-law equivalence (Eqs. 72–73).

## Source correspondence

- **§5.1 (Eqs. 58–63)**: `stockA`, `stockA_rank`, `dimlessCount_stockA`, `stockE`,
  `stockE_isKernelBasisMatrix`, `piVec_stockE_0`..`piVec_stockE_7`.
- **§5.2 (Eqs. 64–71)**: `stockPsi`, `stockPhi`, `stockPhi_eq_stockPsi_logVec`,
  `stockPhi_eq_zero_iff`, `contDiff_stockPsi`, `stockJ`, `jacobianMatrix_stockPsi`, `stockJ_rank`,
  `stockJ_scaleInvariant`, `stock_effectiveDimlessCount`,
  `constraintManifold_stockPsi_isEmbeddedSubmanifold`,
  `constraintManifold_stockPsi_tangentSubspace`, `stockC`, `stockC_mul_transpose`,
  `reducedConstraintMatrix_stock`, `stockC_rank`, `stockC_mulVec_eq_zero_iff`,
  `stock_pi_relations_of_constraint`, `stock_pi_relations_const_on_Icc`,
  `stock_accounting_identities`, `stock_buckingham_relation`, `stock_buckingham_relation_zero`,
  `stock_law_local_contDiffOn`.
- **§§5.2–5.3, Eq. 78**: `stock_law_pbr_eq_f_pr_local`, `stockPowerLaw_iff_log`,
  `stockPowerObservable`, `stock_nondegenerate_witness`.

## Formalization notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Manifold Matrix Module Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Private summation and product helpers -/

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_def]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
  ring

private lemma prod_fin10 (f : Fin 10 → ℝ) :
    ∏ j : Fin 10, f j =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  rw [Fin.prod_univ_def]
  change f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * (f 8 * (f 9 * 1))))))))) = _
  ring

/-! ### Dimension matrix `A`, kernel basis `E`, and candidate dimensionless groups (§5.1) -/

section StockDimensionAndBasis

/-- Dimension matrix `A ∈ ℝ^{3 × 10}` for `(PPS, EPS, BPS, DPS, PER, PBR, EY, ROE, DY, PR)` in
fundamental dimensions `(C, S, T)` (Eqs. 58–60). -/
@[expose] def stockA : Matrix (Fin 3) (Fin 10) ℝ :=
  Matrix.of
    ![![1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
      ![-1, -1, -1, -1, 0, 0, 0, 0, 0, 0],
      ![0, -1, 0, -1, 1, 0, -1, -1, -1, 0]]

/-- `stockA` has rank `2`: row 1 equals `-row 0` and columns `(0, 4)` in rows `(0, 2)` form `I₂`
(Eq. 60). -/
theorem stockA_rank : stockA.rank = 2 := by
  refine le_antisymm ?_ ?_
  · let L : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1]]
    let R : Matrix (Fin 2) (Fin 10) ℝ :=
      Matrix.of ![![1, 1, 1, 1, 0, 0, 0, 0, 0, 0], ![0, -1, 0, -1, 1, 0, -1, -1, -1, 0]]
    refine (Matrix.rank_le_iff_exists_eq_mul stockA 2).2 ⟨L, R, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stockA, L, R, Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
      ⟨⟨![0, 2], by decide⟩, ⟨![0, 4], by decide⟩, ?_⟩
    rw [Matrix.det_fin_two]
    simp [stockA]

/-- Unconstrained number of candidate dimensionless groups `d = 10 - rank A = 8` (Eq. 61). -/
theorem dimlessCount_stockA : dimlessCount stockA = 8 := by
  rw [dimlessCount_eq, stockA_rank]

/-- Explicit kernel basis matrix `E = [e₁, …, e₈] ∈ ℝ^{10 × 8}` for `ker stockA` (Eq. 62). -/
@[expose] def stockE : Matrix (Fin 10) (Fin 8) ℝ :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0],
      ![-1, -1, -1, 0, 0, 0, 0, 0],
      ![-1, 0, -1, 1, 1, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1]]

/-- Verification that `stockE` is a valid kernel basis matrix of `stockA`. -/
theorem stockE_isKernelBasisMatrix : IsKernelBasisMatrix stockA stockE := by
  refine ⟨dimlessCount_stockA.symm, ?_, ?_⟩
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [stockA, stockE, Matrix.mul_apply, sum_fin10]
  · rw [← Matrix.rank_transpose]
    have hli : LinearIndependent ℝ stockEᵀ.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      fin_cases k <;> first
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 0
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 1
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 2
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 6
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 7
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 8
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 5
        | simpa [stockE, Fin.sum_univ_eight] using congrFun hc 9
    exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 8)

private lemma piVec_stockE_eval (x : Fin 10 → ℝ) (k : Fin 8) :
    piVec stockE x k =
      x 0 ^ stockE 0 k * x 1 ^ stockE 1 k * x 2 ^ stockE 2 k * x 3 ^ stockE 3 k *
        x 4 ^ stockE 4 k * x 5 ^ stockE 5 k * x 6 ^ stockE 6 k * x 7 ^ stockE 7 k *
        x 8 ^ stockE 8 k * x 9 ^ stockE 9 k := by
  rw [piVec_apply, monomial_def, prod_fin10]; rfl

/-- `π₁ = PPS / (DPS · PER)` (Eq. 63). -/
theorem piVec_stockE_0 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockE x 0 = x 0 / (x 3 * x 4) := by
  rw [piVec_stockE_eval]
  simp only [stockE, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.rpow_zero, Real.rpow_one, mul_one,
    Real.rpow_neg (hx 3).le, Real.rpow_neg (hx 4).le]
  ring

/-- `π₂ = EPS / DPS` (Eq. 63). -/
theorem piVec_stockE_1 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockE x 1 = x 1 / x 3 := by
  rw [piVec_stockE_eval]
  simp only [stockE, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.rpow_zero, Real.rpow_one, mul_one, Real.rpow_neg (hx 3).le]
  ring

/-- `π₃ = BPS / (DPS · PER)` (Eq. 63). -/
theorem piVec_stockE_2 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockE x 2 = x 2 / (x 3 * x 4) := by
  rw [piVec_stockE_eval]
  simp only [stockE, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.rpow_zero, Real.rpow_one, mul_one,
    Real.rpow_neg (hx 3).le, Real.rpow_neg (hx 4).le]
  ring

/-- `π₄ = PER · EY` (Eq. 63). -/
theorem piVec_stockE_3 (x : Fin 10 → ℝ) : piVec stockE x 3 = x 4 * x 6 := by
  rw [piVec_stockE_eval]; simp [stockE]

/-- `π₅ = PER · ROE` (Eq. 63). -/
theorem piVec_stockE_4 (x : Fin 10 → ℝ) : piVec stockE x 4 = x 4 * x 7 := by
  rw [piVec_stockE_eval]; simp [stockE]

/-- `π₆ = PER · DY` (Eq. 63). -/
theorem piVec_stockE_5 (x : Fin 10 → ℝ) : piVec stockE x 5 = x 4 * x 8 := by
  rw [piVec_stockE_eval]; simp [stockE]

/-- `π₇ = PBR` (Eq. 63). -/
theorem piVec_stockE_6 (x : Fin 10 → ℝ) : piVec stockE x 6 = x 5 := by
  rw [piVec_stockE_eval]; simp [stockE]

/-- `π₈ = PR` (Eq. 63). -/
theorem piVec_stockE_7 (x : Fin 10 → ℝ) : piVec stockE x 7 = x 9 := by
  rw [piVec_stockE_eval]; simp [stockE]

end StockDimensionAndBasis

/-! ### Defining constraints, Jacobian, manifold structure, and `d_eff = 2` (§5.2) -/

section StockConstraint

/-- Logarithmic form of the six stock-market indicator definitions (Eq. 65). -/
@[expose] noncomputable def stockPsi (y : EuclideanSpace ℝ (Fin 10)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![y 4 - y 0 + y 1, y 5 - y 0 + y 2, y 6 - y 1 + y 0,
    y 7 - y 1 + y 2, y 8 - y 3 + y 0, y 9 - y 3 + y 1]

@[simp]
theorem stockPsi_apply (y : EuclideanSpace ℝ (Fin 10)) : stockPsi y =
    WithLp.toLp 2 ![y 4 - y 0 + y 1, y 5 - y 0 + y 2, y 6 - y 1 + y 0,
      y 7 - y 1 + y 2, y 8 - y 3 + y 0, y 9 - y 3 + y 1] := rfl

/-- Physical constraint map in logarithmic differences representing the six indicator definitions
`PER = PPS/EPS`, `PBR = PPS/BPS`, `EY = EPS/PPS`, `ROE = EPS/BPS`, `DY = DPS/PPS`, and
`PR = DPS/EPS` (Eq. 64). -/
@[expose] noncomputable def stockPhi (x : Fin 10 → ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![Real.log (x 4) - Real.log (x 0 / x 1), Real.log (x 5) - Real.log (x 0 / x 2),
      Real.log (x 6) - Real.log (x 1 / x 0), Real.log (x 7) - Real.log (x 1 / x 2),
      Real.log (x 8) - Real.log (x 3 / x 0), Real.log (x 9) - Real.log (x 3 / x 1)]

@[simp]
theorem stockPhi_apply (x : Fin 10 → ℝ) : stockPhi x =
    WithLp.toLp 2
      ![Real.log (x 4) - Real.log (x 0 / x 1), Real.log (x 5) - Real.log (x 0 / x 2),
        Real.log (x 6) - Real.log (x 1 / x 0), Real.log (x 7) - Real.log (x 1 / x 2),
        Real.log (x 8) - Real.log (x 3 / x 0), Real.log (x 9) - Real.log (x 3 / x 1)] := rfl

/-- Agreement `stockPhi x = stockPsi (logVec x)` on positive vectors `ℝ_{>0}^{10}` (Eqs. 64–65). -/
theorem stockPhi_eq_stockPsi_logVec {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    stockPhi x = stockPsi (logVec x) := by
  ext i
  fin_cases i <;> simp [stockPhi_apply, stockPsi_apply, Real.log_div, (hx _).ne'] <;> ring

/-- Equivalence `stockPhi x = 0` with the six defining stock-market equations on `ℝ_{>0}^{10}`
(Eq. 64). -/
theorem stockPhi_eq_zero_iff {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    stockPhi x = 0 ↔
      x 4 = x 0 / x 1 ∧ x 5 = x 0 / x 2 ∧ x 6 = x 1 / x 0 ∧
      x 7 = x 1 / x 2 ∧ x 8 = x 3 / x 0 ∧ x 9 = x 3 / x 1 := by
  have hlog (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      Real.log a - Real.log (b / c) = 0 ↔ a = b / c := by
    rw [sub_eq_zero, Real.log_injOn_pos.eq_iff ha (div_pos hb hc)]
  constructor
  · intro h
    have hc (i : Fin 6) : stockPhi x i = 0 := congrArg (fun v ↦ v i) h
    exact
      ⟨(hlog _ _ _ (hx 4) (hx 0) (hx 1)).1 (hc 0), (hlog _ _ _ (hx 5) (hx 0) (hx 2)).1 (hc 1),
       (hlog _ _ _ (hx 6) (hx 1) (hx 0)).1 (hc 2), (hlog _ _ _ (hx 7) (hx 1) (hx 2)).1 (hc 3),
       (hlog _ _ _ (hx 8) (hx 3) (hx 0)).1 (hc 4), (hlog _ _ _ (hx 9) (hx 3) (hx 1)).1 (hc 5)⟩
  · rintro ⟨h4, h5, h6, h7, h8, h9⟩
    ext i
    fin_cases i <;> simp [stockPhi_apply, h4, h5, h6, h7, h8, h9]

/-- Constant Jacobian matrix `J ∈ ℝ^{6 × 10}` of `stockPsi` (Eq. 66). -/
@[expose] def stockJ : Matrix (Fin 6) (Fin 10) ℝ :=
  Matrix.of
    ![![-1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
      ![-1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
      ![1, -1, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, -1, 1, 0, 0, 0, 0, 1, 0, 0],
      ![1, 0, 0, -1, 0, 0, 0, 0, 1, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 1]]

private lemma stockPsi_eq_toEuclideanLin :
    stockPsi = ⇑(Matrix.toEuclideanLin stockJ).toContinuousLinearMap := by
  ext y i
  change stockPsi y i = (stockJ *ᵥ WithLp.ofLp y) i
  rw [Matrix.mulVec, dotProduct, sum_fin10]
  fin_cases i <;> simp [stockPsi, stockJ, Matrix.of_apply] <;> ring

/-- Smoothness of `stockPsi` as a linear map on `EuclideanSpace ℝ (Fin 10)`. -/
theorem contDiff_stockPsi : ContDiff ℝ ω stockPsi := by
  rw [stockPsi_eq_toEuclideanLin]
  exact ContinuousLinearMap.contDiff _

/-- `jacobianMatrix stockPsi y = stockJ` everywhere on `EuclideanSpace ℝ (Fin 10)` (Eq. 66). -/
theorem jacobianMatrix_stockPsi (y : EuclideanSpace ℝ (Fin 10)) :
    jacobianMatrix stockPsi y = stockJ := by
  have hfderiv :
      fderiv ℝ stockPsi y = (Matrix.toEuclideanLin stockJ).toContinuousLinearMap := by
    rw [stockPsi_eq_toEuclideanLin]
    exact (Matrix.toEuclideanLin stockJ).toContinuousLinearMap.hasFDerivAt.fderiv
  ext i j
  rw [jacobianMatrix_apply, hfderiv]
  change (stockJ *ᵥ Pi.single j (1 : ℝ)) i = stockJ i j
  simp [Matrix.mulVec_single]

/-- `rank stockJ = 6` (Eq. 66). -/
theorem stockJ_rank : stockJ.rank = 6 := by
  have hli : LinearIndependent ℝ stockJ.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [stockJ, Fin.sum_univ_six] using congrFun hc 4
    · simpa [stockJ, Fin.sum_univ_six] using congrFun hc 5
    · simpa [stockJ, Fin.sum_univ_six] using congrFun hc 6
    · simpa [stockJ, Fin.sum_univ_six] using congrFun hc 7
    · simpa [stockJ, Fin.sum_univ_six] using congrFun hc 8
    · simpa [stockJ, Fin.sum_univ_six] using congrFun hc 9
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 6)

/-- Scale invariance `J Aᵀ = 0` for the stock-market indicator definitions (§5.2). -/
theorem stockJ_scaleInvariant : IsScaleInvariantJacobian stockA stockJ := by
  rw [isScaleInvariantJacobian_iff_mul_transpose_eq_zero]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [stockJ, stockA, Matrix.mul_apply, sum_fin10]

/-- Effective dimensionless count `d_eff = 10 - rank A - rank J = 2` (Eq. 70). -/
theorem stock_effectiveDimlessCount : effectiveDimlessCount stockJ stockE = 2 := by
  rw [effectiveDimlessCount_eq_sub_ranks_of_scaleInvariant stockE_isKernelBasisMatrix
    stockJ_scaleInvariant, stockA_rank, stockJ_rank]

/-- The constraint manifold `stockPsi⁻¹(0)` is a `4`-dimensional locally flat `C^ω` embedded
submanifold of `EuclideanSpace ℝ (Fin 10)` (Eq. 65). -/
theorem constraintManifold_stockPsi_isEmbeddedSubmanifold :
    ∃ C : ChartedSpace (Fin 4 → ℝ) ↥(constraintManifold stockPsi Set.univ),
      let _inst := C
      IsManifold 𝓘(ℝ, Fin 4 → ℝ) ω ↥(constraintManifold stockPsi Set.univ) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 10)) ω
        (Subtype.val : ↥(constraintManifold stockPsi Set.univ) → EuclideanSpace ℝ (Fin 10)) ∧
      TauCeti.IsLocallyFlat (Fin 4 → ℝ) (Fin 6 → ℝ)
        (Subtype.val :
          ↥(constraintManifold stockPsi Set.univ) → EuclideanSpace ℝ (Fin 10)) := by
  have h4 : 10 - 6 = 4 := rfl
  rw [← h4]
  refine constraintManifold_isEmbeddedSubmanifold (n := 10) (l := 6) (k := 6) le_top
    contDiff_stockPsi.contDiffOn
    fun y _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, Subset.rfl, fun z _ ↦ ?_⟩
  rw [jacobianMatrix_stockPsi, stockJ_rank]

/-- At every point `y ∈ stockPsi⁻¹(0)`, the tangent space equals `ker stockJ` (Eqs. 65–66). -/
theorem constraintManifold_stockPsi_tangentSubspace (y : EuclideanSpace ℝ (Fin 10))
    (hy : y ∈ constraintManifold stockPsi Set.univ) :
    Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 10))
        (constraintManifold stockPsi Set.univ) y) =
      LinearMap.ker (Matrix.toEuclideanLin stockJ) := by
  rw [← jacobianMatrix_stockPsi y]
  exact constraintManifold_tangentSubspace (n := 10) (l := 6) (k := 6) le_top
    contDiff_stockPsi.contDiffOn
    (fun z _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, Subset.rfl, fun w _ ↦ by
      rw [jacobianMatrix_stockPsi, stockJ_rank]⟩)
    hy

end StockConstraint

/-! ### Reduced constraint matrix `C`, `π`-relations, and accounting identities (§5.2) -/

section StockReduction

/-- Explicit reduced constraint matrix `C ∈ ℝ^{6 × 8}` for the stock-market system (Eq. 67). -/
@[expose] def stockC : Matrix (Fin 6) (Fin 8) ℝ :=
  Matrix.of
    ![![-1, 1, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 1, 0, 0, 0, 1, 0],
      ![1, -1, 0, 1, 0, 0, 0, 0],
      ![0, -1, 1, 0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 1]]

/-- Factorization `C Eᵀ = J` for `stockC`, `stockE`, `stockJ` (Eqs. 40, 67). -/
theorem stockC_mul_transpose : stockC * stockEᵀ = stockJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stockC, stockE, stockJ, Matrix.mul_apply, Fin.sum_univ_eight]

/-- Identification `reducedConstraintMatrix stockJ stockE = stockC` via uniqueness (Eq. 67). -/
theorem reducedConstraintMatrix_stock : reducedConstraintMatrix stockJ stockE = stockC :=
  (eq_reducedConstraintMatrix_of_mul_transpose_eq stockE_isKernelBasisMatrix
    stockC_mul_transpose).symm

/-- `rank stockC = 6` (Eq. 67). -/
theorem stockC_rank : stockC.rank = 6 := by
  rw [← reducedConstraintMatrix_stock,
    rank_reducedConstraintMatrix stockE_isKernelBasisMatrix stockJ_scaleInvariant, stockJ_rank]

private lemma stockC_mulVec_eq_iff (u v : Fin 8 → ℝ) :
    stockC *ᵥ u = stockC *ᵥ v ↔
      u 3 = v 3 ∧ u 4 - u 6 = v 4 - v 6 ∧ u 5 - u 7 = v 5 - v 7 ∧
      u 0 + u 7 = v 0 + v 7 ∧ u 1 + u 7 = v 1 + v 7 ∧ u 2 + u 6 + u 7 = v 2 + v 6 + v 7 := by
  have hrow (w : Fin 8 → ℝ) :
      (stockC *ᵥ w) 0 = -w 0 + w 1 ∧ (stockC *ᵥ w) 1 = -w 0 + w 2 + w 6 ∧
      (stockC *ᵥ w) 2 = w 0 - w 1 + w 3 ∧ (stockC *ᵥ w) 3 = -w 1 + w 2 + w 4 ∧
      (stockC *ᵥ w) 4 = w 0 + w 5 ∧ (stockC *ᵥ w) 5 = w 1 + w 7 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stockC, sub_eq_add_neg]
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu5⟩ := hrow u
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩ := hrow v
  constructor
  · intro h
    have hc (i : Fin 6) : (stockC *ᵥ u) i = (stockC *ᵥ v) i := congrFun h i
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    have h3 := hc 3; have h4 := hc 4; have h5 := hc 5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h3, h46, h57, h07, h17, h267⟩
    ext i
    fin_cases i <;>
      first
      | (change (stockC *ᵥ u) 0 = (stockC *ᵥ v) 0; linarith)
      | (change (stockC *ᵥ u) 1 = (stockC *ᵥ v) 1; linarith)
      | (change (stockC *ᵥ u) 2 = (stockC *ᵥ v) 2; linarith)
      | (change (stockC *ᵥ u) 3 = (stockC *ᵥ v) 3; linarith)
      | (change (stockC *ᵥ u) 4 = (stockC *ᵥ v) 4; linarith)
      | (change (stockC *ᵥ u) 5 = (stockC *ᵥ v) 5; linarith)

/-- Linearized constraint equivalence `C v = 0` in 0-indexed `π`-coordinates (Eqs. 67–68). -/
theorem stockC_mulVec_eq_zero_iff (v : Fin 8 → ℝ) :
    stockC *ᵥ v = 0 ↔
      v 3 = 0 ∧ v 4 - v 6 = 0 ∧ v 5 - v 7 = 0 ∧
      v 0 + v 7 = 0 ∧ v 1 + v 7 = 0 ∧ v 2 + v 6 + v 7 = 0 := by
  simpa only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero, add_zero] using
    stockC_mulVec_eq_iff v 0

private lemma log_eq_zero_of_pos {a : ℝ} (ha : 0 < a) : Real.log a = 0 ↔ a = 1 := by
  rw [← Real.log_one, Real.log_injOn_pos.eq_iff ha one_pos]

/-- On positive variables, `stockPsi (ln x) = 0` holds iff the six reduced dimensionless
relations of Eq. (68) hold with constant `1`: `π₄ = 1`, `π₅ / π₇ = 1`, `π₆ / π₈ = 1`,
`π₁ · π₈ = 1`, `π₂ · π₈ = 1`, `π₃ · π₇ · π₈ = 1`. -/
theorem stock_pi_relations_of_constraint {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    stockPsi (logVec x) = 0 ↔
      piVec stockE x 3 = 1 ∧
      piVec stockE x 4 / piVec stockE x 6 = 1 ∧
      piVec stockE x 5 / piVec stockE x 7 = 1 ∧
      piVec stockE x 0 * piVec stockE x 7 = 1 ∧
      piVec stockE x 1 * piVec stockE x 7 = 1 ∧
      piVec stockE x 2 * piVec stockE x 6 * piVec stockE x 7 = 1 := by
  have hCpi : stockC *ᵥ WithLp.ofLp (logVec (piVec stockE x)) =
      WithLp.ofLp (stockPsi (logVec x)) := by
    calc stockC *ᵥ WithLp.ofLp (logVec (piVec stockE x))
        = stockC *ᵥ (stockEᵀ *ᵥ WithLp.ofLp (logVec x)) := by rw [logVec_piVec stockE hx]; rfl
      _ = stockJ *ᵥ WithLp.ofLp (logVec x) := by rw [Matrix.mulVec_mulVec, stockC_mul_transpose]
      _ = WithLp.ofLp (stockPsi (logVec x)) := by rw [stockPsi_eq_toEuclideanLin]; rfl
  have hpsi_iff : stockPsi (logVec x) = 0 ↔
      stockC *ᵥ WithLp.ofLp (logVec (piVec stockE x)) = 0 := by
    rw [hCpi]
    exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ (WithLp.equiv 2 (Fin 6 → ℝ)).injective h⟩
  rw [hpsi_iff, stockC_mulVec_eq_zero_iff]
  have hp := isPosVec_piVec stockE hx
  simp only [logVec_apply]
  rw [← Real.log_div (hp 4).ne' (hp 6).ne', ← Real.log_div (hp 5).ne' (hp 7).ne',
    ← Real.log_mul (hp 0).ne' (hp 7).ne', ← Real.log_mul (hp 1).ne' (hp 7).ne',
    ← Real.log_mul (hp 2).ne' (hp 6).ne',
    ← Real.log_mul (mul_pos (hp 2) (hp 6)).ne' (hp 7).ne',
    log_eq_zero_of_pos (hp 3), log_eq_zero_of_pos (div_pos (hp 4) (hp 6)),
    log_eq_zero_of_pos (div_pos (hp 5) (hp 7)), log_eq_zero_of_pos (mul_pos (hp 0) (hp 7)),
    log_eq_zero_of_pos (mul_pos (hp 1) (hp 7)),
    log_eq_zero_of_pos (mul_pos (mul_pos (hp 2) (hp 6)) (hp 7))]

/-- Along any differentiable curve `x : ℝ → Fin 10 → ℝ` on `[a, b]` lying in `ℝ_{>0}^{10}` and on
a constant level `stockPsi (ln x(s)) = c₀`, all six reduced combinations of Eq. (68) are constant
between `a` and `b`. -/
theorem stock_pi_relations_const_on_Icc {a b : ℝ} (hab : a ≤ b) {x : ℝ → Fin 10 → ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 6)}
    (hx_pos : ∀ s ∈ Set.Icc a b, IsPosVec (x s))
    (hx_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ x s)
    (hcurve : ∀ s ∈ Set.Icc a b, stockPsi (logVec (x s)) = c₀) :
    piVec stockE (x b) 3 = piVec stockE (x a) 3 ∧
    piVec stockE (x b) 4 / piVec stockE (x b) 6 =
      piVec stockE (x a) 4 / piVec stockE (x a) 6 ∧
    piVec stockE (x b) 5 / piVec stockE (x b) 7 =
      piVec stockE (x a) 5 / piVec stockE (x a) 7 ∧
    piVec stockE (x b) 0 * piVec stockE (x b) 7 =
      piVec stockE (x a) 0 * piVec stockE (x a) 7 ∧
    piVec stockE (x b) 1 * piVec stockE (x b) 7 =
      piVec stockE (x a) 1 * piVec stockE (x a) 7 ∧
    piVec stockE (x b) 2 * piVec stockE (x b) 6 * piVec stockE (x b) 7 =
      piVec stockE (x a) 2 * piVec stockE (x a) 6 * piVec stockE (x a) 7 := by
  have hC := reducedConstraintMatrix_mulVec_logVec_piVec_const_on_Icc stockE_isKernelBasisMatrix
    hab hx_pos hx_diff (fun s _ ↦ contDiff_stockPsi.differentiable (by simp) _)
    (fun s _ ↦ by rw [jacobianMatrix_stockPsi]; exact stockJ_scaleInvariant)
    (fun s _ ↦ by rw [jacobianMatrix_stockPsi, reducedConstraintMatrix_stock]) hcurve
  rw [stockC_mulVec_eq_iff] at hC
  obtain ⟨h3, h46, h57, h07, h17, h267⟩ := hC
  have ha := isPosVec_piVec stockE (hx_pos a (left_mem_Icc.2 hab))
  have hb := isPosVec_piVec stockE (hx_pos b (right_mem_Icc.2 hab))
  refine ⟨Real.log_injOn_pos (hb 3) (ha 3) h3,
    Real.log_injOn_pos (div_pos (hb 4) (hb 6)) (div_pos (ha 4) (ha 6))
      (by simpa only [Real.log_div (hb 4).ne' (hb 6).ne', Real.log_div (ha 4).ne' (ha 6).ne']),
    Real.log_injOn_pos (div_pos (hb 5) (hb 7)) (div_pos (ha 5) (ha 7))
      (by simpa only [Real.log_div (hb 5).ne' (hb 7).ne', Real.log_div (ha 5).ne' (ha 7).ne']),
    Real.log_injOn_pos (mul_pos (hb 0) (hb 7)) (mul_pos (ha 0) (ha 7))
      (by simpa only [Real.log_mul (hb 0).ne' (hb 7).ne', Real.log_mul (ha 0).ne' (ha 7).ne']),
    Real.log_injOn_pos (mul_pos (hb 1) (hb 7)) (mul_pos (ha 1) (ha 7))
      (by simpa only [Real.log_mul (hb 1).ne' (hb 7).ne', Real.log_mul (ha 1).ne' (ha 7).ne']),
    Real.log_injOn_pos (mul_pos (mul_pos (hb 2) (hb 6)) (hb 7))
      (mul_pos (mul_pos (ha 2) (ha 6)) (ha 7))
      (by simpa only [Real.log_mul (mul_pos (hb 2) (hb 6)).ne' (hb 7).ne',
        Real.log_mul (hb 2).ne' (hb 6).ne', Real.log_mul (mul_pos (ha 2) (ha 6)).ne' (ha 7).ne',
        Real.log_mul (ha 2).ne' (ha 6).ne'])⟩

/-- The accounting identities `EY = 1 / PER`, `ROE = PBR / PER`, and `DY = PR / PER` derived
directly from the first three reduced relations of `stockC` (Eq. 69). -/
theorem stock_accounting_identities {x : Fin 10 → ℝ} (hx : IsPosVec x)
    (hphi : stockPhi x = 0) :
    x 6 = 1 / x 4 ∧ x 7 = x 5 / x 4 ∧ x 8 = x 9 / x 4 := by
  have hpsi : stockPsi (logVec x) = 0 := by rwa [← stockPhi_eq_stockPsi_logVec hx]
  obtain ⟨hr3, hr46, hr57, _⟩ := (stock_pi_relations_of_constraint hx).1 hpsi
  rw [piVec_stockE_3 x] at hr3
  rw [piVec_stockE_4 x, piVec_stockE_6 x] at hr46
  rw [piVec_stockE_5 x, piVec_stockE_7 x] at hr57
  refine ⟨(eq_div_iff (hx 4).ne').2 (by linarith), ?_, ?_⟩
  · rw [div_eq_one_iff_eq (hx 5).ne'] at hr46; exact (eq_div_iff (hx 4).ne').2 (by linarith)
  · rw [div_eq_one_iff_eq (hx 9).ne'] at hr57; exact (eq_div_iff (hx 4).ne').2 (by linarith)

end StockReduction

/-! ### Reduced stock-market law `F(PBR, PR) = 0`, `PBR = f(PR)`, and witness (§§5.2–5.3) -/

section StockLaw

private lemma piVec_stockE_eq_of_constraint {x : Fin 10 → ℝ} (hx : IsPosVec x)
    (hphi : stockPhi x = 0) :
    piVec stockE x = ![(x 9)⁻¹, (x 9)⁻¹, (x 5 * x 9)⁻¹, 1, x 5, x 9, x 5, x 9] := by
  have hpsi : stockPsi (logVec x) = 0 := by rwa [← stockPhi_eq_stockPsi_logVec hx]
  obtain ⟨hr3, hr46, hr57, hr07, hr17, hr267⟩ := (stock_pi_relations_of_constraint hx).1 hpsi
  have hp6 := piVec_stockE_6 x
  have hp7 := piVec_stockE_7 x
  ext k
  fin_cases k
  · rw [hp7] at hr07; exact eq_inv_of_mul_eq_one_left hr07
  · rw [hp7] at hr17; exact eq_inv_of_mul_eq_one_left hr17
  · rw [hp6, hp7, mul_assoc] at hr267; exact eq_inv_of_mul_eq_one_left hr267
  · exact hr3
  · rw [hp6, div_eq_one_iff_eq (hx 5).ne'] at hr46; exact hr46
  · rw [hp7, div_eq_one_iff_eq (hx 9).ne'] at hr57; exact hr57
  · exact hp6
  · exact hp7

/-- **Constrained Buckingham reduction for stock-market indicators (Eq. 71)**: any scaling-invariant
law `G : (Fin 10 → ℝ) → β` on `ℝ_{>0}^{10}` reduces under the six defining constraints to a
function `F(PBR, PR)` of `PBR = x 5` and `PR = x 9` alone. -/
theorem stock_buckingham_relation {β : Type*} (G : (Fin 10 → ℝ) → β)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 10 → ℝ), IsPosVec x →
      G (scaleQuantities stockA lam x) = G x) :
    ∃ F : ℝ → ℝ → β,
      (∀ x : Fin 10 → ℝ, IsPosVec x → stockPhi x = 0 → G x = F (x 5) (x 9)) ∧
      (∀ pbr pr : ℝ,
        F pbr pr = G (piLift stockE ![pr⁻¹, pr⁻¹, (pbr * pr)⁻¹, 1, pbr, pr, pbr, pr])) := by
  refine ⟨fun pbr pr ↦
    G (piLift stockE ![pr⁻¹, pr⁻¹, (pbr * pr)⁻¹, 1, pbr, pr, pbr, pr]), ?_, fun _ _ ↦ rfl⟩
  intro x hx hphi
  obtain ⟨F0, hF0x, hF0p⟩ := buckingham_pi_theorem stockE_isKernelBasisMatrix G hinv
  rw [hF0x x hx, hF0p (piVec stockE x) (isPosVec_piVec stockE hx),
    piVec_stockE_eq_of_constraint hx hphi]

/-- **Constrained zero-set Buckingham reduction for stock-market indicators (Eq. 71)**: any
relation `G(x) = 0` whose zero set is scaling-invariant reduces under the defining constraints to
`F(PBR, PR) = 0`. -/
theorem stock_buckingham_relation_zero (G : (Fin 10 → ℝ) → ℝ)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 10 → ℝ), IsPosVec x →
      (G (scaleQuantities stockA lam x) = 0 ↔ G x = 0)) :
    ∃ F : ℝ → ℝ → ℝ,
      (∀ x : Fin 10 → ℝ, IsPosVec x → stockPhi x = 0 → (G x = 0 ↔ F (x 5) (x 9) = 0)) ∧
      (∀ pbr pr : ℝ,
        F pbr pr = G (piLift stockE ![pr⁻¹, pr⁻¹, (pbr * pr)⁻¹, 1, pbr, pr, pbr, pr])) := by
  refine ⟨fun pbr pr ↦
    G (piLift stockE ![pr⁻¹, pr⁻¹, (pbr * pr)⁻¹, 1, pbr, pr, pbr, pr]), ?_, fun _ _ ↦ rfl⟩
  intro x hx hphi
  obtain ⟨F0, hF0x, hF0p⟩ := buckingham_pi_relation stockE_isKernelBasisMatrix G hinv
  rw [hF0x x hx, hF0p (piVec stockE x) (isPosVec_piVec stockE hx),
    piVec_stockE_eq_of_constraint hx hphi]

/-- Applying `exists_local_reduced_law` to the stock-market system yields a local `C^r` law in
`d_eff = 2` dimensionless coordinates around any positive constrained firm state (Eq. 71). -/
theorem stock_law_local_contDiffOn {E_cod : Type*}
    [NormedAddCommGroup E_cod] [NormedSpace ℝ E_cod] {r : ℕ∞ω} (hr : 1 ≤ r)
    {x₀ : Fin 10 → ℝ} (hx₀ : IsPosVec x₀) (hphi₀ : stockPhi x₀ = 0)
    {G : (Fin 10 → ℝ) → E_cod} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hGinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 10 → ℝ), IsPosVec x →
      G (scaleQuantities stockA lam x) = G x) :
    let J₀ := jacobianMatrix stockPsi (logVec x₀)
    ∃ (freeIdx : Fin (effectiveDimlessCount J₀ stockE) → Fin 8)
      (V_x : Set (Fin 10 → ℝ)) (W_pos : Set (Fin (effectiveDimlessCount J₀ stockE) → ℝ))
      (F_eff : (Fin (effectiveDimlessCount J₀ stockE) → ℝ) → E_cod),
      Function.Injective freeIdx ∧
      IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ Set.univ) ∧
      IsOpen W_pos ∧ (fun i ↦ piVec stockE x₀ (freeIdx i)) ∈ W_pos ∧
      ContDiffOn ℝ r F_eff W_pos ∧
      (∀ x ∈ V_x, stockPsi (logVec x) = 0 →
        G x = F_eff (fun i ↦ piVec stockE x (freeIdx i))) := by
  refine exists_local_reduced_law hr stockE_isKernelBasisMatrix isOpen_univ
    (contDiff_stockPsi.of_le le_top).contDiffOn (fun z _ ↦ by
      rw [jacobianMatrix_stockPsi]; exact stockJ_scaleInvariant) hx₀ (Set.mem_univ _) ?_ ?_ hG hGinv
  · rw [← stockPhi_eq_stockPsi_logVec hx₀]; exact hphi₀
  · rw [jacobianMatrix_stockPsi, stockJ_rank]

/-- **Local explicit stock-market law `PBR = f(PR)` (Eq. 78)**: if a `C^r` (`1 ≤ r`)
scaling-invariant relation `G(x) = 0` holds at a positive constrained firm state `x₀` with
nonvanishing partial sensitivity `∂_PBR ≠ 0`, then in a neighborhood of `x₀` on the constraint
locus, `G(x) = 0 ↔ PBR(x) = f(PR(x))` for a `C^r` function `f`. -/
theorem stock_law_pbr_eq_f_pr_local {r : ℕ∞ω} (hr : 1 ≤ r)
    {x₀ : Fin 10 → ℝ} (hx₀ : IsPosVec x₀) (hphi₀ : stockPhi x₀ = 0)
    {G : (Fin 10 → ℝ) → ℝ} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hGinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 10 → ℝ), IsPosVec x →
      G (scaleQuantities stockA lam x) = G x)
    (hGx₀ : G x₀ = 0)
    (hnondeg : fderiv ℝ (fun p : ℝ × ℝ ↦
      G (piLift stockE ![p.1⁻¹, p.1⁻¹, (p.2 * p.1)⁻¹, 1, p.2, p.1, p.2, p.1]))
      (x₀ 9, x₀ 5) (0, 1) ≠ 0) :
    ∃ (W_pr : Set ℝ) (V_x : Set (Fin 10 → ℝ)) (f : ℝ → ℝ),
      IsOpen W_pr ∧ x₀ 9 ∈ W_pr ∧ ContDiffOn ℝ r f W_pr ∧
      IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x) ∧
      (∀ x ∈ V_x, stockPhi x = 0 → (G x = 0 ↔ x 5 = f (x 9))) := by
  let F2 : ℝ × ℝ → ℝ := fun p ↦
    G (piLift stockE ![p.1⁻¹, p.1⁻¹, (p.2 * p.1)⁻¹, 1, p.2, p.1, p.2, p.1])
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
  have hS : IsOpen S :=
    (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)
  have hp₀S : (x₀ 9, x₀ 5) ∈ S := ⟨hx₀ 9, hx₀ 5⟩
  have hF2_smooth : ContDiffOn ℝ r F2 S := by
    have hmap : ContDiffOn ℝ r
        (fun p : ℝ × ℝ ↦ (![p.1⁻¹, p.1⁻¹, (p.2 * p.1)⁻¹, 1, p.2, p.1, p.2, p.1] : Fin 8 → ℝ))
        S := by
      have hfst : ContDiffOn ℝ r (fun p : ℝ × ℝ ↦ p.1) S :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffOn
      have hsnd : ContDiffOn ℝ r (fun p : ℝ × ℝ ↦ p.2) S :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffOn
      have hinv1 := hfst.inv fun _ hp ↦ hp.1.ne'
      have hinv21 := (hsnd.mul hfst).inv fun _ hp ↦ (mul_pos hp.2 hp.1).ne'
      refine contDiffOn_pi.2 fun k ↦ ?_
      fin_cases k <;> [exact hinv1; exact hinv1; exact hinv21; exact contDiffOn_const;
        exact hsnd; exact hfst; exact hsnd; exact hfst]
    refine (buckingham_pi_theorem_contDiffOn stockE_isKernelBasisMatrix hG hGinv).1.comp hmap
      fun p hp k ↦ ?_
    fin_cases k <;> simp [inv_pos, hp.1, hp.2]
  let d01 : ℝ := fderiv ℝ F2 (x₀ 9, x₀ 5) (0, 1)
  have hd01_ne : d01 ≠ 0 := hnondeg
  let e_inv : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ d01 * v, invFun := fun w ↦ d01⁻¹ * w
      left_inv := fun v ↦ by simp [hd01_ne], right_inv := fun w ↦ by simp [hd01_ne]
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hinr :
      fderiv ℝ F2 (x₀ 9, x₀ 5) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ = (e_inv : ℝ →L[ℝ] ℝ) := by
    ext
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply]
    change fderiv ℝ F2 (x₀ 9, x₀ 5) (0, 1) = d01 * 1; rw [mul_one]
  have hi : (fderiv ℝ F2 (x₀ 9, x₀ 5) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨e_inv, hinr.symm⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  obtain ⟨W_pr, hW_pr_open, hpr₀_W, hf_smooth⟩ :=
    hF2_smooth.exists_isOpen_contDiffOn_implicitFunction hS hp₀S hr0 hi
  let hF2_at := hF2_smooth.contDiffAt (hS.mem_nhds hp₀S)
  let f := hF2_at.implicitFunction hr0 hi
  have hev := hF2_at.eventually_apply_eq_iff_implicitFunction hr0 hi
  obtain ⟨F0, hF0x, hF0p⟩ := stock_buckingham_relation G hGinv
  have hF2_zero : F2 (x₀ 9, x₀ 5) = 0 := by
    change G (piLift stockE _) = 0; rw [← hF0p (x₀ 5) (x₀ 9), ← hF0x x₀ hx₀ hphi₀, hGx₀]
  let pairMap : (Fin 10 → ℝ) → ℝ × ℝ := fun x ↦ (x 9, x 5)
  have hpair_nhds : {x | IsPosVec x} ∩
      (pairMap ⁻¹' {p | F2 p = F2 (x₀ 9, x₀ 5) ↔ f p.1 = p.2}) ∈ 𝓝 x₀ :=
    Filter.inter_mem ((isOpen_isPosVec 10).mem_nhds hx₀)
      (((continuous_apply 9).prodMk (continuous_apply 5)).continuousAt.preimage_mem_nhds hev)
  obtain ⟨V_x, hVx_sub, hVx_open, hx₀_Vx⟩ := mem_nhds_iff.1 hpair_nhds
  refine ⟨W_pr, V_x, f, hW_pr_open, hpr₀_W, hf_smooth, hVx_open, hx₀_Vx,
    fun x hx ↦ (hVx_sub hx).1, fun x hx hphi ↦ ?_⟩
  have hG_F2 : G x = F2 (pairMap x) := by rw [hF0x x (hVx_sub hx).1 hphi, hF0p]
  have hiff : F2 (pairMap x) = F2 (x₀ 9, x₀ 5) ↔ f (pairMap x).1 = (pairMap x).2 := (hVx_sub hx).2
  rw [hG_F2, ← hF2_zero, hiff, eq_comm]

/-- Algebraic log-power-law equivalence `PBR = k · PR^a ↔ ln(PBR) = ln k + a · ln(PR)`
(Eqs. 72–73). -/
theorem stockPowerLaw_iff_log {pbr pr k a : ℝ} (hpbr : 0 < pbr) (hpr : 0 < pr) (hk : 0 < k) :
    pbr = k * pr ^ a ↔ Real.log pbr = Real.log k + a * Real.log pr := by
  have hrhs : 0 < k * pr ^ a := mul_pos hk (Real.rpow_pos_of_pos hpr a)
  rw [← Real.log_injOn_pos.eq_iff hpbr hrhs,
    Real.log_mul hk.ne' (Real.rpow_pos_of_pos hpr a).ne', Real.log_rpow hpr]

/-- Concrete smooth power-law observable `G(x) = PBR - 2 · PR⁻¹` on `(Fin 10 → ℝ)`. -/
@[expose] noncomputable def stockPowerObservable (x : Fin 10 → ℝ) : ℝ :=
  x 5 - 2 * (x 9) ^ (-1 : ℝ)

@[simp]
theorem stockPowerObservable_apply (x : Fin 10 → ℝ) :
    stockPowerObservable x = x 5 - 2 * (x 9) ^ (-1 : ℝ) := rfl

/-- Non-degenerate Section 5 witness combining firm state `x₀` (`PPS = 100, EPS = 5, BPS = 50,
DPS = 2`), zero-locus state `x₁` (`BPS = 20, PBR = 5, ROE = 1/4`), and `stockPowerObservable`
satisfying regularity, scale invariance, nondegenerate `∂_PBR ≠ 0`, and non-constancy. -/
theorem stock_nondegenerate_witness :
    let x₀ : Fin 10 → ℝ := ![100, 5, 50, 2, 20, 2, 1 / 20, 1 / 10, 1 / 50, 2 / 5]
    let x₁ : Fin 10 → ℝ := ![100, 5, 20, 2, 20, 5, 1 / 20, 1 / 4, 1 / 50, 2 / 5]
    IsPosVec x₀ ∧
    (x₀ 4 = x₀ 0 / x₀ 1 ∧ x₀ 5 = x₀ 0 / x₀ 2 ∧ x₀ 6 = x₀ 1 / x₀ 0 ∧
      x₀ 7 = x₀ 1 / x₀ 2 ∧ x₀ 8 = x₀ 3 / x₀ 0 ∧ x₀ 9 = x₀ 3 / x₀ 1) ∧
    stockPhi x₀ = 0 ∧ stockPsi (logVec x₀) = 0 ∧
    IsPosVec x₁ ∧ stockPhi x₁ = 0 ∧ stockPsi (logVec x₁) = 0 ∧
    stockPowerObservable x₁ = 0 ∧ stockPowerObservable x₀ ≠ 0 ∧
    ContDiffOn ℝ ω stockPowerObservable {x | IsPosVec x} ∧
    (∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 10 → ℝ), IsPosVec x →
      stockPowerObservable (scaleQuantities stockA lam x) = stockPowerObservable x) ∧
    fderiv ℝ (fun p : ℝ × ℝ ↦
      stockPowerObservable (piLift stockE ![p.1⁻¹, p.1⁻¹, (p.2 * p.1)⁻¹, 1, p.2, p.1, p.2, p.1]))
      (x₁ 9, x₁ 5) (0, 1) ≠ 0 ∧
    (∀ x : Fin 10 → ℝ, IsPosVec x →
      (stockPowerObservable x = 0 ↔ x 5 = 2 * (x 9) ^ (-1 : ℝ))) := by
  intro x₀ x₁
  have hx₀ : IsPosVec x₀ := fun j ↦ by fin_cases j <;> norm_num [x₀]
  have hx₁ : IsPosVec x₁ := fun j ↦ by fin_cases j <;> norm_num [x₁]
  have hdef₀ : x₀ 4 = x₀ 0 / x₀ 1 ∧ x₀ 5 = x₀ 0 / x₀ 2 ∧ x₀ 6 = x₀ 1 / x₀ 0 ∧
      x₀ 7 = x₀ 1 / x₀ 2 ∧ x₀ 8 = x₀ 3 / x₀ 0 ∧ x₀ 9 = x₀ 3 / x₀ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [x₀]
  have hphi₀ : stockPhi x₀ = 0 := (stockPhi_eq_zero_iff hx₀).2 hdef₀
  have hphi₁ : stockPhi x₁ = 0 :=
    (stockPhi_eq_zero_iff hx₁).2 (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [x₁])
  have hG_smooth : ContDiffOn ℝ ω stockPowerObservable {x | IsPosVec x} := by
    let p5 : (Fin 10 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 5
    let p9 : (Fin 10 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 9
    have hs : ContDiffOn ℝ ω (fun x : Fin 10 → ℝ ↦ x 5 - 2 * (x 9)⁻¹) {x | IsPosVec x} :=
      p5.contDiff.contDiffOn.sub
        (contDiffOn_const.mul (p9.contDiff.contDiffOn.inv fun x hx ↦ (hx 9).ne'))
    exact hs.congr fun x _ ↦ by rw [stockPowerObservable_apply, Real.rpow_neg_one]
  have hG_inv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 10 → ℝ), IsPosVec x →
      stockPowerObservable (scaleQuantities stockA lam x) = stockPowerObservable x := by
    intro lam x hx
    have hpi := piVec_scale_invariant stockE_isKernelBasisMatrix.mul_eq_zero lam hx
    have h5 : scaleQuantities stockA lam x 5 = x 5 := by
      have h6 := congrFun hpi 6
      rwa [piVec_stockE_6 (scaleQuantities stockA lam x), piVec_stockE_6 x] at h6
    have h9 : scaleQuantities stockA lam x 9 = x 9 := by
      have h7 := congrFun hpi 7
      rwa [piVec_stockE_7 (scaleQuantities stockA lam x), piVec_stockE_7 x] at h7
    simp only [stockPowerObservable_apply, h5, h9]
  refine ⟨hx₀, hdef₀, hphi₀, by rwa [← stockPhi_eq_stockPsi_logVec hx₀],
    hx₁, hphi₁, by rwa [← stockPhi_eq_stockPsi_logVec hx₁], ?_, ?_, hG_smooth, hG_inv, ?_, ?_⟩
  · simp [stockPowerObservable_apply, Real.rpow_neg_one, x₁]; norm_num
  · simp [stockPowerObservable_apply, Real.rpow_neg_one, x₀]; norm_num
  · rw [show (x₁ 9, x₁ 5) = ((2 / 5 : ℝ), (5 : ℝ)) by norm_num [x₁]]
    have hS : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)
    have hev : (fun p : ℝ × ℝ ↦ stockPowerObservable
        (piLift stockE ![p.1⁻¹, p.1⁻¹, (p.2 * p.1)⁻¹, 1, p.2, p.1, p.2, p.1])) =ᶠ[𝓝 (2 / 5, 5)]
        fun p : ℝ × ℝ ↦ p.2 - 2 * p.1⁻¹ := by
      filter_upwards [hS.mem_nhds ⟨by norm_num, by norm_num⟩] with p hp
      let q : Fin 8 → ℝ := ![p.1⁻¹, p.1⁻¹, (p.2 * p.1)⁻¹, 1, p.2, p.1, p.2, p.1]
      have hq_pos : IsPosVec q := fun k ↦ by fin_cases k <;> simp [q, inv_pos, hp.1, hp.2]
      have hpi := piVec_piLift_eq_self stockE_isKernelBasisMatrix hq_pos
      have h5 : piLift stockE q 5 = p.2 := by
        rw [← piVec_stockE_6 (piLift stockE q)]; exact congrFun hpi 6
      have h9 : piLift stockE q 9 = p.1 := by
        rw [← piVec_stockE_7 (piLift stockE q)]; exact congrFun hpi 7
      change piLift stockE q 5 - 2 * (piLift stockE q 9) ^ (-1 : ℝ) = p.2 - 2 * p.1⁻¹
      rw [Real.rpow_neg_one, h5, h9]
    have hinv_at := (hasDerivAt_inv (by norm_num : (2 / 5 : ℝ) ≠ 0)).hasFDerivAt.comp (2 / 5, 5)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - 2 * p.1⁻¹) _ (2 / 5, 5) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub (hinv_at.const_mul (2 : ℝ))
    rw [hev.fderiv_eq, hderiv.fderiv]; simp
  · intro x _; rw [stockPowerObservable_apply, sub_eq_zero]

end StockLaw

end Papers.arxiv_2603_21527
