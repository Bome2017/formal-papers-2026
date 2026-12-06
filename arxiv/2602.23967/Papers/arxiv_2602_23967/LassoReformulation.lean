module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongpei Li, Yicheng Huang, Huikang Liu,
   Dongdong Ge, Yinyu Ye, "PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP",
   arXiv:2602.23967, https://arxiv.org/abs/2602.23967v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23967.PrimalQP

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shifted Geometric Mean and Lasso Epigraph QP Reformulation

Shifted geometric mean $\text{SGM}_{10}$ with AM–GM upper bound, the $\ell_1$-regularized Lasso
problem $\min_x \|A x - b\|_2^2 + \lambda \|x\|_1$, its equivalent epigraph quadratic program
$\min_{x, y, t} y^\top y + \lambda \mathbf{1}^\top t$ subject to $y = A x - b$ and $-t \le x \le t$,
and its canonical embedding into `twoSidedQPObj` / `IsTwoSidedQPFeasible` from Section 6 of
Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced Version
of PDHCG for Large-Scale Convex QP* (`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.shiftedGeomMean10`,
  `Papers.arxiv_2602_23967.shiftedGeomMean10_nonneg`,
  `Papers.arxiv_2602_23967.shiftedGeomMean10_const`,
  `Papers.arxiv_2602_23967.shiftedGeomMean10_mono`,
  `Papers.arxiv_2602_23967.shiftedGeomMean10_le_mean`.
- `Papers.arxiv_2602_23967.lassoObj`, `Papers.arxiv_2602_23967.lassoEpigraphObj`,
  `Papers.arxiv_2602_23967.IsLassoEpigraphFeasible`,
  `Papers.arxiv_2602_23967.lassoObj_le_lassoEpigraphObj`,
  `Papers.arxiv_2602_23967.isLassoOpt_iff_exists_lassoEpigraphOpt`,
  `Papers.arxiv_2602_23967.sInf_lassoObj_eq_sInf_lassoEpigraphObj`,
  `Papers.arxiv_2602_23967.lassoQPMatrix`, `Papers.arxiv_2602_23967.posSemidef_lassoQPMatrix`,
  `Papers.arxiv_2602_23967.isLassoEpigraphFeasible_iff_isTwoSidedQPFeasible`,
  `Papers.arxiv_2602_23967.twoSidedQPObj_lassoQP_eq_lassoEpigraphObj`,
  `Papers.arxiv_2602_23967.exists_fin2_lasso_reformulation_witness`.

## Source correspondence

Anchored to `text/exp.tex` (`arXiv:2602.23967v1`, Section 6):

- Section 6.2 Evaluation Metrics, Eq. (20) (lines 23–28): `shiftedGeomMean10`,
  `shiftedGeomMean10_def`, `shiftedGeomMean10_nonneg`, `shiftedGeomMean10_const`,
  `shiftedGeomMean10_mono`, `shiftedGeomMean10_le_mean`.
- Section 6.4 Real-world Large-scale QP Problems, Eqs. (21)–(22)
  (lines 105–122): `lassoObj`, `lassoEpigraphObj`, `IsLassoEpigraphFeasible`,
  `lassoObj_le_lassoEpigraphObj`, `isLassoOpt_iff_exists_lassoEpigraphOpt`,
  `sInf_lassoObj_eq_sInf_lassoEpigraphObj`, `lassoQPMatrix`, `posSemidef_lassoQPMatrix`,
  `lassoQPCost`, `lassoQPConstraint`, `lassoQPVarLo`, `lassoQPVarHi`, `lassoQPConLo`,
  `lassoQPConHi`, `isLassoEpigraphFeasible_iff_isTwoSidedQPFeasible`,
  `twoSidedQPObj_lassoQP_eq_lassoEpigraphObj`, `exists_fin2_lasso_reformulation_witness`.

## Formalization Notes

- In `text/exp.tex:114` (Section 6.4), the prose refers to Eq. (22) as arising "when considering
  its dual form", whereas Eq. (22) is the epigraph QP reformulation of Eq. (21).
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

/-! ### 1. Shifted Geometric Mean $\text{SGM}_{10}$ -/

section ShiftedGeometricMean
variable {ι : Type*} [Fintype ι]

/-- Shifted geometric mean `\text{SGM}_{10}(t) = \exp((1 / |ι|) \sum_i \ln(t_i + 10)) - 10`
(`arXiv:2602.23967v1`, Section 6.2, Eq. (20)). -/
noncomputable def shiftedGeomMean10 (t : ι → ℝ) : ℝ :=
  Real.exp ((∑ i : ι, Real.log (t i + 10)) / (Fintype.card ι : ℝ)) - 10
theorem shiftedGeomMean10_def (t : ι → ℝ) :
    shiftedGeomMean10 t = Real.exp ((∑ i : ι, Real.log (t i + 10)) / (Fintype.card ι : ℝ)) - 10 :=
  by rfl

/-- Constant invariance `shiftedGeomMean10 (fun _ ↦ c) = c` for `-10 < c` and `[Nonempty ι]`. -/
theorem shiftedGeomMean10_const [Nonempty ι] {c : ℝ} (hc : -10 < c) :
    shiftedGeomMean10 (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shiftedGeomMean10_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard, Real.exp_log (by linarith), add_sub_cancel_right]

/-- Monotonicity of `shiftedGeomMean10` for inputs strictly above `-10`. -/
theorem shiftedGeomMean10_mono {t₁ t₂ : ι → ℝ} (ht₁ : ∀ i, -10 < t₁ i) (hle : ∀ i, t₁ i ≤ t₂ i) :
    shiftedGeomMean10 t₁ ≤ shiftedGeomMean10 t₂ := by
  rw [shiftedGeomMean10_def, shiftedGeomMean10_def, sub_le_sub_iff_right]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun i _ ↦ Real.log_le_log (by linarith [ht₁ i]) (by linarith [hle i])

/-- Nonnegativity of `shiftedGeomMean10 t` when every entry satisfies `0 ≤ t i`. -/
theorem shiftedGeomMean10_nonneg [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    0 ≤ shiftedGeomMean10 t := by
  calc (0 : ℝ) = shiftedGeomMean10 (fun _ : ι ↦ 0) :=
        (shiftedGeomMean10_const (by norm_num)).symm
    _ ≤ shiftedGeomMean10 t := shiftedGeomMean10_mono (fun _ ↦ by norm_num) ht

/-- AM–GM upper bound `shiftedGeomMean10 t ≤ (∑ i, t i) / Fintype.card ι` for `∀ i, -10 < t i`. -/
theorem shiftedGeomMean10_le_mean [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, -10 < t i) :
    shiftedGeomMean10 t ≤ (∑ i : ι, t i) / (Fintype.card ι : ℝ) := by
  set nR : ℝ := (Fintype.card ι : ℝ)
  have hnPos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := (∑ i : ι, (t i + 10)) / nR
  have hμPos : 0 < μ := div_pos (Finset.sum_pos (fun i _ ↦ by linarith [ht i]) Finset.univ_nonempty)
    hnPos
  have hlog_le : (∑ i : ι, Real.log (t i + 10)) / nR ≤ Real.log μ := by
    rw [div_le_iff₀ hnPos]
    have hsum : ∑ i : ι, Real.log ((t i + 10) / μ) ≤ 0 := by
      calc ∑ i : ι, Real.log ((t i + 10) / μ)
          ≤ ∑ i : ι, ((t i + 10) / μ - 1) :=
            Finset.sum_le_sum fun i _ ↦
              Real.log_le_sub_one_of_pos (div_pos (by linarith [ht i]) hμPos)
        _ = (∑ i : ι, (t i + 10)) / μ - nR := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one]
        _ = 0 := by
            have hμ_mul : (∑ i : ι, (t i + 10)) = μ * nR := (div_eq_iff hnPos.ne').mp rfl
            rw [hμ_mul, mul_div_cancel_left₀ _ hμPos.ne', sub_self]
    have hlog_div : ∑ i : ι, Real.log ((t i + 10) / μ) =
        (∑ i : ι, Real.log (t i + 10)) - Real.log μ * nR := by
      calc ∑ i : ι, Real.log ((t i + 10) / μ)
          = ∑ i : ι, (Real.log (t i + 10) - Real.log μ) :=
            Finset.sum_congr rfl fun i _ ↦
              Real.log_div (by have := ht i; linarith : t i + 10 ≠ 0) hμPos.ne'
        _ = (∑ i : ι, Real.log (t i + 10)) - Real.log μ * nR := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hexp : Real.exp ((∑ i : ι, Real.log (t i + 10)) / nR) ≤ μ :=
    (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log hμPos)
  have hμ_eq : μ = (∑ i : ι, t i) / nR + 10 := by
    dsimp only [μ]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ (10 : ℝ) hnPos.ne']
  rw [shiftedGeomMean10_def]; linarith

end ShiftedGeometricMean

/-! ### 2. Lasso Problem and Epigraph Convex QP Reformulation -/

section LassoEquivalence
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Unconstrained $\ell_1$-regularized Lasso objective `‖A x - b‖₂² + lam * ∑ j, |x j|`
(`arXiv:2602.23967v1`, Section 6.4, Eq. (21)). -/
noncomputable def lassoObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖eucMulVec A x - b‖ ^ 2 + lam * ∑ j : n, |x j|
theorem lassoObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ n) :
    lassoObj A b lam x = ‖eucMulVec A x - b‖ ^ 2 + lam * ∑ j : n, |x j| := by rfl

/-- Epigraph QP objective `‖y‖₂² + lam * ∑ j, t j` (`arXiv:2602.23967v1`, Section 6.4, Eq. (22)).
-/
noncomputable def lassoEpigraphObj (lam : ℝ) (y : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) :
    ℝ :=
  ‖y‖ ^ 2 + lam * ∑ j : n, t j
theorem lassoEpigraphObj_def (lam : ℝ) (y : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) :
    lassoEpigraphObj lam y t = ‖y‖ ^ 2 + lam * ∑ j : n, t j := by rfl

/-- Epigraph QP feasibility `y = A x - b ∧ ∀ j, -t j ≤ x j ∧ x j ≤ t j`. -/
def IsLassoEpigraphFeasible (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) : Prop :=
  y = eucMulVec A x - b ∧ ∀ j : n, -t j ≤ x j ∧ x j ≤ t j
omit [Fintype m] in
theorem isLassoEpigraphFeasible_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) :
    IsLassoEpigraphFeasible A b x y t =
      (y = eucMulVec A x - b ∧ ∀ j : n, -t j ≤ x j ∧ x j ≤ t j) := by rfl

omit [Fintype m] in
/-- Canonical epigraph lift `(x, A x - b, |x|)` is always `IsLassoEpigraphFeasible`. -/
theorem isLassoEpigraphFeasible_abs (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    IsLassoEpigraphFeasible A b x (eucMulVec A x - b) (WithLp.toLp 2 fun j ↦ |x j|) :=
  ⟨rfl, fun j ↦ ⟨neg_abs_le (x j), le_abs_self (x j)⟩⟩

/-- Exact objective agreement along the canonical epigraph lift `(x, A x - b, |x|)`. -/
theorem lassoEpigraphObj_abs_eq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ n) :
    lassoEpigraphObj lam (eucMulVec A x - b) (WithLp.toLp 2 fun j ↦ |x j|) =
      lassoObj A b lam x := by rfl

/-- Lower-bound domination `lassoObj A b lam x ≤ lassoEpigraphObj lam y t` on epigraph-feasible
triples whenever `0 ≤ lam`. -/
theorem lassoObj_le_lassoEpigraphObj {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {lam : ℝ}
    (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ n} {y : EuclideanSpace ℝ m} {t : EuclideanSpace ℝ n}
    (hFeas : IsLassoEpigraphFeasible A b x y t) :
    lassoObj A b lam x ≤ lassoEpigraphObj lam y t := by
  rw [lassoObj_def, lassoEpigraphObj_def, hFeas.1]
  have habs : ∑ j : n, |x j| ≤ ∑ j : n, t j :=
    Finset.sum_le_sum fun j _ ↦ abs_le.mpr (hFeas.2 j)
  linarith [mul_le_mul_of_nonneg_left habs hlam]

/-- **Lasso ↔ Epigraph QP Global Optimality Equivalence**: for `0 ≤ lam`, `xStar` minimizes
`lassoObj A b lam` if and only if `(xStar, A xStar - b, |xStar|)` minimizes `lassoEpigraphObj lam`
over `IsLassoEpigraphFeasible A b`. -/
theorem isLassoOpt_iff_exists_lassoEpigraphOpt (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) (xStar : EuclideanSpace ℝ n) :
    (∀ x : EuclideanSpace ℝ n, lassoObj A b lam xStar ≤ lassoObj A b lam x) ↔
      let yStar := eucMulVec A xStar - b
      let tStar : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ |xStar j|
      IsLassoEpigraphFeasible A b xStar yStar tStar ∧
        ∀ x y t, IsLassoEpigraphFeasible A b x y t →
          lassoEpigraphObj lam yStar tStar ≤ lassoEpigraphObj lam y t := by
  dsimp only
  refine ⟨fun hopt ↦ ⟨isLassoEpigraphFeasible_abs A b xStar, fun x y t hFeas ↦ ?_⟩,
    fun ⟨_, hEpi⟩ x ↦ ?_⟩
  · rw [lassoEpigraphObj_abs_eq]
    exact (hopt x).trans (lassoObj_le_lassoEpigraphObj hlam hFeas)
  · rw [← lassoEpigraphObj_abs_eq A b lam xStar, ← lassoEpigraphObj_abs_eq A b lam x]
    exact hEpi x _ _ (isLassoEpigraphFeasible_abs A b x)

/-- **Lasso ↔ Epigraph QP Infimum Equality**: for `0 ≤ lam`, the infimum of `lassoObj A b lam`
equals the infimum of `lassoEpigraphObj lam` over `IsLassoEpigraphFeasible A b`. -/
theorem sInf_lassoObj_eq_sInf_lassoEpigraphObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (range (lassoObj A b lam)) =
      sInf {v : ℝ | ∃ x y t, IsLassoEpigraphFeasible A b x y t ∧ lassoEpigraphObj lam y t = v} := by
  have hBdd1 : BddBelow (range (lassoObj A b lam)) := ⟨0, by
    rintro _ ⟨x, rfl⟩; rw [lassoObj_def]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)))⟩
  have hBdd2 : BddBelow
      {v : ℝ | ∃ x y t, IsLassoEpigraphFeasible A b x y t ∧ lassoEpigraphObj lam y t = v} :=
    ⟨0, by
      rintro _ ⟨x, y, t, hFeas, rfl⟩
      exact le_trans (by
        rw [lassoObj_def]
        exact add_nonneg (sq_nonneg _)
          (mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j))))
        (lassoObj_le_lassoEpigraphObj hlam hFeas)⟩
  refine le_antisymm
    (le_csInf ⟨_, ⟨0, eucMulVec A 0 - b, WithLp.toLp 2 fun j ↦ |(0 : EuclideanSpace ℝ n) j|,
      isLassoEpigraphFeasible_abs A b 0, rfl⟩⟩ ?_)
    (le_csInf (range_nonempty _) ?_)
  · rintro _ ⟨x, y, t, hFeas, rfl⟩
    exact (csInf_le hBdd1 ⟨x, rfl⟩).trans (lassoObj_le_lassoEpigraphObj hlam hFeas)
  · rintro _ ⟨x, rfl⟩
    rw [← lassoEpigraphObj_abs_eq A b lam x]
    exact csInf_le hBdd2 ⟨x, eucMulVec A x - b, WithLp.toLp 2 fun j ↦ |x j|,
      isLassoEpigraphFeasible_abs A b x, rfl⟩

end LassoEquivalence

/-! ### 3. Embedding of Lasso Epigraph QP into Two-Sided Convex QP -/

section LassoTwoSidedEmbedding
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Combined variable index `n ⊕ m ⊕ n` representing `(x, y, t)` in the Lasso epigraph QP. -/
abbrev LassoQPVarIdx (m n : Type*) : Type _ := n ⊕ m ⊕ n

/-- Combined constraint index `m ⊕ n ⊕ n` representing `A x - y = b`, `x - t ≤ 0`, `-x - t ≤ 0`. -/
abbrev LassoQPConIdx (m n : Type*) : Type _ := m ⊕ n ⊕ n

/-- Diagonal PSD Hessian `diag(0, 2 I_m, 0)` on `(x, y, t)` realizing `(1/2) zᵀ Q z = ‖y‖₂²`. -/
noncomputable def lassoQPMatrix (m n : Type*) [DecidableEq m] [DecidableEq n] :
    Matrix (LassoQPVarIdx m n) (LassoQPVarIdx m n) ℝ :=
  Matrix.diagonal fun idx ↦ match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr _) => 0

omit [Fintype m] [Fintype n] in
/-- Positive semidefiniteness of `lassoQPMatrix m n`. -/
theorem posSemidef_lassoQPMatrix [DecidableEq m] [DecidableEq n] :
    (lassoQPMatrix m n).PosSemidef := by
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, lassoQPMatrix,
      diagonal_transpose], fun z ↦ ?_⟩
  simp only [Finsupp.sum, lassoQPMatrix, diagonal_apply, star_trivial]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ (h hi).elim)]
  rcases i with _ | i | _
  · simp
  · simp only [↓reduceIte]
    have hs := sq_nonneg (z (Sum.inr (Sum.inl i))); rw [sq] at hs; linarith
  · simp

/-- Linear objective vector `(0, 0, lam • 1)` on `(x, y, t)` realizing `⟪c, z⟫ = lam * ∑ j, t j`.
-/
noncomputable def lassoQPCost (m n : Type*) (lam : ℝ) :
    EuclideanSpace ℝ (LassoQPVarIdx m n) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => lam

/-- Linear constraint matrix `[A, -I_m, 0; I_n, 0, -I_n; -I_n, 0, -I_n]` on `(x, y, t)`. -/
def lassoQPConstraint [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    Matrix (LassoQPConIdx m n) (LassoQPVarIdx m n) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inl i, Sum.inr (Sum.inl i') => if i = i' then -1 else 0
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl j), Sum.inl j' => if j = j' then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr j') => if j = j' then -1 else 0
    | Sum.inr (Sum.inr j), Sum.inl j' => if j = j' then -1 else 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr j), Sum.inr (Sum.inr j') => if j = j' then -1 else 0

/-- Lower variable bounds `⊥` on `(x, y, t)`. -/
noncomputable def lassoQPVarLo (m n : Type*) : LassoQPVarIdx m n → EReal := fun _ ↦ ⊥
/-- Upper variable bounds `⊤` on `(x, y, t)`. -/
noncomputable def lassoQPVarHi (m n : Type*) : LassoQPVarIdx m n → EReal := fun _ ↦ ⊤

/-- Lower constraint bounds `(b, ⊥, ⊥)` for `A x - y = b`, `x - t ≤ 0`, `-x - t ≤ 0`. -/
noncomputable def lassoQPConLo (b : EuclideanSpace ℝ m) : LassoQPConIdx m n → EReal
  | Sum.inl i => (b i : EReal)
  | Sum.inr (Sum.inl _) => ⊥
  | Sum.inr (Sum.inr _) => ⊥

/-- Upper constraint bounds `(b, 0, 0)` for `A x - y = b`, `x - t ≤ 0`, `-x - t ≤ 0`. -/
noncomputable def lassoQPConHi (b : EuclideanSpace ℝ m) : LassoQPConIdx m n → EReal
  | Sum.inl i => (b i : EReal)
  | Sum.inr (Sum.inl _) => (0 : EReal)
  | Sum.inr (Sum.inr _) => (0 : EReal)

/-- Bundling `(x, y, t)` into `EuclideanSpace ℝ (LassoQPVarIdx m n)`. -/
noncomputable def packLassoQPVar (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    (t : EuclideanSpace ℝ n) : EuclideanSpace ℝ (LassoQPVarIdx m n) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl j => x j
    | Sum.inr (Sum.inl i) => y i
    | Sum.inr (Sum.inr j) => t j

/-- Exact objective identity `twoSidedQPObj (lassoQPMatrix m n) (lassoQPCost m n lam) (pack x y t) =
lassoEpigraphObj lam y t`. -/
theorem twoSidedQPObj_lassoQP_eq_lassoEpigraphObj [DecidableEq m] [DecidableEq n] (lam : ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) :
    twoSidedQPObj (lassoQPMatrix m n) (lassoQPCost m n lam) (packLassoQPVar x y t) =
      lassoEpigraphObj lam y t := by
  rw [twoSidedQPObj_def, lassoEpigraphObj_def, PiLp.inner_apply, PiLp.inner_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    EuclideanSpace.real_norm_sq_eq]
  simp only [RCLike.inner_apply, conj_trivial, eucMulVec_apply, mulVec_diagonal, lassoQPMatrix,
    lassoQPCost, packLassoQPVar, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have h1 : ∑ i : m, 2 * y i * y i = 2 * ∑ i : m, y i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ j : n, t j * lam = lam * ∑ j : n, t j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]; ring

/-- Exact feasibility equivalence between `IsLassoEpigraphFeasible` and `IsTwoSidedQPFeasible`. -/
theorem isLassoEpigraphFeasible_iff_isTwoSidedQPFeasible [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) :
    IsLassoEpigraphFeasible A b x y t ↔
      IsTwoSidedQPFeasible (lassoQPConstraint A) (lassoQPVarLo m n) (lassoQPVarHi m n)
        (lassoQPConLo b) (lassoQPConHi b) (packLassoQPVar x y t) := by
  rw [isLassoEpigraphFeasible_def, isTwoSidedQPFeasible_iff, BoxProjection.mem_extendedBox_iff,
    BoxProjection.mem_extendedBox_iff]
  have hVarAll : ∀ idx : LassoQPVarIdx m n,
      packLassoQPVar x y t idx ∈
        BoxProjection.extendedScalarInterval (lassoQPVarLo m n idx) (lassoQPVarHi m n idx) := by
    intro idx; rw [BoxProjection.mem_extendedScalarInterval_iff]; exact ⟨bot_le, le_top⟩
  refine ⟨fun ⟨hy, hxt⟩ ↦ ⟨hVarAll, fun row ↦ ?_⟩, fun ⟨_, hCon⟩ ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · rw [BoxProjection.mem_extendedScalarInterval_iff, eucMulVec_apply]
    rcases row with i | j | j
    · have hrow : (lassoQPConstraint A *ᵥ (packLassoQPVar x y t).ofLp) (Sum.inl i) =
          (eucMulVec A x).ofLp i - y i := by
        simp [lassoQPConstraint, packLassoQPVar, mulVec, dotProduct, Fintype.sum_sum_type,
          eucMulVec_apply, sub_eq_add_neg]
      rw [hrow, hy, PiLp.sub_apply, sub_sub_cancel]; exact ⟨le_rfl, le_rfl⟩
    · have hrow : (lassoQPConstraint A *ᵥ (packLassoQPVar x y t).ofLp) (Sum.inr (Sum.inl j)) =
          x j - t j := by
        simp [lassoQPConstraint, packLassoQPVar, mulVec, dotProduct, Fintype.sum_sum_type,
          sub_eq_add_neg]
      rw [hrow]; exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (sub_nonpos.mpr (hxt j).2)⟩
    · have hrow : (lassoQPConstraint A *ᵥ (packLassoQPVar x y t).ofLp) (Sum.inr (Sum.inr j)) =
          -x j - t j := by
        simp [lassoQPConstraint, packLassoQPVar, mulVec, dotProduct, Fintype.sum_sum_type,
          sub_eq_add_neg]
      rw [hrow]; exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by linarith [(hxt j).1])⟩
  · ext i
    have hi := BoxProjection.mem_extendedScalarInterval_iff.mp (hCon (Sum.inl i))
    rw [eucMulVec_apply] at hi
    have hrow : (lassoQPConstraint A *ᵥ (packLassoQPVar x y t).ofLp) (Sum.inl i) =
        (eucMulVec A x).ofLp i - y i := by
      simp [lassoQPConstraint, packLassoQPVar, mulVec, dotProduct, Fintype.sum_sum_type,
        eucMulVec_apply, sub_eq_add_neg]
    rw [hrow] at hi; simp only [lassoQPConLo, lassoQPConHi, EReal.coe_le_coe_iff] at hi
    rw [PiLp.sub_apply]; linarith [hi.1, hi.2]
  · have h1 := BoxProjection.mem_extendedScalarInterval_iff.mp (hCon (Sum.inr (Sum.inl j)))
    have h2 := BoxProjection.mem_extendedScalarInterval_iff.mp (hCon (Sum.inr (Sum.inr j)))
    rw [eucMulVec_apply] at h1 h2
    have hr1 : (lassoQPConstraint A *ᵥ (packLassoQPVar x y t).ofLp) (Sum.inr (Sum.inl j)) =
        x j - t j := by
      simp [lassoQPConstraint, packLassoQPVar, mulVec, dotProduct, Fintype.sum_sum_type,
        sub_eq_add_neg]
    have hr2 : (lassoQPConstraint A *ᵥ (packLassoQPVar x y t).ofLp) (Sum.inr (Sum.inr j)) =
        -x j - t j := by
      simp [lassoQPConstraint, packLassoQPVar, mulVec, dotProduct, Fintype.sum_sum_type,
        sub_eq_add_neg]
    rw [hr1] at h1; rw [hr2] at h2
    simp only [lassoQPConHi, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1 h2
    exact ⟨by linarith [h2.2], by linarith [h1.2]⟩

end LassoTwoSidedEmbedding

/-! ### 4. Concrete `Fin 2` Lasso Reformulation and $\text{SGM}_{10}$ Witness -/

section WitnessFin2

/-- Non-degenerate `Fin 2` witness certifying soft-thresholding Lasso global optimality
`xStar = (1, 0)` for `A = I_2`, `b = (2, 1/2)`, `lam = 2`, its epigraph two-sided QP lift, and
the `SGM_{10}` bound on `(2, 10)`. -/
theorem exists_fin2_lasso_reformulation_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b xStar : EuclideanSpace ℝ (Fin 2)) (lam : ℝ)
      (tBench : Fin 2 → ℝ),
      0 < lam ∧ xStar ≠ 0 ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), lassoObj A b lam xStar ≤ lassoObj A b lam x) ∧
        IsTwoSidedQPFeasible (lassoQPConstraint A) (lassoQPVarLo (Fin 2) (Fin 2))
          (lassoQPVarHi (Fin 2) (Fin 2)) (lassoQPConLo b) (lassoQPConHi b)
          (packLassoQPVar xStar (eucMulVec A xStar - b) (WithLp.toLp 2 fun j ↦ |xStar j|)) ∧
        twoSidedQPObj (lassoQPMatrix (Fin 2) (Fin 2)) (lassoQPCost (Fin 2) (Fin 2) lam)
          (packLassoQPVar xStar (eucMulVec A xStar - b) (WithLp.toLp 2 fun j ↦ |xStar j|)) =
          13 / 4 ∧
        0 ≤ shiftedGeomMean10 tBench ∧
        shiftedGeomMean10 tBench ≤ (∑ i : Fin 2, tBench i) / (Fintype.card (Fin 2) : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := !₂[2, 1 / 2]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let lam : ℝ := 2
  let tBench : Fin 2 → ℝ := ![2, 10]
  have hAxStar : eucMulVec A xStar = xStar := by
    ext j; fin_cases j <;> simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, xStar]
  have hOpt : ∀ x : EuclideanSpace ℝ (Fin 2), lassoObj A b lam xStar ≤ lassoObj A b lam x := by
    intro x
    have hAx : eucMulVec A x = x := by
      ext j; fin_cases j <;> simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A]
    rw [lassoObj_def, lassoObj_def, hAxStar, hAx, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, b, xStar, lam]
    have h0 : (x.ofLp 0 - 1) ^ 2 + 3 ≤ (x.ofLp 0 - 2) ^ 2 + 2 * |x.ofLp 0| := by
      nlinarith [le_abs_self (x.ofLp 0), sq_nonneg (x.ofLp 0 - 1)]
    have h1 : (1 / 4 : ℝ) ≤ (x.ofLp 1 - 1 / 2) ^ 2 + 2 * |x.ofLp 1| := by
      have habs := le_abs_self (x.ofLp 1)
      have habs' := abs_nonneg (x.ofLp 1)
      have hsq1 := sq_nonneg (x.ofLp 1)
      have hid1 : (x.ofLp 1 - 1 / 2) ^ 2 = (x.ofLp 1) ^ 2 - x.ofLp 1 + 1 / 4 := by ring
      linarith
    have hsq := sq_nonneg (x.ofLp 0 - 1)
    have hsum : (x.ofLp 0 - 1) ^ 2 + 13 / 4 ≤
        (x.ofLp 0 - 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2 + 2 * (|x.ofLp 0| + |x.ofLp 1|) := by
      linarith
    norm_num at *; linarith
  have hObjStar : lassoObj A b lam xStar = 13 / 4 := by
    rw [lassoObj_def, hAxStar, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [PiLp.sub_apply, b, xStar, lam]; norm_num
  have hQPFeas :=
    (isLassoEpigraphFeasible_iff_isTwoSidedQPFeasible A b xStar (eucMulVec A xStar - b)
      (WithLp.toLp 2 fun j ↦ |xStar j|)).mp (isLassoEpigraphFeasible_abs A b xStar)
  have hQPObj : twoSidedQPObj (lassoQPMatrix (Fin 2) (Fin 2)) (lassoQPCost (Fin 2) (Fin 2) lam)
      (packLassoQPVar xStar (eucMulVec A xStar - b) (WithLp.toLp 2 fun j ↦ |xStar j|)) = 13 / 4 :=
    (twoSidedQPObj_lassoQP_eq_lassoEpigraphObj lam xStar (eucMulVec A xStar - b)
      (WithLp.toLp 2 fun j ↦ |xStar j|)).trans
      ((lassoEpigraphObj_abs_eq A b lam xStar).trans hObjStar)
  refine ⟨A, b, xStar, lam, tBench, by norm_num [lam], ?_, hOpt, hQPFeas, hQPObj,
    shiftedGeomMean10_nonneg fun i ↦ by fin_cases i <;> norm_num [tBench],
    shiftedGeomMean10_le_mean fun i ↦ by fin_cases i <;> norm_num [tBench]⟩
  intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [xStar] at h00

end WitnessFin2

end Papers.arxiv_2602_23967
