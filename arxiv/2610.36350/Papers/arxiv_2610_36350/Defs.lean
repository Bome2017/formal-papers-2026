module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cold-Chain Allocation Model: Arrhenius One-Factor Risk, Efficiency Ratio, and Shared Budget

This module defines the core mathematical objects of the multi-retailer cold-chain allocation model
in `arXiv:2610.36350v2` (`research_v2.tex`, `\label{sec:model}`,
`\label{sec:hidden}`):

1. **Arrhenius one-factor thermal risk matrix** (`arrheniusLoading`, `oneFactorRiskMatrix`,
   `IsOneFactorRiskMatrix`): the subgroup thermal loading
   $b_k = (\ln Q_{10,k} / 10)\,\sigma$ and rank-one-plus-diagonal covariance matrix
   $\Sigma = b b^\top + \mathrm{diag}(\delta_1^2, \ldots, \delta_d^2)$, together with symmetry,
   positive semidefiniteness, positive definiteness, rank-one characterization, and subgroup
   ordering.
2. **Co-allocation cost matrix and quadratic-fractional efficiency**
   (`coAllocationCostMatrix`, `AgentParams`, `quadForm`, `AgentParams.riskNumerator`,
   `AgentParams.costDenominator`, `AgentParams.efficiency`, `AgentParams.dinkelbachObjective`):
   the DEA-style ratio $\varphi_i(x_i) = (x_i^\top \Sigma_i x_i + a_i^\top x_i + \alpha_i) /
   (x_i^\top H_i x_i + c_i^\top x_i + \gamma_i)$ and its parametric Dinkelbach auxiliary
   objective $N_i(x_i) - \rho D_i(x_i)$.
3. **Individual polyhedral constraints, shared risk budget, and GNEP**
   (`polyhedralFeasibleSet`, `polyhedralBox`, `MultiAgentModel.aggregateRisk`,
   `MultiAgentModel.sharedRiskConstraint`, `MultiAgentModel.jointFeasibleSet`,
   `MultiAgentModel.IsGNEPSolution`, `MultiAgentModel`): individual polytopes
   $\mathcal{X}_i = \{x \ge 0 : A_i x \le u_i,\, B_i x = q_i\}$, shared quadratic risk budget
   $\sum_i x_i^\top \Sigma_i x_i \le R$, convexity, closedness, and compactness of $\mathcal{C}$,
   and concrete non-degenerate multi-retailer instances with non-commuting $(\Sigma_i, H_i)$.

## Main declarations

- `Papers.«arxiv-2610.36350».arrheniusLoading`, `Papers.«arxiv-2610.36350».oneFactorRiskMatrix`,
  `Papers.«arxiv-2610.36350».IsOneFactorRiskMatrix`,
  `Papers.«arxiv-2610.36350».oneFactorRiskMatrix_isSymm`,
  `Papers.«arxiv-2610.36350».oneFactorRiskMatrix_posSemidef`,
  `Papers.«arxiv-2610.36350».oneFactorRiskMatrix_posDef`,
  `Papers.«arxiv-2610.36350».rank_vecMulVec_self_eq_one`.
- `Papers.«arxiv-2610.36350».coAllocationCostMatrix`,
  `Papers.«arxiv-2610.36350».coAllocationCostMatrix_posDef`.
- `Papers.«arxiv-2610.36350».quadForm`, `Papers.«arxiv-2610.36350».AgentParams`,
  `Papers.«arxiv-2610.36350».AgentParams.IsRegular`,
  `Papers.«arxiv-2610.36350».AgentParams.riskNumerator`,
  `Papers.«arxiv-2610.36350».AgentParams.costDenominator`,
  `Papers.«arxiv-2610.36350».AgentParams.efficiency`,
  `Papers.«arxiv-2610.36350».AgentParams.dinkelbachMatrix`,
  `Papers.«arxiv-2610.36350».AgentParams.dinkelbachObjective`.
- `Papers.«arxiv-2610.36350».polyhedralFeasibleSet`, `Papers.«arxiv-2610.36350».polyhedralBox`,
  `Papers.«arxiv-2610.36350».convex_polyhedralFeasibleSet`,
  `Papers.«arxiv-2610.36350».isClosed_polyhedralFeasibleSet`,
  `Papers.«arxiv-2610.36350».MultiAgentModel`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.aggregateRisk`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.sharedRiskConstraint`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.jointFeasibleSet`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.convex_jointFeasibleSet`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.isClosed_jointFeasibleSet`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.isCompact_jointFeasibleSet`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.IsGNEPSolution`.
- `Papers.«arxiv-2610.36350».noncommutingAgentParams`,
  `Papers.«arxiv-2610.36350».isRegular_noncommutingAgentParams`,
  `Papers.«arxiv-2610.36350».noncommutingAgentParams_not_commute`,
  `Papers.«arxiv-2610.36350».noncommutingMultiAgentModel`.

## Source correspondence

- `\label{eq:loading}`: `arrheniusLoading`, `arrheniusLoading_def`, `arrheniusLoading_apply`,
  `arrheniusLoading_pos`.
- `\label{eq:sigma}`: `oneFactorRiskMatrix`, `IsOneFactorRiskMatrix`,
  `oneFactorRiskMatrix_posSemidef`, `oneFactorRiskMatrix_posDef`, `rank_vecMulVec_self_eq_one`.
- `\label{eq:phi}`: `AgentParams`, `AgentParams.riskNumerator`, `AgentParams.costDenominator`,
  `AgentParams.efficiency`, `coAllocationCostMatrix`, `coAllocationCostMatrix_posDef`.
- `\label{eq:shared}`, `\label{eq:gnep}`: `polyhedralFeasibleSet`,
  `MultiAgentModel.aggregateRisk`, `MultiAgentModel.sharedRiskConstraint`,
  `MultiAgentModel.jointFeasibleSet`, `MultiAgentModel.convex_jointFeasibleSet`,
  `MultiAgentModel.IsGNEPSolution`.
- `\label{ass:reg}`: `AgentParams.IsRegular`.
- `\label{rem:noncommut}`: `noncommutingAgentParams`, `noncommutingAgentParams_not_commute`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2610_36350

noncomputable section

/-! ### Quadratic forms on `EuclideanSpace ℝ (Fin d)` -/

section QuadForm

/-- The real quadratic form `xᵀ A x = inner ℝ x (A.toEuclideanLin x)` associated with a matrix
`A : Matrix (Fin d) (Fin d) ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ x (A.toEuclideanLin x)

/-- Definitional unfolding of `quadForm`. -/
lemma quadForm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    quadForm A = fun x ↦ inner ℝ x (A.toEuclideanLin x) := rfl

@[grind =]
lemma quadForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadForm A x = inner ℝ x (A.toEuclideanLin x) := rfl

/-- Coordinate expansion `quadForm A x = dotProduct x.ofLp (A.mulVec x.ofLp)`. -/
theorem quadForm_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm A x = dotProduct x.ofLp (A.mulVec x.ofLp) := by
  simp only [quadForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  rfl

/-- Double-sum expansion `quadForm A x = ∑ i, ∑ j, x i * A i j * x j`. -/
theorem quadForm_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm A x = ∑ i : Fin d, ∑ j : Fin d, x.ofLp i * A i j * x.ofLp j := by
  rw [quadForm_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

@[simp]
lemma quadForm_zero_vec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : quadForm A 0 = 0 := by
  simp [quadForm_apply]

@[simp]
lemma quadForm_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (1 : Matrix (Fin d) (Fin d) ℝ) x = ‖x‖ ^ 2 := by
  rw [quadForm_eq_dotProduct, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

@[simp]
lemma quadForm_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  simp only [quadForm_apply, map_add, LinearMap.add_apply, inner_add_right]

@[simp]
lemma quadForm_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp only [quadForm_apply, map_sub, LinearMap.sub_apply, inner_sub_right]

@[simp]
lemma quadForm_smul {d : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (r • A) x = r * quadForm A x := by
  simp only [quadForm_apply, map_smul, LinearMap.smul_apply, real_inner_smul_right]

/-- Quadratic form of a diagonal matrix: `xᵀ diag(w) x = ∑ j, w j * (x j) ^ 2`. -/
theorem quadForm_diagonal {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (Matrix.diagonal w) x = ∑ j : Fin d, w j * (x.ofLp j) ^ 2 := by
  rw [quadForm_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mulVec_vecMulVec_apply {d : ℕ} (b c v : Fin d → ℝ) :
    (Matrix.vecMulVec b c).mulVec v = (dotProduct c v) • b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form of the rank-one outer product `b bᵀ`: `xᵀ (b bᵀ) x = (dotProduct b x) ^ 2`. -/
theorem quadForm_vecMulVec_self {d : ℕ} (b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (Matrix.vecMulVec b b) x = (dotProduct b x.ofLp) ^ 2 := by
  rw [quadForm_eq_dotProduct, mulVec_vecMulVec_apply, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x.ofLp b, sq]

/-- A positive semidefinite matrix induces a nonnegative quadratic form. -/
theorem quadForm_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadForm A x := by
  rw [quadForm_eq_dotProduct]
  simpa [star_trivial] using hA.dotProduct_mulVec_nonneg x.ofLp

/-- A positive definite matrix induces a strictly positive quadratic form on nonzero vectors. -/
theorem quadForm_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : 0 < quadForm A x := by
  rw [quadForm_eq_dotProduct]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx'

/-- Continuity of `quadForm A` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (quadForm A) := by
  rw [quadForm_def]
  exact continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional

/-- Convexity of `quadForm A` on any convex set when `A` is positive semidefinite. -/
theorem convexOn_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S) :
    ConvexOn ℝ S (quadForm A) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hAt : A.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin d),
      inner ℝ u (A.toEuclideanLin v) = inner ℝ v (A.toEuclideanLin u) :=
    fun u v ↦ Matrix.inner_toEuclideanLin_comm_of_isSymm hAt u v
  have hdiff : 0 ≤ quadForm A (x - y) := quadForm_nonneg hA (x - y)
  have hexp1 : quadForm A (a • x + b • y) =
      a ^ 2 * quadForm A x + 2 * a * b * inner ℝ x (A.toEuclideanLin y) +
        b ^ 2 * quadForm A y := by
    simp only [quadForm_apply, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hsym y x]
    ring
  have hexp2 : quadForm A (x - y) =
      quadForm A x - 2 * inner ℝ x (A.toEuclideanLin y) + quadForm A y := by
    simp only [quadForm_apply, map_sub, inner_sub_left, inner_sub_right, hsym y x]
    ring
  have hba : 0 ≤ a * b * quadForm A (x - y) := mul_nonneg (mul_nonneg ha hb) hdiff
  simp only [smul_eq_mul]
  have hident : a * quadForm A x + b * quadForm A y - quadForm A (a • x + b • y) =
      a * b * quadForm A (x - y) := by
    rw [hexp1, hexp2]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  linarith

end QuadForm

/-! ### Arrhenius One-Factor Thermal Risk Structure -/

section ArrheniusRisk

/-- Arrhenius one-factor subgroup loading `b_k = (Real.log (q10 k) / 10) * σ`
(`\label{eq:loading}`). -/
def arrheniusLoading {K : ℕ} (q10 : Fin K → ℝ) (σ : ℝ) (k : Fin K) : ℝ :=
  Real.log (q10 k) / 10 * σ

/-- Definitional unfolding of `arrheniusLoading`. -/
lemma arrheniusLoading_def {K : ℕ} (q10 : Fin K → ℝ) (σ : ℝ) :
    arrheniusLoading q10 σ = fun k ↦ Real.log (q10 k) / 10 * σ := rfl

@[simp, grind =]
lemma arrheniusLoading_apply {K : ℕ} (q10 : Fin K → ℝ) (σ : ℝ) (k : Fin K) :
    arrheniusLoading q10 σ k = Real.log (q10 k) / 10 * σ := rfl

/-- If `1 < q10 k` and `0 < σ`, then the Arrhenius loading `b_k` is strictly positive. -/
theorem arrheniusLoading_pos {K : ℕ} {q10 : Fin K → ℝ} {σ : ℝ} {k : Fin K}
    (hq : 1 < q10 k) (hσ : 0 < σ) : 0 < arrheniusLoading q10 σ k := by
  rw [arrheniusLoading_apply]
  exact mul_pos (div_pos (Real.log_pos hq) (by norm_num)) hσ

/-- Monotonicity of the Arrhenius loading in the thermal sensitivity parameter `Q₁₀`. -/
theorem arrheniusLoading_lt_arrheniusLoading {K : ℕ} {q10 : Fin K → ℝ} {σ : ℝ} {k₁ k₂ : Fin K}
    (h1 : 0 < q10 k₁) (hlt : q10 k₁ < q10 k₂) (hσ : 0 < σ) :
    arrheniusLoading q10 σ k₁ < arrheniusLoading q10 σ k₂ := by
  simp only [arrheniusLoading_apply]
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Real.log_lt_log h1 hlt) (by norm_num)) hσ

/-- The rank-one-plus-diagonal one-factor thermal risk matrix
`Σ = b bᵀ + diag(dDiag)` (`\label{eq:sigma}`). -/
def oneFactorRiskMatrix {d : ℕ} (b : Fin d → ℝ) (dDiag : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec b b + Matrix.diagonal dDiag

/-- Definitional unfolding of `oneFactorRiskMatrix`. -/
lemma oneFactorRiskMatrix_def {d : ℕ} (b : Fin d → ℝ) (dDiag : Fin d → ℝ) :
    oneFactorRiskMatrix b dDiag = Matrix.vecMulVec b b + Matrix.diagonal dDiag := rfl

@[simp, grind =]
lemma oneFactorRiskMatrix_apply {d : ℕ} (b : Fin d → ℝ) (dDiag : Fin d → ℝ) (i j : Fin d) :
    oneFactorRiskMatrix b dDiag i j = b i * b j + Matrix.diagonal dDiag i j := rfl

/-- Predicate asserting that `S` admits a one-factor decomposition `S = b bᵀ + diag(dDiag)`
with `dDiag ≥ 0` (so `D = diag(dDiag) ∈ 𝕊₊ᵈ`), matching `\label{ass:reg}`. -/
def IsOneFactorRiskMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (b dDiag : Fin d → ℝ), (∀ j, 0 ≤ dDiag j) ∧ S = oneFactorRiskMatrix b dDiag

/-- Definitional unfolding of `IsOneFactorRiskMatrix`. -/
lemma isOneFactorRiskMatrix_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    IsOneFactorRiskMatrix S =
      (∃ (b dDiag : Fin d → ℝ), (∀ j, 0 ≤ dDiag j) ∧ S = oneFactorRiskMatrix b dDiag) := rfl

@[simp, grind =]
lemma isOneFactorRiskMatrix_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    IsOneFactorRiskMatrix S ↔
      ∃ (b dDiag : Fin d → ℝ), (∀ j, 0 ≤ dDiag j) ∧ S = oneFactorRiskMatrix b dDiag := Iff.rfl

/-- `oneFactorRiskMatrix b dDiag` is symmetric. -/
theorem oneFactorRiskMatrix_isSymm {d : ℕ} (b dDiag : Fin d → ℝ) :
    (oneFactorRiskMatrix b dDiag).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, oneFactorRiskMatrix_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hji, mul_comm]

/-- The rank-one outer product `b bᵀ` is positive semidefinite for any `b : Fin d → ℝ`. -/
theorem posSemidef_vecMulVec_self {d : ℕ} (b : Fin d → ℝ) :
    (Matrix.vecMulVec b b).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, mulVec_vecMulVec_apply, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x b]
    exact mul_self_nonneg (dotProduct b x)

/-- The rank-one outer product `b bᵀ` has matrix rank `1` whenever `b ≠ 0` (`\label{eq:sigma}`). -/
theorem rank_vecMulVec_self_eq_one {d : ℕ} {b : Fin d → ℝ} (hb : b ≠ 0) :
    (Matrix.vecMulVec b b).rank = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := Function.ne_iff.mp hb
  have hrange : LinearMap.range (Matrix.vecMulVec b b).mulVecLin = Submodule.span ℝ {b} := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, mulVec_vecMulVec_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton b))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨fun j ↦ if j = k then (b k)⁻¹ else 0, ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_vecMulVec_apply]
      have hdot : dotProduct b (fun j ↦ if j = k then (b k)⁻¹ else 0) = 1 := by
        simp [dotProduct, hk]
      rw [hdot, one_smul]
  rw [Matrix.rank, hrange, finrank_span_singleton hb]

/-- Sum of a positive semidefinite matrix and a positive definite matrix is positive definite. -/
theorem posSemidef_add_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x)
    ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hx)

/-- Sum of a positive definite matrix and a positive semidefinite matrix is positive definite. -/
theorem posDef_add_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [add_comm]
  exact posSemidef_add_posDef hB hA

/-- If `dDiag ≥ 0`, then `oneFactorRiskMatrix b dDiag` is positive semidefinite. -/
theorem oneFactorRiskMatrix_posSemidef {d : ℕ} (b : Fin d → ℝ) {dDiag : Fin d → ℝ}
    (hd : ∀ j, 0 ≤ dDiag j) : (oneFactorRiskMatrix b dDiag).PosSemidef := by
  rw [oneFactorRiskMatrix_def]
  exact (posSemidef_vecMulVec_self b).add (Matrix.posSemidef_diagonal_iff.mpr hd)

/-- If `dDiag > 0`, then `oneFactorRiskMatrix b dDiag` is positive definite
(`\label{eq:sigma}`). -/
theorem oneFactorRiskMatrix_posDef {d : ℕ} (b : Fin d → ℝ) {dDiag : Fin d → ℝ}
    (hd : ∀ j, 0 < dDiag j) : (oneFactorRiskMatrix b dDiag).PosDef := by
  rw [oneFactorRiskMatrix_def]
  exact posSemidef_add_posDef (posSemidef_vecMulVec_self b) (Matrix.posDef_diagonal_iff.mpr hd)

/-- Every matrix satisfying `IsOneFactorRiskMatrix` is positive semidefinite. -/
theorem IsOneFactorRiskMatrix.posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsOneFactorRiskMatrix S) : S.PosSemidef := by
  rcases hS with ⟨b, dDiag, hd, rfl⟩
  exact oneFactorRiskMatrix_posSemidef b hd

/-- Additive co-allocation cost matrix `H = H_store + β • (v vᵀ)` (`\label{ssec:efficiency}`). -/
def coAllocationCostMatrix {d : ℕ} (Hstore : Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Hstore + β • Matrix.vecMulVec v v

/-- Definitional unfolding of `coAllocationCostMatrix`. -/
lemma coAllocationCostMatrix_def {d : ℕ} (Hstore : Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (v : Fin d → ℝ) :
    coAllocationCostMatrix Hstore β v = Hstore + β • Matrix.vecMulVec v v := rfl

/-- If `Hstore` is positive definite and `β ≥ 0`, then `coAllocationCostMatrix Hstore β v`
is positive definite (`\label{ssec:efficiency}`, `\label{sec:ext}`). -/
theorem coAllocationCostMatrix_posDef {d : ℕ} {Hstore : Matrix (Fin d) (Fin d) ℝ}
    (hH : Hstore.PosDef) {β : ℝ} (hβ : 0 ≤ β) (v : Fin d → ℝ) :
    (coAllocationCostMatrix Hstore β v).PosDef := by
  rw [coAllocationCostMatrix_def]
  exact posDef_add_posSemidef hH ((posSemidef_vecMulVec_self v).smul hβ)

end ArrheniusRisk

/-! ### Single-Agent Fractional Efficiency Parameters and Dinkelbach Auxiliary -/

section SingleAgent

/-- Parameters of a single retailer's quadratic-fractional efficiency problem (`\label{eq:phi}`):
`φ(x) = (xᵀ Σ x + inner ℝ a x + α) / (xᵀ H x + inner ℝ c x + γ)` over feasible set `X ⊆ ℝ^d`. -/
@[ext]
structure AgentParams (d : ℕ) where
  /-- Thermal risk matrix `Σ ∈ 𝕊₊ᵈ`. -/
  sigma : Matrix (Fin d) (Fin d) ℝ
  /-- Co-allocation cost matrix `H ∈ 𝕊₊₊ᵈ`. -/
  costMat : Matrix (Fin d) (Fin d) ℝ
  /-- Linear numerator coefficient vector `a ∈ ℝ^d`. -/
  numLin : EuclideanSpace ℝ (Fin d)
  /-- Constant numerator term `α ∈ ℝ`. -/
  numConst : ℝ
  /-- Linear denominator coefficient vector `c ∈ ℝ^d`. -/
  denLin : EuclideanSpace ℝ (Fin d)
  /-- Constant denominator term `γ ∈ ℝ`. -/
  denConst : ℝ
  /-- Individual feasible allocation set `X ⊆ ℝ^d`. -/
  feasible : Set (EuclideanSpace ℝ (Fin d))

namespace AgentParams

variable {d : ℕ} (p : AgentParams d)

/-- Numerator quadratic function `N(x) = xᵀ Σ x + inner ℝ a x + α`. -/
def riskNumerator (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  quadForm p.sigma x + inner ℝ p.numLin x + p.numConst

/-- Definitional unfolding of `AgentParams.riskNumerator`. -/
lemma riskNumerator_def :
    p.riskNumerator = fun x ↦ quadForm p.sigma x + inner ℝ p.numLin x + p.numConst := rfl

@[simp, grind =]
lemma riskNumerator_apply (x : EuclideanSpace ℝ (Fin d)) :
    p.riskNumerator x = quadForm p.sigma x + inner ℝ p.numLin x + p.numConst := rfl

/-- Denominator quadratic function `D(x) = xᵀ H x + inner ℝ c x + γ`. -/
def costDenominator (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  quadForm p.costMat x + inner ℝ p.denLin x + p.denConst

/-- Definitional unfolding of `AgentParams.costDenominator`. -/
lemma costDenominator_def :
    p.costDenominator = fun x ↦ quadForm p.costMat x + inner ℝ p.denLin x + p.denConst := rfl

@[simp, grind =]
lemma costDenominator_apply (x : EuclideanSpace ℝ (Fin d)) :
    p.costDenominator x = quadForm p.costMat x + inner ℝ p.denLin x + p.denConst := rfl

/-- Quadratic-fractional efficiency `φ(x) = N(x) / D(x)` (`\label{eq:phi}`). -/
def efficiency (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.riskNumerator x / p.costDenominator x

/-- Definitional unfolding of `AgentParams.efficiency`. -/
lemma efficiency_def :
    p.efficiency = fun x ↦ p.riskNumerator x / p.costDenominator x := rfl

@[simp, grind =]
lemma efficiency_apply (x : EuclideanSpace ℝ (Fin d)) :
    p.efficiency x = p.riskNumerator x / p.costDenominator x := rfl

/-- Dinkelbach parametric matrix `M(ρ) = Σ - ρ • H` (`\label{eq:dink-i}`). -/
def dinkelbachMatrix (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  p.sigma - ρ • p.costMat

/-- Definitional unfolding of `AgentParams.dinkelbachMatrix`. -/
lemma dinkelbachMatrix_def (ρ : ℝ) :
    p.dinkelbachMatrix ρ = p.sigma - ρ • p.costMat := rfl

/-- Dinkelbach linear vector `r(ρ) = a - ρ • c`. -/
def dinkelbachLin (ρ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  p.numLin - ρ • p.denLin

/-- Dinkelbach constant term `s(ρ) = α - ρ * γ`. -/
def dinkelbachConst (ρ : ℝ) : ℝ :=
  p.numConst - ρ * p.denConst

/-- Dinkelbach parametric objective `N(x) - ρ * D(x)` (`\label{eq:dink-i}`). -/
def dinkelbachObjective (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.riskNumerator x - ρ * p.costDenominator x

/-- Definitional unfolding of `AgentParams.dinkelbachObjective`. -/
lemma dinkelbachObjective_def (ρ : ℝ) :
    p.dinkelbachObjective ρ = fun x ↦ p.riskNumerator x - ρ * p.costDenominator x := rfl

@[simp, grind =]
lemma dinkelbachObjective_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p.dinkelbachObjective ρ x = p.riskNumerator x - ρ * p.costDenominator x := rfl

/-- Expanded quadratic form of `dinkelbachObjective ρ x`:
`N(x) - ρ D(x) = xᵀ (Σ - ρ H) x + inner ℝ (a - ρ c) x + (α - ρ γ)`. -/
theorem dinkelbachObjective_eq_quad (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p.dinkelbachObjective ρ x =
      quadForm (p.dinkelbachMatrix ρ) x + inner ℝ (p.dinkelbachLin ρ) x +
        p.dinkelbachConst ρ := by
  simp only [dinkelbachObjective_apply, riskNumerator_apply, costDenominator_apply,
    dinkelbachMatrix, dinkelbachLin, dinkelbachConst, quadForm_sub, quadForm_smul,
    inner_sub_left, real_inner_smul_left]
  ring

/-- Regularity assumption (`\label{ass:reg}`): `H ∈ 𝕊₊₊ᵈ` and `Σ = b bᵀ + D` with `D ≥ 0`
diagonal. -/
def IsRegular : Prop :=
  p.costMat.PosDef ∧ IsOneFactorRiskMatrix p.sigma

/-- Definitional unfolding of `AgentParams.IsRegular`. -/
lemma isRegular_def :
    p.IsRegular = (p.costMat.PosDef ∧ IsOneFactorRiskMatrix p.sigma) := rfl

@[simp, grind =]
lemma isRegular_iff :
    p.IsRegular ↔ p.costMat.PosDef ∧ IsOneFactorRiskMatrix p.sigma := Iff.rfl

/-- Under `IsRegular`, the thermal risk matrix `Σ` is positive semidefinite. -/
theorem IsRegular.sigma_posSemidef (h : p.IsRegular) : p.sigma.PosSemidef :=
  h.2.posSemidef

/-- Under `IsRegular`, the co-allocation cost matrix `H` is positive definite. -/
theorem IsRegular.costMat_posDef (h : p.IsRegular) : p.costMat.PosDef := h.1

/-- Continuity of `riskNumerator`. -/
@[fun_prop]
theorem continuous_riskNumerator : Continuous p.riskNumerator := by
  rw [riskNumerator_def]
  exact ((continuous_quadForm p.sigma).add
    (Continuous.inner continuous_const continuous_id)).add continuous_const

/-- Continuity of `costDenominator`. -/
@[fun_prop]
theorem continuous_costDenominator : Continuous p.costDenominator := by
  rw [costDenominator_def]
  exact ((continuous_quadForm p.costMat).add
    (Continuous.inner continuous_const continuous_id)).add continuous_const

/-- Continuity of `dinkelbachObjective ρ`. -/
@[fun_prop]
theorem continuous_dinkelbachObjective (ρ : ℝ) : Continuous (p.dinkelbachObjective ρ) := by
  rw [dinkelbachObjective_def]
  exact p.continuous_riskNumerator.sub (continuous_const.mul p.continuous_costDenominator)

/-- Continuity of `efficiency` on any set where `costDenominator x ≠ 0`. -/
theorem continuousOn_efficiency {S : Set (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ x ∈ S, p.costDenominator x ≠ 0) : ContinuousOn p.efficiency S :=
  p.continuous_riskNumerator.continuousOn.div p.continuous_costDenominator.continuousOn hD

/-- When `H` is positive semidefinite, `c_j ≥ 0`, and `x_j ≥ 0`, the denominator satisfies
`costDenominator x ≥ γ` (`\label{ssec:dink-conv}`). -/
theorem denConst_le_costDenominator_of_nonneg (hH : p.costMat.PosSemidef)
    (hc : ∀ j, 0 ≤ p.denLin.ofLp j) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j, 0 ≤ x.ofLp j) :
    p.denConst ≤ p.costDenominator x := by
  rw [costDenominator_apply]
  have hq : 0 ≤ quadForm p.costMat x := quadForm_nonneg hH x
  have hl : 0 ≤ inner ℝ p.denLin x := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_nonneg (hx j) (hc j)
  linarith

end AgentParams

end SingleAgent

/-! ### Polyhedral Individual Constraints, Shared Risk Budget, and Multi-Agent GNEP -/

section MultiAgent

/-- Individual polyhedral feasible set `X = {x ∈ ℝ^d₊ : A x ≤ u, B x = q}`
(`\label{ssec:gnep}`). -/
def polyhedralFeasibleSet {d mIneq mEq : ℕ}
    (A : Matrix (Fin mIneq) (Fin d) ℝ) (u : Fin mIneq → ℝ)
    (B : Matrix (Fin mEq) (Fin d) ℝ) (q : Fin mEq → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ j, 0 ≤ x.ofLp j) ∧ (∀ r, A.mulVec x.ofLp r ≤ u r) ∧ (∀ s, B.mulVec x.ofLp s = q s)}

/-- Definitional unfolding of `polyhedralFeasibleSet`. -/
lemma polyhedralFeasibleSet_def {d mIneq mEq : ℕ}
    (A : Matrix (Fin mIneq) (Fin d) ℝ) (u : Fin mIneq → ℝ)
    (B : Matrix (Fin mEq) (Fin d) ℝ) (q : Fin mEq → ℝ) :
    polyhedralFeasibleSet A u B q =
      {x | (∀ j, 0 ≤ x.ofLp j) ∧ (∀ r, A.mulVec x.ofLp r ≤ u r) ∧
        (∀ s, B.mulVec x.ofLp s = q s)} := rfl

@[simp, grind =]
lemma mem_polyhedralFeasibleSet_iff {d mIneq mEq : ℕ}
    {A : Matrix (Fin mIneq) (Fin d) ℝ} {u : Fin mIneq → ℝ}
    {B : Matrix (Fin mEq) (Fin d) ℝ} {q : Fin mEq → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ polyhedralFeasibleSet A u B q ↔
      (∀ j, 0 ≤ x.ofLp j) ∧ (∀ r, A.mulVec x.ofLp r ≤ u r) ∧
        (∀ s, B.mulVec x.ofLp s = q s) := Iff.rfl

/-- Every polyhedral individual feasible set is convex. -/
theorem convex_polyhedralFeasibleSet {d mIneq mEq : ℕ}
    (A : Matrix (Fin mIneq) (Fin d) ℝ) (u : Fin mIneq → ℝ)
    (B : Matrix (Fin mEq) (Fin d) ℝ) (q : Fin mEq → ℝ) :
    Convex ℝ (polyhedralFeasibleSet A u B q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · have hlin : A.mulVec (a • x + b • y).ofLp = a • A.mulVec x.ofLp + b • A.mulVec y.ofLp := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hlin, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc a * A.mulVec x.ofLp r + b * A.mulVec y.ofLp r
        ≤ a * u r + b * u r := add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 r) ha)
          (mul_le_mul_of_nonneg_left (hy.2.1 r) hb)
      _ = u r := by rw [← add_mul, hab, one_mul]
  · have hlin : B.mulVec (a • x + b • y).ofLp = a • B.mulVec x.ofLp + b • B.mulVec y.ofLp := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hlin, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hx.2.2 s, hy.2.2 s, ← add_mul, hab, one_mul]

/-- Every polyhedral individual feasible set is closed. -/
theorem isClosed_polyhedralFeasibleSet {d mIneq mEq : ℕ}
    (A : Matrix (Fin mIneq) (Fin d) ℝ) (u : Fin mIneq → ℝ)
    (B : Matrix (Fin mEq) (Fin d) ℝ) (q : Fin mEq → ℝ) :
    IsClosed (polyhedralFeasibleSet A u B q) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ j, 0 ≤ x.ofLp j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ r, A.mulVec x.ofLp r ≤ u r} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r ↦
      isClosed_le ((PiLp.continuous_apply 2 _ r).comp
        A.toEuclideanLin.continuous_of_finiteDimensional) continuous_const
  have h3 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ s, B.mulVec x.ofLp s = q s} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦
      isClosed_eq ((PiLp.continuous_apply 2 _ s).comp
        B.toEuclideanLin.continuous_of_finiteDimensional) continuous_const
  exact h1.inter (h2.inter h3)

/-- Coordinate capacity box `∏_j [0, u_j] = polyhedralFeasibleSet 1 u 0 Fin.elim0` as a special
case of `polyhedralFeasibleSet`. -/
def polyhedralBox {d : ℕ} (u : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  polyhedralFeasibleSet (1 : Matrix (Fin d) (Fin d) ℝ) u (0 : Matrix (Fin 0) (Fin d) ℝ) Fin.elim0

/-- Definitional unfolding of `polyhedralBox`. -/
lemma polyhedralBox_def {d : ℕ} (u : Fin d → ℝ) :
    polyhedralBox u = polyhedralFeasibleSet (1 : Matrix (Fin d) (Fin d) ℝ) u
      (0 : Matrix (Fin 0) (Fin d) ℝ) Fin.elim0 := rfl

@[simp, grind =]
lemma mem_polyhedralBox_iff {d : ℕ} {u : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ polyhedralBox u ↔ (∀ j, 0 ≤ x.ofLp j) ∧ (∀ j, x.ofLp j ≤ u j) := by
  simp only [polyhedralBox, mem_polyhedralFeasibleSet_iff, Matrix.one_mulVec]
  exact ⟨fun ⟨h0, hu, _⟩ ↦ ⟨h0, hu⟩, fun ⟨h0, hu⟩ ↦ ⟨h0, hu, fun s ↦ Fin.elim0 s⟩⟩

/-- Every `polyhedralBox u` is convex. -/
theorem convex_polyhedralBox {d : ℕ} (u : Fin d → ℝ) : Convex ℝ (polyhedralBox u) :=
  convex_polyhedralFeasibleSet _ _ _ _

/-- Every `polyhedralBox u` is compact. -/
theorem isCompact_polyhedralBox {d : ℕ} (u : Fin d → ℝ) : IsCompact (polyhedralBox u) := by
  have heq : polyhedralBox u =
      (WithLp.equiv 2 (Fin d → ℝ)).symm '' (Set.univ.pi fun j : Fin d ↦ Set.Icc (0 : ℝ) (u j)) := by
    ext x
    simp only [mem_polyhedralBox_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
    exact ⟨fun ⟨h0, hu⟩ ↦ ⟨x.ofLp, fun j ↦ ⟨h0 j, hu j⟩, rfl⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨fun j ↦ (hy j).1, fun j ↦ (hy j).2⟩⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- `polyhedralBox u` is nonempty (containing `0`) whenever `0 ≤ u j` for all `j`. -/
theorem nonempty_polyhedralBox {d : ℕ} {u : Fin d → ℝ} (hu : ∀ j, 0 ≤ u j) :
    (polyhedralBox u).Nonempty :=
  ⟨0, mem_polyhedralBox_iff.mpr ⟨fun _ ↦ le_rfl, hu⟩⟩

/-- Multi-retailer cold-chain GNEP with `n` retailers of dimension `d` sharing a quadratic
thermal risk budget `R` (`\label{eq:shared}`, `\label{eq:gnep}`). -/
@[ext]
structure MultiAgentModel (n d : ℕ) where
  /-- Per-retailer parameters `(Σ_i, H_i, a_i, α_i, c_i, γ_i, X_i)`. -/
  agents : Fin n → AgentParams d
  /-- Shared network thermal risk budget `R > 0`. -/
  riskBudget : ℝ

namespace MultiAgentModel

variable {n d : ℕ} (M : MultiAgentModel n d)

/-- Joint strategy space `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))` equipped with the
Euclidean block inner product `∑ i, inner ℝ (x i) (y i)`. -/
abbrev JointSpace (n d : ℕ) := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))

/-- Aggregate network thermal risk `∑ i, x_iᵀ Σ_i x_i` (`\label{eq:shared}`). -/
def aggregateRisk (x : JointSpace n d) : ℝ :=
  ∑ i : Fin n, quadForm (M.agents i).sigma (x.ofLp i)

/-- Definitional unfolding of `MultiAgentModel.aggregateRisk`. -/
lemma aggregateRisk_def :
    M.aggregateRisk = fun x ↦ ∑ i : Fin n, quadForm (M.agents i).sigma (x.ofLp i) := rfl

@[simp, grind =]
lemma aggregateRisk_apply (x : JointSpace n d) :
    M.aggregateRisk x = ∑ i : Fin n, quadForm (M.agents i).sigma (x.ofLp i) := rfl

/-- Shared risk-budget constraint function `g(x) = ∑ i, x_iᵀ Σ_i x_i - R` (`\label{eq:shared}`). -/
def sharedRiskConstraint (x : JointSpace n d) : ℝ :=
  M.aggregateRisk x - M.riskBudget

/-- Definitional unfolding of `MultiAgentModel.sharedRiskConstraint`. -/
lemma sharedRiskConstraint_def :
    M.sharedRiskConstraint = fun x ↦ M.aggregateRisk x - M.riskBudget := rfl

@[simp, grind =]
lemma sharedRiskConstraint_apply (x : JointSpace n d) :
    M.sharedRiskConstraint x = M.aggregateRisk x - M.riskBudget := rfl

/-- Joint feasible set `C = {x ∈ ∏_i X_i : g(x) ≤ 0}` (`\label{eq:shared}`). -/
def jointFeasibleSet : Set (JointSpace n d) :=
  {x | (∀ i, x.ofLp i ∈ (M.agents i).feasible) ∧ M.sharedRiskConstraint x ≤ 0}

/-- Definitional unfolding of `MultiAgentModel.jointFeasibleSet`. -/
lemma jointFeasibleSet_def :
    M.jointFeasibleSet =
      {x | (∀ i, x.ofLp i ∈ (M.agents i).feasible) ∧ M.sharedRiskConstraint x ≤ 0} := rfl

@[simp, grind =]
lemma mem_jointFeasibleSet_iff {x : JointSpace n d} :
    x ∈ M.jointFeasibleSet ↔
      (∀ i, x.ofLp i ∈ (M.agents i).feasible) ∧ M.sharedRiskConstraint x ≤ 0 := Iff.rfl

/-- Continuity of `aggregateRisk`. -/
@[fun_prop]
theorem continuous_aggregateRisk : Continuous M.aggregateRisk := by
  rw [aggregateRisk_def]
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun x : JointSpace n d ↦ ∑ i ∈ s, quadForm (M.agents i).sigma (x.ofLp i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t hat ih =>
      have heq : (fun x : JointSpace n d ↦
          ∑ i ∈ insert a t, quadForm (M.agents i).sigma (x.ofLp i)) =
          fun x ↦ quadForm (M.agents a).sigma (x.ofLp a) +
            ∑ i ∈ t, quadForm (M.agents i).sigma (x.ofLp i) :=
        funext fun x ↦ Finset.sum_insert hat
      rw [heq]
      exact ((continuous_quadForm (M.agents a).sigma).comp (PiLp.continuous_apply 2 _ a)).add ih
  exact hsum Finset.univ

/-- Continuity of `sharedRiskConstraint`. -/
@[fun_prop]
theorem continuous_sharedRiskConstraint : Continuous M.sharedRiskConstraint :=
  M.continuous_aggregateRisk.sub continuous_const

/-- Convexity of `sharedRiskConstraint` when every `Σ_i` is positive semidefinite. -/
theorem convexOn_sharedRiskConstraint (hS : ∀ i, (M.agents i).sigma.PosSemidef) :
    ConvexOn ℝ Set.univ M.sharedRiskConstraint := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sharedRiskConstraint_apply, aggregateRisk_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, quadForm (M.agents i).sigma ((a • x + b • y).ofLp i) ≤
      ∑ i : Fin n, (a * quadForm (M.agents i).sigma (x.ofLp i) +
        b * quadForm (M.agents i).sigma (y.ofLp i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci := (convexOn_quadForm (hS i) convex_univ).2 (Set.mem_univ (x.ofLp i))
      (Set.mem_univ (y.ofLp i)) ha hb hab
    simpa [smul_eq_mul] using hci
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hR : a * M.riskBudget + b * M.riskBudget = M.riskBudget := by rw [← add_mul, hab, one_mul]
  linarith

/-- Convexity of the joint feasible set `C` when each `X_i` is convex and each `Σ_i` is PSD. -/
theorem convex_jointFeasibleSet (hX : ∀ i, Convex ℝ (M.agents i).feasible)
    (hS : ∀ i, (M.agents i).sigma.PosSemidef) : Convex ℝ M.jointFeasibleSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ hX i (hx.1 i) (hy.1 i) ha hb hab, ?_⟩
  have hconv := (M.convexOn_sharedRiskConstraint hS).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hle : a * M.sharedRiskConstraint x + b * M.sharedRiskConstraint y ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2) (mul_nonpos_of_nonneg_of_nonpos hb hy.2)
  exact hconv.trans hle

/-- Closedness of `jointFeasibleSet` when each `X_i` is closed. -/
theorem isClosed_jointFeasibleSet (hX : ∀ i, IsClosed (M.agents i).feasible) :
    IsClosed M.jointFeasibleSet := by
  have hprod : IsClosed {x : JointSpace n d | ∀ i, x.ofLp i ∈ (M.agents i).feasible} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (hX i).preimage (PiLp.continuous_apply 2 _ i)
  have hsub : IsClosed {x : JointSpace n d | M.sharedRiskConstraint x ≤ 0} :=
    isClosed_le M.continuous_sharedRiskConstraint continuous_const
  exact hprod.inter hsub

/-- Compactness of `jointFeasibleSet` when each `X_i` is compact (`\label{ssec:gnep}`). -/
theorem isCompact_jointFeasibleSet (hX : ∀ i, IsCompact (M.agents i).feasible) :
    IsCompact M.jointFeasibleSet := by
  let P : Set (JointSpace n d) := {x | ∀ i, x.ofLp i ∈ (M.agents i).feasible}
  have hP_comp : IsCompact P := by
    have hpi : IsCompact (Set.univ.pi fun i : Fin n ↦ (M.agents i).feasible) :=
      isCompact_univ_pi hX
    have heq : P = (WithLp.equiv 2 (∀ _ : Fin n, EuclideanSpace ℝ (Fin d))).symm ''
        (Set.univ.pi fun i : Fin n ↦ (M.agents i).feasible) := by
      ext x
      simp only [P, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
    rw [heq]
    exact hpi.image (PiLp.continuous_toLp 2 _)
  have hsub_closed : IsClosed {x : JointSpace n d | M.sharedRiskConstraint x ≤ 0} :=
    isClosed_le M.continuous_sharedRiskConstraint continuous_const
  exact hP_comp.inter_right hsub_closed

/-- Rival-constrained strategy update: replace player `i`'s component in `x` with `xi`. -/
def updateAgent (x : JointSpace n d) (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)) :
    JointSpace n d :=
  WithLp.toLp 2 (Function.update x.ofLp i xi)

/-- Definitional unfolding of `MultiAgentModel.updateAgent`. -/
lemma updateAgent_def (x : JointSpace n d) (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)) :
    updateAgent x i xi = WithLp.toLp 2 (Function.update x.ofLp i xi) := rfl

@[simp, grind =]
lemma updateAgent_ofLp (x : JointSpace n d) (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)) :
    (updateAgent x i xi).ofLp = Function.update x.ofLp i xi := rfl

@[simp]
lemma updateAgent_same (x : JointSpace n d) (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)) :
    (updateAgent x i xi).ofLp i = xi := by
  simp [updateAgent]

lemma updateAgent_ne (x : JointSpace n d) {i j : Fin n} (hji : j ≠ i)
    (xi : EuclideanSpace ℝ (Fin d)) :
    (updateAgent x i xi).ofLp j = x.ofLp j := by
  simp [updateAgent, hji]

/-- A joint allocation `x⋆` is a Generalized Nash Equilibrium (GNEP) solution (`\label{eq:gnep}`)
if `x⋆ ∈ C` and no retailer `i` can strictly lower `φ_i` by a unilateral deviation keeping the
joint vector in `C`. -/
def IsGNEPSolution (xStar : JointSpace n d) : Prop :=
  xStar ∈ M.jointFeasibleSet ∧
    ∀ (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)),
      updateAgent xStar i xi ∈ M.jointFeasibleSet →
        (M.agents i).efficiency (xStar.ofLp i) ≤ (M.agents i).efficiency xi

/-- Definitional unfolding of `MultiAgentModel.IsGNEPSolution`. -/
lemma isGNEPSolution_def (xStar : JointSpace n d) :
    M.IsGNEPSolution xStar =
      (xStar ∈ M.jointFeasibleSet ∧
        ∀ (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)),
          updateAgent xStar i xi ∈ M.jointFeasibleSet →
            (M.agents i).efficiency (xStar.ofLp i) ≤ (M.agents i).efficiency xi) := rfl

@[simp, grind =]
lemma isGNEPSolution_iff {xStar : JointSpace n d} :
    M.IsGNEPSolution xStar ↔
      xStar ∈ M.jointFeasibleSet ∧
        ∀ (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)),
          updateAgent xStar i xi ∈ M.jointFeasibleSet →
            (M.agents i).efficiency (xStar.ofLp i) ≤ (M.agents i).efficiency xi := Iff.rfl

end MultiAgentModel

end MultiAgent

/-! ### Concrete Non-Degenerate Intended-Domain Witness with Non-Commuting `(Σ, H)` -/

section NoncommutingWitness

/-- Concrete 2-subgroup loading vector `b = ![1, 2]` for a non-commuting cold-chain witness. -/
def witnessLoading : Fin 2 → ℝ := ![1, 2]

/-- Concrete 2-subgroup idiosyncratic variance diagonal `dDiag = ![1, 1]`. -/
def witnessIdioDiag : Fin 2 → ℝ := ![1, 1]

/-- Concrete 2×2 co-allocation cost matrix `H = diag(1, 3)` (positive definite, non-scalar). -/
def witnessCostMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]

/-- Concrete 2D compact polyhedral feasible box `[0, 1] × [0, 1]`. -/
def witnessFeasibleBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  polyhedralBox ![1, 1]

/-- Concrete non-degenerate single-agent parameters with non-commuting `(Σ, H)`
(`Σ = b bᵀ + I₂`, `H = diag(1, 3)`, `γ = 1`). -/
def noncommutingAgentParams : AgentParams 2 where
  sigma := oneFactorRiskMatrix witnessLoading witnessIdioDiag
  costMat := witnessCostMatrix
  numLin := WithLp.toLp 2 ![1, 1]
  numConst := 1
  denLin := WithLp.toLp 2 ![1, 1]
  denConst := 1
  feasible := witnessFeasibleBox

/-- `noncommutingAgentParams` satisfies the regularity condition `\label{ass:reg}`
(`IsRegular`). -/
theorem isRegular_noncommutingAgentParams : noncommutingAgentParams.IsRegular := by
  refine ⟨?_, witnessLoading, witnessIdioDiag,
    fun j ↦ by fin_cases j <;> norm_num [witnessIdioDiag], rfl⟩
  rw [noncommutingAgentParams, witnessCostMatrix, Matrix.posDef_diagonal_iff]
  intro j; fin_cases j <;> norm_num

/-- `Σ` and `H` in `noncommutingAgentParams` do not commute (`\label{rem:noncommut}`):
`(Σ H - H Σ)₀₁ = 4 ≠ 0`. -/
theorem noncommutingAgentParams_not_commute :
    noncommutingAgentParams.sigma * noncommutingAgentParams.costMat ≠
      noncommutingAgentParams.costMat * noncommutingAgentParams.sigma := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [noncommutingAgentParams, oneFactorRiskMatrix, witnessLoading, witnessIdioDiag,
    witnessCostMatrix, Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Matrix.diagonal_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Concrete 2-retailer non-degenerate `MultiAgentModel` with shared budget `R = 20`. -/
def noncommutingMultiAgentModel : MultiAgentModel 2 2 where
  agents := fun _ ↦ noncommutingAgentParams
  riskBudget := 20

/-- The feasible set `witnessFeasibleBox` is compact, convex, and nonempty. -/
theorem witnessFeasibleBox_compact_convex_nonempty :
    IsCompact witnessFeasibleBox ∧ Convex ℝ witnessFeasibleBox ∧ witnessFeasibleBox.Nonempty :=
  ⟨isCompact_polyhedralBox _, convex_polyhedralBox _,
    nonempty_polyhedralBox fun j ↦ by fin_cases j <;> norm_num⟩

/-- The joint feasible set of `noncommutingMultiAgentModel` is nonempty (contains `0`),
compact, and convex. -/
theorem noncommutingMultiAgentModel_jointFeasibleSet_props :
    noncommutingMultiAgentModel.jointFeasibleSet.Nonempty ∧
      IsCompact noncommutingMultiAgentModel.jointFeasibleSet ∧
      Convex ℝ noncommutingMultiAgentModel.jointFeasibleSet := by
  obtain ⟨hcomp, hconv, _⟩ := witnessFeasibleBox_compact_convex_nonempty
  refine ⟨⟨0, fun _ ↦ mem_polyhedralBox_iff.mpr ⟨fun _ ↦ le_rfl,
      fun j ↦ by fin_cases j <;> norm_num⟩, ?_⟩,
    noncommutingMultiAgentModel.isCompact_jointFeasibleSet (fun _ ↦ hcomp),
    noncommutingMultiAgentModel.convex_jointFeasibleSet (fun _ ↦ hconv)
      (fun _ ↦ isRegular_noncommutingAgentParams.sigma_posSemidef)⟩
  simp [MultiAgentModel.sharedRiskConstraint_apply, MultiAgentModel.aggregateRisk_apply,
    noncommutingMultiAgentModel]

end NoncommutingWitness

end

end Papers.arxiv_2610_36350
