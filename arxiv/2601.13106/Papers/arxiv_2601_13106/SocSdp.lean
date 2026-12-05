module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Lipardi, David Mestel, Georgios
   Stamoulis, "Product-State Approximation Algorithms for the Transverse Field Ising Model",
   arXiv:2601.13106, https://arxiv.org/abs/2601.13106. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2601_13106.Model
import CslibFrontier.Foundations.Analysis.Normed.UnitSphere
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# SOC-SDP Relaxation and Grothendieck's Identity

This module formalizes Section 4 (the anticommutation tradeoff, the SOC-SDP relaxation, and its
soundness upper-bounding `OPT`) together with Grothendieck's Identity (Lemma 3) and the
Goemans–Williamson constant `α_GW` (Definition 2) from *Product-State Approximation Algorithms
for the Transverse Field Ising Model* (`arXiv:2601.13106`).

## Main definitions

* `SocSdpMatrixFeasible`, `SocSdpSolution`: matrix and Gram-vector formulations of the SOC-SDP
  relaxation (Definition 1).
* `sdpEdgeT`, `sdpEdgeTerm`, `sdpFieldTerm`, `sdpEdgeObj`, `sdpFieldObj`, `sdpObj`, `sdpOpt`:
  the SOC-SDP objective decomposition `SDP = SDP_E + SDP_X` and optimum.
* `grothendieckK`, `hyperplaneSign`: the Grothendieck kernel `K(t) = (2/π) arcsin(t)` and
  Gaussian hyperplane rounding signs `s_i = sign(⟨g, u_i⟩)`.
* `ratioA`, `alphaGW`: `R_A(t) = (1 + K(t)) / (1 + t)` and `α_GW = min_{t ∈ [0, 1]} R_A(t)`.

## Main results

* `anticomm_tradeoff`: Lemma 1 (`anticomm`), `⟨A⟩_ρ² + ⟨B⟩_ρ² ≤ 1` for anticommuting Hermitian
  involutions `A, B`.
* `exists_socSdpSolution_of_matrixFeasible`, `exists_optimal_socSdpSolution`: equivalence between
  PSD Gram matrices and unit vectors, and attainment of `sdpOpt`.
* `densityMatrix_to_socSdpSolution`, `tfimOpt_le_sdpOpt`: Lemma 2 (`sdpopt`), `SDP ≥ OPT` for
  arbitrary coupling sign patterns `J_{ij} ∈ {-1, +1}`.
* `grothendieck_identity`: Lemma 3 (`grothendieck`), `E[s_i s_j] = K(⟨u_i, u_j⟩)`.
* `exists_isMinOn_ratioA`, `alphaGW_mul_le_one_add_grothendieckK`, `lt_alphaGW`, `alphaGW_lt`:
  properties and certified bounds `0.87856 < α_GW < 0.87857`.
-/

public section

namespace Papers.arxiv_2601_13106

open Matrix Finset MeasureTheory ProbabilityTheory Real Set Cslib.Quantum
open Cslib.Algorithms.Lean.MaxCut
open scoped RealInnerProductSpace ComplexOrder MatrixOrder

private theorem ofReal_nonneg_iff' (r : ℝ) : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  rw [Complex.le_def]
  simp

/-! ### Section 4.1: The anticommutation tradeoff inequality (Lemma 1) -/

/-- **Lemma 1 (`anticomm`, `main.tex:332-349`)**: if `A` and `B` are Hermitian involutions
(`A² = B² = I`) that anticommute (`A B = -B A`), then for every density matrix `ρ`,
`⟨A⟩_ρ² + ⟨B⟩_ρ² ≤ 1`. -/
theorem anticomm_tradeoff {ι : Type*} [Fintype ι] [DecidableEq ι] {A B ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA2 : A * A = 1) (hB2 : B * B = 1)
    (hAB : A * B = -(B * A)) (hρ : IsDensityMatrix ρ) :
    expectVal ρ A ^ 2 + expectVal ρ B ^ 2 ≤ 1 := by
  set a : ℝ := expectVal ρ A
  set b : ℝ := expectVal ρ B
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · have : a ^ 2 + b ^ 2 = 0 := by rw [← hr_sq, ← hr0]; ring
    linarith
  · let M : Matrix ι ι ℂ := (a : ℂ) • A + (b : ℂ) • B
    have hM_herm : M.IsHermitian := by
      unfold M
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, hA.eq, hB.eq]
      simp [Complex.conj_ofReal]
    have hM_sq : M * M = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      unfold M
      have hcross : A * B + B * A = 0 := by rw [hAB, neg_add_cancel]
      calc ((a : ℂ) • A + (b : ℂ) • B) * ((a : ℂ) • A + (b : ℂ) • B)
          = ((a : ℂ) * (a : ℂ)) • (A * A) + ((b : ℂ) * (b : ℂ)) • (B * B) +
              ((a : ℂ) * (b : ℂ)) • (A * B + B * A) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        _ = (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
            rw [hA2, hB2, hcross, smul_zero, add_zero]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
        _ = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by rw [hr_sq]
    let Q : Matrix ι ι ℂ := (r : ℂ) • (1 : Matrix ι ι ℂ) - M
    have hQ_herm : Q.IsHermitian := by
      unfold Q
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hM_herm.eq]
      simp [Complex.conj_ofReal]
    have hQ_sq : Q * Q = ((2 * r : ℝ) : ℂ) • Q := by
      unfold Q
      calc ((r : ℂ) • 1 - M) * ((r : ℂ) • 1 - M)
          = ((r : ℂ) * (r : ℂ)) • (1 : Matrix ι ι ℂ) - (r : ℂ) • M - (r : ℂ) • M + M * M := by
            simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Matrix.one_mul, Matrix.mul_one]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = ((2 * r : ℝ) : ℂ) • ((r : ℂ) • 1 - M) := by
            rw [hM_sq]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
    have hQ_psd : Q.PosSemidef := by
      have hinv : Q = (((2 * r)⁻¹ : ℝ) : ℂ) • (Q * Qᴴ) := by
        rw [hQ_herm.eq, hQ_sq, smul_smul]
        have h1 : (((2 * r)⁻¹ : ℝ) : ℂ) * ((2 * r : ℝ) : ℂ) = 1 := by
          norm_cast
          exact inv_mul_cancel₀ (by positivity)
        rw [h1, one_smul]
      rw [hinv]
      exact (Matrix.posSemidef_self_mul_conjTranspose Q).smul
        ((ofReal_nonneg_iff' _).mpr (by positivity))
    have hnn := expectVal_nonneg hρ.posSemidef hQ_psd
    have hQ_val : expectVal ρ Q = r - (a ^ 2 + b ^ 2) := by
      unfold Q M
      rw [expectVal_sub, expectVal_real_smul, expectVal_one hρ, mul_one,
        expectVal_add, expectVal_real_smul, expectVal_real_smul]
      ring
    rw [hQ_val, ← hr_sq] at hnn
    have hr_le : r ≤ 1 := by nlinarith
    rw [← hr_sq]
    nlinarith

/-! ### Section 4.2: The SOC-SDP relaxation (Definition 1 and Lemma 2) -/

section SocSdpSection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Definition 1 (`def:socsdp`, matrix form)**: feasibility of `(x, C)` for the SOC-SDP
relaxation of a TFIM instance (`C ⪰ 0`, `C_{ii} = 1`, `x_i ∈ [-1, 1]`, and
`x_i² + C_{ij}² ≤ 1` for all incident edges `{i, j} ∈ E`). -/
structure SocSdpMatrixFeasible (inst : TFIMInstance V) (x : V → ℝ) (C : Matrix V V ℝ) : Prop where
  /-- The correlation matrix `C` is positive semidefinite. -/
  posSemidef : C.PosSemidef
  /-- Unit diagonal entries `C_{ii} = 1`. -/
  diag_eq_one : ∀ i, C i i = 1
  /-- Field variables satisfy `x_i ∈ [-1, 1]`. -/
  x_mem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1
  /-- Second-order cone anticommutation constraints `x_i² + C_{ij}² ≤ 1` for `{i, j} ∈ E`. -/
  soc : ∀ {i j : V}, s(i, j) ∈ inst.edges → x i ^ 2 + C i j ^ 2 ≤ 1

/-- Matrix-form SOC-SDP objective value (Eq. `sdpobj`). -/
noncomputable def sdpMatrixObj (inst : TFIMInstance V) (x : V → ℝ) (C : Matrix V V ℝ) : ℝ :=
  (∑ e ∈ inst.edges, inst.w e *
    ((1 - inst.J e * Sym2.lift ⟨fun i j ↦ (C i j + C j i) / 2,
      fun _ _ ↦ by ring⟩ e) / 2)) +
  ∑ i, inst.h i * ((1 + x i) / 2)

/-- **Definition 1 (`def:socsdp`, Gram-vector form)**: a feasible SOC-SDP solution `(x, u)` with
unit vectors `u : V → F` in a real inner product space `F`. -/
@[ext] structure SocSdpSolution (inst : TFIMInstance V) (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  /-- Field marginal variables `x_i ∈ [-1, 1]`. -/
  x : V → ℝ
  /-- Unit vectors `u_i ∈ F` realizing the Gram matrix `c_{ij} = ⟨u_i, u_j⟩`. -/
  u : V → F
  /-- Each vector `u_i` has unit norm. -/
  norm_u : ∀ i, ‖u i‖ = 1
  /-- Field variables lie in `[-1, 1]`. -/
  x_mem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1
  /-- Second-order cone constraints `x_i² + ⟨u_i, u_j⟩² ≤ 1` for every edge `{i, j} ∈ E`. -/
  soc : ∀ {i j : V}, s(i, j) ∈ inst.edges → x i ^ 2 + ⟪u i, u j⟫ ^ 2 ≤ 1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Gram matrix `C_{ij} = ⟨u_i, u_j⟩` of a vector SOC-SDP solution. -/
noncomputable def SocSdpSolution.gramMatrix {inst : TFIMInstance V}
    (sol : SocSdpSolution inst F) : Matrix V V ℝ :=
  fun i j ↦ ⟪sol.u i, sol.u j⟫

/-- Every `SocSdpSolution` induces a `SocSdpMatrixFeasible` Gram matrix. -/
theorem SocSdpSolution.matrixFeasible {inst : TFIMInstance V} (sol : SocSdpSolution inst F) :
    SocSdpMatrixFeasible inst sol.x sol.gramMatrix where
  posSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun b ↦ ?_⟩
    · ext i j
      simp [conjTranspose_apply, SocSdpSolution.gramMatrix, real_inner_comm]
    · have hnorm : star b ⬝ᵥ (sol.gramMatrix *ᵥ b) = ‖∑ i, b i • sol.u i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, mulVec,
          star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [SocSdpSolution.gramMatrix]
        ring
      rw [hnorm]
      positivity
  diag_eq_one i := by
    simp [SocSdpSolution.gramMatrix, sol.norm_u i]
  x_mem := sol.x_mem
  soc := sol.soc

/-- Gram factorization: every matrix-feasible `(x, C)` admits a unit-vector `SocSdpSolution` in
`EuclideanSpace ℝ V` with `⟨u_i, u_j⟩ = C_{ij}`. -/
theorem exists_socSdpSolution_of_matrixFeasible {inst : TFIMInstance V} {x : V → ℝ}
    {C : Matrix V V ℝ} (hfeas : SocSdpMatrixFeasible inst x C) :
    ∃ sol : SocSdpSolution inst (EuclideanSpace ℝ V),
      sol.x = x ∧ ∀ i j, ⟪sol.u i, sol.u j⟫ = C i j := by
  let S : Matrix V V ℝ := CFC.sqrt C
  have hS : S * Sᵀ = C := hfeas.posSemidef.sqrt_mul_transpose_sqrt
  let u : V → EuclideanSpace ℝ V := fun i ↦ WithLp.toLp 2 (fun k ↦ S i k)
  have hinner : ∀ i j, ⟪u i, u j⟫ = C i j := fun i j ↦ by
    have h1 : (S * Sᵀ) i j = C i j := congr_fun (congr_fun hS i) j
    rw [← h1, Matrix.mul_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.transpose_apply, u]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hnorm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner i i, hfeas.diag_eq_one i]
    nlinarith [norm_nonneg (u i)]
  refine ⟨⟨x, u, hnorm, hfeas.x_mem, fun he ↦ by rw [hinner]; exact hfeas.soc he⟩, rfl, hinner⟩

/-- Signed edge correlation `t_{ij} = -J_{ij} ⟨u_i, u_j⟩`. -/
noncomputable def sdpEdgeT (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    (e : Sym2 V) : ℝ :=
  -inst.J e * Sym2.lift ⟨fun i j ↦ ⟪sol.u i, sol.u j⟫, fun _ _ ↦ real_inner_comm _ _⟩ e

/-- Explicit formula for `sdpEdgeT` on `s(i, j)`. -/
theorem sdpEdgeT_mk (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (i j : V) :
    sdpEdgeT inst sol s(i, j) = -inst.J s(i, j) * ⟪sol.u i, sol.u j⟫ := by rfl

/-- `t_{ij} ∈ [-1, 1]` for every edge `e ∈ E`. -/
theorem sdpEdgeT_mem_Icc (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    {e : Sym2 V} (he : e ∈ inst.edges) : sdpEdgeT inst sol e ∈ Set.Icc (-1 : ℝ) 1 := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [sdpEdgeT_mk]
    have hcs : |⟪sol.u i, sol.u j⟫| ≤ 1 := by
      simpa [sol.norm_u i, sol.norm_u j] using abs_real_inner_le_norm (sol.u i) (sol.u j)
    have hJ : |-inst.J s(i, j)| = 1 := by rw [abs_neg, inst.abs_J he]
    have habs : |-inst.J s(i, j) * ⟪sol.u i, sol.u j⟫| ≤ 1 := by
      rw [abs_mul, hJ, one_mul]; exact hcs
    exact abs_le.mp habs

/-- Single-edge SOC-SDP contribution `SDP_E[i, j] = w_{ij} (1 + t_{ij}) / 2`. -/
noncomputable def sdpEdgeTerm (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    (e : Sym2 V) : ℝ :=
  inst.w e * ((1 + sdpEdgeT inst sol e) / 2)

/-- Single-vertex SOC-SDP field contribution `SDP_X[i] = h_i (1 + x_i) / 2`. -/
noncomputable def sdpFieldTerm (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    (i : V) : ℝ :=
  inst.h i * ((1 + sol.x i) / 2)

/-- Total Ising (edge) part `SDP_E = ∑_{e ∈ E} SDP_E[e]`. -/
noncomputable def sdpEdgeObj (inst : TFIMInstance V) (sol : SocSdpSolution inst F) : ℝ :=
  ∑ e ∈ inst.edges, sdpEdgeTerm inst sol e

/-- Total field part `SDP_X = ∑_{i ∈ V} SDP_X[i]`. -/
noncomputable def sdpFieldObj (inst : TFIMInstance V) (sol : SocSdpSolution inst F) : ℝ :=
  ∑ i, sdpFieldTerm inst sol i

/-- Total SOC-SDP objective `SDP = SDP_E + SDP_X`. -/
noncomputable def sdpObj (inst : TFIMInstance V) (sol : SocSdpSolution inst F) : ℝ :=
  sdpEdgeObj inst sol + sdpFieldObj inst sol

/-- `SDP_E` unfolds to the sum of edge terms. -/
theorem sdpEdgeObj_eq (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    sdpEdgeObj inst sol = ∑ e ∈ inst.edges, sdpEdgeTerm inst sol e := by rfl

/-- `SDP_X` unfolds to the sum of field terms. -/
theorem sdpFieldObj_eq (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    sdpFieldObj inst sol = ∑ i, sdpFieldTerm inst sol i := by rfl

/-- `SDP = SDP_E + SDP_X`. -/
theorem sdpObj_eq (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    sdpObj inst sol = sdpEdgeObj inst sol + sdpFieldObj inst sol := by rfl

/-- `SDP_E[e] = w_e (1 + t_e) / 2`. -/
theorem sdpEdgeTerm_eq (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (e : Sym2 V) :
    sdpEdgeTerm inst sol e = inst.w e * ((1 + sdpEdgeT inst sol e) / 2) := by rfl

/-- `SDP_X[i] = h_i (1 + x_i) / 2`. -/
theorem sdpFieldTerm_eq (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (i : V) :
    sdpFieldTerm inst sol i = inst.h i * ((1 + sol.x i) / 2) := by rfl

/-- `SDP_E ≥ 0`. -/
theorem sdpEdgeObj_nonneg (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    0 ≤ sdpEdgeObj inst sol := by
  refine Finset.sum_nonneg fun e he ↦ ?_
  have ht := (sdpEdgeT_mem_Icc inst sol he).1
  exact mul_nonneg (inst.w_nonneg e he) (by linarith)

/-- `SDP_X ≥ 0`. -/
theorem sdpFieldObj_nonneg (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    0 ≤ sdpFieldObj inst sol := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hx := (sol.x_mem i).1
  exact mul_nonneg (inst.h_nonneg i) (by linarith)

/-- `SDP ≥ 0`. -/
theorem sdpObj_nonneg (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    0 ≤ sdpObj inst sol :=
  add_nonneg (sdpEdgeObj_nonneg inst sol) (sdpFieldObj_nonneg inst sol)

/-- Vector objective `sdpObj` equals matrix objective `sdpMatrixObj` on the Gram matrix. -/
theorem sdpObj_eq_sdpMatrixObj (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    sdpObj inst sol = sdpMatrixObj inst sol.x sol.gramMatrix := by
  unfold sdpObj sdpEdgeObj sdpFieldObj sdpEdgeTerm sdpFieldTerm sdpMatrixObj
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [sdpEdgeT_mk, Sym2.lift_mk, SocSdpSolution.gramMatrix,
      real_inner_comm (sol.u j) (sol.u i)]
    ring

/-- The optimal SOC-SDP value `SDP* = sup { sdpMatrixObj x C | SocSdpMatrixFeasible x C }`. -/
noncomputable def sdpOpt (inst : TFIMInstance V) : ℝ :=
  sSup { v : ℝ | ∃ x C, SocSdpMatrixFeasible inst x C ∧ sdpMatrixObj inst x C = v }

/-- Every `SocSdpMatrixFeasible` objective is bounded above by `edgeWeightSum + fieldWeightSum`. -/
theorem sdpMatrixObj_le (inst : TFIMInstance V) {x : V → ℝ} {C : Matrix V V ℝ}
    (hfeas : SocSdpMatrixFeasible inst x C) :
    sdpMatrixObj inst x C ≤ edgeWeightSum inst + fieldWeightSum inst := by
  obtain ⟨sol, hx, hC⟩ := exists_socSdpSolution_of_matrixFeasible hfeas
  have heq : sdpMatrixObj inst x C = sdpObj inst sol := by
    rw [sdpObj_eq_sdpMatrixObj, hx]
    congr 1; ext i j; exact (hC i j).symm
  rw [heq, sdpObj, sdpEdgeObj, sdpFieldObj, edgeWeightSum_eq, fieldWeightSum_eq]
  refine add_le_add (Finset.sum_le_sum fun e he ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
  · have ht := (sdpEdgeT_mem_Icc inst sol he).2
    have hw := inst.w_nonneg e he
    unfold sdpEdgeTerm; nlinarith
  · have hx1 := (sol.x_mem i).2
    have hh := inst.h_nonneg i
    unfold sdpFieldTerm; nlinarith

/-- Every `SocSdpSolution` has objective at most `sdpOpt`. -/
theorem sdpObj_le_sdpOpt (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    sdpObj inst sol ≤ sdpOpt inst := by
  rw [sdpObj_eq_sdpMatrixObj, sdpOpt]
  refine le_csSup ?_ ⟨sol.x, sol.gramMatrix, sol.matrixFeasible, rfl⟩
  exact ⟨edgeWeightSum inst + fieldWeightSum inst, by
    rintro _ ⟨x, C, hfeas, rfl⟩; exact sdpMatrixObj_le inst hfeas⟩

private theorem continuous_finset_sum_aux {X α : Type*} [TopologicalSpace X] (t : Finset α)
    (g : α → X → ℝ) (hg : ∀ a ∈ t, Continuous (g a)) :
    Continuous (fun p ↦ ∑ a ∈ t, g a p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun p ↦ ∑ x ∈ insert a s, g x p) = fun p ↦ g a p + ∑ x ∈ s, g x p :=
      funext fun p ↦ Finset.sum_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self _ _)).add
      (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))

/-- Attainment of `sdpOpt`: there exists a feasible `SocSdpSolution` in `EuclideanSpace ℝ V`
achieving `sdpObj inst sol = sdpOpt inst`. -/
theorem exists_optimal_socSdpSolution (inst : TFIMInstance V) :
    ∃ sol : SocSdpSolution inst (EuclideanSpace ℝ V), sdpObj inst sol = sdpOpt inst := by
  let S : Set ((V → ℝ) × (V → EuclideanSpace ℝ V)) :=
    { p | (∀ i, ‖p.2 i‖ = 1) ∧ (∀ i, p.1 i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ {i j : V}, s(i, j) ∈ inst.edges → p.1 i ^ 2 + ⟪p.2 i, p.2 j⟫ ^ 2 ≤ 1 }
  let f : (V → ℝ) × (V → EuclideanSpace ℝ V) → ℝ := fun p ↦
    (∑ e ∈ inst.edges, inst.w e * ((1 - inst.J e *
      Sym2.lift ⟨fun i j ↦ ⟪p.2 i, p.2 j⟫, fun _ _ ↦ real_inner_comm _ _⟩ e) / 2)) +
    ∑ i, inst.h i * ((1 + p.1 i) / 2)
  have hS_ne : S.Nonempty := by
    let u₀ : V → EuclideanSpace ℝ V := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hu₀_inner : ∀ i j, ⟪u₀ i, u₀ j⟫ = if i = j then 1 else 0 := fun i j ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, u₀]
      change ∑ k : V, (Pi.single j (1 : ℝ) : V → ℝ) k * (Pi.single i (1 : ℝ) : V → ℝ) k = _
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · simp
    refine ⟨(fun _ ↦ 0, u₀), fun i ↦ ?_, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    · have hsq : ‖u₀ i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hu₀_inner i i, ite_eq_left rfl]
      nlinarith [norm_nonneg (u₀ i)]
    · intro i j hij
      have hne : i ≠ j := fun h ↦ inst.loopless _ hij (by simp [h])
      rw [hu₀_inner i j, ite_eq_right hne]
      norm_num
  have hS_compact : IsCompact S := by
    let K : Set ((V → ℝ) × (V → EuclideanSpace ℝ V)) :=
      (Set.univ.pi fun _ : V ↦ Set.Icc (-1 : ℝ) 1) ×ˢ
        { u : V → EuclideanSpace ℝ V | ∀ i, ‖u i‖ = 1 }
    have hK : IsCompact K :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (NormedSpace.isCompact_unitSphereFun V (EuclideanSpace ℝ V))
    have hsub : S ⊆ K := fun p hp ↦ ⟨fun i _ ↦ hp.2.1 i, hp.1⟩
    have hclosed : IsClosed S := by
      have h1 : IsClosed { p : (V → ℝ) × (V → EuclideanSpace ℝ V) | ∀ i, ‖p.2 i‖ = 1 } := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i ↦
          isClosed_eq (by fun_prop) continuous_const
      have h2 : IsClosed { p : (V → ℝ) × (V → EuclideanSpace ℝ V) |
          ∀ i, p.1 i ∈ Set.Icc (-1 : ℝ) 1 } := by
        have h2eq : { p : (V → ℝ) × (V → EuclideanSpace ℝ V) |
            ∀ i, p.1 i ∈ Set.Icc (-1 : ℝ) 1 } =
            ⋂ i, (fun p : (V → ℝ) × (V → EuclideanSpace ℝ V) ↦ p.1 i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
          ext p; simp
        rw [h2eq]
        exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (by fun_prop)
      have h3 : IsClosed { p : (V → ℝ) × (V → EuclideanSpace ℝ V) |
          ∀ i j, s(i, j) ∈ inst.edges → p.1 i ^ 2 + ⟪p.2 i, p.2 j⟫ ^ 2 ≤ 1 } := by
        have : { p : (V → ℝ) × (V → EuclideanSpace ℝ V) |
            ∀ i j, s(i, j) ∈ inst.edges → p.1 i ^ 2 + ⟪p.2 i, p.2 j⟫ ^ 2 ≤ 1 } =
            ⋂ i, ⋂ j, ⋂ (_ : s(i, j) ∈ inst.edges),
              { p | p.1 i ^ 2 + ⟪p.2 i, p.2 j⟫ ^ 2 ≤ 1 } := by
          ext p; simp
        rw [this]
        refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
        exact isClosed_le (by fun_prop) continuous_const
      exact h1.inter (h2.inter h3)
    exact hK.of_isClosed_subset hclosed hsub
  have hf_cont : Continuous f := by
    unfold f
    refine Continuous.add ?_ ?_
    · refine continuous_finset_sum_aux inst.edges _ fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ i j =>
        simp only [Sym2.lift_mk]
        fun_prop
    · exact continuous_finset_sum_aux Finset.univ _ fun i _ ↦ by fun_prop
  obtain ⟨p, hpS, hpMax⟩ := hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn
  let sol : SocSdpSolution inst (EuclideanSpace ℝ V) := ⟨p.1, p.2, hpS.1, hpS.2.1, hpS.2.2⟩
  refine ⟨sol, le_antisymm (sdpObj_le_sdpOpt inst sol) ?_⟩
  rw [sdpOpt]
  refine csSup_le ⟨sdpObj inst sol, sol.x, sol.gramMatrix, sol.matrixFeasible,
    (sdpObj_eq_sdpMatrixObj inst sol).symm⟩ ?_
  rintro v ⟨x, C, hfeas, rfl⟩
  obtain ⟨sol', hx', hC'⟩ := exists_socSdpSolution_of_matrixFeasible hfeas
  have hmem : (sol'.x, sol'.u) ∈ S := ⟨sol'.norm_u, sol'.x_mem, sol'.soc⟩
  have hv : sdpMatrixObj inst x C = f (sol'.x, sol'.u) := by
    have h1 : sdpMatrixObj inst x C = sdpObj inst sol' := by
      rw [sdpObj_eq_sdpMatrixObj, hx']
      congr 1; ext i j; exact (hC' i j).symm
    rw [h1]
    unfold sdpObj sdpEdgeObj sdpFieldObj sdpEdgeTerm sdpFieldTerm f
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j => simp only [sdpEdgeT_mk, Sym2.lift_mk]; ring
  have hsol : sdpObj inst sol = f p := by
    unfold sdpObj sdpEdgeObj sdpFieldObj sdpEdgeTerm sdpFieldTerm f
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j => simp only [sdpEdgeT_mk, Sym2.lift_mk, sol]; ring
  rw [hv, hsol]
  exact isMaxOn_iff.mp hpMax _ hmem

/-- **Lemma 2 (`sdpopt`, `main.tex:395-438`, matrix form)**: every `n`-qubit density matrix `ρ`
induces a feasible solution `(x, C)` to Definition 1 with objective equal to `⟨H_TFIM'⟩_ρ`. -/
theorem densityMatrix_to_socSdpMatrixFeasible (inst : TFIMInstance V)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    let x : V → ℝ := fun i ↦ expectVal ρ (pauliXAt i)
    let C : Matrix V V ℝ := fun i j ↦ expectVal ρ (pauliZAt i * pauliZAt j)
    SocSdpMatrixFeasible inst x C ∧
      sdpMatrixObj inst x C = expectVal ρ (hamiltonianTFIM' inst) := by
  intro x C
  have hC_symm : C.IsSymm := by
    ext i j
    change expectVal ρ (pauliZAt j * pauliZAt i) = expectVal ρ (pauliZAt i * pauliZAt j)
    rw [pauliZAt_comm]
  have hC_psd : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hC_symm, fun b ↦ ?_⟩
    let Zb : Matrix (V → Bool) (V → Bool) ℂ := ∑ i, (b i : ℂ) • pauliZAt i
    have hZb_herm : Zb.IsHermitian := by
      unfold Zb
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul, (pauliZAt_isHermitian i).eq]
      simp [Complex.conj_ofReal]
    have hZb_sq : Zb * Zb =
        ∑ i, ∑ j, ((b i * b j : ℝ) : ℂ) • (pauliZAt i * pauliZAt j) := by
      unfold Zb
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    have hquad : star b ⬝ᵥ (C *ᵥ b) = expectVal ρ (Zb * Zb) := by
      rw [hZb_sq, expectVal_sum]
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [expectVal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [expectVal_real_smul]
      simp only [C]; ring
    rw [hquad]
    have hpsd : (Zb * Zb).PosSemidef := by
      have : Zb * Zb = Zb * Zbᴴ := by rw [hZb_herm.eq]
      rw [this]
      exact Matrix.posSemidef_self_mul_conjTranspose Zb
    exact expectVal_nonneg hρ.posSemidef hpsd
  have hdiag : ∀ i, C i i = 1 := fun i ↦ by
    simp [C, pauliZAt_mul_self, expectVal_one hρ]
  have hx_mem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    have hsq := anticomm_tradeoff (pauliXAt_isHermitian i) (pauliZAt_isHermitian i)
      (pauliXAt_mul_self i) (pauliZAt_mul_self i) (pauliXAt_mul_pauliZAt_self i) hρ
    exact abs_le.mp (by nlinarith [sq_nonneg (expectVal ρ (pauliZAt i)), sq_abs (x i)])
  have hsoc : ∀ {i j : V}, s(i, j) ∈ inst.edges → x i ^ 2 + C i j ^ 2 ≤ 1 := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ inst.loopless _ hij (by simp [h])
    exact anticomm_tradeoff (pauliXAt_isHermitian i) (pauliZAt_mul_isHermitian i j)
      (pauliXAt_mul_self i) (pauliZAt_mul_sq i j) (pauliXAt_anticomm_pauliZZ hne) hρ
  refine ⟨⟨hC_psd, hdiag, hx_mem, hsoc⟩, ?_⟩
  rw [sdpMatrixObj, expectVal_hamiltonianTFIM', expectVal_hamiltonianZ, expectVal_hamiltonianX]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [expectVal_projZ hρ]
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk, pauliZZ_mk, C, pauliZAt_comm j i]
      ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectVal_projX hρ]

/-- **Lemma 2 (`sdpopt`, Gram-vector form)**: every `n`-qubit density matrix `ρ` induces a
`SocSdpSolution` in `EuclideanSpace ℝ V` with objective `⟨H_TFIM'⟩_ρ`. -/
theorem densityMatrix_to_socSdpSolution (inst : TFIMInstance V)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ sol : SocSdpSolution inst (EuclideanSpace ℝ V),
      sdpObj inst sol = expectVal ρ (hamiltonianTFIM' inst) := by
  obtain ⟨hfeas, hobj⟩ := densityMatrix_to_socSdpMatrixFeasible inst hρ
  obtain ⟨sol, hx, hC⟩ := exists_socSdpSolution_of_matrixFeasible hfeas
  refine ⟨sol, ?_⟩
  rw [sdpObj_eq_sdpMatrixObj, ← hobj, hx]
  congr 1; ext i j; exact hC i j

/-- **Lemma 2 (`sdpopt`, consequence)**: `OPT = λ_max(H_TFIM') ≤ SDP` for arbitrary sign patterns
`J_{ij} ∈ {-1, +1}`. -/
theorem tfimOpt_le_sdpOpt (inst : TFIMInstance V) :
    tfimOpt inst ≤ sdpOpt inst := by
  obtain ⟨ψ, hψ, hval⟩ := exists_pureState_expectVal_eq_tfimOpt inst
  obtain ⟨sol, hsol⟩ := densityMatrix_to_socSdpSolution inst (isDensityMatrix_pureState hψ)
  rw [← hval, ← hsol]
  exact sdpObj_le_sdpOpt inst sol

end SocSdpSection

/-! ### Section 5.1: Grothendieck's Identity (Lemma 3) and `α_GW` (Definition 2) -/

/-- The Grothendieck kernel `K(t) = (2 / π) arcsin(t)`. -/
noncomputable def grothendieckK (t : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arcsin t

/-- Formula for `grothendieckK t`. -/
theorem grothendieckK_eq (t : ℝ) : grothendieckK t = (2 / Real.pi) * Real.arcsin t := by rfl

/-- `grothendieckK` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_grothendieckK : Continuous grothendieckK := by
  unfold grothendieckK; fun_prop

/-- `K` is an odd function: `K(-t) = -K(t)`. -/
theorem grothendieckK_neg (t : ℝ) : grothendieckK (-t) = -grothendieckK t := by
  simp [grothendieckK, Real.arcsin_neg]

/-- `K(0) = 0`. -/
theorem grothendieckK_zero : grothendieckK 0 = 0 := by
  simp [grothendieckK]

/-- `K(1) = 1`. -/
theorem grothendieckK_one : grothendieckK 1 = 1 := by
  simp [grothendieckK, Real.arcsin_one]

/-- `K(t) ≥ 0` for `0 ≤ t`. -/
theorem grothendieckK_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ grothendieckK t :=
  mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (Real.arcsin_nonneg.mpr ht)

/-- `K(t) ≤ 0` for `t ≤ 0`. -/
theorem grothendieckK_nonpos {t : ℝ} (ht : t ≤ 0) : grothendieckK t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two Real.pi_pos.le)
    (Real.arcsin_nonpos.mpr ht)

/-- `K(t) ≤ t` on `[0, 1]` (equivalently `sin((π/2) t) ≥ t` by concavity of `sin` on `[0, π/2]`). -/
theorem grothendieckK_le_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    grothendieckK t ≤ t := by
  have hθ0 : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.mpr h0
  have hθ1 : Real.arcsin t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two t
  have hsin := Real.mul_le_sin hθ0 hθ1
  rw [Real.sin_arcsin (by linarith) h1] at hsin
  exact hsin

/-- `t ≤ K(t)` on `[-1, 0]`. -/
theorem self_le_grothendieckK {t : ℝ} (h1 : -1 ≤ t) (h0 : t ≤ 0) :
    t ≤ grothendieckK t := by
  have h := grothendieckK_le_self (t := -t) (by linarith) (by linarith)
  rw [grothendieckK_neg] at h
  linarith

/-- Hyperplane rounding sign `s_i(g) = +1` if `0 ≤ ⟨u_i, g⟩` else `-1`. -/
noncomputable def hyperplaneSign {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : V → F) (g : F) (i : V) : ℝ :=
  if hyperplaneSide u g i then 1 else -1

/-- `s_i(g) ∈ {-1, +1}`, hence `s_i(g)² = 1`. -/
theorem hyperplaneSign_sq {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : V → F) (g : F) (i : V) : hyperplaneSign u g i ^ 2 = 1 := by
  unfold hyperplaneSign
  cases hyperplaneSide u g i <;> norm_num

/-- Product of two hyperplane signs in terms of the separation indicator. -/
theorem hyperplaneSign_mul_eq {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : V → F) (g : F) (i j : V) :
    hyperplaneSign u g i * hyperplaneSign u g j =
      1 - 2 * if hyperplaneSide u g i ≠ hyperplaneSide u g j then (1 : ℝ) else 0 := by
  unfold hyperplaneSign
  cases hyperplaneSide u g i <;> cases hyperplaneSide u g j <;> norm_num

/-- `g ↦ s_i(g) s_j(g)` is integrable under any finite measure on `F`. -/
theorem integrable_hyperplaneSign_mul {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (u : V → F) (i j : V) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ hyperplaneSign u g i * hyperplaneSign u g j) μ := by
  have heq : (fun g ↦ hyperplaneSign u g i * hyperplaneSign u g j) =
      fun g ↦ (1 : ℝ) - (2 : ℝ) *
        (if hyperplaneSide u g i ≠ hyperplaneSide u g j then (1 : ℝ) else 0) :=
    funext fun g ↦ hyperplaneSign_mul_eq u g i j
  rw [heq]
  exact (integrable_const (1 : ℝ)).sub
    ((integrable_ite_const μ (measurableSet_hyperplaneSide_ne u i j) 1).const_mul 2)

/-- **Lemma 3 (Grothendieck's Identity, `grothendieck`, `main.tex:479-486`)**: for arbitrary unit
vectors `u_i, u_j` in a finite-dimensional real inner product space `F` and `g ~ N(0, I)`,
`E[s_i s_j] = K(⟨u_i, u_j⟩) = (2 / π) arcsin(⟨u_i, u_j⟩)`. -/
theorem grothendieck_identity {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {u : V → F} (hu : ∀ k, ‖u k‖ = 1) (i j : V) :
    ∫ g, hyperplaneSign u g i * hyperplaneSign u g j ∂stdGaussian F =
      grothendieckK ⟪u i, u j⟫ := by
  have heq : (fun g ↦ hyperplaneSign u g i * hyperplaneSign u g j) =
      fun g ↦ (1 : ℝ) - (2 : ℝ) *
        (if hyperplaneSide u g i ≠ hyperplaneSide u g j then (1 : ℝ) else 0) :=
    funext fun g ↦ hyperplaneSign_mul_eq u g i j
  have hint : Integrable
      (fun g ↦ (2 : ℝ) * if hyperplaneSide u g i ≠ hyperplaneSide u g j then 1 else 0)
      (stdGaussian F) :=
    (integrable_ite_const (stdGaussian F) (measurableSet_hyperplaneSide_ne u i j) 1).const_mul 2
  rw [heq, integral_sub (integrable_const 1) hint,
    integral_const_mul, integral_hyperplaneSide_ne hu i j]
  simp only [integral_const, probReal_univ, one_smul]
  have hpi := Real.pi_ne_zero
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  unfold grothendieckK
  field_simp
  ring

/-- **Definition 2 (`GW`, `main.tex:496-503`)**: `R_A(t) = (1 + K(t)) / (1 + t)`. -/
noncomputable def ratioA (t : ℝ) : ℝ :=
  (1 + grothendieckK t) / (1 + t)

/-- Formula for `ratioA t`. -/
theorem ratioA_eq (t : ℝ) : ratioA t = (1 + grothendieckK t) / (1 + t) := by rfl

/-- **Definition 2 (`GW`)**: `α_GW = inf_{t ∈ [0, 1]} R_A(t)`. -/
noncomputable def alphaGW : ℝ :=
  sInf (ratioA '' Set.Icc (0 : ℝ) 1)

/-- Formula for `alphaGW`. -/
theorem alphaGW_eq_sInf : alphaGW = sInf (ratioA '' Set.Icc (0 : ℝ) 1) := by rfl

/-- `R_A(t)` is continuous on `[0, 1]`. -/
theorem continuousOn_ratioA : ContinuousOn ratioA (Set.Icc (0 : ℝ) 1) := by
  unfold ratioA grothendieckK
  refine ContinuousOn.div ?_ ?_ fun t ht ↦ by linarith [ht.1]
  · fun_prop
  · fun_prop

/-- The infimum `α_GW` is attained at some `t ∈ [0, 1]`. -/
theorem exists_isMinOn_ratioA :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, IsMinOn ratioA (Set.Icc (0 : ℝ) 1) t ∧ ratioA t = alphaGW := by
  obtain ⟨t, ht, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) continuousOn_ratioA
  refine ⟨t, ht, hmin, le_antisymm ?_ ?_⟩
  · refine le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact isMinOn_iff.mp hmin s hs
  · refine csInf_le ⟨0, ?_⟩ ⟨t, ht, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    unfold ratioA
    exact div_nonneg (by linarith [grothendieckK_nonneg hs.1]) (by linarith [hs.1])

/-- `α_GW ≤ R_A(t)` for every `t ∈ [0, 1]`. -/
theorem alphaGW_le_ratioA {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    alphaGW ≤ ratioA t := by
  obtain ⟨t₀, _, hmin, hEq⟩ := exists_isMinOn_ratioA
  rw [← hEq]
  exact isMinOn_iff.mp hmin t ht

/-- `α_GW ≤ 1`. -/
theorem alphaGW_le_one : alphaGW ≤ 1 := by
  have h := alphaGW_le_ratioA ⟨le_rfl, zero_le_one⟩
  simpa [ratioA, grothendieckK_zero] using h

/-- For all `t ∈ [-1, 1]`, `Real.goemansWilliamsonConstant * ((1 + t) / 2) ≤ (1 + K(t)) / 2`. -/
theorem goemansWilliamsonConstant_mul_le_one_add_grothendieckK {t : ℝ}
    (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    Real.goemansWilliamsonConstant * ((1 + t) / 2) ≤ (1 + grothendieckK t) / 2 := by
  have hgw := Real.goemansWilliamsonConstant_mul_le_arccos (y := -t) (by linarith) (by linarith)
  have hpi := Real.pi_ne_zero
  have harc : Real.arccos (-t) = Real.pi / 2 + Real.arcsin t := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]
    ring
  rw [harc] at hgw
  unfold grothendieckK
  have hlhs : (1 - -t) / 2 = (1 + t) / 2 := by ring
  have hrhs : (Real.pi / 2 + Real.arcsin t) / Real.pi =
      (1 + (2 / Real.pi) * Real.arcsin t) / 2 := by
    field_simp
  rw [hlhs, hrhs] at hgw
  exact hgw

/-- `Real.goemansWilliamsonConstant ≤ α_GW`. -/
theorem goemansWilliamsonConstant_le_alphaGW : Real.goemansWilliamsonConstant ≤ alphaGW := by
  obtain ⟨t, ht, _, hEq⟩ := exists_isMinOn_ratioA
  rw [← hEq, ratioA, le_div_iff₀ (by linarith [ht.1])]
  have h := goemansWilliamsonConstant_mul_le_one_add_grothendieckK (by linarith [ht.1]) ht.2
  linarith

/-- For all `t ∈ [-1, 1]`, `α_GW * ((1 + t) / 2) ≤ (1 + K(t)) / 2`. -/
theorem alphaGW_mul_le_one_add_grothendieckK {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    alphaGW * ((1 + t) / 2) ≤ (1 + grothendieckK t) / 2 := by
  rcases le_or_gt 0 t with ht | ht
  · have h := alphaGW_le_ratioA ⟨ht, h2⟩
    rw [ratioA, le_div_iff₀ (by linarith)] at h
    linarith
  · have hk := self_le_grothendieckK h1 ht.le
    have hle1 := alphaGW_le_one
    nlinarith

/-- Certified lower bound `0.87856 < α_GW`. -/
theorem lt_alphaGW : (0.87856 : ℝ) < alphaGW :=
  Real.lt_goemansWilliamsonConstant.trans_le goemansWilliamsonConstant_le_alphaGW

/-- Certified upper bound `α_GW < 0.87857`, witnessed at `t = cos(0.810474)`. -/
theorem alphaGW_lt : alphaGW < 0.87857 := by
  set x₀ : ℝ := 810474 / 1000000
  have hcos := Real.cos_bound_ten (x := x₀) (by rw [abs_of_pos (by positivity)]; norm_num [x₀])
  rw [abs_of_pos (by positivity : (0 : ℝ) < x₀), abs_le] at hcos
  have hc1 : (3445775199 / 5000000000 : ℝ) ≤ Real.cos x₀ := by norm_num [x₀] at hcos; linarith
  have hplo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hphi : Real.pi < 3141593 / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hx0_mem : Real.cos x₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by norm_num) hc1, Real.cos_le_one _⟩
  refine (alphaGW_le_ratioA hx0_mem).trans_lt ?_
  unfold ratioA grothendieckK
  have harc : Real.arcsin (Real.cos x₀) = Real.pi / 2 - x₀ := by
    rw [← Real.sin_pi_div_two_sub, Real.arcsin_sin (by norm_num [x₀]; linarith)
      (by norm_num [x₀])]
  rw [harc, div_lt_iff₀ (by linarith [hx0_mem.1])]
  have hpi := Real.pi_pos
  have hsimp : 1 + 2 / Real.pi * (Real.pi / 2 - x₀) = 2 * (Real.pi - x₀) / Real.pi := by
    field_simp; ring
  rw [hsimp, div_lt_iff₀ hpi]
  norm_num [x₀]
  nlinarith

end Papers.arxiv_2601_13106
