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

public import Papers.arxiv_2610_32867.LinearOperatorCausality
public import Papers.arxiv_2610_32867.TwoStateGranger
public import Papers.arxiv_2610_32867.MultivariatePenalty
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import PaperLib.Analysis.Matrix.HermitianLogDet

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Gaussian Transfer Entropy, Noise Whitening, and Conditioning Ordering

Formalizes the transfer entropy results of Cattafesta, Dawson, and Srivastava
(`arXiv:2610.32867v1`), Section "Connection to transfer entropy" (`main.tex` lines 181–200:
`eq:TE_GC_relation`, `eq:TE_bound`, `eq:TE_Ndim`) and Appendix E (`si:te`, lines 462–523:
`si:te_gaussian`, `si:te_multivariate`, `eq:penalty_TE`), under standard Lean axioms.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder Topology
namespace Papers.arxiv_2610_32867

section ScalarGaussianTE

/-- **Base-2 Gaussian transfer entropy** `TE = (1/2) log₂(1 + fGC)` (`eq:TE_GC_relation`). -/
def scalarTE (fGC : ℝ) : ℝ := 2⁻¹ * Real.logb 2 (1 + fGC)
/-- Definitional unfolding of `scalarTE`. -/
theorem scalarTE_def (fGC : ℝ) :
    scalarTE fGC = 2⁻¹ * Real.logb 2 (1 + fGC) := by rw [scalarTE.eq_1]

/-- **Variance-ratio form of scalar Gaussian transfer entropy** (`\label{eq:TE_var_ratio}`). -/
def scalarVarRatioTE (σ_tilde_sq σ_ε_sq : ℝ) : ℝ := 2⁻¹ * Real.logb 2 (σ_tilde_sq / σ_ε_sq)
/-- Definitional unfolding of `scalarVarRatioTE`. -/
theorem scalarVarRatioTE_def (σ_tilde_sq σ_ε_sq : ℝ) :
    scalarVarRatioTE σ_tilde_sq σ_ε_sq = 2⁻¹ * Real.logb 2 (σ_tilde_sq / σ_ε_sq) := by
  rw [scalarVarRatioTE.eq_1]
/-- Equivalence `scalarVarRatioTE σ̃² σ² = scalarTE (scalarGranger σ̃² σ²)` (`eq:TE_GC_si`). -/
theorem scalarVarRatioTE_eq_scalarTE_scalarGranger {σ_tilde_sq σ_ε_sq : ℝ} (hε : σ_ε_sq ≠ 0) :
    scalarVarRatioTE σ_tilde_sq σ_ε_sq = scalarTE (scalarGranger σ_tilde_sq σ_ε_sq) := by
  rw [scalarVarRatioTE_def, scalarTE_def, one_add_scalarGranger hε]

/-- Gaussian differential entropy in bits: `h(N(m, σ²)) / ln 2 = (1/2) log₂(2πeσ²)`. -/
theorem gaussianReal_diffEntropy_div_log_two (m : ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    (InformationTheory.diffEntropy (gaussianReal m σ_sq.toNNReal)).toReal / Real.log 2 =
      2⁻¹ * Real.logb 2 (2 * Real.pi * Real.exp 1 * σ_sq) := by
  rw [InformationTheory.diffEntropy_gaussianReal m (Real.toNNReal_pos.mpr hσ).ne',
    EReal.toReal_coe, Real.coe_toNNReal _ hσ.le, Real.logb]; ring

/-- Difference of Gaussian differential entropies in bits equals `scalarVarRatioTE` and
`scalarTE (scalarGranger ...)` (`\label{si:te_gaussian}`). -/
theorem gaussianReal_diffEntropy_sub_eq_scalarVarRatioTE (m₁ m₀ : ℝ)
    {σ_tilde_sq σ_ε_sq : ℝ} (hε : 0 < σ_ε_sq) (htilde : 0 < σ_tilde_sq) :
    (InformationTheory.diffEntropy (gaussianReal m₁ σ_tilde_sq.toNNReal) -
        InformationTheory.diffEntropy (gaussianReal m₀ σ_ε_sq.toNNReal)).toReal / Real.log 2 =
      scalarVarRatioTE σ_tilde_sq σ_ε_sq ∧
      scalarVarRatioTE σ_tilde_sq σ_ε_sq = scalarTE (scalarGranger σ_tilde_sq σ_ε_sq) := by
  rw [InformationTheory.diffEntropy_gaussianReal m₁ (Real.toNNReal_pos.mpr htilde).ne',
    InformationTheory.diffEntropy_gaussianReal m₀ (Real.toNNReal_pos.mpr hε).ne',
    ← EReal.coe_sub, EReal.toReal_coe, Real.coe_toNNReal _ htilde.le, Real.coe_toNNReal _ hε.le]
  have hpi : (2 : ℝ) * Real.pi * Real.exp 1 ≠ 0 := by positivity
  rw [show (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ_tilde_sq) -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ_ε_sq)) / Real.log 2 =
      2⁻¹ * Real.logb 2 (σ_tilde_sq / σ_ε_sq) by
    rw [← mul_sub, ← Real.log_div (mul_ne_zero hpi htilde.ne') (mul_ne_zero hpi hε.ne'),
      Real.logb, mul_div_assoc]; congr 3; field_simp, ← scalarVarRatioTE_def]
  exact ⟨rfl, scalarVarRatioTE_eq_scalarTE_scalarGranger hε.ne'⟩

/-- **Two-state Barnett–Barrett–Seth identity and operator upper bound** (`\label{eq:TE_bound}`):
`TE_{y→x} = (1/2) log₂[1 + F^{op}_{y→x} (1 - ρ²)] ≤ TE^{op}_{y→x}`, equality iff `ρ = 0`. -/
theorem scalarTE_twoState_eq_and_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hcov_yε : cov[y, εx; P] = 0)
    (hVx : 0 < Var[x; P]) (hVy : 0 < Var[y; P]) (hVε : 0 < Var[εx; P]) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    let σ_tilde_sq := Var[fun ω ↦ x_next ω - a_tilde * x ω; P]
    let fGC := scalarGranger σ_tilde_sq Var[εx; P]
    let fOp := scalarLoca c Var[y; P] Var[εx; P]
    let ρ := pearsonCorr x y P
    scalarVarRatioTE σ_tilde_sq Var[εx; P] = scalarTE fGC ∧
      scalarTE fGC = 2⁻¹ * Real.logb 2 (1 + fOp * (1 - ρ ^ 2)) ∧
      0 ≤ scalarTE fGC ∧ scalarTE fGC ≤ scalarTE fOp ∧
      (0 < fOp → (scalarTE fGC = scalarTE fOp ↔ ρ = 0)) := by
  intro a_tilde σ_tilde_sq fGC fOp ρ
  have hpen := scalarGranger_eq_scalarLoca_mul_one_sub_pearsonCorr_sq hx hy hεx hrec
    hcov_xε hcov_yε hVx hVy hVε
  obtain ⟨⟨hgc_nn, hgc_le⟩, heq_iff, -, -, -⟩ :=
    scalarGranger_twoState_penalty_corollaries hx hy hεx hrec hcov_xε hcov_yε hVx hVy hVε
  refine ⟨scalarVarRatioTE_eq_scalarTE_scalarGranger hVε.ne',
    (by rw [scalarTE_def]; exact congrArg (fun t ↦ 2⁻¹ * Real.logb 2 (1 + t)) hpen),
    (by rw [scalarTE_def]
        exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by linarith))),
    (by rw [scalarTE_def, scalarTE_def]
        exact mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)) (by norm_num)),
    fun hfop_pos ↦ ?_⟩
  have heq : fGC = fOp ↔ ρ = 0 :=
    heq_iff fun hc0 ↦ by simp [fOp, hc0, scalarLoca_def] at hfop_pos
  rw [← heq, scalarTE_def, scalarTE_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hlog : Real.logb 2 (1 + fGC) = Real.logb 2 (1 + fOp) := by linarith
  linarith [(Real.logb_le_logb one_lt_two (by linarith) (by linarith)).mp hlog.le,
    (Real.logb_le_logb one_lt_two (by linarith) (by linarith)).mp hlog.ge]

/-- Stationary Barnett–Seth transfer entropy equivalence. -/
theorem scalarTE_barnettGranger_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    {x_cur y_cur x_next y_next εx εy : Ω → ℝ}
    (hx : MemLp x_cur 2 P) (hy : MemLp y_cur 2 P) (hεx : MemLp εx 2 P) (hεy : MemLp εy 2 P)
    (hx_rec : x_next =ᵐ[P] fun ω ↦ a * x_cur ω + c * y_cur ω + εx ω)
    (hy_rec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω)
    (hxεx : cov[x_cur, εx; P] = 0) (hyεx : cov[y_cur, εx; P] = 0)
    (hxεy : cov[x_cur, εy; P] = 0) (hyεy : cov[y_cur, εy; P] = 0) (hεxy : cov[εx, εy; P] = 0)
    (hstat_x : Var[x_next; P] = Var[x_cur; P]) (hstat_y : Var[y_next; P] = Var[y_cur; P])
    (hstat_xy : cov[x_next, y_next; P] = cov[x_cur, y_cur; P])
    (hVεx : 0 < Var[εx; P]) (hVεy : 0 < Var[εy; P]) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x_cur, y_cur; P] Var[x_cur; P]
    scalarTE (barnettGranger a b c Var[εx; P] Var[εy; P]) =
        scalarTE (scalarGranger Var[fun ω ↦ x_next ω - a_tilde * x_cur ω; P] Var[εx; P]) ∧
      scalarTE (barnettGranger a b c Var[εx; P] Var[εy; P]) =
        2⁻¹ * Real.logb 2 (1 + scalarLoca c (Var[εy; P] / (1 - b ^ 2)) Var[εx; P] *
          (1 - pearsonCorr x_cur y_cur P ^ 2)) := by
  intro a_tilde
  obtain ⟨h1, h2⟩ := barnettGranger_eq_scalarGranger_stationary ha hb hx hy hεx hεy hx_rec hy_rec
    hxεx hyεx hxεy hyεy hεxy hstat_x hstat_y hstat_xy hVεx hVεy
  exact ⟨congrArg scalarTE h1, by rw [h2, scalarTE_def]⟩

end ScalarGaussianTE

section MultivariateTEAndCMI

/-- **Multivariate Gaussian conditional TE** (`eq:TE_GC_multivariate`, `eq:TE_op_multivariate`):
`TE_{s→r|o} = (1/2) log₂ det(I + Σ_{ε_r}⁻¹ A_{rs} Σ_{s|(r,o)} A_{rs}ᵀ)`. -/
def groupTE {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    (covEpsR : Matrix r r ℝ) (A_rs : Matrix r s ℝ) (covS_cond : Matrix s s ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + covEpsR⁻¹ * A_rs * covS_cond * A_rsᵀ).det
/-- Definitional unfolding of `groupTE`. -/
theorem groupTE_def {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    (covEpsR : Matrix r r ℝ) (A_rs : Matrix r s ℝ) (covS_cond : Matrix s s ℝ) :
    groupTE covEpsR A_rs covS_cond =
      2⁻¹ * Real.logb 2 (1 + covEpsR⁻¹ * A_rs * covS_cond * A_rsᵀ).det := by rw [groupTE.eq_1]

/-- **Determinant-ratio form of multivariate Gaussian TE** (`\label{eq:TE_multivariate}`). -/
def groupTEDetRatio {r : Type*} [Fintype r] [DecidableEq r]
    (covEpsTilde covEpsR : Matrix r r ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (covEpsTilde.det / covEpsR.det)
/-- Definitional unfolding of `groupTEDetRatio`. -/
theorem groupTEDetRatio_def {r : Type*} [Fintype r] [DecidableEq r]
    (covEpsTilde covEpsR : Matrix r r ℝ) : groupTEDetRatio covEpsTilde covEpsR =
      2⁻¹ * Real.logb 2 (covEpsTilde.det / covEpsR.det) := by rw [groupTEDetRatio.eq_1]

/-- **Multivariate TE correlation penalty** `𝒫^{TE}_{s→r|o}` (`\label{eq:penalty_TE}`). -/
def groupTEPenalty {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    (covEpsR : Matrix r r ℝ) (A_rs : Matrix r s ℝ) (covS covS_cond : Matrix s s ℝ) : ℝ :=
  1 - groupTE covEpsR A_rs covS_cond / groupTE covEpsR A_rs covS
/-- Definitional unfolding of `groupTEPenalty`. -/
theorem groupTEPenalty_def {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    (covEpsR : Matrix r r ℝ) (A_rs : Matrix r s ℝ) (covS covS_cond : Matrix s s ℝ) :
    groupTEPenalty covEpsR A_rs covS covS_cond =
      1 - groupTE covEpsR A_rs covS_cond / groupTE covEpsR A_rs covS := by
  rw [groupTEPenalty.eq_1]

/-- Substitution `Σ_{ε̃_r} = A_{rs} Σ_{s|(r,o)} A_{rs}ᵀ + Σ_{ε_r}` turns `groupTEDetRatio` into
`groupTE` (`\label{eq:TE_multivariate}`, `\label{eq:TE_GC_multivariate}`). -/
theorem groupTEDetRatio_eq_groupTE {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    {covEpsTilde covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) (A_rs : Matrix r s ℝ)
    (covS_cond : Matrix s s ℝ) (hcov : covEpsTilde = A_rs * covS_cond * A_rsᵀ + covEpsR) :
    groupTEDetRatio covEpsTilde covEpsR = groupTE covEpsR A_rs covS_cond := by
  have hmul := Matrix.mul_nonsing_inv covEpsR (isUnit_iff_ne_zero.mpr hε.det_pos.ne')
  rw [groupTEDetRatio_def, groupTE_def,
    show covEpsTilde = covEpsR * (1 + covEpsR⁻¹ * A_rs * covS_cond * A_rsᵀ) by
      rw [hcov, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hmul, Matrix.one_mul, add_comm],
    Matrix.det_mul, mul_div_cancel_left₀ _ hε.det_pos.ne']

/-- Joint covariance matrix of `(Z_k, (X_{r,k+1}, X_{s,k}))` on `(r ⊕ o) ⊕ (r ⊕ s)`. -/
def jointTECov {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) (A_rz : Matrix r (r ⊕ o) ℝ)
    (A_rs : Matrix r s ℝ) (covEpsR : Matrix r r ℝ) :
    Matrix ((r ⊕ o) ⊕ (r ⊕ s)) ((r ⊕ o) ⊕ (r ⊕ s)) ℝ :=
  let S_s := S.submatrix Sum.inl Sum.inl; let S_sz := S.submatrix Sum.inl Sum.inr
  let S_zs := S.submatrix Sum.inr Sum.inl; let S_z := S.submatrix Sum.inr Sum.inr
  let B₁ := A_rz * S_z + A_rs * S_sz; let B₂ := A_rz * S_zs + A_rs * S_s
  Matrix.fromBlocks S_z (Matrix.fromCols (S_z * A_rzᵀ + S_zs * A_rsᵀ) S_zs)
    (Matrix.fromRows B₁ S_sz)
    (Matrix.fromBlocks (B₁ * A_rzᵀ + B₂ * A_rsᵀ + covEpsR) B₂ (S_sz * A_rzᵀ + S_s * A_rsᵀ) S_s)

/-- Definitional unfolding of `jointTECov`. -/
theorem jointTECov_def {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) (A_rz : Matrix r (r ⊕ o) ℝ)
    (A_rs : Matrix r s ℝ) (covEpsR : Matrix r r ℝ) :
    jointTECov S A_rz A_rs covEpsR =
      let S_s := S.submatrix Sum.inl Sum.inl; let S_sz := S.submatrix Sum.inl Sum.inr
      let S_zs := S.submatrix Sum.inr Sum.inl; let S_z := S.submatrix Sum.inr Sum.inr
      let B₁ := A_rz * S_z + A_rs * S_sz; let B₂ := A_rz * S_zs + A_rs * S_s
      Matrix.fromBlocks S_z (Matrix.fromCols (S_z * A_rzᵀ + S_zs * A_rsᵀ) S_zs)
        (Matrix.fromRows B₁ S_sz)
        (Matrix.fromBlocks (B₁ * A_rzᵀ + B₂ * A_rsᵀ + covEpsR) B₂
          (S_sz * A_rzᵀ + S_s * A_rsᵀ) S_s) := by rw [jointTECov.eq_1]

private def jointTEEquiv (s r o : Type*) : ((r ⊕ o) ⊕ (r ⊕ s)) ≃ ((r ⊕ o) ⊕ s) ⊕ r where
  toFun | Sum.inl z => Sum.inl (Sum.inl z) | Sum.inr (Sum.inl xr) => Sum.inr xr
        | Sum.inr (Sum.inr xs) => Sum.inl (Sum.inr xs)
  invFun | Sum.inl (Sum.inl z) => Sum.inl z | Sum.inl (Sum.inr xs) => Sum.inr (Sum.inr xs)
         | Sum.inr xr => Sum.inr (Sum.inl xr)
  left_inv | Sum.inl _ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl
  right_inv | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr _) | Sum.inr _ => rfl

private def jointTELinear {s r o : Type*} [DecidableEq s] [DecidableEq r] [DecidableEq o]
    (A_rz : Matrix r (r ⊕ o) ℝ) (A_rs : Matrix r s ℝ) :
    Matrix (((r ⊕ o) ⊕ s) ⊕ r) (((r ⊕ o) ⊕ s) ⊕ r) ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.fromCols A_rz A_rs) 1

private lemma jointTECov_eq_conjugate {s r o : Type*} [Fintype s] [DecidableEq s] [Fintype r]
    [DecidableEq r] [Fintype o] [DecidableEq o] (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ)
    (A_rz : Matrix r (r ⊕ o) ℝ) (A_rs : Matrix r s ℝ) (covEpsR : Matrix r r ℝ) :
    jointTECov S A_rz A_rs covEpsR =
      (jointTELinear A_rz A_rs * Matrix.fromBlocks
          (S.submatrix (Equiv.sumComm (r ⊕ o) s) (Equiv.sumComm (r ⊕ o) s)) 0 0 covEpsR *
        (jointTELinear A_rz A_rs)ᵀ).submatrix (jointTEEquiv s r o) (jointTEEquiv s r o) := by
  set S_reord := S.submatrix (Equiv.sumComm (r ⊕ o) s) (Equiv.sumComm (r ⊕ o) s)
  set L := jointTELinear A_rz A_rs; set K := Matrix.fromCols A_rz A_rs
  have hLT : Lᵀ = Matrix.fromBlocks 1 Kᵀ 0 1 := by
    ext (i | i) (j | j) <;> simp [L, jointTELinear, K, Matrix.one_apply, eq_comm]
  have h1 : L * Matrix.fromBlocks S_reord 0 0 covEpsR =
      Matrix.fromBlocks S_reord 0 (K * S_reord) covEpsR := by
    simp [L, jointTELinear, K, Matrix.fromBlocks_multiply]
  have hS_reord : S_reord = Matrix.fromBlocks (S.submatrix Sum.inr Sum.inr)
      (S.submatrix Sum.inr Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inl Sum.inl) := by ext (i | i) (j | j) <;> rfl
  have hKT : Kᵀ = Matrix.fromRows A_rzᵀ A_rsᵀ := by ext (i | i) j <;> simp [K]
  rw [h1, hLT, Matrix.fromBlocks_multiply]; ext (i | (i | i)) (j | (j | j)) <;>
    simp [jointTECov_def, jointTEEquiv, hS_reord, hKT, K, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows, add_comm]

/-- Positive definiteness of `jointTECov` whenever `S.PosDef` and `covEpsR.PosDef`. -/
theorem posDef_jointTECov {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.PosDef) (A_rz : Matrix r (r ⊕ o) ℝ)
    (A_rs : Matrix r s ℝ) {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) :
    (jointTECov S A_rz A_rs covEpsR).PosDef := by
  classical
  rw [jointTECov_eq_conjugate]
  have hdiag := Matrix.PosDef.fromBlocks_diagonal_iff.mpr
    ⟨hS.submatrix (Equiv.sumComm (r ⊕ o) s).injective, hε⟩
  have hLunit : IsUnit (jointTELinear A_rz A_rs)ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; simp [jointTELinear])
  have hstar : star (jointTELinear A_rz A_rs)ᵀ = jointTELinear A_rz A_rs := by
    rw [Matrix.star_eq_conjTranspose]; simp
  exact (hstar ▸ (Matrix.IsUnit.posDef_star_left_conjugate_iff hLunit).mpr hdiag).submatrix
    (jointTEEquiv s r o).injective

/-- **Canonical Gaussian CMI bridge** (`si:te`, `eq:TE_GC_multivariate`):
`gaussianCondMutualInfoBase 2 (jointTECov S A_rz A_rs covEpsR) =`
`groupTE covEpsR A_rs (condSourceCov S)`. -/
theorem gaussianCondMutualInfoBase_jointTECov_eq_groupTE {s r o : Type*}
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.PosDef) (A_rz : Matrix r (r ⊕ o) ℝ)
    (A_rs : Matrix r s ℝ) {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) :
    InformationTheory.gaussianCondMutualInfoBase 2 (jointTECov S A_rz A_rs covEpsR) =
      groupTE covEpsR A_rs (condSourceCov S) := by
  set R := jointTECov S A_rz A_rs covEpsR
  set S_s := S.submatrix Sum.inl Sum.inl; set S_sz := S.submatrix Sum.inl Sum.inr
  set S_zs := S.submatrix Sum.inr Sum.inl; set S_z := S.submatrix Sum.inr Sum.inr
  have hzs_eq : S_zs = S_szᵀ := by ext i j; exact hS.isHermitian.isSymm.apply _ _
  have hY : InformationTheory.covBlockY R = S_z := by
    ext i j; simp [InformationTheory.covBlockY_apply, R, jointTECov_def, S_z]
  have hdet_YZ : (InformationTheory.covBlockYZ R).det = S.det := by
    rw [show InformationTheory.covBlockYZ R = S.submatrix (Equiv.sumComm (r ⊕ o) s)
        (Equiv.sumComm (r ⊕ o) s) by
      ext (i | i) (j | j) <;> simp [InformationTheory.covBlockYZ_apply, R, jointTECov_def],
      Matrix.det_submatrix_equiv_self]
  have hdet_R : R.det = S.det * covEpsR.det := by
    dsimp only [R]; rw [jointTECov_eq_conjugate,
      Matrix.det_submatrix_equiv_self (jointTEEquiv s r o), Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, show (jointTELinear A_rz A_rs).det = 1 by simp [jointTELinear],
      one_mul, mul_one, Matrix.det_fromBlocks_zero₁₂, Matrix.det_submatrix_equiv_self]
  have hZ : S_z.PosDef := hS.submatrix Sum.inr_injective
  let : Invertible S_z := hZ.isUnit.invertible
  have hZ_unit : IsUnit S_z.det := isUnit_iff_ne_zero.mpr hZ.det_pos.ne'
  have hdet_YX : (InformationTheory.covBlockYX R).det =
      S_z.det * (A_rs * condSourceCov S * A_rsᵀ + covEpsR).det := by
    rw [show InformationTheory.covBlockYX R =
        Matrix.fromBlocks S_z (S_z * A_rzᵀ + S_zs * A_rsᵀ) (A_rz * S_z + A_rs * S_sz)
          ((A_rz * S_z + A_rs * S_sz) * A_rzᵀ + (A_rz * S_zs + A_rs * S_s) * A_rsᵀ + covEpsR) by
      ext (i | i) (j | j) <;>
        simp [InformationTheory.covBlockYX_apply, R, jointTECov_def, S_z, S_zs, S_sz, S_s],
      Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 1; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S_z⁻¹ S_z, Matrix.nonsing_inv_mul S_z hZ_unit, Matrix.one_mul,
      ← Matrix.mul_assoc S_z S_z⁻¹, Matrix.mul_nonsing_inv S_z hZ_unit, Matrix.one_mul,
      condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, ← hzs_eq,
      Matrix.sub_mul, Matrix.mul_sub]
    dsimp only [S_s, S_sz, S_z]; simp only [Matrix.mul_assoc]; abel_nf
  have hC_pd : (A_rs * condSourceCov S * A_rsᵀ + covEpsR).PosDef := by
    rw [add_comm]; exact hε.add_posSemidef (by
      simpa using (posDef_condSourceCov hS).posSemidef.mul_mul_conjTranspose_same A_rs)
  rw [← groupTEDetRatio_eq_groupTE hε A_rs (condSourceCov S) rfl, groupTEDetRatio_def,
    InformationTheory.gaussianCondMutualInfoBase_def,
    InformationTheory.gaussianCondMutualInfo_def, hdet_YX, hY, hdet_R, hdet_YZ,
    Real.log_mul hZ.det_pos.ne' hC_pd.det_pos.ne', Real.log_mul hS.det_pos.ne' hε.det_pos.ne',
    Real.logb, Real.log_div hC_pd.det_pos.ne' hε.det_pos.ne']
  ring

private lemma memLp_sumEquivProd_symm {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {P : Measure Ω} {u : Ω → EuclideanSpace ℝ α} {v : Ω → EuclideanSpace ℝ β}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ EuclideanSpace.sumEquivProd.symm (u ω, v ω)) 2 P := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).toContinuousLinearEquiv
  refine ((hu.continuousLinearMap_comp (𝕜 := ℝ) (e.symm.toContinuousLinearMap.comp
    (.inl ℝ _ _))).add (hv.continuousLinearMap_comp (𝕜 := ℝ)
    (e.symm.toContinuousLinearMap.comp (.inr ℝ _ _)))).ae_eq (.of_forall fun ω ↦ ?_)
  change e.symm (u ω, 0) + e.symm (0, v ω) = _; rw [← map_add]; simp; rfl

private lemma covMatrix_map_toEuclideanLin {Ω m n : Type*} [MeasurableSpace Ω]
    [Finite m] [Fintype n] [DecidableEq n] {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix m n ℝ) {W : Ω → EuclideanSpace ℝ n} (hW : MemLp W 2 P) :
    TauCeti.covMatrix (P.map (fun ω ↦ A.toEuclideanLin (W ω))) =
      A * TauCeti.covMatrix (P.map W) * Aᵀ := by
  let : Fintype m := Fintype.ofFinite m
  have hAW : MemLp (fun ω ↦ A.toEuclideanLin (W ω)) 2 P :=
    hW.continuousLinearMap_comp (𝕜 := ℝ) A.toEuclideanLin.toContinuousLinearMap
  have hWc (k : n) : MemLp (fun ω ↦ W ω k) 2 P := by
    simpa [EuclideanSpace.coe_proj] using
      hW.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hlin (i : m) : (fun ω ↦ A.toEuclideanLin (W ω) i) = fun ω ↦ ∑ k, A i k * W ω k := by
    ext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  ext a b; rw [covMatrix_map_apply hAW a b, hlin a, hlin b,
    covariance_fun_sum_fun_sum (fun k ↦ (hWc k).const_mul _) (fun l ↦ (hWc l).const_mul _)]
  simp_rw [fun k l ↦ show cov[fun ω ↦ A a k * W ω k, fun ω ↦ A b l * W ω l; P] =
      A a k * TauCeti.covMatrix (P.map W) k l * A b l by
    rw [covariance_const_mul_left, covariance_const_mul_right, covMatrix_map_apply hW k l]; ring]
  rw [Finset.sum_comm]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

/-- Stochastic VAR(1) realization of `jointTECov` and bridge to `gaussianCondMutualInfoBase 2`:
`Y_joint = (Z, (X_r_next, X_s))` has `MemLp 2`, covariance `jointTECov`, and CMI `groupTE`. -/
theorem gaussianCondMutualInfoBase_var1_eq_groupTE {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hX : MemLp X 2 P) (hε : MemLp ε_r 2 P)
    (huncorr : ∀ (i : r) (j : s ⊕ (r ⊕ o)), cov[fun ω ↦ ε_r ω i, fun ω ↦ X ω j; P] = 0)
    (hmodel : ∀ᵐ ω ∂P, X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
      A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω)
    (hcovX : (TauCeti.covMatrix (P.map X)).PosDef)
    (hcovEps : (TauCeti.covMatrix (P.map ε_r)).PosDef) :
    let Y_joint : Ω → EuclideanSpace ℝ ((r ⊕ o) ⊕ (r ⊕ s)) := fun ω ↦
      EuclideanSpace.sumEquivProd.symm ((EuclideanSpace.sumEquivProd (X ω)).2,
        EuclideanSpace.sumEquivProd.symm (X_r_next ω, (EuclideanSpace.sumEquivProd (X ω)).1))
    MemLp Y_joint 2 P ∧
      TauCeti.covMatrix (P.map Y_joint) =
        jointTECov (TauCeti.covMatrix (P.map X)) A_rz A_rs (TauCeti.covMatrix (P.map ε_r)) ∧
      (TauCeti.covMatrix (P.map Y_joint)).PosDef ∧
      InformationTheory.gaussianCondMutualInfoBase 2 (TauCeti.covMatrix (P.map Y_joint)) =
        groupTE (TauCeti.covMatrix (P.map ε_r)) A_rs
          (condSourceCov (TauCeti.covMatrix (P.map X))) := by
  intro Y_joint
  let e_sz := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := s) (κ := r ⊕ o)).toContinuousLinearEquiv
  have hXs : MemLp (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) 2 P :=
    hX.continuousLinearMap_comp (𝕜 := ℝ)
      ((ContinuousLinearMap.fst ℝ _ _).comp e_sz.toContinuousLinearMap)
  have hZ : MemLp (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) 2 P :=
    hX.continuousLinearMap_comp (𝕜 := ℝ)
      ((ContinuousLinearMap.snd ℝ _ _).comp e_sz.toContinuousLinearMap)
  have hNext : MemLp X_r_next 2 P :=
    (((hZ.continuousLinearMap_comp (𝕜 := ℝ) A_rz.toEuclideanLin.toContinuousLinearMap).add
      (hXs.continuousLinearMap_comp (𝕜 := ℝ) A_rs.toEuclideanLin.toContinuousLinearMap)).add
      hε).ae_eq (hmodel.mono fun _ hω ↦ hω.symm)
  have hY : MemLp Y_joint 2 P := memLp_sumEquivProd_symm hZ (memLp_sumEquivProd_symm hNext hXs)
  have hcov : TauCeti.covMatrix (P.map Y_joint) =
      jointTECov (TauCeti.covMatrix (P.map X)) A_rz A_rs (TauCeti.covMatrix (P.map ε_r)) := by
    let W : Ω → EuclideanSpace ℝ (((r ⊕ o) ⊕ s) ⊕ r) := fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.sumEquivProd.symm ((EuclideanSpace.sumEquivProd (X ω)).2,
        (EuclideanSpace.sumEquivProd (X ω)).1), ε_r ω)
    have hW : MemLp W 2 P := memLp_sumEquivProd_symm (memLp_sumEquivProd_symm hZ hXs) hε
    let L := jointTELinear A_rz A_rs
    have hLW : MemLp (fun ω ↦ L.toEuclideanLin (W ω)) 2 P :=
      hW.continuousLinearMap_comp (𝕜 := ℝ) L.toEuclideanLin.toContinuousLinearMap
    have hYW : ∀ᵐ ω ∂P, ∀ i, Y_joint ω i = L.toEuclideanLin (W ω) (jointTEEquiv s r o i) := by
      filter_upwards [hmodel] with ω hω i
      rcases i with i | (i | i) <;> try (change X_r_next ω i = _; rw [hω])
      all_goals simp [Y_joint, L, jointTELinear, jointTEEquiv, W, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]
    have hcovW : TauCeti.covMatrix (P.map W) = Matrix.fromBlocks
        ((TauCeti.covMatrix (P.map X)).submatrix (Equiv.sumComm (r ⊕ o) s)
          (Equiv.sumComm (r ⊕ o) s)) 0 0 (TauCeti.covMatrix (P.map ε_r)) := by
      ext (i | i) (j | j) <;> rw [covMatrix_map_apply hW]
      · rcases i with i | i <;> rcases j with j | j <;>
          (change cov[fun ω ↦ X ω _, fun ω ↦ X ω _; P] = _; rw [← covMatrix_map_apply hX]; rfl)
      · rcases i with i | i <;>
          (change cov[fun ω ↦ X ω _, fun ω ↦ ε_r ω j; P] = 0; rw [covariance_comm, huncorr j _])
      · rcases j with j | j <;> exact huncorr i _
      · exact (covMatrix_map_apply hε i j).symm
    rw [jointTECov_eq_conjugate]; ext i j
    rw [covMatrix_map_apply hY i j,
      TauCeti.covariance_congr_ae (hYW.mono fun _ h ↦ h i) (hYW.mono fun _ h ↦ h j),
      ← covMatrix_map_apply hLW (jointTEEquiv s r o i) (jointTEEquiv s r o j),
      covMatrix_map_toEuclideanLin L hW, hcovW]; rfl
  exact ⟨hY, hcov, hcov ▸ posDef_jointTECov hcovX A_rz A_rs hcovEps,
    hcov ▸ gaussianCondMutualInfoBase_jointTECov_eq_groupTE hcovX A_rz A_rs hcovEps⟩

end MultivariateTEAndCMI

section NoiseWhiteningMonotonicityAndEquality

/-- **Noise-whitening determinant identity** (`\label{si:te_multivariate}`): for `covEpsR.PosDef`,
`det(I + Σ_{ε_r}⁻¹ B) = det(I + Σ_{ε_r}^{-1/2} B Σ_{ε_r}^{-1/2})`. -/
theorem det_one_add_inv_mul_eq_det_one_add_inv_sqrt_mul {r : Type*} [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) (B : Matrix r r ℝ) :
    (1 + covEpsR⁻¹ * B).det = (1 + (CFC.sqrt covEpsR)⁻¹ * B * (CFC.sqrt covEpsR)⁻¹).det := by
  rw [show covEpsR⁻¹ = (CFC.sqrt covEpsR)⁻¹ * (CFC.sqrt covEpsR)⁻¹ by
      simpa using hε.inv_sub_eq_conjugate 0,
    Matrix.mul_assoc ((CFC.sqrt covEpsR)⁻¹) ((CFC.sqrt covEpsR)⁻¹) B,
    Matrix.det_one_add_mul_comm, Matrix.mul_assoc]

private lemma whitened_posSemidef {r : Type*} [Fintype r] [DecidableEq r]
    (covEpsR : Matrix r r ℝ) {B : Matrix r r ℝ} (hB : B.PosSemidef) :
    ((CFC.sqrt covEpsR)⁻¹ * B * (CFC.sqrt covEpsR)⁻¹).PosSemidef := by
  simpa only [Matrix.conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covEpsR)).isHermitian.eq] using
    hB.mul_mul_conjTranspose_same (CFC.sqrt covEpsR)⁻¹

/-- For `covEpsR.PosDef` and `B.PosSemidef`, `1 ≤ (1 + covEpsR⁻¹ * B).det`. -/
theorem one_le_det_one_add_inv_mul {r : Type*} [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) {B : Matrix r r ℝ} (hB : B.PosSemidef) :
    1 ≤ (1 + covEpsR⁻¹ * B).det := by
  rw [det_one_add_inv_mul_eq_det_one_add_inv_sqrt_mul hε B]
  exact (whitened_posSemidef covEpsR hB).one_le_det_one_add

/-- Nonnegativity of `groupTE` when `covEpsR.PosDef` and `covS_cond.PosSemidef`. -/
theorem groupTE_nonneg {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) (A_rs : Matrix r s ℝ)
    {covS_cond : Matrix s s ℝ} (hcov : covS_cond.PosSemidef) :
    0 ≤ groupTE covEpsR A_rs covS_cond := by
  rw [groupTE_def, Matrix.mul_assoc, Matrix.mul_assoc]
  exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (one_le_det_one_add_inv_mul hε
    (by simpa [Matrix.mul_assoc] using hcov.mul_mul_conjTranspose_same A_rs)))

/-- Loewner monotonicity of `det(I + covEpsR⁻¹ B)`. -/
theorem det_one_add_inv_mul_mono_of_le {r : Type*} [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) {B₁ B₂ : Matrix r r ℝ}
    (hB₁ : B₁.PosSemidef) (hle : B₁ ≤ B₂) :
    (1 + covEpsR⁻¹ * B₁).det ≤ (1 + covEpsR⁻¹ * B₂).det := by
  rw [det_one_add_inv_mul_eq_det_one_add_inv_sqrt_mul hε B₁,
    det_one_add_inv_mul_eq_det_one_add_inv_sqrt_mul hε B₂]
  refine (Matrix.PosSemidef.one.add (whitened_posSemidef covEpsR hB₁)).det_le_det
    (Matrix.le_iff.mpr ?_)
  rw [show (1 + (CFC.sqrt covEpsR)⁻¹ * B₂ * (CFC.sqrt covEpsR)⁻¹) -
      (1 + (CFC.sqrt covEpsR)⁻¹ * B₁ * (CFC.sqrt covEpsR)⁻¹) =
      (CFC.sqrt covEpsR)⁻¹ * (B₂ - B₁) * (CFC.sqrt covEpsR)⁻¹ by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel_nf]
  exact whitened_posSemidef covEpsR (Matrix.le_iff.mp hle)

/-- Loewner monotonicity of `groupTE`: `0 ≤ covS₁ ≤ covS₂` implies
`groupTE covEpsR A_rs covS₁ ≤ groupTE covEpsR A_rs covS₂`. -/
theorem groupTE_mono_of_le {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) (A_rs : Matrix r s ℝ)
    {covS₁ covS₂ : Matrix s s ℝ} (hcov₁ : covS₁.PosSemidef) (hle : covS₁ ≤ covS₂) :
    groupTE covEpsR A_rs covS₁ ≤ groupTE covEpsR A_rs covS₂ := by
  have hB₁ : (A_rs * covS₁ * A_rsᵀ).PosSemidef := by
    simpa using hcov₁.mul_mul_conjTranspose_same A_rs
  have hBle : A_rs * covS₁ * A_rsᵀ ≤ A_rs * covS₂ * A_rsᵀ := by
    rw [Matrix.le_iff, show A_rs * covS₂ * A_rsᵀ - A_rs * covS₁ * A_rsᵀ =
      A_rs * (covS₂ - covS₁) * A_rsᵀ by rw [Matrix.mul_sub, Matrix.sub_mul]]
    simpa using (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same A_rs
  have h1 : 0 < (1 + covEpsR⁻¹ * (A_rs * covS₁ * A_rsᵀ)).det :=
    lt_of_lt_of_le zero_lt_one (one_le_det_one_add_inv_mul hε hB₁)
  have hdet := det_one_add_inv_mul_mono_of_le hε hB₁ hBle
  simp only [groupTE_def, Matrix.mul_assoc] at h1 hdet ⊢
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two h1 hdet) (by norm_num)

/-- Monotonic conditioning inequality `TE_{s→r|o} ≤ TE_{s→r}` (`\label{si:te_multivariate}`). -/
theorem groupTE_three_le_two {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef)
    (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.IsSymm)
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) (hcond : (condSourceCov S).PosSemidef) :
    groupTE covEpsR A_rs (condSourceCov S) ≤ groupTE covEpsR A_rs (condSourceCov2p S) :=
  groupTE_mono_of_le hε A_rs hcond (condSourceCov_le_condSourceCov2p hS hZ)

/-- Two-partition TE upper bound `TE_{s→r} ≤ TE^{op}_{s→r}` (`\label{eq:TE_Ndim}`). -/
theorem groupTE_two_le_op {s r o : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) (A_rs : Matrix r s ℝ)
    {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hR : (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)).PosDef)
    (hcond2p : (condSourceCov2p S).PosSemidef) :
    groupTE covEpsR A_rs (condSourceCov2p S) ≤
      groupTE covEpsR A_rs (S.submatrix Sum.inl Sum.inl) :=
  groupTE_mono_of_le hε A_rs hcond2p (condSourceCov2p_le_covS hR)

/-- Full operator-theoretic upper bound `TE_{s→r|o} ≤ TE^{op}_{s→r}` (`\label{eq:TE_Ndim}`). -/
theorem groupTE_three_le_op {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef)
    (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.PosSemidef)
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    groupTE covEpsR A_rs (condSourceCov S) ≤ groupTE covEpsR A_rs (S.submatrix Sum.inl Sum.inl) :=
  groupTE_mono_of_le hε A_rs (posSemidef_condSourceCov hS hZ)
    ((condSourceCov_le_condSourceCov2p hS.isHermitian.isSymm hZ).trans
      (condSourceCov2p_le_covS (hZ.submatrix Sum.inl_injective)))

/-- Nonnegativity of `groupTEPenalty` (`\label{eq:penalty_TE}`). -/
theorem groupTEPenalty_nonneg {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) (A_rs : Matrix r s ℝ)
    {covS covS_cond : Matrix s s ℝ} (hcond : covS_cond.PosSemidef) (hle : covS_cond ≤ covS) :
    0 ≤ groupTEPenalty covEpsR A_rs covS covS_cond := by
  rw [groupTEPenalty_def, sub_nonneg]
  have h1 := groupTE_nonneg hε A_rs hcond; have h2 := groupTE_mono_of_le hε A_rs hcond hle
  rcases eq_or_lt_of_le (h1.trans h2) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr h2

/-- Upper bound `groupTEPenalty ≤ 1` (`\label{eq:penalty_TE}`). -/
theorem groupTEPenalty_le_one {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef) (A_rs : Matrix r s ℝ)
    {covS covS_cond : Matrix s s ℝ} (hcond : covS_cond.PosSemidef) (hcovS : covS.PosSemidef) :
    groupTEPenalty covEpsR A_rs covS covS_cond ≤ 1 := by
  rw [groupTEPenalty_def, sub_le_self_iff]
  exact div_nonneg (groupTE_nonneg hε A_rs hcond) (groupTE_nonneg hε A_rs hcovS)

/-- Monotonicity of the TE correlation penalty (`𝒫^{TE}_{2p} ≤ 𝒫^{TE}_{3p}`). -/
theorem groupTEPenalty_two_le_three {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef)
    (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.PosSemidef)
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    groupTEPenalty covEpsR A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov2p S) ≤
      groupTEPenalty covEpsR A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) := by
  rw [groupTEPenalty_def, groupTEPenalty_def, sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_right
    (groupTE_three_le_two hε A_rs hS.isHermitian.isSymm hZ (posSemidef_condSourceCov hS hZ))
    (groupTE_nonneg hε A_rs (hS.submatrix Sum.inl))

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [hf a (Finset.mem_insert_self a s), ih hs0, Finset.sum_nonneg hs0]

/-- For any positive-semidefinite matrix `P`, `1 + tr(P) ≤ det(1 + P)`. -/
theorem det_one_add_posSemidef_ge_one_add_trace {r : Type*} [Fintype r] [DecidableEq r]
    {P : Matrix r r ℝ} (hP : P.PosSemidef) : 1 + P.trace ≤ (1 + P).det := by
  rw [show (1 : Matrix r r ℝ) + P = 1 - (-1 : ℝ) • P by simp, hP.isHermitian.det_one_sub_smul,
    hP.isHermitian.trace_eq_sum_eigenvalues]
  simpa using one_add_sum_le_prod_one_add Finset.univ hP.isHermitian.eigenvalues
    fun i _ ↦ hP.eigenvalues_nonneg i

/-- Determinant rigidity on the positive-definite cone. -/
theorem eq_zero_of_det_add_eq_of_posDef {r : Type*} [Fintype r] [DecidableEq r]
    {M₁ Δ : Matrix r r ℝ} (hM₁ : M₁.PosDef) (hΔ : Δ.PosSemidef) (hdet : (M₁ + Δ).det = M₁.det) :
    Δ = 0 := by
  let T : Matrix r r ℝ := CFC.sqrt M₁; let P : Matrix r r ℝ := T⁻¹ * Δ * T⁻¹
  have hT_unit : IsUnit T.det :=
    (Matrix.isUnit_iff_isUnit_det T).mp (hM₁.isStrictlyPositive.isUnit_cfcSqrt M₁)
  have hTTinv := Matrix.mul_nonsing_inv T hT_unit; have hTinvT := Matrix.nonsing_inv_mul T hT_unit
  have hT_sq : T * T = M₁ := CFC.sqrt_mul_sqrt_self M₁ hM₁.posSemidef.nonneg
  have hP : P.PosSemidef := whitened_posSemidef M₁ hΔ
  have hfac : T * (1 + P) * T = M₁ + Δ := by
    simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hT_sq, ← Matrix.mul_assoc T T⁻¹, hTTinv, Matrix.one_mul, hTinvT, mul_one]
  have hdet_P : (1 + P).det = 1 := mul_left_cancel₀ hM₁.det_pos.ne' (by
    rw [← hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hT_sq] at hdet
    linarith)
  have hP0 : P = 0 := hP.trace_eq_zero_iff.mp (by
    linarith [hdet_P ▸ det_one_add_posSemidef_ge_one_add_trace hP,
      show 0 ≤ P.trace by simpa [Matrix.trace] using Finset.sum_nonneg fun i _ ↦ hP.diag_nonneg])
  rw [show Δ = T * P * T by
      simp only [P, ← Matrix.mul_assoc, hTTinv, one_mul]; rw [Matrix.mul_assoc, hTinvT, mul_one],
    hP0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Exact equality characterization for the multivariate TE operator bound**
(`eq:TE_Ndim`, `si:te_multivariate`): `TE_{s→r|o} = TE^{op}_{s→r}` iff
`A_{rs} (Σ_{sz} Σ_z⁻¹ Σ_{zs}) A_{rs}ᵀ = 0`. -/
theorem groupTE_eq_groupTE_op_iff {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef)
    (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.IsSymm)
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) (hcond : (condSourceCov S).PosSemidef) :
    groupTE covEpsR A_rs (condSourceCov S) = groupTE covEpsR A_rs (S.submatrix Sum.inl Sum.inl) ↔
      A_rs * (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
        S.submatrix Sum.inr Sum.inl) * A_rsᵀ = 0 := by
  let S_s := S.submatrix Sum.inl Sum.inl; let S_sz := S.submatrix Sum.inl Sum.inr
  let S_zs := S.submatrix Sum.inr Sum.inl; let S_z := S.submatrix Sum.inr Sum.inr
  have hzs : S_szᵀ = S_zs := by ext i j; exact (hS.apply (Sum.inl j) (Sum.inr i)).symm
  let B₁ := A_rs * condSourceCov S * A_rsᵀ; let B₂ := A_rs * S_s * A_rsᵀ
  let B_diff := A_rs * (S_sz * S_z⁻¹ * S_zs) * A_rsᵀ
  have hB_split : B₁ + B_diff = B₂ := by
    dsimp only [B₁, B_diff, B₂, S_s, S_sz, S_zs, S_z]
    rw [condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, hzs,
      Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel]
  let T := CFC.sqrt covEpsR
  let W₁ := T⁻¹ * B₁ * T⁻¹; let ΔW := T⁻¹ * B_diff * T⁻¹; let W₂ := T⁻¹ * B₂ * T⁻¹
  have hW_split : (1 + W₁) + ΔW = 1 + W₂ := by
    rw [add_assoc, show W₁ + ΔW = W₂ by
      dsimp only [W₁, ΔW, W₂]; rw [← Matrix.add_mul, ← Matrix.mul_add, hB_split]]
  have hM₁_pd : (1 + W₁).PosDef := Matrix.PosDef.one.add_posSemidef
    (whitened_posSemidef covEpsR (by simpa [B₁] using hcond.mul_mul_conjTranspose_same A_rs))
  have hΔW_psd : ΔW.PosSemidef := whitened_posSemidef covEpsR (by
    have hm : (S_sz * S_z⁻¹ * S_zs).PosSemidef := by
      rw [← hzs]; simpa using hZ.inv.posSemidef.mul_mul_conjTranspose_same S_sz
    simpa [B_diff] using hm.mul_mul_conjTranspose_same A_rs)
  have hM₂_pd : (1 + W₂).PosDef := hW_split ▸ hM₁_pd.add_posSemidef hΔW_psd
  have hT_unit : IsUnit T.det :=
    (Matrix.isUnit_iff_isUnit_det T).mp (hε.isStrictlyPositive.isUnit_cfcSqrt covEpsR)
  have hte (C : Matrix s s ℝ) : groupTE covEpsR A_rs C =
      2⁻¹ * Real.logb 2 (1 + T⁻¹ * (A_rs * C * A_rsᵀ) * T⁻¹).det := by
    rw [groupTE_def]; simp only [Matrix.mul_assoc]
    rw [det_one_add_inv_mul_eq_det_one_add_inv_sqrt_mul hε]; simp only [T, Matrix.mul_assoc]
  rw [hte (condSourceCov S), hte S_s]
  change 2⁻¹ * Real.logb 2 (1 + W₁).det = 2⁻¹ * Real.logb 2 (1 + W₂).det ↔ B_diff = 0
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by rw [show 1 + W₂ = 1 + W₁ by simp [← hW_split, ΔW, h0]]⟩
  have hlog : Real.logb 2 (1 + W₁).det = Real.logb 2 (1 + W₂).det := by linarith
  have hΔ0 := eq_zero_of_det_add_eq_of_posDef hM₁_pd hΔW_psd (by
    rw [hW_split]; exact le_antisymm
      ((Real.logb_le_logb one_lt_two hM₂_pd.det_pos hM₁_pd.det_pos).mp hlog.ge)
      ((Real.logb_le_logb one_lt_two hM₁_pd.det_pos hM₂_pd.det_pos).mp hlog.le))
  have hTT := Matrix.mul_nonsing_inv T hT_unit; have hTT' := Matrix.nonsing_inv_mul T hT_unit
  rw [show B_diff = T * ΔW * T by
      simp only [ΔW, ← Matrix.mul_assoc, hTT, one_mul]; rw [Matrix.mul_assoc, hTT', mul_one],
    hΔ0, Matrix.mul_zero, Matrix.zero_mul]

/-- Sufficiency of `Σ_{sz} = 0` for equality `TE_{s→r|o} = TE^{op}_{s→r}`
(`\label{si:te_multivariate}`). -/
theorem groupTE_eq_groupTE_op_of_covSZ_eq_zero {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {covEpsR : Matrix r r ℝ} (hε : covEpsR.PosDef)
    (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.IsSymm)
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef)
    (hcond : (condSourceCov S).PosSemidef) (hsz : S.submatrix Sum.inl Sum.inr = 0) :
    groupTE covEpsR A_rs (condSourceCov S) = groupTE covEpsR A_rs (S.submatrix Sum.inl Sum.inl) :=
  (groupTE_eq_groupTE_op_iff hε A_rs hS hZ hcond).mpr (by simp [hsz])

/-- **Non-necessity witness for `Σ_{sz} = 0`** (`\label{si:te_multivariate}`):
2D-source/1D-receiver/1D-other witness with `S.PosDef`, `Σ_{sz} ≠ 0`, `A_{rs} ≠ 0`, positive TE,
and `A_{rs} Σ_{sz} Σ_z⁻¹ Σ_{zs} A_{rs}ᵀ = 0` attaining `TE_{s→r|o} = TE^{op}_{s→r}`. -/
theorem exists_groupTE_equality_with_nonzero_covSZ_witness :
    ∃ (S : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ)
      (A_rs : Matrix (Fin 1) (Fin 2) ℝ) (covEpsR : Matrix (Fin 1) (Fin 1) ℝ),
      S.PosDef ∧ covEpsR.PosDef ∧ S.submatrix Sum.inl Sum.inr ≠ 0 ∧ A_rs ≠ 0 ∧
      A_rs * (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
        S.submatrix Sum.inr Sum.inl) * A_rsᵀ = 0 ∧
      0 < groupTE covEpsR A_rs (condSourceCov S) ∧
      groupTE covEpsR A_rs (condSourceCov S) =
        groupTE covEpsR A_rs (S.submatrix Sum.inl Sum.inl) := by
  let S : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal ![(2 : ℝ), 2]) (Matrix.of fun _ _ ↦ (1 : ℝ))
      (Matrix.of fun _ _ ↦ (1 : ℝ))
      (Matrix.fromBlocks (Matrix.of ![![(5 : ℝ)]]) 0 0 (Matrix.of ![![(5 : ℝ)]]))
  let A_rs : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -1]]
  let covEpsR : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
    · ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;> simp [S]
    · let x₀ := x (Sum.inl 0); let x₁ := x (Sum.inl 1)
      let xr := x (Sum.inr (Sum.inl 0)); let xo := x (Sum.inr (Sum.inr 0))
      have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ xr ≠ 0 ∨ xo ≠ 0 := by
        by_contra h; push Not at h
        exact hx (by ext (i | (i | i)) <;> fin_cases i <;> simp [x₀, x₁, xr, xo, h])
      rw [show star x ⬝ᵥ S *ᵥ x = (x₀ + xr + xo) ^ 2 + (x₁ + xr + xo) ^ 2 +
          2 * (xr - xo) ^ 2 + x₀ ^ 2 + x₁ ^ 2 + xr ^ 2 + xo ^ 2 by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
          S, x₀, x₁, xr, xo]; ring]
      rcases hne with h0 | h1 | hr | ho <;>
        nlinarith [sq_nonneg (x₀ + xr + xo), sq_nonneg (x₁ + xr + xo), sq_nonneg (xr - xo),
          sq_nonneg x₀, sq_nonneg x₁, sq_nonneg xr, sq_nonneg xo, sq_pos_of_ne_zero (by assumption)]
  have hkill : A_rs * (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
      S.submatrix Sum.inr Sum.inl) * A_rsᵀ = 0 := by
    have h0 : A_rs * S.submatrix Sum.inl Sum.inr = 0 := by
      ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [A_rs, S, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [← Matrix.mul_assoc, h0, Matrix.zero_mul]
  have heq := (groupTE_eq_groupTE_op_iff Matrix.PosDef.one A_rs hS_pd.isHermitian.isSymm
    (hS_pd.submatrix Sum.inr_injective) (posDef_condSourceCov hS_pd).posSemidef).mpr hkill
  have hop_val : groupTE covEpsR A_rs (S.submatrix Sum.inl Sum.inl) = 2⁻¹ * Real.logb 2 5 := by
    rw [groupTE_def, show (1 + covEpsR⁻¹ * A_rs * S.submatrix Sum.inl Sum.inl * A_rsᵀ) =
        Matrix.of ![![(5 : ℝ)]] by
      ext i j; fin_cases i; fin_cases j
      simp [covEpsR, A_rs, S, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Function.swap]
      norm_num, Matrix.det_unique]; rfl
  exact ⟨S, A_rs, covEpsR, hS_pd, Matrix.PosDef.one,
    fun h ↦ by have := congrFun (congrFun h 0) (Sum.inl 0); simp [S] at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [A_rs] at this, hkill,
    by rw [heq, hop_val]; exact mul_pos (by norm_num) (Real.logb_pos one_lt_two (by norm_num)),
    heq⟩

/-- Scalar algebraic reduction of `groupTE` (`\label{si:te_multivariate}`). -/
theorem groupTE_finOne_eq_scalarTE {covEpsR : Matrix (Fin 1) (Fin 1) ℝ} (hε : covEpsR 0 0 ≠ 0)
    (A_rs covS_cond : Matrix (Fin 1) (Fin 1) ℝ) :
    groupTE covEpsR A_rs covS_cond =
      scalarTE (scalarLoca (A_rs 0 0) (covS_cond 0 0) (covEpsR 0 0)) := by
  have hinv : covEpsR⁻¹ 0 0 = (covEpsR 0 0)⁻¹ := by
    rw [Matrix.inv_eq_right_inv (show covEpsR * Matrix.of (fun _ _ : Fin 1 ↦ (covEpsR 0 0)⁻¹) =
        1 by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hε]), Matrix.of_apply]
  rw [groupTE_def, scalarTE_def, scalarLoca_def, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hinv]
  congr 2; field_simp [hε]

/-- **Scalar limit of multivariate TE** (`\label{si:te_multivariate}`, line 520): for
`s = r = Fin 1` and empty `o`, `groupTE` reduces to `(1/2) log₂[1 + F^{op}(1 - ρ²)]`. -/
theorem groupTE_finOne_isEmpty_eq_scalarTE {Ω o : Type*} [MeasurableSpace Ω]
    [Fintype o] [DecidableEq o] [IsEmpty o] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ o))} (hX : MemLp X 2 P)
    (A_rs : Matrix (Fin 1) (Fin 1) ℝ) {covEpsR : Matrix (Fin 1) (Fin 1) ℝ}
    (hε : covEpsR 0 0 ≠ 0) :
    let S := TauCeti.covMatrix (P.map X)
    let x_s := fun ω ↦ X ω (Sum.inl 0); let x_r := fun ω ↦ X ω (Sum.inr (Sum.inl 0))
    groupTE covEpsR A_rs (condSourceCov S) =
        2⁻¹ * Real.logb 2 (1 + scalarLoca (A_rs 0 0) Var[x_s; P] (covEpsR 0 0) *
          (1 - pearsonCorr x_s x_r P ^ 2)) ∧
      groupTE covEpsR A_rs (S.submatrix Sum.inl Sum.inl) =
        2⁻¹ * Real.logb 2 (1 + scalarLoca (A_rs 0 0) Var[x_s; P] (covEpsR 0 0)) := by
  intro S x_s x_r
  have hs : MemLp x_s 2 P := by
    simpa [EuclideanSpace.coe_proj] using
      hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj (Sum.inl 0))
  have h1 : groupTE covEpsR A_rs (condSourceCov S) =
      scalarTE (groupGranger A_rs (condSourceCov S) covEpsR) := by
    rw [groupTE_finOne_eq_scalarTE hε, groupGranger_def, scalarLoca_def]
    simp [Matrix.trace, Matrix.mul_apply]; congr 1; ring
  refine ⟨by rw [h1, groupGranger_finOne_isEmpty_eq_scalarLoca_mul_one_sub_pearsonCorr_sq hX
      A_rs covEpsR, scalarTE_def], ?_⟩
  dsimp only [S]; rw [groupTE_finOne_eq_scalarTE hε, Matrix.submatrix_apply, covMatrix_map_apply hX,
    covariance_self hs.aemeasurable, scalarTE_def]

end NoiseWhiteningMonotonicityAndEquality

section ScalarGaussianCMIBridge

/-- Joint covariance matrix of `(x_k, (x_{k+1}, y_k))` on `Fin 1 ⊕ (Fin 1 ⊕ Fin 1)`. -/
def scalarJointTECov (a c covXY varX varY σ_εx_sq : ℝ) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.fromBlocks (Matrix.of ![![varX]])
    (Matrix.fromCols (Matrix.of ![![a * varX + c * covXY]]) (Matrix.of ![![covXY]]))
    (Matrix.fromRows (Matrix.of ![![a * varX + c * covXY]]) (Matrix.of ![![covXY]]))
    (Matrix.fromBlocks
      (Matrix.of ![![a ^ 2 * varX + 2 * a * c * covXY + c ^ 2 * varY + σ_εx_sq]])
      (Matrix.of ![![a * covXY + c * varY]]) (Matrix.of ![![a * covXY + c * varY]])
      (Matrix.of ![![varY]]))

/-- Definitional unfolding of `scalarJointTECov`. -/
theorem scalarJointTECov_def (a c covXY varX varY σ_εx_sq : ℝ) :
    scalarJointTECov a c covXY varX varY σ_εx_sq =
      Matrix.fromBlocks (Matrix.of ![![varX]])
        (Matrix.fromCols (Matrix.of ![![a * varX + c * covXY]]) (Matrix.of ![![covXY]]))
        (Matrix.fromRows (Matrix.of ![![a * varX + c * covXY]]) (Matrix.of ![![covXY]]))
        (Matrix.fromBlocks
          (Matrix.of ![![a ^ 2 * varX + 2 * a * c * covXY + c ^ 2 * varY + σ_εx_sq]])
          (Matrix.of ![![a * covXY + c * varY]]) (Matrix.of ![![a * covXY + c * varY]])
          (Matrix.of ![![varY]])) := by rw [scalarJointTECov.eq_1]

/-- Positive definiteness of `scalarJointTECov`. -/
theorem posDef_scalarJointTECov (a c : ℝ) {covXY varX varY σ_εx_sq : ℝ}
    (hVx : 0 < varX) (hdet : covXY ^ 2 < varX * varY) (hVε : 0 < σ_εx_sq) :
    (scalarJointTECov a c covXY varX varY σ_εx_sq).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun v hv ↦ ?_⟩
  · ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [scalarJointTECov_def]
  · let vx := v (Sum.inl 0); let vxp := v (Sum.inr (Sum.inl 0)); let vy := v (Sum.inr (Sum.inr 0))
    have hne : vx ≠ 0 ∨ vxp ≠ 0 ∨ vy ≠ 0 := by
      by_contra h; push Not at h
      exact hv (by ext (i | (i | i)) <;> fin_cases i <;> simp [vx, vxp, vy, h])
    rw [show star v ⬝ᵥ (scalarJointTECov a c covXY varX varY σ_εx_sq *ᵥ v) =
        varX * (vx + a * vxp + (covXY / varX) * (vy + c * vxp)) ^ 2 +
          (varY - covXY ^ 2 / varX) * (vy + c * vxp) ^ 2 + σ_εx_sq * vxp ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, scalarJointTECov_def, vx, vxp, vy]
      field_simp [hVx.ne']; ring]
    have hschur : 0 < varY - covXY ^ 2 / varX := by rw [sub_pos, div_lt_iff₀ hVx]; linarith
    by_cases hvxp : vxp = 0
    · by_cases hvy : vy = 0
      · have hvx : vx ≠ 0 := by rcases hne with h | h | h <;> simp_all
        rw [hvxp, hvy]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]; positivity
      · linarith [mul_nonneg hVx.le (sq_nonneg (vx + a * vxp + (covXY / varX) * (vy + c * vxp))),
          mul_pos hschur (sq_pos_of_ne_zero (show vy + c * vxp ≠ 0 by simp [hvxp, hvy])),
          mul_nonneg hVε.le (sq_nonneg vxp)]
    · linarith [mul_nonneg hVx.le (sq_nonneg (vx + a * vxp + (covXY / varX) * (vy + c * vxp))),
        mul_nonneg hschur.le (sq_nonneg (vy + c * vxp)), mul_pos hVε (sq_pos_of_ne_zero hvxp)]

/-- Base-2 Gaussian CMI of `scalarJointTECov` equals `scalarVarRatioTE` and `scalarTE`
(`\label{si:te_gaussian}`). -/
theorem gaussianCondMutualInfoBase_scalarJointTECov_eq (a c : ℝ) {covXY varX varY σ_εx_sq : ℝ}
    (hVx : 0 < varX) (hdet : covXY ^ 2 < varX * varY) (hVε : 0 < σ_εx_sq) :
    let σ_tilde_sq := σ_εx_sq + c ^ 2 * (varY - covXY ^ 2 / varX)
    InformationTheory.gaussianCondMutualInfoBase 2
        (scalarJointTECov a c covXY varX varY σ_εx_sq) =
      scalarVarRatioTE σ_tilde_sq σ_εx_sq ∧
      scalarVarRatioTE σ_tilde_sq σ_εx_sq = scalarTE (scalarGranger σ_tilde_sq σ_εx_sq) := by
  intro σ_tilde_sq; let R := scalarJointTECov a c covXY varX varY σ_εx_sq
  have hR_pd : R.PosDef := posDef_scalarJointTECov a c hVx hdet hVε
  let v := varY - covXY ^ 2 / varX
  have hv_pos : 0 < v := by rw [sub_pos, div_lt_iff₀ hVx]; linarith
  have hσ_tilde_pos : 0 < σ_tilde_sq := by positivity
  let S := R.toBlocks₂₂ - R.toBlocks₂₁ * (InformationTheory.covBlockY R)⁻¹ * R.toBlocks₁₂
  have hS_eq : S = Matrix.fromBlocks (Matrix.of ![![σ_tilde_sq]]) (Matrix.of ![![c * v]])
      (Matrix.of ![![c * v]]) (Matrix.of ![![v]]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, R, scalarJointTECov_def,
        Matrix.mul_apply, v, σ_tilde_sq] <;> field_simp [hVx.ne'] <;> ring
  have hS_det : S.det = σ_εx_sq * v := by
    rw [← Matrix.det_submatrix_equiv_self (@finSumFinEquiv 1 1).symm S, Matrix.det_fin_two, hS_eq]
    simp [Matrix.submatrix_apply, show (@finSumFinEquiv 1 1).symm 0 = Sum.inl 0 by decide,
      show (@finSumFinEquiv 1 1).symm 1 = Sum.inr 0 by decide, σ_tilde_sq, v]; ring
  rw [InformationTheory.gaussianCondMutualInfoBase_def,
    InformationTheory.gaussianCondMutualInfo_eq_schur hR_pd,
    show S.toBlocks₁₁.det = σ_tilde_sq by rw [hS_eq, Matrix.toBlocks_fromBlocks₁₁]; simp,
    show S.toBlocks₂₂.det = v by rw [hS_eq, Matrix.toBlocks_fromBlocks₂₂]; simp,
    hS_det, Real.log_mul hVε.ne' hv_pos.ne', ← scalarVarRatioTE_eq_scalarTE_scalarGranger hVε.ne',
    scalarVarRatioTE_def, Real.logb, Real.log_div hσ_tilde_pos.ne' hVε.ne']
  exact ⟨by ring, rfl⟩

/-- Stochastic bridge from `InformationTheory.gaussianCondMutualInfoBase 2` on the joint
covariance matrix of `(x_cur, x_next, y_cur)` to `scalarTE` (`\label{si:te_gaussian}`). -/
theorem gaussianCondMutualInfoBase_twoState_covMatrix_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a c : ℝ} {x_cur y_cur x_next εx : Ω → ℝ}
    (hx : MemLp x_cur 2 P) (hy : MemLp y_cur 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x_cur ω + c * y_cur ω + εx ω)
    (hxε : cov[x_cur, εx; P] = 0) (hyε : cov[y_cur, εx; P] = 0)
    (hVx : 0 < Var[x_cur; P]) (hdet : cov[x_cur, y_cur; P] ^ 2 < Var[x_cur; P] * Var[y_cur; P])
    (hVε : 0 < Var[εx; P]) :
    let e₁ : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) := EuclideanSpace.single (Sum.inl 0) 1
    let e₂ : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) :=
      EuclideanSpace.single (Sum.inr (Sum.inl 0)) 1
    let e₃ : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) :=
      EuclideanSpace.single (Sum.inr (Sum.inr 0)) 1
    let X₃ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) := fun ω ↦
      x_cur ω • e₁ + x_next ω • e₂ + y_cur ω • e₃
    let a_tilde := twoStateRestrictedCoeff a c cov[x_cur, y_cur; P] Var[x_cur; P]
    let σ_tilde_sq := Var[fun ω ↦ x_next ω - a_tilde * x_cur ω; P]
    MemLp X₃ 2 P ∧ (TauCeti.covMatrix (P.map X₃)).PosDef ∧
      InformationTheory.gaussianCondMutualInfoBase 2 (TauCeti.covMatrix (P.map X₃)) =
        scalarTE (scalarGranger σ_tilde_sq Var[εx; P]) := by
  intro e₁ e₂ e₃ X₃ a_tilde σ_tilde_sq
  have hx_next : MemLp x_next 2 P :=
    (((hx.const_mul a).add (hy.const_mul c)).add hεx).ae_eq hrec.symm
  have hsmul (f : Ω → ℝ) (v : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))) (hf : MemLp f 2 P) :
      MemLp (fun ω ↦ f ω • v) 2 P := hf.continuousLinearMap_comp (𝕜 := ℝ) (.smulRight (.id ℝ ℝ) v)
  have hX₃ : MemLp X₃ 2 P :=
    ((hsmul x_cur e₁ hx).add (hsmul x_next e₂ hx_next)).add (hsmul y_cur e₃ hy)
  have hcov_eq : TauCeti.covMatrix (P.map X₃) =
      scalarJointTECov a c cov[x_cur, y_cur; P] Var[x_cur; P] Var[y_cur; P] Var[εx; P] := by
    have hc1 : (fun ω ↦ X₃ ω (Sum.inl 0)) = x_cur := by ext ω; simp [X₃, e₁, e₂, e₃]
    have hc2 : (fun ω ↦ X₃ ω (Sum.inr (Sum.inl 0))) = x_next := by ext ω; simp [X₃, e₁, e₂, e₃]
    have hc3 : (fun ω ↦ X₃ ω (Sum.inr (Sum.inr 0))) = y_cur := by ext ω; simp [X₃, e₁, e₂, e₃]
    have hax := hx.const_smul a; have hcy := hy.const_smul c
    have hcxn : cov[x_cur, x_next; P] = a * Var[x_cur; P] + c * cov[x_cur, y_cur; P] := by
      rw [TauCeti.covariance_congr_ae .rfl hrec]
      change cov[x_cur, a • x_cur + c • y_cur + εx; P] = _
      rw [covariance_add_right hx (hax.add hcy) hεx, covariance_add_right hx hax hcy]
      simp [covariance_smul_right, covariance_self hx.aemeasurable, hxε]
    have hny : cov[x_next, y_cur; P] = a * cov[x_cur, y_cur; P] + c * Var[y_cur; P] := by
      rw [TauCeti.covariance_congr_ae hrec .rfl]
      change cov[a • x_cur + c • y_cur + εx, y_cur; P] = _
      rw [covariance_add_left (hax.add hcy) hεx hy, covariance_add_left hax hcy hy]
      simp [covariance_smul_left, covariance_self hy.aemeasurable, covariance_comm εx y_cur, hyε]
    have hvxn : Var[x_next; P] = a ^ 2 * Var[x_cur; P] + 2 * a * c * cov[x_cur, y_cur; P] +
        c ^ 2 * Var[y_cur; P] + Var[εx; P] := by
      rw [variance_congr hrec]; change Var[a • x_cur + c • y_cur + εx; P] = _
      rw [variance_add (hax.add hcy) hεx, variance_add hax hcy, variance_smul, variance_smul,
        covariance_add_left hax hcy hεx]
      simp only [covariance_smul_left, covariance_smul_right, hxε, hyε]; ring
    ext (i | (i | i)) (j | (j | j)) <;>
      (obtain rfl : i = 0 := Subsingleton.elim _ _; obtain rfl : j = 0 := Subsingleton.elim _ _;
       rw [covMatrix_map_apply hX₃]; simp [scalarJointTECov_def, hc1, hc2, hc3,
         covariance_self hx.aemeasurable, covariance_self hy.aemeasurable,
         covariance_self hx_next.aemeasurable, hvxn, hcxn, hny,
         (covariance_comm x_next x_cur).trans hcxn,
         (covariance_comm y_cur x_next).trans hny, covariance_comm y_cur x_cur])
  obtain ⟨h1, h2⟩ := gaussianCondMutualInfoBase_scalarJointTECov_eq a c hVx hdet hVε
  refine ⟨hX₃, hcov_eq ▸ posDef_scalarJointTECov a c hVx hdet hVε, ?_⟩
  rw [hcov_eq, h1, h2]
  exact congrArg (fun t ↦ scalarTE (scalarGranger t Var[εx; P]))
    (variance_restricted_residual_eq hx hy hεx hrec hxε hyε hVx.ne').symm

end ScalarGaussianCMIBridge

end Papers.arxiv_2610_32867
