module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Hashemi, Yuji Nakatsukasa, "Error
   bounds for the Sherman-Morrison formula and its modification with improved stability",
   arXiv:2609.12266, https://arxiv.org/abs/2609.12266. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import PaperLib.NumericalAnalysis.FloatingPoint.Gamma
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions, Exact Solvers, and Floating-Point Models for SM and MSM

This module provides the shared definitions, exact algebraic identities, diagonal-perturbation
calculus, and IEEE-style floating-point execution predicates for the Sherman–Morrison (SM) and
Modified Sherman–Morrison (MSM) algorithms studied in `arXiv:2609.12266`.

## Main declarations

- `Papers.arxiv_2609_12266.rankOnePerturbed`,
  `Papers.arxiv_2609_12266.l2_opNorm_vecMulVec_le`: rank-one matrix update $A + u v^T$ and its
  Euclidean spectral norm bound $\|u v^T\|_2 \le \|u\|_2 \|v\|_2$.
- `Papers.arxiv_2609_12266.diagPertMatrix`: diagonal perturbation matrix $\Theta = I_n + D$,
  Neumann inverse bounds `(eq:Theta-inv-bnd)` and `(eq:Theta-I-bnd)`, and Higham $\gamma_k$
  bounds.
- `Papers.arxiv_2609_12266.flDot_eq_dotProduct_diagPertMatrix`: diagonal perturbation
  representation $\mathrm{fl}(v^T y) = v^T \Theta y$ of floating-point inner products.
- `Papers.arxiv_2609_12266.smExactSolve`, `Papers.arxiv_2609_12266.bemExactSolve`,
  `Papers.arxiv_2609_12266.msmExactSolve`: exact SM (`SM:alg`), BEM (`BEM:alg`), and MSM
  (`MSM:alg`) solvers, bordered system equivalence `(eq:bordered2)`, BEM correction identity
  `(eq:bordered_corr_BEM)`, MSM correction identity `(MSM_equations:eq)`, and Section 3.2
  right-hand-side splitting identity.
- `Papers.arxiv_2609_12266.IsNormwiseBackwardStableSolve`: normwise backward-stable linear
  solver predicate `(eq:nrmBackStab_Ayb)` and solution norm bound.
- `Papers.arxiv_2609_12266.IsSMFloatOutput`, `Papers.arxiv_2609_12266.IsMSMFloatOutput`:
  floating-point execution predicates for Algorithms 1 and 3 and their diagonal-perturbation
  extraction lemmas.
- `Papers.arxiv_2609_12266.smBackwardGrowthFactor`,
  `Papers.arxiv_2609_12266.smForwardGrowthFactor0`,
  `Papers.arxiv_2609_12266.smForwardGrowthFactor`,
  `Papers.arxiv_2609_12266.msmBackwardGrowthFactor`,
  `Papers.arxiv_2609_12266.msmForwardGrowthFactor1`,
  `Papers.arxiv_2609_12266.msmForwardGrowthFactor`: Section 4.3 backward and forward stability
  growth factors.

## Source correspondence

- `MSM.tex`:
  - Section 1 (`eq:maingoal`, `SM:alg`, `eq:nrmBackStab_Ayb`, `eq:Theta-inv-bnd`,
    `eq:Theta-I-bnd`): `rankOnePerturbed`, `smExactSolve`, `IsNormwiseBackwardStableSolve`,
    `diagPertMatrix`, `IsSMFloatOutput`.
  - Section 3 (`eq:bordered2`, `BEM:alg`, `eq:bordered_corr_BEM`, `MSM:alg`,
    `MSM_equations:eq`, Section 3.2): `bordered_system_iff`, `bemExactSolve`, `msmExactSolve`,
    `smExactSolve_rhs_split`.
  - Section 4 (`MSM:alg` steps, `solution-norm-bound:eq`, `SMbackStabCriterion:eq`,
    `SMforStabCriterion0:eq`, `SMforStabCriterion:eq`, `MSMbackStabCriterion:eq`,
    `MSMforStabCriterion1:eq`, `MSMforStabCriterion:eq`): `IsMSMFloatOutput`,
    `norm_inv_le_of_residual_lower_bound`, and the six growth factors.

## Source notes

None in this foundational definitions module; see `## Formalization Notes` in
`Papers/arxiv_2609_12266/README.md` for discrepancies in Sections 2, 4, and Appendix A.
-/

public section

namespace Papers.arxiv_2609_12266

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### Rank-one matrix updates and Euclidean operator-norm lemmas -/

section RankOneAndNorms
variable {n : ℕ}

/-- The rank-one perturbed matrix $B = A + u v^T$. -/
def rankOnePerturbed (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  A + Matrix.vecMulVec u.ofLp v.ofLp

/-- Definitional expansion of `rankOnePerturbed`. -/
theorem rankOnePerturbed_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    rankOnePerturbed A u v = A + Matrix.vecMulVec u.ofLp v.ofLp := by rfl

/-- Entrywise evaluation of `rankOnePerturbed`. -/
@[simp] theorem rankOnePerturbed_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    rankOnePerturbed A u v i j = A i j + u.ofLp i * v.ofLp j := by rfl

/-- Action of `Matrix.vecMulVec u.ofLp v.ofLp` as a Euclidean linear map. -/
theorem toEuclideanLin_vecMulVec (u v x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin x = (dotProduct v.ofLp x.ofLp) • u := by
  apply WithLp.ofLp_injective 2
  ext i
  change ∑ j : Fin n, (u.ofLp i * v.ofLp j) * x.ofLp j =
    (∑ j : Fin n, v.ofLp j * x.ofLp j) * u.ofLp i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Cauchy–Schwarz bound for coordinate `dotProduct` of `EuclideanSpace ℝ (Fin n)` vectors. -/
theorem abs_dotProduct_le_norm (u v : EuclideanSpace ℝ (Fin n)) :
    |dotProduct u.ofLp v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  have hinner : @inner ℝ _ _ u v = dotProduct u.ofLp v.ofLp := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [← hinner]
  exact abs_real_inner_le_norm u v

/-- Euclidean spectral norm bound `‖u v^T‖ ≤ ‖u‖ * ‖v‖` for rank-one outer products. -/
theorem l2_opNorm_vecMulVec_le (u v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_vecMulVec, norm_smul, Real.norm_eq_abs]
  calc |dotProduct v.ofLp x.ofLp| * ‖u‖
      ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_dotProduct_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

/-- Euclidean operator-norm bound `‖M x‖ ≤ ‖M‖ * ‖x‖` for `M.toEuclideanLin`. -/
theorem l2_opNorm_toEuclideanLin_le (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  have h := M.l2_opNorm_mulVec x
  have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec M x.ofLp) =
      M.toEuclideanLin x := by rfl
  rwa [heq] at h

/-- Transpose invariance of the real Euclidean matrix $2$-norm: `‖Matrix.transpose M‖ = ‖M‖`. -/
@[simp] theorem l2_opNorm_transpose (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.transpose M‖ = ‖M‖ := by
  simpa using Matrix.l2_opNorm_conjTranspose M

/-- For `[NeZero n]`, every nonsingular matrix `B` has strictly positive Euclidean norm. -/
theorem l2_opNorm_pos_of_isUnit [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    0 < ‖B‖ := by
  have h1 : 1 ≤ B.l2CondNumber := Matrix.one_le_l2CondNumber hB
  rw [Matrix.l2CondNumber_def] at h1
  by_contra hle
  have h0 : ‖B‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg B)
  rw [h0, zero_mul] at h1
  linarith

/-- For `[NeZero n]`, every nonsingular matrix `B` has strictly positive `‖B⁻¹‖`. -/
theorem l2_opNorm_inv_pos_of_isUnit [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    0 < ‖B⁻¹‖ := by
  have h1 : 1 ≤ B.l2CondNumber := Matrix.one_le_l2CondNumber hB
  rw [Matrix.l2CondNumber_def] at h1
  by_contra hle
  have h0 : ‖B⁻¹‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg B⁻¹)
  rw [h0, mul_zero] at h1
  linarith

/-- Triangle-inequality lower bound `1 ≤ (‖A‖ + ‖u‖ * ‖v‖) / ‖A + u v^T‖` when `A + u v^T` is
nonsingular and `[NeZero n]`. -/
theorem one_le_ratio_norm_add_vecMulVec [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (u v : EuclideanSpace ℝ (Fin n)) (hB : IsUnit (rankOnePerturbed A u v)) :
    1 ≤ (‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖ := by
  have hBpos : 0 < ‖rankOnePerturbed A u v‖ := l2_opNorm_pos_of_isUnit hB
  rw [one_le_div hBpos, rankOnePerturbed_def]
  have htri : ‖A + Matrix.vecMulVec u.ofLp v.ofLp‖ ≤
      ‖A‖ + ‖Matrix.vecMulVec u.ofLp v.ofLp‖ := norm_add_le _ _
  linarith [l2_opNorm_vecMulVec_le u v]

/-- A posteriori lower bound on `‖x‖` and upper bound on `1 / ‖x‖` from residual `r = b - B x_hat`
(`solution-norm-bound:eq` and `MSM.tex` L1945): when `IsUnit B`, `B x = b`, and
`0 < ‖x_hat‖ - ‖r‖ * σ_{n-1}(B)⁻¹`, we have `0 < ‖x‖`,
`1 / ‖x‖ ≤ 1 / (‖x_hat‖ - ‖r‖ * σ_{n-1}(B)⁻¹)`, and
`‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber ≤ ‖B‖ * ‖x‖`. -/
theorem norm_inv_le_of_residual_lower_bound [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) {b x x_hat : EuclideanSpace ℝ (Fin n)} (hx : B.toEuclideanLin x = b) :
    let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let r := B.linearResidual b x_hat
    ‖x_hat‖ - ‖r‖ * σmin⁻¹ ≤ ‖x‖ ∧
      ‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber ≤ ‖B‖ * ‖x‖ ∧
      (0 < ‖x_hat‖ - ‖r‖ * σmin⁻¹ →
        0 < ‖x‖ ∧ 1 / ‖x‖ ≤ 1 / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) := by
  dsimp only
  have hdetB : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  have hdiff : x - x_hat = B⁻¹.toEuclideanLin (B.linearResidual b x_hat) := by
    rw [B.linearResidual_sub_of_toEuclideanLin_eq hx x_hat]
    apply WithLp.ofLp_injective 2
    change (x - x_hat).ofLp = Matrix.mulVec B⁻¹ (Matrix.mulVec B (x - x_hat).ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdetB, Matrix.one_mulVec]
  have hσ : ‖B⁻¹‖ = ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹ :=
    Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB
  have herr_le : ‖x - x_hat‖ ≤
      ‖B.linearResidual b x_hat‖ * ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹ := by
    rw [hdiff, ← hσ, mul_comm]
    exact l2_opNorm_toEuclideanLin_le B⁻¹ (B.linearResidual b x_hat)
  have hrev : ‖x_hat‖ - ‖x - x_hat‖ ≤ ‖x‖ := by
    have := norm_sub_norm_le x_hat x
    rw [norm_sub_rev x_hat x] at this
    linarith
  have hlow : ‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹ ≤ ‖x‖ := by linarith
  have hcond_low : ‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber ≤ ‖B‖ * ‖x‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlow (norm_nonneg B)
    have hcond : ‖B‖ * (‖B.linearResidual b x_hat‖ *
        ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹) =
        ‖B.linearResidual b x_hat‖ * B.l2CondNumber := by
      rw [← hσ, Matrix.l2CondNumber_def]; ring
    linarith
  refine ⟨hlow, hcond_low, fun hpos ↦ ?_⟩
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hpos hlow
  exact ⟨hxpos, one_div_le_one_div_of_le hpos hlow⟩

end RankOneAndNorms

/-! ### Diagonal perturbation matrices $\Theta = I_n + D$ -/

section DiagPertMatrix
variable {n : ℕ}

/-- Diagonal rounding-error perturbation matrix $\Theta = I_n + \mathrm{diag}(d)$. -/
def diagPertMatrix (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.diagonal d

/-- Definitional expansion of `diagPertMatrix`. -/
theorem diagPertMatrix_def (d : Fin n → ℝ) :
    diagPertMatrix d = 1 + Matrix.diagonal d := by rfl

/-- `diagPertMatrix 0 = 1`. -/
@[simp] theorem diagPertMatrix_zero : diagPertMatrix (0 : Fin n → ℝ) = 1 := by
  simp [diagPertMatrix_def]

/-- `diagPertMatrix d - 1 = Matrix.diagonal d`. -/
@[simp] theorem diagPertMatrix_sub_one (d : Fin n → ℝ) :
    diagPertMatrix d - 1 = Matrix.diagonal d := by
  rw [diagPertMatrix_def, add_sub_cancel_left]

/-- Diagonal perturbation matrices are symmetric. -/
@[simp] theorem diagPertMatrix_transpose (d : Fin n → ℝ) :
    Matrix.transpose (diagPertMatrix d) = diagPertMatrix d := by
  rw [diagPertMatrix_def, Matrix.transpose_add, Matrix.transpose_one, Matrix.diagonal_transpose]

/-- Product of two diagonal perturbation matrices. -/
@[simp] theorem diagPertMatrix_mul (d₁ d₂ : Fin n → ℝ) :
    diagPertMatrix d₁ * diagPertMatrix d₂ =
      diagPertMatrix (fun i ↦ (1 + d₁ i) * (1 + d₂ i) - 1) := by
  rw [diagPertMatrix_def, diagPertMatrix_def, diagPertMatrix_def,
    add_mul, mul_add, mul_add, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [one_mul, mul_one, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Scalar multiple of a diagonal perturbation matrix. -/
theorem smul_diagPertMatrix (c : ℝ) (d : Fin n → ℝ) :
    c • diagPertMatrix d = diagPertMatrix (fun i ↦ c * (1 + d i) - 1) := by
  rw [diagPertMatrix_def, diagPertMatrix_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- `diagPertMatrix d` is nonsingular whenever `1 + d i ≠ 0` for all `i`. -/
theorem diagPertMatrix_isUnit {d : Fin n → ℝ} (hd : ∀ i, 1 + d i ≠ 0) :
    IsUnit (diagPertMatrix d) := by
  refine ⟨⟨diagPertMatrix d, diagPertMatrix (fun i ↦ (1 + d i)⁻¹ - 1), ?_, ?_⟩, rfl⟩
  · rw [diagPertMatrix_mul]
    have hfun : (fun i ↦ (1 + d i) * (1 + ((1 + d i)⁻¹ - 1)) - 1) = (0 : Fin n → ℝ) := by
      ext i; simp [mul_inv_cancel₀ (hd i)]
    rw [hfun, diagPertMatrix_zero]
  · rw [diagPertMatrix_mul]
    have hfun : (fun i ↦ (1 + ((1 + d i)⁻¹ - 1)) * (1 + d i) - 1) = (0 : Fin n → ℝ) := by
      ext i; simp [inv_mul_cancel₀ (hd i)]
    rw [hfun, diagPertMatrix_zero]

/-- Explicit inverse of `diagPertMatrix d` when `1 + d i ≠ 0` for all `i`. -/
theorem diagPertMatrix_inv_eq {d : Fin n → ℝ} (hd : ∀ i, 1 + d i ≠ 0) :
    (diagPertMatrix d)⁻¹ = diagPertMatrix (fun i ↦ (1 + d i)⁻¹ - 1) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagPertMatrix_mul]
  have hfun : (fun i ↦ (1 + d i) * (1 + ((1 + d i)⁻¹ - 1)) - 1) = (0 : Fin n → ℝ) := by
    ext i; simp [mul_inv_cancel₀ (hd i)]
  rw [hfun, diagPertMatrix_zero]

/-- Operator-norm bound `‖diagPertMatrix d - 1‖ ≤ r` when `|d i| ≤ r` and `0 ≤ r`. -/
theorem l2_opNorm_diagPertMatrix_sub_one_le {d : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i, |d i| ≤ r) : ‖diagPertMatrix d - 1‖ ≤ r := by
  rw [diagPertMatrix_sub_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hd i

/-- Operator-norm bound `‖diagPertMatrix d‖ ≤ 1 + r` when `|d i| ≤ r` and `0 ≤ r`. -/
theorem l2_opNorm_diagPertMatrix_le {d : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i, |d i| ≤ r) : ‖diagPertMatrix d‖ ≤ 1 + r := by
  have h1 : diagPertMatrix d = 1 + (diagPertMatrix d - 1) := by abel
  calc ‖diagPertMatrix d‖
      = ‖(1 : Matrix (Fin n) (Fin n) ℝ) + (diagPertMatrix d - 1)‖ := by rw [← h1]
    _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖diagPertMatrix d - 1‖ := norm_add_le _ _
    _ ≤ 1 + r := add_le_add Matrix.l2_opNorm_one_le (l2_opNorm_diagPertMatrix_sub_one_le hr hd)

/-- Neumann inverse norm bound `(eq:Theta-inv-bnd)`: `‖(diagPertMatrix d)⁻¹‖ ≤ 1 / (1 - r)`
when `0 ≤ r < 1` and `|d i| ≤ r`. -/
theorem l2_opNorm_diagPertMatrix_inv_le {d : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hd : ∀ i, |d i| ≤ r) : ‖(diagPertMatrix d)⁻¹‖ ≤ 1 / (1 - r) := by
  have hd_ne : ∀ i, 1 + d i ≠ 0 := fun i ↦ by linarith [(abs_le.mp (hd i)).1]
  rw [diagPertMatrix_inv_eq hd_ne]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbound : ‖diagPertMatrix (fun i ↦ (1 + d i)⁻¹ - 1)‖ ≤ 1 + r / (1 - r) := by
    refine l2_opNorm_diagPertMatrix_le (div_nonneg hr h1r.le) fun i ↦ ?_
    have hden : 1 - r ≤ 1 + d i := by linarith [(abs_le.mp (hd i)).1]
    have hpos : 0 < 1 + d i := lt_of_lt_of_le h1r hden
    have heq : (1 + d i)⁻¹ - 1 = -d i / (1 + d i) := by
      rw [inv_eq_one_div, div_sub_one hpos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hpos]
    exact div_le_div₀ hr (hd i) h1r hden
  have hsimp : 1 + r / (1 - r) = 1 / (1 - r) := by field_simp [h1r.ne']; ring
  rwa [hsimp] at hbound

/-- Inverse deviation bound `‖(diagPertMatrix d)⁻¹ - 1‖ ≤ r / (1 - r)` when `0 ≤ r < 1` and
`|d i| ≤ r`. -/
theorem l2_opNorm_diagPertMatrix_inv_sub_one_le {d : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) (hd : ∀ i, |d i| ≤ r) : ‖(diagPertMatrix d)⁻¹ - 1‖ ≤ r / (1 - r) := by
  have hd_ne : ∀ i, 1 + d i ≠ 0 := fun i ↦ by linarith [(abs_le.mp (hd i)).1]
  rw [diagPertMatrix_inv_eq hd_ne]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine l2_opNorm_diagPertMatrix_sub_one_le (div_nonneg hr h1r.le) fun i ↦ ?_
  have hden : 1 - r ≤ 1 + d i := by linarith [(abs_le.mp (hd i)).1]
  have hpos : 0 < 1 + d i := lt_of_lt_of_le h1r hden
  have heq : (1 + d i)⁻¹ - 1 = -d i / (1 + d i) := by
    rw [inv_eq_one_div, div_sub_one hpos.ne']; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hpos]
  exact div_le_div₀ hr (hd i) h1r hden

/-- Single-step inverse deviation bound `(eq:Theta-I-bnd)`:
`‖(diagPertMatrix d)⁻¹ - 1‖ ≤ FloatingPoint.gammaConst 1 epsM` when `0 ≤ epsM < 1` and
`|d i| ≤ epsM`. -/
theorem l2_opNorm_diagPertMatrix_inv_sub_one_le_gammaConst_one {d : Fin n → ℝ} {epsM : ℝ}
    (h0 : 0 ≤ epsM) (h1 : epsM < 1) (hd : ∀ i, |d i| ≤ epsM) :
    ‖(diagPertMatrix d)⁻¹ - 1‖ ≤ FloatingPoint.gammaConst 1 epsM := by
  have h := l2_opNorm_diagPertMatrix_inv_sub_one_le h0 h1 hd
  simpa [FloatingPoint.gammaConst_def] using h

/-- Higham $\gamma_k$ deviation bound for `diagPertMatrix d` when each entry satisfies
`FloatingPoint.IsThetaProd epsM k (d i)`. -/
theorem l2_opNorm_diagPertMatrix_sub_one_le_gammaConst {k : ℕ} {d : Fin n → ℝ} {epsM : ℝ}
    (h0 : 0 ≤ epsM) (hk : (k : ℝ) * epsM < 1)
    (hd : ∀ i, FloatingPoint.IsThetaProd epsM k (d i)) :
    ‖diagPertMatrix d - 1‖ ≤ FloatingPoint.gammaConst k epsM := by
  refine l2_opNorm_diagPertMatrix_sub_one_le (FloatingPoint.gammaConst_nonneg k h0 hk) fun i ↦ ?_
  have h := (hd i).abs_le_highamGamma h0 hk
  simpa [FloatingPoint.highamGamma_def, FloatingPoint.gammaConst_def] using h

/-- Higham $1 + \gamma_k$ norm bound for `diagPertMatrix d` when each entry satisfies
`FloatingPoint.IsThetaProd epsM k (d i)`. -/
theorem l2_opNorm_diagPertMatrix_le_one_add_gammaConst {k : ℕ} {d : Fin n → ℝ} {epsM : ℝ}
    (h0 : 0 ≤ epsM) (hk : (k : ℝ) * epsM < 1)
    (hd : ∀ i, FloatingPoint.IsThetaProd epsM k (d i)) :
    ‖diagPertMatrix d‖ ≤ 1 + FloatingPoint.gammaConst k epsM := by
  refine l2_opNorm_diagPertMatrix_le (FloatingPoint.gammaConst_nonneg k h0 hk) fun i ↦ ?_
  have h := (hd i).abs_le_highamGamma h0 hk
  simpa [FloatingPoint.highamGamma_def, FloatingPoint.gammaConst_def] using h

/-- Diagonal perturbation representation of floating-point inner products:
`FloatingPoint.flDot v y δ η = dotProduct v (Matrix.mulVec (diagPertMatrix d) y)` where each
diagonal entry `d i` is an `n`-factor signed relative-error product. -/
theorem flDot_eq_dotProduct_diagPertMatrix :
    ∀ {m : ℕ} (v y δ η : Fin m → ℝ) {epsM : ℝ}, 0 ≤ epsM →
      (∀ i, |δ i| ≤ epsM) → (∀ i, |η i| ≤ epsM) →
      ∃ d : Fin m → ℝ, (∀ i, FloatingPoint.IsThetaProd epsM m (d i)) ∧
        FloatingPoint.flDot v y δ η = dotProduct v (Matrix.mulVec (diagPertMatrix d) y)
  | 0, _, _, _, _, _, _, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  | 1, v, y, δ, η, epsM, _, hδ, _ => by
    refine ⟨fun _ ↦ δ 0, fun _ ↦ FloatingPoint.isThetaProd_of_abs_le (hδ 0), ?_⟩
    rw [FloatingPoint.flDot_def, FloatingPoint.flSum_one, diagPertMatrix_def]
    simp [dotProduct, Matrix.add_mulVec]
    ring
  | k + 2, v, y, δ, η, epsM, h0, hδ, hη => by
    obtain ⟨d₀, hd₀, heq₀⟩ :=
      flDot_eq_dotProduct_diagPertMatrix (Fin.init v) (Fin.init y) (Fin.init δ) (Fin.init η)
        h0 (fun i ↦ hδ i.castSucc) (fun i ↦ hη i.castSucc)
    let e_last : ℝ := η (Fin.last (k + 1))
    have he_last : FloatingPoint.IsThetaProd epsM 1 e_last :=
      FloatingPoint.isThetaProd_of_abs_le (hη (Fin.last (k + 1)))
    let d : Fin (k + 2) → ℝ := Fin.snoc
      (fun j : Fin (k + 1) ↦ (1 + d₀ j) * (1 + e_last) - 1)
      ((1 + δ (Fin.last (k + 1))) * (1 + e_last) - 1)
    refine ⟨d, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [d, Fin.snoc_last]
        have h2 : FloatingPoint.IsThetaProd epsM 2
            ((1 + δ (Fin.last (k + 1))) * (1 + e_last) - 1) :=
          (FloatingPoint.isThetaProd_of_abs_le (hδ (Fin.last (k + 1)))).mul he_last
        exact h2.mono h0 (by omega)
      · intro j
        simp only [d, Fin.snoc_castSucc]
        exact (hd₀ j).mul he_last
    · rw [FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ]
      have hinit_eq : FloatingPoint.flSum (Fin.init fun i ↦ v i * y i * (1 + δ i)) (Fin.init η) =
          FloatingPoint.flDot (Fin.init v) (Fin.init y) (Fin.init δ) (Fin.init η) := by
        rw [FloatingPoint.flDot_def]; rfl
      rw [hinit_eq, heq₀]
      change (dotProduct (Fin.init v) (Matrix.mulVec (diagPertMatrix d₀) (Fin.init y)) +
          v (Fin.last (k + 1)) * y (Fin.last (k + 1)) * (1 + δ (Fin.last (k + 1)))) *
          (1 + e_last) =
        dotProduct v (Matrix.mulVec (diagPertMatrix d) y)
      simp only [dotProduct]
      rw [Fin.sum_univ_castSucc (n := k + 1), add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [diagPertMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
          Pi.add_apply, Fin.init, d, Fin.snoc_castSucc]
        ring
      · simp only [diagPertMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
          Pi.add_apply, d, Fin.snoc_last]
        ring

end DiagPertMatrix

/-! ### Exact SM, BEM, and MSM solvers and Section 3 algebraic identities -/

section ExactSolvers
variable {n : ℕ}

/-- Exact Sherman–Morrison solution (`SM:alg`): $y = A^{-1} b$, $z = A^{-1} u$,
$\alpha = v^T y$, $\beta = 1 + v^T z$, $\theta = \alpha / \beta$, $x = y - \theta z$. -/
noncomputable def smExactSolve (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let y := A⁻¹.toEuclideanLin b
  let z := A⁻¹.toEuclideanLin u
  let α := dotProduct v.ofLp y.ofLp
  let β := 1 + dotProduct v.ofLp z.ofLp
  y - (α / β) • z

/-- Definitional expansion of `smExactSolve`. -/
theorem smExactSolve_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b : EuclideanSpace ℝ (Fin n)) :
    smExactSolve A u v b =
      A⁻¹.toEuclideanLin b -
        (dotProduct v.ofLp (A⁻¹.toEuclideanLin b).ofLp /
          (1 + dotProduct v.ofLp (A⁻¹.toEuclideanLin u).ofLp)) • A⁻¹.toEuclideanLin u := by rfl

/-- Exactness of `smExactSolve` (`SM:alg`): when `IsUnit A` and `1 + v^T A⁻¹ u ≠ 0`,
`rankOnePerturbed A u v` is nonsingular and `smExactSolve A u v b` equals `(A + u v^T)⁻¹ b`. -/
theorem smExactSolve_eq_inv_toEuclideanLin {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hβ : 1 + dotProduct v.ofLp (A⁻¹.toEuclideanLin u).ofLp ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsUnit (rankOnePerturbed A u v) ∧
      smExactSolve A u v b = (rankOnePerturbed A u v)⁻¹.toEuclideanLin b := by
  have hβ' : 1 + dotProduct v.ofLp (Matrix.mulVec A⁻¹ u.ofLp) ≠ 0 := hβ
  have hB : IsUnit (rankOnePerturbed A u v) := by
    rw [rankOnePerturbed_def]
    exact (Matrix.sherman_morrison_isUnit_iff hA u.ofLp v.ofLp).mpr hβ'
  refine ⟨hB, ?_⟩
  rw [smExactSolve_def, rankOnePerturbed_def, Matrix.sherman_morrison_inv hA hβ']
  apply WithLp.ofLp_injective 2
  ext i
  change (Matrix.mulVec A⁻¹ b.ofLp) i -
      (dotProduct v.ofLp (Matrix.mulVec A⁻¹ b.ofLp) /
        (1 + dotProduct v.ofLp (Matrix.mulVec A⁻¹ u.ofLp))) *
        (Matrix.mulVec A⁻¹ u.ofLp) i =
    (Matrix.mulVec (A⁻¹ - (1 + dotProduct v.ofLp (Matrix.mulVec A⁻¹ u.ofLp))⁻¹ •
      Matrix.vecMulVec (Matrix.mulVec A⁻¹ u.ofLp) (Matrix.vecMul v.ofLp A⁻¹)) b.ofLp) i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hvec : (Matrix.mulVec (Matrix.vecMulVec (Matrix.mulVec A⁻¹ u.ofLp)
      (Matrix.vecMul v.ofLp A⁻¹)) b.ofLp) i =
      (Matrix.mulVec A⁻¹ u.ofLp) i * dotProduct v.ofLp (Matrix.mulVec A⁻¹ b.ofLp) := by
    let c : ℝ := (Matrix.mulVec A⁻¹ u.ofLp) i
    change ∑ j : Fin n, (c * (Matrix.vecMul v.ofLp A⁻¹) j) * b.ofLp j =
      c * ∑ j : Fin n, v.ofLp j * (Matrix.mulVec A⁻¹ b.ofLp) j
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec]
    have hlhs : ∀ j : Fin n, (c * ∑ k : Fin n, v.ofLp k * A⁻¹ k j) * b.ofLp j =
        ∑ k : Fin n, c * (v.ofLp k * A⁻¹ k j * b.ofLp j) := by
      intro j
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hlhs]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hvec, div_eq_mul_inv]
  ring

/-- `smExactSolve A u v b` solves `(A + u v^T) x = b` (`eq:maingoal`). -/
theorem toEuclideanLin_smExactSolve {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hβ : 1 + dotProduct v.ofLp (A⁻¹.toEuclideanLin u).ofLp ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) :
    (rankOnePerturbed A u v).toEuclideanLin (smExactSolve A u v b) = b := by
  obtain ⟨hB, heq⟩ := smExactSolve_eq_inv_toEuclideanLin hA hβ b
  rw [heq]
  apply WithLp.ofLp_injective 2
  change Matrix.mulVec (rankOnePerturbed A u v)
    (Matrix.mulVec (rankOnePerturbed A u v)⁻¹ b.ofLp) = b.ofLp
  have hdetB : IsUnit (rankOnePerturbed A u v).det :=
    (rankOnePerturbed A u v).isUnit_iff_isUnit_det.mp hB
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetB, Matrix.one_mulVec]

/-- Bordered system equivalence `(eq:bordered2)`:
$A x + \theta u = b$ and $v^T x - \theta = 0$ if and only if $(A + u v^T) x = b$ and
$\theta = v^T x$. -/
theorem bordered_system_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    (A.toEuclideanLin x + θ • u = b ∧ dotProduct v.ofLp x.ofLp - θ = 0) ↔
      ((rankOnePerturbed A u v).toEuclideanLin x = b ∧ θ = dotProduct v.ofLp x.ofLp) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hθ : θ = dotProduct v.ofLp x.ofLp := (sub_eq_zero.mp h2).symm
    refine ⟨?_, hθ⟩
    rw [rankOnePerturbed_def, map_add, LinearMap.add_apply, toEuclideanLin_vecMulVec, ← hθ]
    exact h1
  · rintro ⟨h1, hθ⟩
    refine ⟨?_, sub_eq_zero.mpr hθ.symm⟩
    rw [rankOnePerturbed_def, map_add, LinearMap.add_apply, toEuclideanLin_vecMulVec, ← hθ] at h1
    exact h1

/-- Exact Block Elimination Mixed (BEM) solver (`BEM:alg`, `MSM.tex` L862–876)
returning `(x, θ)`. -/
noncomputable def bemExactSolve (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℝ :=
  let f := (Matrix.transpose A)⁻¹.toEuclideanLin v
  let β_BED := 1 + dotProduct f.ofLp u.ofLp
  let α_BED := dotProduct f.ofLp b.ofLp
  let θ_BED := α_BED / β_BED
  let z := A⁻¹.toEuclideanLin u
  let β_BEC := 1 + dotProduct v.ofLp z.ofLp
  let d := b - θ_BED • u
  let w := A⁻¹.toEuclideanLin d
  let θ_1 := (dotProduct v.ofLp w.ofLp - θ_BED) / β_BEC
  (w - θ_1 • z, θ_BED + θ_1)

/-- Definitional expansion of `bemExactSolve`. -/
theorem bemExactSolve_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b : EuclideanSpace ℝ (Fin n)) :
    bemExactSolve A u v b =
      (let f := (Matrix.transpose A)⁻¹.toEuclideanLin v;
      let β_BED := 1 + dotProduct f.ofLp u.ofLp;
      let α_BED := dotProduct f.ofLp b.ofLp;
      let θ_BED := α_BED / β_BED;
      let z := A⁻¹.toEuclideanLin u;
      let β_BEC := 1 + dotProduct v.ofLp z.ofLp;
      let d := b - θ_BED • u;
      let w := A⁻¹.toEuclideanLin d;
      let θ_1 := (dotProduct v.ofLp w.ofLp - θ_BED) / β_BEC;
      (w - θ_1 • z, θ_BED + θ_1)) := by rfl

/-- Exactness of `bemExactSolve`: the BEM correction pair solves `(eq:bordered_corr_BEM)`,
`(bemExactSolve A u v b)` solves the bordered system `(eq:bordered2)`, and its vector part
equals `smExactSolve A u v b`. -/
theorem bemExactSolve_spec {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hβ : 1 + dotProduct v.ofLp (A⁻¹.toEuclideanLin u).ofLp ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) :
    let f := (Matrix.transpose A)⁻¹.toEuclideanLin v;
    let θ_BED := dotProduct f.ofLp b.ofLp / (1 + dotProduct f.ofLp u.ofLp);
    let w := A⁻¹.toEuclideanLin (b - θ_BED • u);
    let θ_1 := (dotProduct v.ofLp w.ofLp - θ_BED) /
      (1 + dotProduct v.ofLp (A⁻¹.toEuclideanLin u).ofLp);
    (A.toEuclideanLin (bemExactSolve A u v b).1 + θ_1 • u = b - θ_BED • u ∧
      dotProduct v.ofLp (bemExactSolve A u v b).1.ofLp - θ_1 = θ_BED) ∧
    (bemExactSolve A u v b).1 = smExactSolve A u v b ∧
    (bemExactSolve A u v b).2 = dotProduct v.ofLp (bemExactSolve A u v b).1.ofLp := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAt : (Matrix.transpose A)⁻¹ = Matrix.transpose A⁻¹ :=
    (Matrix.transpose_nonsing_inv A).symm
  have hf_eq : ∀ q : EuclideanSpace ℝ (Fin n),
      dotProduct ((Matrix.transpose A)⁻¹.toEuclideanLin v).ofLp q.ofLp =
        dotProduct v.ofLp (A⁻¹.toEuclideanLin q).ofLp := by
    intro q
    change dotProduct (Matrix.mulVec (Matrix.transpose A)⁻¹ v.ofLp) q.ofLp =
      dotProduct v.ofLp (Matrix.mulVec A⁻¹ q.ofLp)
    rw [hAt, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hAinv_self : ∀ q : EuclideanSpace ℝ (Fin n),
      A.toEuclideanLin (A⁻¹.toEuclideanLin q) = q := by
    intro q
    apply WithLp.ofLp_injective 2
    change Matrix.mulVec A (Matrix.mulVec A⁻¹ q.ofLp) = q.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
  let f := (Matrix.transpose A)⁻¹.toEuclideanLin v
  let θ_BED := dotProduct f.ofLp b.ofLp / (1 + dotProduct f.ofLp u.ofLp)
  let z := A⁻¹.toEuclideanLin u
  let β := 1 + dotProduct v.ofLp z.ofLp
  let d := b - θ_BED • u
  let w := A⁻¹.toEuclideanLin d
  let θ_1 := (dotProduct v.ofLp w.ofLp - θ_BED) / β
  have hx_eq : (bemExactSolve A u v b).1 = w - θ_1 • z := by rfl
  have hθ_eq : (bemExactSolve A u v b).2 = θ_BED + θ_1 := by rfl
  have hrow1 : A.toEuclideanLin (w - θ_1 • z) + θ_1 • u = d := by
    rw [map_sub, map_smul, hAinv_self d, hAinv_self u]
    abel
  have hvw_sub : dotProduct v.ofLp (w - θ_1 • z).ofLp =
      dotProduct v.ofLp w.ofLp - θ_1 * dotProduct v.ofLp z.ofLp := by
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hrow2 : dotProduct v.ofLp (w - θ_1 • z).ofLp - θ_1 = θ_BED := by
    rw [hvw_sub]
    have hmul : θ_1 * β = dotProduct v.ofLp w.ofLp - θ_BED := div_mul_cancel₀ _ hβ
    dsimp only [β, θ_1] at hmul ⊢
    linear_combination -hmul
  have hw_lin : w = A⁻¹.toEuclideanLin b - θ_BED • z := by
    simp only [w, d, z, map_sub, map_smul]
  have hvw_lin : dotProduct v.ofLp w.ofLp =
      dotProduct v.ofLp (A⁻¹.toEuclideanLin b).ofLp - θ_BED * dotProduct v.ofLp z.ofLp := by
    rw [hw_lin]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hθ_BED_eq : θ_BED = dotProduct v.ofLp (A⁻¹.toEuclideanLin b).ofLp / β := by
    dsimp only [θ_BED, f, β, z]
    rw [hf_eq b, hf_eq u]
  have hsum_θ : θ_BED + θ_1 = dotProduct v.ofLp (A⁻¹.toEuclideanLin b).ofLp / β := by
    have hmul : θ_1 * β = dotProduct v.ofLp w.ofLp - θ_BED := div_mul_cancel₀ _ hβ
    rw [hvw_lin] at hmul
    have hmul2 : (θ_BED + θ_1) * β = dotProduct v.ofLp (A⁻¹.toEuclideanLin b).ofLp := by
      dsimp only [β] at hmul ⊢
      linear_combination hmul
    exact (eq_div_iff hβ).mpr hmul2
  have hsm : w - θ_1 • z = smExactSolve A u v b := by
    rw [hw_lin, smExactSolve_def]
    change A⁻¹.toEuclideanLin b - θ_BED • z - θ_1 • z =
      A⁻¹.toEuclideanLin b - (dotProduct v.ofLp (A⁻¹.toEuclideanLin b).ofLp / β) • z
    rw [sub_sub, ← add_smul, hsum_θ]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hx_eq]; exact hrow1
  · rw [hx_eq]; exact hrow2
  · rw [hx_eq]; exact hsm
  · rw [hθ_eq, hx_eq]
    linear_combination -hrow2

/-- Exact Modified Sherman–Morrison (MSM) solver (`MSM:alg`, `MSM.tex` L970–983). -/
noncomputable def msmExactSolve (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let y := A⁻¹.toEuclideanLin b
  let z := A⁻¹.toEuclideanLin u
  let α := dotProduct v.ofLp y.ofLp
  let β := 1 + dotProduct v.ofLp z.ofLp
  let θ := α / β
  let d := b - θ • u
  let w := A⁻¹.toEuclideanLin d
  let θ_1 := (dotProduct v.ofLp w.ofLp - θ) / β
  let p := θ_1 • z
  w - p

/-- Definitional expansion of `msmExactSolve`. -/
theorem msmExactSolve_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b : EuclideanSpace ℝ (Fin n)) :
    msmExactSolve A u v b =
      (let y := A⁻¹.toEuclideanLin b;
      let z := A⁻¹.toEuclideanLin u;
      let β := 1 + dotProduct v.ofLp z.ofLp;
      let θ := dotProduct v.ofLp y.ofLp / β;
      let w := A⁻¹.toEuclideanLin (b - θ • u);
      let θ_1 := (dotProduct v.ofLp w.ofLp - θ) / β;
      w - θ_1 • z) := by rfl

/-- Exactness of `msmExactSolve`: in exact arithmetic, the MSM correction equations
`(MSM_equations:eq)` hold, $\theta_1 = 0$, and `msmExactSolve A u v b = smExactSolve A u v b`. -/
theorem msmExactSolve_spec {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hβ : 1 + dotProduct v.ofLp (A⁻¹.toEuclideanLin u).ofLp ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) :
    let y := A⁻¹.toEuclideanLin b;
    let z := A⁻¹.toEuclideanLin u;
    let β := 1 + dotProduct v.ofLp z.ofLp;
    let θ := dotProduct v.ofLp y.ofLp / β;
    let d := b - θ • u;
    let w := A⁻¹.toEuclideanLin d;
    let θ_1 := (dotProduct v.ofLp w.ofLp - θ) / β;
    (A.toEuclideanLin (msmExactSolve A u v b) + θ_1 • u = d ∧
      dotProduct v.ofLp (msmExactSolve A u v b).ofLp - θ_1 = θ) ∧
    θ_1 = 0 ∧
    msmExactSolve A u v b = smExactSolve A u v b := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAinv_self : ∀ q : EuclideanSpace ℝ (Fin n),
      A.toEuclideanLin (A⁻¹.toEuclideanLin q) = q := by
    intro q
    apply WithLp.ofLp_injective 2
    change Matrix.mulVec A (Matrix.mulVec A⁻¹ q.ofLp) = q.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
  let y := A⁻¹.toEuclideanLin b
  let z := A⁻¹.toEuclideanLin u
  let β := 1 + dotProduct v.ofLp z.ofLp
  let θ := dotProduct v.ofLp y.ofLp / β
  let d := b - θ • u
  let w := A⁻¹.toEuclideanLin d
  let θ_1 := (dotProduct v.ofLp w.ofLp - θ) / β
  have hx_eq : msmExactSolve A u v b = w - θ_1 • z := by rfl
  have hrow1 : A.toEuclideanLin (w - θ_1 • z) + θ_1 • u = d := by
    rw [map_sub, map_smul, hAinv_self d, hAinv_self u]
    abel
  have hvw_sub : dotProduct v.ofLp (w - θ_1 • z).ofLp =
      dotProduct v.ofLp w.ofLp - θ_1 * dotProduct v.ofLp z.ofLp := by
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hrow2 : dotProduct v.ofLp (w - θ_1 • z).ofLp - θ_1 = θ := by
    rw [hvw_sub]
    have hmul : θ_1 * β = dotProduct v.ofLp w.ofLp - θ := div_mul_cancel₀ _ hβ
    dsimp only [β, θ_1] at hmul ⊢
    linear_combination -hmul
  have hw_lin : w = y - θ • z := by simp only [w, d, y, z, map_sub, map_smul]
  have hnum0 : dotProduct v.ofLp w.ofLp - θ = 0 := by
    rw [hw_lin]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hmul : θ * β = dotProduct v.ofLp y.ofLp := div_mul_cancel₀ _ hβ
    have hβ_expand : β = 1 + dotProduct v.ofLp z.ofLp := rfl
    have heq : dotProduct v.ofLp y.ofLp - θ * dotProduct v.ofLp z.ofLp - θ =
        dotProduct v.ofLp y.ofLp - θ * β := by
      rw [hβ_expand]; ring
    rw [heq, hmul, sub_self]
  have hθ1_0 : θ_1 = 0 := by simp only [θ_1, hnum0, zero_div]
  have hsm : w - θ_1 • z = smExactSolve A u v b := by
    rw [hθ1_0, zero_smul, sub_zero, hw_lin, smExactSolve_def]
  exact ⟨⟨by rw [hx_eq]; exact hrow1, by rw [hx_eq]; exact hrow2⟩, hθ1_0,
    by rw [hx_eq]; exact hsm⟩

/-- Section 3.2 right-hand-side splitting identity (`MSM.tex` L1016–1063): for any scalar
`θ_approx : ℝ`, splitting $b = (b - \widehat{\theta} u) + \widehat{\theta} u$ gives
`smExactSolve A u v (θ_approx • u) = (θ_approx / β) • z` and recovers
`smExactSolve A u v b = w - ((v^T w - θ_approx) / β) • z`. -/
theorem smExactSolve_rhs_split {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hβ : 1 + dotProduct v.ofLp (A⁻¹.toEuclideanLin u).ofLp ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) (θ_approx : ℝ) :
    let z := A⁻¹.toEuclideanLin u;
    let β := 1 + dotProduct v.ofLp z.ofLp;
    let w := A⁻¹.toEuclideanLin (b - θ_approx • u);
    smExactSolve A u v (θ_approx • u) = (θ_approx / β) • z ∧
      smExactSolve A u v (b - θ_approx • u) + smExactSolve A u v (θ_approx • u) =
        smExactSolve A u v b ∧
      smExactSolve A u v b = w - ((dotProduct v.ofLp w.ofLp - θ_approx) / β) • z := by
  let z := A⁻¹.toEuclideanLin u
  let β := 1 + dotProduct v.ofLp z.ofLp
  let w := A⁻¹.toEuclideanLin (b - θ_approx • u)
  have hxf : smExactSolve A u v (θ_approx • u) = (θ_approx / β) • z := by
    rw [smExactSolve_def]
    have h1 : A⁻¹.toEuclideanLin (θ_approx • u) = θ_approx • z := map_smul _ _ _
    have h2 : dotProduct v.ofLp (θ_approx • z).ofLp = θ_approx * dotProduct v.ofLp z.ofLp := by
      simp only [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]
    change A⁻¹.toEuclideanLin (θ_approx • u) -
        (dotProduct v.ofLp (A⁻¹.toEuclideanLin (θ_approx • u)).ofLp / β) • z =
      (θ_approx / β) • z
    rw [h1, h2, ← sub_smul]
    congr 1
    have hβ_ne : β ≠ 0 := hβ
    have hβ_expand : β = 1 + dotProduct v.ofLp z.ofLp := rfl
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc θ_approx - (θ_approx * dotProduct v.ofLp z.ofLp) * β⁻¹
        = (θ_approx * β - θ_approx * dotProduct v.ofLp z.ofLp) * β⁻¹ := by
          rw [sub_mul, mul_assoc θ_approx β β⁻¹, mul_inv_cancel₀ hβ_ne, mul_one]
      _ = θ_approx * β⁻¹ := by rw [hβ_expand]; ring
  have hlin : smExactSolve A u v (b - θ_approx • u) + smExactSolve A u v (θ_approx • u) =
      smExactSolve A u v b := by
    rw [(smExactSolve_eq_inv_toEuclideanLin hA hβ (b - θ_approx • u)).2,
      (smExactSolve_eq_inv_toEuclideanLin hA hβ (θ_approx • u)).2,
      (smExactSolve_eq_inv_toEuclideanLin hA hβ b).2,
      ← map_add, sub_add_cancel]
  have hcomb : smExactSolve A u v b = w - ((dotProduct v.ofLp w.ofLp - θ_approx) / β) • z := by
    rw [← hlin, hxf, smExactSolve_def]
    change w - (dotProduct v.ofLp w.ofLp / β) • z + (θ_approx / β) • z =
      w - ((dotProduct v.ofLp w.ofLp - θ_approx) / β) • z
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
    congr 2
    ring
  exact ⟨hxf, hlin, hcomb⟩

end ExactSolvers

/-! ### Normwise backward-stable solver predicate and floating-point SM / MSM models -/

section FloatExecutionModels
variable {n : ℕ}

/-- Normwise backward-stable solver assumption `(eq:nrmBackStab_Ayb)`: $\widehat{x}$ solves
$(A + \Delta A)\widehat{x} = \mathrm{rhs} + \Delta\mathrm{rhs}$ with
$\|\Delta A\| \le c_s \varepsilon_M \|A\|$ and
$\|\Delta\mathrm{rhs}\| \le c_s \varepsilon_M \|\mathrm{rhs}\|$. -/
def IsNormwiseBackwardStableSolve (A : Matrix (Fin n) (Fin n) ℝ)
    (rhs x_hat : EuclideanSpace ℝ (Fin n)) (c_s epsM : ℝ) : Prop :=
  ∃ (ΔA : Matrix (Fin n) (Fin n) ℝ) (Δrhs : EuclideanSpace ℝ (Fin n)),
    (A + ΔA).toEuclideanLin x_hat = rhs + Δrhs ∧
      ‖ΔA‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δrhs‖ ≤ c_s * epsM * ‖rhs‖

/-- Definitional expansion of `IsNormwiseBackwardStableSolve`. -/
theorem isNormwiseBackwardStableSolve_def (A : Matrix (Fin n) (Fin n) ℝ)
    (rhs x_hat : EuclideanSpace ℝ (Fin n)) (c_s epsM : ℝ) :
    IsNormwiseBackwardStableSolve A rhs x_hat c_s epsM =
      (∃ (ΔA : Matrix (Fin n) (Fin n) ℝ) (Δrhs : EuclideanSpace ℝ (Fin n)),
        (A + ΔA).toEuclideanLin x_hat = rhs + Δrhs ∧
          ‖ΔA‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δrhs‖ ≤ c_s * epsM * ‖rhs‖) := by rfl

/-- Characterization of `IsNormwiseBackwardStableSolve`. -/
@[simp] theorem isNormwiseBackwardStableSolve_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (rhs x_hat : EuclideanSpace ℝ (Fin n)) (c_s epsM : ℝ) :
    IsNormwiseBackwardStableSolve A rhs x_hat c_s epsM ↔
      ∃ (ΔA : Matrix (Fin n) (Fin n) ℝ) (Δrhs : EuclideanSpace ℝ (Fin n)),
        (A + ΔA).toEuclideanLin x_hat = rhs + Δrhs ∧
          ‖ΔA‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δrhs‖ ≤ c_s * epsM * ‖rhs‖ := Iff.rfl

/-- Solution norm bound for a normwise backward-stable solve `(eq:nrmBackStab_Ayb)`:
when `IsUnit A` and `c_s * epsM * A.l2CondNumber < 1`,
`‖x_hat‖ ≤ (1 + c_s * epsM) * ‖A⁻¹‖ * ‖rhs‖ / (1 - c_s * epsM * A.l2CondNumber)`. -/
theorem norm_le_of_isNormwiseBackwardStableSolve {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {rhs x_hat : EuclideanSpace ℝ (Fin n)} {c_s epsM : ℝ}
    (hsmall : c_s * epsM * A.l2CondNumber < 1)
    (hsolve : IsNormwiseBackwardStableSolve A rhs x_hat c_s epsM) :
    ‖x_hat‖ ≤ (1 + c_s * epsM) * ‖A⁻¹‖ * ‖rhs‖ / (1 - c_s * epsM * A.l2CondNumber) := by
  rcases hsolve with ⟨ΔA, Δrhs, heq, hΔA, hΔrhs⟩
  have hAinv_ΔA : ‖A⁻¹‖ * ‖ΔA‖ < 1 := by
    calc ‖A⁻¹‖ * ‖ΔA‖
        ≤ ‖A⁻¹‖ * (c_s * epsM * ‖A‖) := mul_le_mul_of_nonneg_left hΔA (norm_nonneg A⁻¹)
      _ = c_s * epsM * A.l2CondNumber := by rw [Matrix.l2CondNumber_def]; ring
      _ < 1 := hsmall
  obtain ⟨hunit, hinv_le⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le hA hAinv_ΔA
  have hx_eq : x_hat = (A + ΔA)⁻¹.toEuclideanLin (rhs + Δrhs) := by
    rw [← heq]
    apply WithLp.ofLp_injective 2
    change x_hat.ofLp = Matrix.mulVec (A + ΔA)⁻¹ (Matrix.mulVec (A + ΔA) x_hat.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((A + ΔA).isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  have hden_pos : 0 < 1 - c_s * epsM * A.l2CondNumber := sub_pos.mpr hsmall
  have hden_le : 1 - c_s * epsM * A.l2CondNumber ≤ 1 - ‖A⁻¹‖ * ‖ΔA‖ := by
    have : ‖A⁻¹‖ * ‖ΔA‖ ≤ c_s * epsM * A.l2CondNumber := by
      calc ‖A⁻¹‖ * ‖ΔA‖
          ≤ ‖A⁻¹‖ * (c_s * epsM * ‖A‖) := mul_le_mul_of_nonneg_left hΔA (norm_nonneg A⁻¹)
        _ = c_s * epsM * A.l2CondNumber := by rw [Matrix.l2CondNumber_def]; ring
    linarith
  have hinv_le' : ‖(A + ΔA)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - c_s * epsM * A.l2CondNumber) :=
    le_trans hinv_le (div_le_div_of_nonneg_left (norm_nonneg A⁻¹) hden_pos hden_le)
  have hrhs_le : ‖rhs + Δrhs‖ ≤ (1 + c_s * epsM) * ‖rhs‖ := by
    have htri : ‖rhs + Δrhs‖ ≤ ‖rhs‖ + ‖Δrhs‖ := norm_add_le rhs Δrhs
    linarith
  calc ‖x_hat‖
      = ‖(A + ΔA)⁻¹.toEuclideanLin (rhs + Δrhs)‖ := by rw [hx_eq]
    _ ≤ ‖(A + ΔA)⁻¹‖ * ‖rhs + Δrhs‖ := l2_opNorm_toEuclideanLin_le _ _
    _ ≤ (‖A⁻¹‖ / (1 - c_s * epsM * A.l2CondNumber)) * ((1 + c_s * epsM) * ‖rhs‖) :=
        mul_le_mul hinv_le' hrhs_le (norm_nonneg _) (by positivity)
    _ = (1 + c_s * epsM) * ‖A⁻¹‖ * ‖rhs‖ / (1 - c_s * epsM * A.l2CondNumber) := by ring

/-- Floating-point execution predicate for the Sherman–Morrison algorithm (`SM:alg`). -/
def IsSMFloatOutput (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n))
    (α_hat β_hat θ_hat c_s epsM : ℝ) : Prop :=
  IsNormwiseBackwardStableSolve A b y_hat c_s epsM ∧
  IsNormwiseBackwardStableSolve A u z_hat c_s epsM ∧
  ∃ (δ_α η_α δ_β η_β : Fin n → ℝ) (δ_βadd δ_θdiv : ℝ) (d_3 d_4 : Fin n → ℝ),
    (∀ i, |δ_α i| ≤ epsM) ∧ (∀ i, |η_α i| ≤ epsM) ∧
    (∀ i, |δ_β i| ≤ epsM) ∧ (∀ i, |η_β i| ≤ epsM) ∧
    |δ_βadd| ≤ epsM ∧ |δ_θdiv| ≤ epsM ∧
    (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
    α_hat = FloatingPoint.flDot v.ofLp y_hat.ofLp δ_α η_α ∧
    β_hat = FloatingPoint.flAdd 1 (FloatingPoint.flDot v.ofLp z_hat.ofLp δ_β η_β) δ_βadd ∧
    θ_hat = (α_hat / β_hat) * (1 + δ_θdiv) ∧
    ∀ i, x_hat.ofLp i =
      FloatingPoint.flSub (y_hat.ofLp i) (FloatingPoint.flMul (z_hat.ofLp i) θ_hat (d_3 i)) (d_4 i)

/-- Definitional expansion of `IsSMFloatOutput`. -/
theorem isSMFloatOutput_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n))
    (α_hat β_hat θ_hat c_s epsM : ℝ) :
    IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM =
      (IsNormwiseBackwardStableSolve A b y_hat c_s epsM ∧
      IsNormwiseBackwardStableSolve A u z_hat c_s epsM ∧
      ∃ (δ_α η_α δ_β η_β : Fin n → ℝ) (δ_βadd δ_θdiv : ℝ) (d_3 d_4 : Fin n → ℝ),
        (∀ i, |δ_α i| ≤ epsM) ∧ (∀ i, |η_α i| ≤ epsM) ∧
        (∀ i, |δ_β i| ≤ epsM) ∧ (∀ i, |η_β i| ≤ epsM) ∧
        |δ_βadd| ≤ epsM ∧ |δ_θdiv| ≤ epsM ∧
        (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
        α_hat = FloatingPoint.flDot v.ofLp y_hat.ofLp δ_α η_α ∧
        β_hat = FloatingPoint.flAdd 1 (FloatingPoint.flDot v.ofLp z_hat.ofLp δ_β η_β) δ_βadd ∧
        θ_hat = (α_hat / β_hat) * (1 + δ_θdiv) ∧
        ∀ i, x_hat.ofLp i =
          FloatingPoint.flSub (y_hat.ofLp i)
            (FloatingPoint.flMul (z_hat.ofLp i) θ_hat (d_3 i)) (d_4 i)) := by rfl

/-- Characterization of `IsSMFloatOutput`. -/
@[simp] theorem isSMFloatOutput_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n))
    (α_hat β_hat θ_hat c_s epsM : ℝ) :
    IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM ↔
      (IsNormwiseBackwardStableSolve A b y_hat c_s epsM ∧
      IsNormwiseBackwardStableSolve A u z_hat c_s epsM ∧
      ∃ (δ_α η_α δ_β η_β : Fin n → ℝ) (δ_βadd δ_θdiv : ℝ) (d_3 d_4 : Fin n → ℝ),
        (∀ i, |δ_α i| ≤ epsM) ∧ (∀ i, |η_α i| ≤ epsM) ∧
        (∀ i, |δ_β i| ≤ epsM) ∧ (∀ i, |η_β i| ≤ epsM) ∧
        |δ_βadd| ≤ epsM ∧ |δ_θdiv| ≤ epsM ∧
        (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
        α_hat = FloatingPoint.flDot v.ofLp y_hat.ofLp δ_α η_α ∧
        β_hat = FloatingPoint.flAdd 1 (FloatingPoint.flDot v.ofLp z_hat.ofLp δ_β η_β) δ_βadd ∧
        θ_hat = (α_hat / β_hat) * (1 + δ_θdiv) ∧
        ∀ i, x_hat.ofLp i =
          FloatingPoint.flSub (y_hat.ofLp i)
            (FloatingPoint.flMul (z_hat.ofLp i) θ_hat (d_3 i)) (d_4 i)) := Iff.rfl

/-- Diagonal-perturbation extraction for `IsSMFloatOutput`: extracts the backward-stable solve
perturbations and diagonal matrices $\Theta_1 = I + D_y$, $\Theta_2 = I + D_z$,
$\Theta_3 = I + D_3$, $\Theta_4 = I + D_4$, and relative error factor $\langle 2 \rangle = 1 + k_2$
satisfying `(eq:theta_alpha_beta)` and `(eq:z_theta)`. -/
theorem IsSMFloatOutput.exists_diag_pert {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (heps0 : 0 ≤ epsM) (hβ : β_hat ≠ 0) :
    ∃ (Δ₁A Δ₂A : Matrix (Fin n) (Fin n) ℝ) (Δ₁b Δ₁u : EuclideanSpace ℝ (Fin n))
      (d_y d_z d_3 d_4 : Fin n → ℝ) (k₂ : ℝ),
      (A + Δ₁A).toEuclideanLin y_hat = b + Δ₁b ∧
      ‖Δ₁A‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δ₁b‖ ≤ c_s * epsM * ‖b‖ ∧
      (A + Δ₂A).toEuclideanLin z_hat = u + Δ₁u ∧
      ‖Δ₂A‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δ₁u‖ ≤ c_s * epsM * ‖u‖ ∧
      (∀ i, FloatingPoint.IsThetaProd epsM n (d_y i)) ∧
      (∀ i, FloatingPoint.IsThetaProd epsM n (d_z i)) ∧
      (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
      FloatingPoint.IsThetaProd epsM 2 k₂ ∧
      1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp) ≠ 0 ∧
      θ_hat = (dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_y) y_hat.ofLp) /
        (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp))) * (1 + k₂) ∧
      x_hat.ofLp = Matrix.mulVec (diagPertMatrix d_4)
        (y_hat.ofLp - Matrix.mulVec (diagPertMatrix d_3) (θ_hat • z_hat.ofLp)) := by
  rcases hsm with ⟨⟨Δ₁A, Δ₁b, hy_eq, hΔ₁A, hΔ₁b⟩, ⟨Δ₂A, Δ₁u, hz_eq, hΔ₂A, hΔ₁u⟩,
    δ_α, η_α, δ_β, η_β, δ_βadd, δ_θdiv, d_3, d_4,
    hδα, hηα, hδβ, hηβ, hδβadd, hδθdiv, hd3, hd4, hα, hβ_eq, hθ, hx⟩
  obtain ⟨d_y, hdy, hα_dot⟩ :=
    flDot_eq_dotProduct_diagPertMatrix v.ofLp y_hat.ofLp δ_α η_α heps0 hδα hηα
  obtain ⟨d_z, hdz, hβ_dot⟩ :=
    flDot_eq_dotProduct_diagPertMatrix v.ofLp z_hat.ofLp δ_β η_β heps0 hδβ hηβ
  have hβ_prod : β_hat =
      (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp)) * (1 + δ_βadd) := by
    rw [hβ_eq, FloatingPoint.flAdd_def, hβ_dot]
  have hden_ne : 1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hβ_prod
    exact hβ hβ_prod
  have h1_add_ne : 1 + δ_βadd ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hβ_prod
    exact hβ hβ_prod
  let k₂ : ℝ := (1 + δ_θdiv) / (1 + δ_βadd) - 1
  have hk₂ : FloatingPoint.IsThetaProd epsM 2 k₂ :=
    (FloatingPoint.isThetaProd_of_abs_le hδθdiv).div
      (FloatingPoint.isThetaProd_of_abs_le hδβadd)
  have hθ_eq : θ_hat = (dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_y) y_hat.ofLp) /
      (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp))) * (1 + k₂) := by
    rw [hθ, hα, hα_dot, hβ_prod]
    dsimp only [k₂]
    rw [add_sub_cancel]
    field_simp [hden_ne, h1_add_ne]
  have hx_vec : x_hat.ofLp = Matrix.mulVec (diagPertMatrix d_4)
      (y_hat.ofLp - Matrix.mulVec (diagPertMatrix d_3) (θ_hat • z_hat.ofLp)) := by
    ext i
    rw [hx i]
    simp only [FloatingPoint.flSub_def, FloatingPoint.flMul_def, diagPertMatrix_def,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨Δ₁A, Δ₂A, Δ₁b, Δ₁u, d_y, d_z, d_3, d_4, k₂, hy_eq, hΔ₁A, hΔ₁b, hz_eq, hΔ₂A, hΔ₁u,
    hdy, hdz, hd3, hd4, hk₂, hden_ne, hθ_eq, hx_vec⟩

/-- Floating-point execution predicate for the Modified Sherman–Morrison algorithm (`MSM:alg`). -/
def IsMSMFloatOutput (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n))
    (α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ) : Prop :=
  IsNormwiseBackwardStableSolve A b y_hat c_s epsM ∧
  IsNormwiseBackwardStableSolve A u z_hat c_s epsM ∧
  ∃ (δ_α η_α δ_β η_β : Fin n → ℝ) (δ_βadd δ_θdiv : ℝ) (d_3 d_4 : Fin n → ℝ)
    (δ_lam η_lam : Fin n → ℝ) (δ_sub δ_θ1div : ℝ) (d_6 d_7 : Fin n → ℝ),
    (∀ i, |δ_α i| ≤ epsM) ∧ (∀ i, |η_α i| ≤ epsM) ∧
    (∀ i, |δ_β i| ≤ epsM) ∧ (∀ i, |η_β i| ≤ epsM) ∧
    |δ_βadd| ≤ epsM ∧ |δ_θdiv| ≤ epsM ∧
    (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
    (∀ i, |δ_lam i| ≤ epsM) ∧ (∀ i, |η_lam i| ≤ epsM) ∧
    |δ_sub| ≤ epsM ∧ |δ_θ1div| ≤ epsM ∧
    (∀ i, |d_6 i| ≤ epsM) ∧ (∀ i, |d_7 i| ≤ epsM) ∧
    α_hat = FloatingPoint.flDot v.ofLp y_hat.ofLp δ_α η_α ∧
    β_hat = FloatingPoint.flAdd 1 (FloatingPoint.flDot v.ofLp z_hat.ofLp δ_β η_β) δ_βadd ∧
    θ_hat = (α_hat / β_hat) * (1 + δ_θdiv) ∧
    (∀ i, d_hat.ofLp i =
      FloatingPoint.flSub (b.ofLp i) (FloatingPoint.flMul (u.ofLp i) θ_hat (d_3 i)) (d_4 i)) ∧
    IsNormwiseBackwardStableSolve A d_hat w_hat c_s epsM ∧
    θ1_hat =
      (FloatingPoint.flSub (FloatingPoint.flDot v.ofLp w_hat.ofLp δ_lam η_lam) θ_hat δ_sub /
        β_hat) * (1 + δ_θ1div) ∧
    (∀ i, p_hat.ofLp i = FloatingPoint.flMul (z_hat.ofLp i) θ1_hat (d_6 i)) ∧
    (∀ i, x_hat.ofLp i = FloatingPoint.flSub (w_hat.ofLp i) (p_hat.ofLp i) (d_7 i))

/-- Definitional expansion of `IsMSMFloatOutput`. -/
theorem isMSMFloatOutput_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n))
    (α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ) :
    IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM =
      (IsNormwiseBackwardStableSolve A b y_hat c_s epsM ∧
      IsNormwiseBackwardStableSolve A u z_hat c_s epsM ∧
      ∃ (δ_α η_α δ_β η_β : Fin n → ℝ) (δ_βadd δ_θdiv : ℝ) (d_3 d_4 : Fin n → ℝ)
        (δ_lam η_lam : Fin n → ℝ) (δ_sub δ_θ1div : ℝ) (d_6 d_7 : Fin n → ℝ),
        (∀ i, |δ_α i| ≤ epsM) ∧ (∀ i, |η_α i| ≤ epsM) ∧
        (∀ i, |δ_β i| ≤ epsM) ∧ (∀ i, |η_β i| ≤ epsM) ∧
        |δ_βadd| ≤ epsM ∧ |δ_θdiv| ≤ epsM ∧
        (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
        (∀ i, |δ_lam i| ≤ epsM) ∧ (∀ i, |η_lam i| ≤ epsM) ∧
        |δ_sub| ≤ epsM ∧ |δ_θ1div| ≤ epsM ∧
        (∀ i, |d_6 i| ≤ epsM) ∧ (∀ i, |d_7 i| ≤ epsM) ∧
        α_hat = FloatingPoint.flDot v.ofLp y_hat.ofLp δ_α η_α ∧
        β_hat = FloatingPoint.flAdd 1 (FloatingPoint.flDot v.ofLp z_hat.ofLp δ_β η_β) δ_βadd ∧
        θ_hat = (α_hat / β_hat) * (1 + δ_θdiv) ∧
        (∀ i, d_hat.ofLp i =
          FloatingPoint.flSub (b.ofLp i)
            (FloatingPoint.flMul (u.ofLp i) θ_hat (d_3 i)) (d_4 i)) ∧
        IsNormwiseBackwardStableSolve A d_hat w_hat c_s epsM ∧
        θ1_hat =
          (FloatingPoint.flSub (FloatingPoint.flDot v.ofLp w_hat.ofLp δ_lam η_lam)
            θ_hat δ_sub / β_hat) * (1 + δ_θ1div) ∧
        (∀ i, p_hat.ofLp i = FloatingPoint.flMul (z_hat.ofLp i) θ1_hat (d_6 i)) ∧
        (∀ i, x_hat.ofLp i =
          FloatingPoint.flSub (w_hat.ofLp i) (p_hat.ofLp i) (d_7 i))) := by rfl

/-- Characterization of `IsMSMFloatOutput`. -/
@[simp] theorem isMSMFloatOutput_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n))
    (α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ) :
    IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM ↔
      (IsNormwiseBackwardStableSolve A b y_hat c_s epsM ∧
      IsNormwiseBackwardStableSolve A u z_hat c_s epsM ∧
      ∃ (δ_α η_α δ_β η_β : Fin n → ℝ) (δ_βadd δ_θdiv : ℝ) (d_3 d_4 : Fin n → ℝ)
        (δ_lam η_lam : Fin n → ℝ) (δ_sub δ_θ1div : ℝ) (d_6 d_7 : Fin n → ℝ),
        (∀ i, |δ_α i| ≤ epsM) ∧ (∀ i, |η_α i| ≤ epsM) ∧
        (∀ i, |δ_β i| ≤ epsM) ∧ (∀ i, |η_β i| ≤ epsM) ∧
        |δ_βadd| ≤ epsM ∧ |δ_θdiv| ≤ epsM ∧
        (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
        (∀ i, |δ_lam i| ≤ epsM) ∧ (∀ i, |η_lam i| ≤ epsM) ∧
        |δ_sub| ≤ epsM ∧ |δ_θ1div| ≤ epsM ∧
        (∀ i, |d_6 i| ≤ epsM) ∧ (∀ i, |d_7 i| ≤ epsM) ∧
        α_hat = FloatingPoint.flDot v.ofLp y_hat.ofLp δ_α η_α ∧
        β_hat = FloatingPoint.flAdd 1 (FloatingPoint.flDot v.ofLp z_hat.ofLp δ_β η_β) δ_βadd ∧
        θ_hat = (α_hat / β_hat) * (1 + δ_θdiv) ∧
        (∀ i, d_hat.ofLp i =
          FloatingPoint.flSub (b.ofLp i)
            (FloatingPoint.flMul (u.ofLp i) θ_hat (d_3 i)) (d_4 i)) ∧
        IsNormwiseBackwardStableSolve A d_hat w_hat c_s epsM ∧
        θ1_hat =
          (FloatingPoint.flSub (FloatingPoint.flDot v.ofLp w_hat.ofLp δ_lam η_lam)
            θ_hat δ_sub / β_hat) * (1 + δ_θ1div) ∧
        (∀ i, p_hat.ofLp i = FloatingPoint.flMul (z_hat.ofLp i) θ1_hat (d_6 i)) ∧
        (∀ i, x_hat.ofLp i =
          FloatingPoint.flSub (w_hat.ofLp i) (p_hat.ofLp i) (d_7 i))) := Iff.rfl

/-- Diagonal-perturbation extraction for `IsMSMFloatOutput`: extracts all backward-stable solve
perturbations, diagonal matrices $\Theta_1, \dots, \Theta_7$, and relative error factors
$\langle 2 \rangle = 1 + k_2$ and $\langle 3 \rangle = 1 + k_3$ satisfying
`(eq:b1-expanded)`–`(eq:x-step)`. -/
theorem IsMSMFloatOutput.exists_diag_pert {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (heps0 : 0 ≤ epsM) (hβ : β_hat ≠ 0) :
    ∃ (Δ₁A Δ₂A Δ₃A : Matrix (Fin n) (Fin n) ℝ)
      (Δ₁b Δ₁u Δd : EuclideanSpace ℝ (Fin n))
      (d_y d_z d_w d_3 d_4 d_6 d_7 : Fin n → ℝ) (k₂ k₃ : ℝ),
      (A + Δ₁A).toEuclideanLin y_hat = b + Δ₁b ∧
      ‖Δ₁A‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δ₁b‖ ≤ c_s * epsM * ‖b‖ ∧
      (A + Δ₂A).toEuclideanLin z_hat = u + Δ₁u ∧
      ‖Δ₂A‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δ₁u‖ ≤ c_s * epsM * ‖u‖ ∧
      (A + Δ₃A).toEuclideanLin w_hat = d_hat + Δd ∧
      ‖Δ₃A‖ ≤ c_s * epsM * ‖A‖ ∧ ‖Δd‖ ≤ c_s * epsM * ‖d_hat‖ ∧
      (∀ i, FloatingPoint.IsThetaProd epsM n (d_y i)) ∧
      (∀ i, FloatingPoint.IsThetaProd epsM n (d_z i)) ∧
      (∀ i, FloatingPoint.IsThetaProd epsM n (d_w i)) ∧
      (∀ i, |d_3 i| ≤ epsM) ∧ (∀ i, |d_4 i| ≤ epsM) ∧
      (∀ i, |d_6 i| ≤ epsM) ∧ (∀ i, |d_7 i| ≤ epsM) ∧
      FloatingPoint.IsThetaProd epsM 2 k₂ ∧
      FloatingPoint.IsThetaProd epsM 3 k₃ ∧
      1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp) ≠ 0 ∧
      θ_hat = (dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_y) y_hat.ofLp) /
        (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp))) * (1 + k₂) ∧
      d_hat.ofLp = Matrix.mulVec (diagPertMatrix d_4)
        (b.ofLp - Matrix.mulVec (diagPertMatrix d_3) (θ_hat • u.ofLp)) ∧
      θ1_hat = ((dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_w) w_hat.ofLp) - θ_hat) /
        (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp))) * (1 + k₃) ∧
      p_hat.ofLp = Matrix.mulVec (diagPertMatrix d_6) (θ1_hat • z_hat.ofLp) ∧
      x_hat.ofLp = Matrix.mulVec (diagPertMatrix d_7) (w_hat.ofLp - p_hat.ofLp) := by
  rcases hmsm with ⟨⟨Δ₁A, Δ₁b, hy_eq, hΔ₁A, hΔ₁b⟩, ⟨Δ₂A, Δ₁u, hz_eq, hΔ₂A, hΔ₁u⟩,
    δ_α, η_α, δ_β, η_β, δ_βadd, δ_θdiv, d_3, d_4, δ_lam, η_lam, δ_sub, δ_θ1div, d_6, d_7,
    hδα, hηα, hδβ, hηβ, hδβadd, hδθdiv, hd3, hd4, hδlam, hηlam, hδsub, hδθ1div, hd6, hd7,
    hα, hβ_eq, hθ, hd_hat, ⟨Δ₃A, Δd, hw_eq, hΔ₃A, hΔd⟩, hθ1, hp_hat, hx_hat⟩
  obtain ⟨d_y, hdy, hα_dot⟩ :=
    flDot_eq_dotProduct_diagPertMatrix v.ofLp y_hat.ofLp δ_α η_α heps0 hδα hηα
  obtain ⟨d_z, hdz, hβ_dot⟩ :=
    flDot_eq_dotProduct_diagPertMatrix v.ofLp z_hat.ofLp δ_β η_β heps0 hδβ hηβ
  obtain ⟨d_w, hdw, hlam_dot⟩ :=
    flDot_eq_dotProduct_diagPertMatrix v.ofLp w_hat.ofLp δ_lam η_lam heps0 hδlam hηlam
  have hβ_prod : β_hat =
      (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp)) * (1 + δ_βadd) := by
    rw [hβ_eq, FloatingPoint.flAdd_def, hβ_dot]
  have hden_ne : 1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hβ_prod
    exact hβ hβ_prod
  have h1_add_ne : 1 + δ_βadd ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hβ_prod
    exact hβ hβ_prod
  let k₂ : ℝ := (1 + δ_θdiv) / (1 + δ_βadd) - 1
  have hk₂ : FloatingPoint.IsThetaProd epsM 2 k₂ :=
    (FloatingPoint.isThetaProd_of_abs_le hδθdiv).div
      (FloatingPoint.isThetaProd_of_abs_le hδβadd)
  let k₃_pre : ℝ := (1 + δ_sub) * (1 + δ_θ1div) - 1
  have hk₃_pre : FloatingPoint.IsThetaProd epsM 2 k₃_pre :=
    (FloatingPoint.isThetaProd_of_abs_le hδsub).mul
      (FloatingPoint.isThetaProd_of_abs_le hδθ1div)
  let k₃ : ℝ := (1 + k₃_pre) / (1 + δ_βadd) - 1
  have hk₃ : FloatingPoint.IsThetaProd epsM 3 k₃ :=
    hk₃_pre.div (FloatingPoint.isThetaProd_of_abs_le hδβadd)
  have hθ_eq : θ_hat = (dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_y) y_hat.ofLp) /
      (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp))) * (1 + k₂) := by
    rw [hθ, hα, hα_dot, hβ_prod]
    dsimp only [k₂]
    rw [add_sub_cancel]
    field_simp [hden_ne, h1_add_ne]
  have hθ1_eq : θ1_hat = ((dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_w) w_hat.ofLp) -
      θ_hat) / (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp))) *
      (1 + k₃) := by
    rw [hθ1, FloatingPoint.flSub_def, hlam_dot, hβ_prod]
    dsimp only [k₃, k₃_pre]
    rw [add_sub_cancel, add_sub_cancel]
    field_simp [hden_ne, h1_add_ne]
  have hd_vec : d_hat.ofLp = Matrix.mulVec (diagPertMatrix d_4)
      (b.ofLp - Matrix.mulVec (diagPertMatrix d_3) (θ_hat • u.ofLp)) := by
    ext i
    rw [hd_hat i]
    simp only [FloatingPoint.flSub_def, FloatingPoint.flMul_def, diagPertMatrix_def,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hp_vec : p_hat.ofLp = Matrix.mulVec (diagPertMatrix d_6) (θ1_hat • z_hat.ofLp) := by
    ext i
    rw [hp_hat i]
    simp only [FloatingPoint.flMul_def, diagPertMatrix_def, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx_vec : x_hat.ofLp = Matrix.mulVec (diagPertMatrix d_7) (w_hat.ofLp - p_hat.ofLp) := by
    ext i
    rw [hx_hat i]
    simp only [FloatingPoint.flSub_def, diagPertMatrix_def, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply]
    ring
  exact ⟨Δ₁A, Δ₂A, Δ₃A, Δ₁b, Δ₁u, Δd, d_y, d_z, d_w, d_3, d_4, d_6, d_7, k₂, k₃,
    hy_eq, hΔ₁A, hΔ₁b, hz_eq, hΔ₂A, hΔ₁u, hw_eq, hΔ₃A, hΔd,
    hdy, hdz, hdw, hd3, hd4, hd6, hd7, hk₂, hk₃, hden_ne, hθ_eq, hd_vec, hθ1_eq, hp_vec, hx_vec⟩

end FloatExecutionModels

/-! ### Section 4.3 backward and forward stability growth factors -/

section GrowthFactors
variable {n : ℕ}

/-- SM backward-stability growth factor `(SMbackStabCriterion:eq)`:
$((\|A\| + \|u\|\|v\|)\|\widehat{y}\|) / (\|A+uv^T\|\|\widehat{x}\| + \|b\|)$. -/
noncomputable def smBackwardGrowthFactor (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat y_hat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) / (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖)

/-- Definitional expansion of `smBackwardGrowthFactor`. -/
theorem smBackwardGrowthFactor_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat y_hat : EuclideanSpace ℝ (Fin n)) :
    smBackwardGrowthFactor A u v b x_hat y_hat =
      ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) /
        (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖) := by rfl

/-- First SM forward-stability growth factor `(SMforStabCriterion0:eq)`:
$((\|A\| + \|u\|\|v\|)\|\widehat{y}\|) / \|b\|$. -/
noncomputable def smForwardGrowthFactor0 (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) / ‖b‖

/-- Definitional expansion of `smForwardGrowthFactor0`. -/
theorem smForwardGrowthFactor0_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b y_hat : EuclideanSpace ℝ (Fin n)) :
    smForwardGrowthFactor0 A u v b y_hat = ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) / ‖b‖ := by rfl

/-- Second SM forward-stability growth factor `(SMforStabCriterion:eq)`:
$((\|A\| + \|u\|\|v\|)\|\widehat{y}\|) / (\|A+uv^T\|\|\widehat{x}\| - \|r\|\kappa(A+uv^T))$. -/
noncomputable def smForwardGrowthFactor (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat y_hat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let B := rankOnePerturbed A u v
  let r := B.linearResidual b x_hat
  ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber)

/-- Definitional expansion of `smForwardGrowthFactor`. -/
theorem smForwardGrowthFactor_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat y_hat : EuclideanSpace ℝ (Fin n)) :
    smForwardGrowthFactor A u v b x_hat y_hat =
      ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) /
        (‖rankOnePerturbed A u v‖ * ‖x_hat‖ -
          ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
            (rankOnePerturbed A u v).l2CondNumber) := by rfl

/-- MSM backward-stability growth factor `(MSMbackStabCriterion:eq)`:
$(\|u\|(|\widehat{\theta}| + |\widehat{\theta}_1|) + \|b\|) /
(\|A+uv^T\|\|\widehat{x}\| + \|b\|)$. -/
noncomputable def msmBackwardGrowthFactor (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat : EuclideanSpace ℝ (Fin n)) (θ_hat θ1_hat : ℝ) : ℝ :=
  (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) / (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖)

/-- Definitional expansion of `msmBackwardGrowthFactor`. -/
theorem msmBackwardGrowthFactor_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat : EuclideanSpace ℝ (Fin n)) (θ_hat θ1_hat : ℝ) :
    msmBackwardGrowthFactor A u v b x_hat θ_hat θ1_hat =
      (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) /
        (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖) := by rfl

/-- First MSM forward-stability growth factor `(MSMforStabCriterion1:eq)`:
$(\|A\| + \|u\|\|v\|) \cdot
(\|\widehat{p}\| + |\widehat{\theta}| + |\widehat{\theta}_1|) / \|b\|$. -/
noncomputable def msmForwardGrowthFactor1 (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b p_hat : EuclideanSpace ℝ (Fin n)) (θ_hat θ1_hat : ℝ) : ℝ :=
  (‖A‖ + ‖u‖ * ‖v‖) * ((‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖b‖)

/-- Definitional expansion of `msmForwardGrowthFactor1`. -/
theorem msmForwardGrowthFactor1_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b p_hat : EuclideanSpace ℝ (Fin n)) (θ_hat θ1_hat : ℝ) :
    msmForwardGrowthFactor1 A u v b p_hat θ_hat θ1_hat =
      (‖A‖ + ‖u‖ * ‖v‖) * ((‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖b‖) := by rfl

/-- Second MSM forward-stability growth factor `(MSMforStabCriterion:eq)`:
$(\|A\| + \|u\|\|v\|) \cdot (\|\widehat{p}\| + |\widehat{\theta}| + |\widehat{\theta}_1|) /
(\|A+uv^T\|\|\widehat{x}\| - \|r\|\kappa(A+uv^T))$. -/
noncomputable def msmForwardGrowthFactor (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat p_hat : EuclideanSpace ℝ (Fin n)) (θ_hat θ1_hat : ℝ) : ℝ :=
  let B := rankOnePerturbed A u v
  let r := B.linearResidual b x_hat
  (‖A‖ + ‖u‖ * ‖v‖) *
    ((‖p_hat‖ + |θ_hat| + |θ1_hat|) / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber))

/-- Definitional expansion of `msmForwardGrowthFactor`. -/
theorem msmForwardGrowthFactor_def (A : Matrix (Fin n) (Fin n) ℝ)
    (u v b x_hat p_hat : EuclideanSpace ℝ (Fin n)) (θ_hat θ1_hat : ℝ) :
    msmForwardGrowthFactor A u v b x_hat p_hat θ_hat θ1_hat =
      (‖A‖ + ‖u‖ * ‖v‖) *
        ((‖p_hat‖ + |θ_hat| + |θ1_hat|) /
          (‖rankOnePerturbed A u v‖ * ‖x_hat‖ -
            ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
              (rankOnePerturbed A u v).l2CondNumber)) := by rfl

end GrowthFactors

end Papers.arxiv_2609_12266
