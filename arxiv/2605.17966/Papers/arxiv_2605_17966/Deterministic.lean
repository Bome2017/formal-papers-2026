module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Control-Channel Informativity for
   Koopman EDMDc under Behavior-Policy Data", arXiv:2605.17966,
   https://arxiv.org/abs/2605.17966. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Concentration
public import Papers.arxiv_2605_17966.Defs

import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import PaperLib.Probability.SelfNormalized.PredictableDesign
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Deterministic Control-Channel Informativity and Fixed-Design Bound

Formalizes Section 3 Theorem 1, Appendix B, and the fixed-design sub-Gaussian
error bound of Yue Wu, *"Control-Channel Informativity for Koopman
EDMDc under Behavior-Policy Data"* (`arXiv:2605.17966`).

## Main declarations

- `Papers.arxiv_2605_17966.residualInput_mul_transpose_singular_ker` and
  `Papers.arxiv_2605_17966.exists_confounding_relation_of_cint_eq_zero`: confounding direction
  $a \ne 0$ and $h$ with $a^\top U = h^\top Z$ when $C_{\mathrm{int}} = 0$.
- `Papers.arxiv_2605_17966.exists_isEDMDcMinimizer`,
  `Papers.arxiv_2605_17966.isEDMDcMinimizer_b_eq_bHat`, and
  `Papers.arxiv_2605_17966.bHat_sub_eq`: existence of EDMDc minimizers, uniqueness of the
  $B$-block estimator $\widehat B$, and error decomposition.
- `Papers.arxiv_2605_17966.isControlSampleIdentifiable_iff_cint_pos`,
  `Papers.arxiv_2605_17966.counterfactual_error_of_cint_eq_zero`, and
  `Papers.arxiv_2605_17966.thm_deterministic`: necessary and sufficient sample-identifiability,
  counterfactual discrepancy, and bundled Section 3 Theorem 1.
- `Papers.arxiv_2605_17966.l2_opNorm_residual_pinv`,
  `Papers.arxiv_2605_17966.l2_opNorm_residual_bias_le`, and
  `Papers.arxiv_2605_17966.fixedDesign_subgaussian_bound`: spectral norm of the residualized
  design pseudoinverse and high-probability fixed-design sub-Gaussian bound.

## Source correspondence

- `main.tex`, Section 3 (lines 145–191) and Appendix B
  (lines 387–394).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17966

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace NNReal ENNReal

section DeterministicInformativity

variable {ιZ ιU ιY ιN : Type*}

private lemma nonempty_u_of_cint_pos [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] {Z : Matrix ιZ ιN ℝ} {U : Matrix ιU ιN ℝ}
    (h : 0 < cint Z U) : Nonempty ιU := by
  by_contra hnu
  have : IsEmpty ιU := not_nonempty_iff.mp hnu
  rw [cint_def, Matrix.lambdaMin_empty] at h
  exact lt_irrefl 0 h

private lemma nonempty_n_of_cint_pos [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] {Z : Matrix ιZ ιN ℝ} {U : Matrix ιU ιN ℝ}
    (h : 0 < cint Z U) : Nonempty ιN := by
  by_contra hnn
  have : IsEmpty ιN := not_nonempty_iff.mp hnn
  rw [cint_def, Fintype.card_eq_zero] at h
  simp [Matrix.lambdaMin_zero] at h

private lemma residualGram_posDef_of_cint_pos [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] {Z : Matrix ιZ ιN ℝ} {U : Matrix ιU ιN ℝ}
    (hcint : 0 < cint Z U) :
    (residualInput Z U * (residualInput Z U)ᵀ).PosDef := by
  have _ : Nonempty ιU := nonempty_u_of_cint_pos hcint
  have _ : Nonempty ιN := nonempty_n_of_cint_pos hcint
  exact (cint_pos_iff_gram_posDef Z U).mp hcint

private lemma residualGram_isUnit_det_of_cint_pos [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] {Z : Matrix ιZ ιN ℝ} {U : Matrix ιU ιN ℝ}
    (hcint : 0 < cint Z U) :
    IsUnit (residualInput Z U * (residualInput Z U)ᵀ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (residualGram_posDef_of_cint_pos hcint).isUnit

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))]
  simp [funext_iff]

/-- When $C_{\mathrm{int}} = 0$ and the control space is nonempty, there exists a nonzero vector
$a \in \mathbb{R}^m$ with $a^\top U_\perp = 0$. -/
theorem residualInput_mul_transpose_singular_ker [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] [Nonempty ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (hcint : cint Z U = 0) :
    ∃ a : ιU → ℝ, a ≠ 0 ∧ a ᵥ* residualInput Z U = 0 := by
  classical
  by_cases hN : Nonempty ιN
  · have hnot : ¬ 0 < cint Z U := (cint_eq_zero_iff_not_pos Z U).mp hcint
    rw [cint_pos_iff_gram_posDef] at hnot
    let M : Matrix ιU ιU ℝ := residualInput Z U * (residualInput Z U)ᵀ
    have hM : M.PosSemidef := residualInput_mul_transpose_posSemidef Z U
    have hex : ∃ a : ιU → ℝ, a ≠ 0 ∧ ¬ 0 < star a ⬝ᵥ M *ᵥ a := by
      by_contra hall
      push Not at hall
      exact hnot (Matrix.PosDef.of_dotProduct_mulVec_pos hM.isHermitian fun a ha ↦ hall a ha)
    obtain ⟨a, ha_ne, ha_not⟩ := hex
    have hnonneg : 0 ≤ star a ⬝ᵥ M *ᵥ a := hM.dotProduct_mulVec_nonneg a
    have hzero : star a ⬝ᵥ M *ᵥ a = 0 := le_antisymm (not_lt.mp ha_not) hnonneg
    have hmul : M *ᵥ a = 0 := hM.dotProduct_mulVec_zero_iff.mp hzero
    have hdot_mul : a ⬝ᵥ M *ᵥ a = 0 := by rw [hmul, dotProduct_zero]
    have hker_sq : (a ᵥ* residualInput Z U) ⬝ᵥ (a ᵥ* residualInput Z U) = 0 := by
      have h1 : a ⬝ᵥ M *ᵥ a =
          (a ᵥ* residualInput Z U) ⬝ᵥ (a ᵥ* residualInput Z U) := by
        dsimp only [M]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      linarith
    exact ⟨a, ha_ne, (dotProduct_self_eq_zero_iff _).mp hker_sq⟩
  · have hEmpty : IsEmpty ιN := not_nonempty_iff.mp hN
    let u₀ : ιU := Classical.arbitrary ιU
    refine ⟨Pi.single u₀ (1 : ℝ), ?_, ?_⟩
    · intro h0
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 u₀)
    · ext j
      exact hEmpty.elim j

/-- When $C_{\mathrm{int}} = 0$ and the control space is nonempty, there exist $a \ne 0$ and $h$
such that $a^\top U = h^\top Z$. -/
theorem exists_confounding_relation_of_cint_eq_zero [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] [Nonempty ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (hcint : cint Z U = 0) :
    ∃ a : ιU → ℝ, a ≠ 0 ∧ ∃ h : ιZ → ℝ, a ᵥ* U = h ᵥ* Z := by
  obtain ⟨a, ha_ne, ha_ker⟩ := residualInput_mul_transpose_singular_ker Z U hcint
  refine ⟨a, ha_ne, a ᵥ* (U * Zᵀ * (Z * Zᵀ).pinv), ?_⟩
  rw [residualInput_def, stateProjCompl_def, stateProj_def, Matrix.mul_sub, Matrix.mul_one,
    Matrix.vecMul_sub] at ha_ker
  simp only [← Matrix.mul_assoc, ← Matrix.vecMul_vecMul] at ha_ker ⊢
  exact sub_eq_zero.mp ha_ker

/-- An EDMDc least-squares minimizer always exists via row-wise Moore–Penrose pseudoinverse. -/
theorem exists_isEDMDcMinimizer [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) :
    ∃ (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ), IsEDMDcMinimizer Z U Y A B := by
  classical
  let sol : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU) :=
    fun i ↦ ((jointFeatureMatrix Z U)ᵀ).pinv.toEuclideanLin (WithLp.toLp 2 (Y i))
  let A : Matrix ιY ιZ ℝ := Matrix.of fun i j ↦ (sol i).ofLp (Sum.inl j)
  let B : Matrix ιY ιU ℝ := Matrix.of fun i j ↦ (sol i).ofLp (Sum.inr j)
  refine ⟨A, B, (isEDMDcMinimizer_iff_isLeastSquaresSol_rows Z U Y A B).mpr fun i ↦ ?_⟩
  have hsol : WithLp.toLp 2 (Matrix.fromCols A B i) = sol i := by
    ext (j | j) <;> simp [A, B]
  rw [hsol]
  exact Matrix.isLeastSquaresSol_pinv (jointFeatureMatrix Z U)ᵀ (WithLp.toLp 2 (Y i))

/-- Part 2 of Theorem 1: if $C_{\mathrm{int}} > 0$, then every EDMDc
least-squares minimizer `(A, B)` has $B = \widehat B$. -/
theorem isEDMDcMinimizer_b_eq_bHat [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιY] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (hcint : 0 < cint Z U) {A : Matrix ιY ιZ ℝ} {B : Matrix ιY ιU ℝ}
    (hmin : IsEDMDcMinimizer Z U Y A B) :
    B = bHat Z U Y := by
  obtain ⟨hZ_norm, hU_norm⟩ := (isEDMDcMinimizer_iff_normal_eq Z U Y A B).mp hmin
  have hMZ_eq : (Y - A * Z - B * U) * stateProjCompl Z = Y - A * Z - B * U := by
    rw [stateProjCompl_def, stateProj_def, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ_norm, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hUperp_t : (residualInput Z U)ᵀ = stateProjCompl Z * Uᵀ := by
    rw [residualInput_def, Matrix.transpose_mul, (stateProjCompl_isSymm Z).eq]
  have hnorm_res : (Y - A * Z - B * U) * stateProjCompl Z * (residualInput Z U)ᵀ = 0 := by
    rw [hUperp_t, ← Matrix.mul_assoc, hMZ_eq, hMZ_eq, hU_norm]
  have hexp : (Y - A * Z - B * U) * stateProjCompl Z * (residualInput Z U)ᵀ =
      Y * stateProjCompl Z * (residualInput Z U)ᵀ -
        B * (residualInput Z U * (residualInput Z U)ᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z, mul_stateProjCompl_eq_zero Z, Matrix.zero_mul,
      Matrix.mul_zero, sub_zero, ← Matrix.mul_assoc U, ← residualInput_def]
  have hBgram : B * (residualInput Z U * (residualInput Z U)ᵀ) =
      Y * stateProjCompl Z * (residualInput Z U)ᵀ := by
    rw [hexp, sub_eq_zero] at hnorm_res
    exact hnorm_res.symm
  have hunit := residualGram_isUnit_det_of_cint_pos hcint
  calc
    B = B * ((residualInput Z U * (residualInput Z U)ᵀ) *
          (residualInput Z U * (residualInput Z U)ᵀ)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    _ = (B * (residualInput Z U * (residualInput Z U)ᵀ)) *
          (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by
        rw [← Matrix.mul_assoc]
    _ = bHat Z U Y := by
        rw [hBgram, ← bHat_def]

/-- When $C_{\mathrm{int}} > 0$, there exists $A$ such that `(A, bHat Z U Y)` is an EDMDc
minimizer. -/
theorem exists_isEDMDcMinimizer_bHat [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιY] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (hcint : 0 < cint Z U) :
    ∃ A : Matrix ιY ιZ ℝ, IsEDMDcMinimizer Z U Y A (bHat Z U Y) := by
  obtain ⟨A, B, hmin⟩ := exists_isEDMDcMinimizer Z U Y
  exact ⟨A, (isEDMDcMinimizer_b_eq_bHat Z U Y hcint hmin) ▸ hmin⟩

/-- Error decomposition: under $Y = A_\star Z + B_\star U + R + E$ and
$C_{\mathrm{int}} > 0$,
$\widehat B - B_\star = (R + E) M_Z U_\perp^\top (U_\perp U_\perp^\top)^{-1}$. -/
theorem bHat_sub_eq [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ) (R E : Matrix ιY ιN ℝ)
    (hmodel : Y = A_star * Z + B_star * U + R + E) (hcint : 0 < cint Z U) :
    bHat Z U Y - B_star =
      (R + E) * stateProjCompl Z * (residualInput Z U)ᵀ *
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by
  have hunit := residualGram_isUnit_det_of_cint_pos hcint
  have hYMZ : Y * stateProjCompl Z =
      B_star * residualInput Z U + (R + E) * stateProjCompl Z := by
    rw [hmodel, add_assoc (A_star * Z + B_star * U), Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_assoc A_star, mul_stateProjCompl_eq_zero Z, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc B_star, ← residualInput_def]
  rw [bHat_def, hYMZ, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_assoc B_star, Matrix.mul_assoc B_star,
    Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one, add_sub_cancel_left]

private lemma vecMulVec_mul_eq {m n k : Type*} [Fintype n]
    (c : m → ℝ) (h : n → ℝ) (M : Matrix n k ℝ) :
    Matrix.vecMulVec c h * M = Matrix.vecMulVec c (h ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, mul_assoc,
    ← Finset.mul_sum]

private lemma vecMulVec_mulVec_eq {m n : Type*} [Fintype n]
    (c : m → ℝ) (h : n → ℝ) (x : n → ℝ) :
    Matrix.vecMulVec c h *ᵥ x = (h ⬝ᵥ x) • c := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Part 1 of Theorem 1: the lifted control channel is sample-identifiable if and only if
$C_{\mathrm{int}} > 0$. -/
theorem isControlSampleIdentifiable_iff_cint_pos [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] [Nonempty ιU] [Nonempty ιY]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    IsControlSampleIdentifiable Z U ιY ↔ 0 < cint Z U := by
  classical
  rw [isControlSampleIdentifiable_iff]
  constructor
  · intro hident
    by_contra hnot
    have hcint : cint Z U = 0 := (cint_eq_zero_iff_not_pos Z U).mpr hnot
    obtain ⟨a, ha_ne, h, hah⟩ := exists_confounding_relation_of_cint_eq_zero Z U hcint
    let y₀ : ιY := Classical.arbitrary ιY
    let c : ιY → ℝ := Pi.single y₀ 1
    have heq : (-Matrix.vecMulVec c h) * Z + (Matrix.vecMulVec c a) * U =
        (0 : Matrix ιY ιZ ℝ) * Z + (0 : Matrix ιY ιU ℝ) * U := by
      rw [Matrix.neg_mul, vecMulVec_mul_eq, vecMulVec_mul_eq, hah, neg_add_cancel,
        Matrix.zero_mul, Matrix.zero_mul, add_zero]
    have hB := hident (-Matrix.vecMulVec c h) 0 (Matrix.vecMulVec c a) 0 heq
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp ha_ne
    have hentry := congrFun (congrFun hB y₀) u₀
    simp only [Matrix.vecMulVec_apply, c, Matrix.zero_apply] at hentry
    rw [Pi.single_eq_same, one_mul] at hentry
    exact hu₀ hentry
  · intro hcint A₁ A₂ B₁ B₂ heq
    have hunit := residualGram_isUnit_det_of_cint_pos hcint
    have hdiff : (B₁ - B₂) * U = (A₂ - A₁) * Z := by
      rw [Matrix.sub_mul, Matrix.sub_mul]
      have heq' : A₁ * Z + B₁ * U = A₂ * Z + B₂ * U := heq
      ext i j
      have hij := congrFun (congrFun heq' i) j
      simp only [Matrix.add_apply] at hij
      simp only [Matrix.sub_apply]
      linarith
    have hres0 : (B₁ - B₂) * residualInput Z U = 0 := by
      calc
        (B₁ - B₂) * residualInput Z U
            = ((B₁ - B₂) * U) * stateProjCompl Z := by rw [residualInput_def, Matrix.mul_assoc]
        _ = (A₂ - A₁) * (Z * stateProjCompl Z) := by rw [hdiff, Matrix.mul_assoc]
        _ = 0 := by rw [mul_stateProjCompl_eq_zero Z, Matrix.mul_zero]
    have hsub0 : B₁ - B₂ = 0 := by
      calc
        B₁ - B₂ = (B₁ - B₂) * ((residualInput Z U * (residualInput Z U)ᵀ) *
              (residualInput Z U * (residualInput Z U)ᵀ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
        _ = ((B₁ - B₂) * residualInput Z U) * (residualInput Z U)ᵀ *
              (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hres0, Matrix.zero_mul, Matrix.zero_mul]
    exact sub_eq_zero.mp hsub0

/-- Part 3 of Theorem 1: if $C_{\mathrm{int}} = 0$, then there exist
$a \ne 0$ and $h$ with $a^\top U = h^\top Z$ such that for any $c \in \mathbb{R}^q$, the shifted
model $(A_c, B_c) = (A_\star - c h^\top, B_\star + c a^\top)$ matches all collected transitions
while disagreeing by $(a^\top u - h^\top z) c$ at a counterfactual pair $(z, u)$. -/
theorem counterfactual_error_of_cint_eq_zero [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] [Nonempty ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (hcint : cint Z U = 0) :
    ∃ a : ιU → ℝ, a ≠ 0 ∧ ∃ h : ιZ → ℝ, a ᵥ* U = h ᵥ* Z ∧
      ∀ (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ) (c : ιY → ℝ),
        let A_c := A_star - Matrix.vecMulVec c h
        let B_c := B_star + Matrix.vecMulVec c a
        A_c * Z + B_c * U = A_star * Z + B_star * U ∧
          ∀ (z : ιZ → ℝ) (u : ιU → ℝ),
            (A_c *ᵥ z + B_c *ᵥ u) - (A_star *ᵥ z + B_star *ᵥ u) =
              (a ⬝ᵥ u - h ⬝ᵥ z) • c := by
  obtain ⟨a, ha_ne, h, hah⟩ := exists_confounding_relation_of_cint_eq_zero Z U hcint
  refine ⟨a, ha_ne, h, hah, fun A_star B_star c ↦ ?_⟩
  dsimp only
  refine ⟨?_, fun z u ↦ ?_⟩
  · rw [Matrix.sub_mul, Matrix.add_mul, vecMulVec_mul_eq, vecMulVec_mul_eq, hah]
    abel
  · rw [Matrix.sub_mulVec, Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
      sub_smul]
    abel

/-- Bundled Section 3 Theorem 1. -/
theorem thm_deterministic [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιY] [Fintype ιN] [DecidableEq ιN] [Nonempty ιU] [Nonempty ιY]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) :
    (IsControlSampleIdentifiable Z U ιY ↔ 0 < cint Z U) ∧
      (0 < cint Z U →
        (∀ A B, IsEDMDcMinimizer Z U Y A B → B = bHat Z U Y) ∧
          (∃ A, IsEDMDcMinimizer Z U Y A (bHat Z U Y)) ∧
          (∀ A_star B_star R E, Y = A_star * Z + B_star * U + R + E →
            bHat Z U Y - B_star =
              (R + E) * stateProjCompl Z * (residualInput Z U)ᵀ *
                (residualInput Z U * (residualInput Z U)ᵀ)⁻¹)) ∧
      (cint Z U = 0 →
        ∃ a : ιU → ℝ, a ≠ 0 ∧ ∃ h : ιZ → ℝ, a ᵥ* U = h ᵥ* Z ∧
          ∀ (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ) (c : ιY → ℝ),
            let A_c := A_star - Matrix.vecMulVec c h
            let B_c := B_star + Matrix.vecMulVec c a
            A_c * Z + B_c * U = A_star * Z + B_star * U ∧
              ∀ (z : ιZ → ℝ) (u : ιU → ℝ),
                (A_c *ᵥ z + B_c *ᵥ u) - (A_star *ᵥ z + B_star *ᵥ u) =
                  (a ⬝ᵥ u - h ⬝ᵥ z) • c) :=
  ⟨isControlSampleIdentifiable_iff_cint_pos Z U,
    fun hcint ↦
      ⟨fun _ _ hmin ↦ isEDMDcMinimizer_b_eq_bHat Z U Y hcint hmin,
        exists_isEDMDcMinimizer_bHat Z U Y hcint,
        fun A_star B_star R E hmodel ↦ bHat_sub_eq Z U Y A_star B_star R E hmodel hcint⟩,
    fun hcint ↦ counterfactual_error_of_cint_eq_zero Z U hcint⟩

end DeterministicInformativity

section FixedDesignBound

variable {ιZ ιU ιY ιN : Type*}

private lemma residual_pinv_transpose_mul_self [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (hcint : 0 < cint Z U) :
    let W := stateProjCompl Z * (residualInput Z U)ᵀ *
      (residualInput Z U * (residualInput Z U)ᵀ)⁻¹
    Wᵀ * W = (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by
  have hunit := residualGram_isUnit_det_of_cint_pos hcint
  have hG_symm : (residualInput Z U * (residualInput Z U)ᵀ).IsSymm :=
    residualInput_mul_transpose_isSymm Z U
  have hGinv_symm : ((residualInput Z U * (residualInput Z U)ᵀ)⁻¹)ᵀ =
      (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_symm.eq]
  have hMZ_Uperp_t : stateProjCompl Z * (residualInput Z U)ᵀ = (residualInput Z U)ᵀ := by
    calc
      stateProjCompl Z * (residualInput Z U)ᵀ
          = (stateProjCompl Z)ᵀ * (residualInput Z U)ᵀ := by rw [(stateProjCompl_isSymm Z).eq]
      _ = (residualInput Z U * stateProjCompl Z)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (residualInput Z U)ᵀ := by rw [residualInput_mul_stateProjCompl]
  intro W
  have hW_eq : W = (residualInput Z U)ᵀ * (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by
    dsimp only [W]
    rw [hMZ_Uperp_t]
  rw [hW_eq, Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm,
    Matrix.mul_assoc, ← Matrix.mul_assoc (residualInput Z U), ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- Exact $\ell_2$ operator norm of the residualized design pseudoinverse
$M_Z U_\perp^\top (U_\perp U_\perp^\top)^{-1}$: equals $(N C_{\mathrm{int}})^{-1/2}$. -/
theorem l2_opNorm_residual_pinv [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (hcint : 0 < cint Z U) :
    ‖stateProjCompl Z * (residualInput Z U)ᵀ *
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹‖ =
      (Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U))⁻¹ := by
  have hU : Nonempty ιU := nonempty_u_of_cint_pos hcint
  have hN : Nonempty ιN := nonempty_n_of_cint_pos hcint
  have hgram_pd := residualGram_posDef_of_cint_pos hcint
  let W := stateProjCompl Z * (residualInput Z U)ᵀ *
    (residualInput Z U * (residualInput Z U)ᵀ)⁻¹
  have hnorm_sq : ‖W‖ ^ 2 = ((Fintype.card ιN : ℝ) * cint Z U)⁻¹ := by
    rw [← Matrix.l2_opNorm_transpose_mul_self W, residual_pinv_transpose_mul_self Z U hcint,
      hgram_pd.l2_opNorm_inv_eq_inv_minEigenvalue,
      ← lambdaMin_eq_minEigenvalue hgram_pd.isHermitian]
    have hcint_eq : cint Z U =
        (Fintype.card ιN : ℝ)⁻¹ * (residualInput Z U * (residualInput Z U)ᵀ).lambdaMin := by
      rw [cint_def, lambdaMin_smul_nonneg (residualInput_mul_transpose_isSymm Z U) (by positivity)]
    rw [hcint_eq, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', one_mul]
  have hpos : 0 ≤ (Fintype.card ιN : ℝ) * cint Z U := by positivity
  have hrhs_sq : ((Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U))⁻¹) ^ 2 =
      ((Fintype.card ιN : ℝ) * cint Z U)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hpos]
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
    (hnorm_sq.trans hrhs_sq.symm)

/-- Deterministic approximation-bias bound in `\label{eq:fixeddesign}`: if
$\|R M_Z\|_2 \le \sqrt{N} \varepsilon_\psi$ and $C_{\mathrm{int}} > 0$, then
$\|R M_Z U_\perp^\top (U_\perp U_\perp^\top)^{-1}\|_2 \le
\varepsilon_\psi / \sqrt{C_{\mathrm{int}}}$. -/
theorem l2_opNorm_residual_bias_le [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιY] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (R : Matrix ιY ιN ℝ)
    (hcint : 0 < cint Z U) {eps_psi : ℝ}
    (hR : ‖R * stateProjCompl Z‖ ≤ Real.sqrt (Fintype.card ιN) * eps_psi) :
    ‖R * stateProjCompl Z * (residualInput Z U)ᵀ *
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹‖ ≤
      eps_psi / Real.sqrt (cint Z U) := by
  have hN : Nonempty ιN := nonempty_n_of_cint_pos hcint
  have hfac : R * stateProjCompl Z * (residualInput Z U)ᵀ *
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ =
      (R * stateProjCompl Z) *
        (stateProjCompl Z * (residualInput Z U)ᵀ *
          (residualInput Z U * (residualInput Z U)ᵀ)⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stateProjCompl Z) (stateProjCompl Z), stateProjCompl_mul_self]
  rw [hfac]
  calc
    ‖(R * stateProjCompl Z) *
        (stateProjCompl Z * (residualInput Z U)ᵀ *
          (residualInput Z U * (residualInput Z U)ᵀ)⁻¹)‖
        ≤ ‖R * stateProjCompl Z‖ *
            ‖stateProjCompl Z * (residualInput Z U)ᵀ *
              (residualInput Z U * (residualInput Z U)ᵀ)⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (Real.sqrt (Fintype.card ιN) * eps_psi) *
          (Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U))⁻¹ := by
        rw [l2_opNorm_residual_pinv Z U hcint]
        exact mul_le_mul_of_nonneg_right hR (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = eps_psi / Real.sqrt (cint Z U) := by
        have hsqrtN : (Real.sqrt (Fintype.card ιN : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
        rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, div_eq_mul_inv]
        field_simp [hsqrtN]

private lemma l2_opNorm_le_two_mul_net_sup [Fintype ιY] [Fintype ιU] [DecidableEq ιU]
    (M : Matrix ιY ιU ℝ)
    {Ny : Finset (EuclideanSpace ℝ ιY)} {Nu : Finset (EuclideanSpace ℝ ιU)}
    (hNy_cov : ∀ u : EuclideanSpace ℝ ιY, ‖u‖ = 1 → ∃ v ∈ Ny, ‖u - v‖ ≤ 1 / 4)
    (hNu_sub : ∀ w ∈ Nu, ‖w‖ ≤ 1)
    (hNu_cov : ∀ x : EuclideanSpace ℝ ιU, ‖x‖ = 1 → ∃ w ∈ Nu, ‖x - w‖ ≤ 1 / 4)
    {S : ℝ} (hS_nn : 0 ≤ S) (hS : ∀ v ∈ Ny, ∀ w ∈ Nu, |⟪v, M.toEuclideanLin w⟫_ℝ| ≤ S) :
    ‖M‖ ≤ 2 * S := by
  classical
  rw [Matrix.l2_opNorm_def]
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ιY) (n := ιU)).trans
    LinearMap.toContinuousLinearMap M
  have hT_half : ‖T‖ ≤ S + (1 / 2 : ℝ) * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg hS_nn (mul_nonneg (by norm_num) (norm_nonneg T))) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let x₀ : EuclideanSpace ℝ ιU := ‖x‖⁻¹ • x
      have hx₀_norm : ‖x₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
      obtain ⟨w, hw_mem, hw_dist⟩ := hNu_cov x₀ hx₀_norm
      have hw_le : ‖w‖ ≤ 1 := hNu_sub w hw_mem
      have hTw_le : ‖T w‖ ≤ S + (1 / 4 : ℝ) * ‖T‖ := by
        by_cases hTw0 : T w = 0
        · rw [hTw0, norm_zero]
          exact add_nonneg hS_nn (mul_nonneg (by norm_num) (norm_nonneg T))
        · have hTw_pos : 0 < ‖T w‖ := norm_pos_iff.mpr hTw0
          let u : EuclideanSpace ℝ ιY := ‖T w‖⁻¹ • T w
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hTw_pos.ne']
          obtain ⟨v, hv_mem, hv_dist⟩ := hNy_cov u hu_norm
          have h_inner_u : ⟪u, T w⟫_ℝ = ‖T w‖ := by
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
              inv_mul_cancel₀ hTw_pos.ne', one_mul]
          have h_split : ⟪u, T w⟫_ℝ = ⟪v, T w⟫_ℝ + ⟪u - v, T w⟫_ℝ := by
            rw [inner_sub_left]; ring
          have h1 : ⟪v, T w⟫_ℝ ≤ S := (le_abs_self _).trans (hS v hv_mem w hw_mem)
          have hTw_op : ‖T w‖ ≤ ‖T‖ :=
            (T.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg T) hw_le)
          have h2 : ⟪u - v, T w⟫_ℝ ≤ (1 / 4 : ℝ) * ‖T‖ :=
            (real_inner_le_norm (u - v) (T w)).trans
              (mul_le_mul hv_dist hTw_op (norm_nonneg _) (by norm_num))
          linarith
      have hTx₀_le : ‖T x₀‖ ≤ S + (1 / 2 : ℝ) * ‖T‖ := by
        have htri : ‖T x₀‖ ≤ ‖T (x₀ - w)‖ + ‖T w‖ := by
          have : T x₀ = T (x₀ - w) + T w := by rw [map_sub, sub_add_cancel]
          rw [this]
          exact norm_add_le _ _
        have hdiff : ‖T (x₀ - w)‖ ≤ (1 / 4 : ℝ) * ‖T‖ :=
          (T.le_opNorm (x₀ - w)).trans
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw_dist (norm_nonneg T))
        linarith
      have hx_eq : x = ‖x‖ • x₀ := by
        dsimp only [x₀]
        rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      calc
        ‖T x‖ = ‖T (‖x‖ • x₀)‖ := by rw [← hx_eq]
        _ = ‖x‖ * ‖T x₀‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
        _ ≤ ‖x‖ * (S + (1 / 2 : ℝ) * ‖T‖) := mul_le_mul_of_nonneg_left hTx₀_le hx_pos.le
        _ = (S + (1 / 2 : ℝ) * ‖T‖) * ‖x‖ := mul_comm _ _
  linarith

private lemma exists_quarter_cover_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ N : Finset E, (∀ x ∈ N, ‖x‖ ≤ 1) ∧
      (∀ u : E, ‖u‖ = 1 → ∃ x ∈ N, ‖u - x‖ ≤ 1 / 4) ∧
      N.card ≤ 9 ^ Module.finrank ℝ E := by
  classical
  have hcov_le : Metric.coveringNumber (1 / 4 : ℝ≥0) (Metric.closedBall (0 : E) 1) ≤
      (Nat.floor ((9 : ℝ) ^ Module.finrank ℝ E) : ℕ∞) := by
    have h := SoftplusNetwork.coveringNumber_le_of_subset_closedBall (E := E) zero_le_one
      Set.Subset.rfl (ε := (1 / 4 : ℝ≥0)) (by norm_num)
    have h9 : (2 * (1 : ℝ) / ((1 / 4 : ℝ≥0) : ℝ) + 1) = 9 := by norm_num
    rwa [h9] at h
  have hne_top : Metric.coveringNumber (1 / 4 : ℝ≥0) (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    (hcov_le.trans_lt (WithTop.coe_lt_top _)).ne
  obtain ⟨S, hS_sub, hS_fin, hS_cov, hS_encard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hne_top
  refine ⟨hS_fin.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Metric.closedBall (0 : E) 1 := hS_sub (hS_fin.mem_toFinset.mp hx)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx'
  · intro u hu
    have hu_mem : u ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hu]
    obtain ⟨x, hxS, hxu⟩ := hS_cov hu_mem
    refine ⟨x, hS_fin.mem_toFinset.mpr hxS, ?_⟩
    have hdist : dist u x ≤ (1 / 4 : ℝ) := by
      have h1 : ENNReal.ofReal (dist u x) ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
        simpa [edist_dist] using hxu
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1
    simpa [dist_eq_norm] using hdist
  · have hencard : (hS_fin.toFinset.card : ℕ∞) = S.encard :=
      (hS_fin.encard_eq_coe_toFinset_card).symm
    have hcard_le : (hS_fin.toFinset.card : ℕ∞) ≤
        (Nat.floor ((9 : ℝ) ^ Module.finrank ℝ E) : ℕ∞) := by
      rw [hencard, hS_encard]
      exact hcov_le
    have hnat : hS_fin.toFinset.card ≤ Nat.floor ((9 : ℝ) ^ Module.finrank ℝ E) :=
      Nat.cast_le.mp hcard_le
    refine hnat.trans ?_
    have heq : Nat.floor ((9 : ℝ) ^ Module.finrank ℝ E) = 9 ^ Module.finrank ℝ E := by
      norm_cast
      exact Nat.floor_natCast _
    exact heq.le

private lemma isCondSubgaussian_linear_proj {Ω ιY : Type*} {N : ℕ} [Fintype ιY]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → Matrix ιY (Fin N) ℝ} {σ : ℝ}
    (hE_meas : ∀ (k : Fin N) (i : ιY), Measurable[ℱ (k + 1)] (fun ω ↦ E ω i k))
    (hE_subg : ∀ (k : Fin N) (v : EuclideanSpace ℝ ιY), ‖v‖ = 1 →
      ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k)) P ∧
        P[fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k) | ℱ k] ≤ᵐ[P]
          fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))
    {v : EuclideanSpace ℝ ιY} (hv : ‖v‖ ≤ 1) :
    ProbabilityTheory.IsCondSubgaussian ℱ P
      (fun k ω ↦ if hk : k < N then ∑ i : ιY, v.ofLp i * E ω i ⟨k, hk⟩ else 0) σ := by
  intro k
  by_cases hk : k < N
  · have hpt : ∀ ω, (if hk' : k < N then ∑ i : ιY, v.ofLp i * E ω i ⟨k, hk'⟩ else 0) =
        ∑ i : ιY, v.ofLp i * E ω i ⟨k, hk⟩ := fun ω ↦ by simp [hk]
    refine ⟨?_, fun r ↦ ?_⟩
    · dsimp only
      simp only [hpt]
      let _ : MeasurableSpace Ω := ℱ (k + 1)
      exact Finset.measurable_sum _ fun i _ ↦ (hE_meas ⟨k, hk⟩ i).const_mul (v.ofLp i)
    · dsimp only
      simp only [hpt]
      by_cases hv0 : v = 0
      · simp only [hv0, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
          Real.exp_zero]
        refine ⟨integrable_const 1, ?_⟩
        rw [condExp_const (ℱ.le k) (1 : ℝ)]
        exact ae_of_all P fun _ ↦ Real.one_le_exp (by positivity)
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let v_unit : EuclideanSpace ℝ ιY := ‖v‖⁻¹ • v
        have hv_unit_norm : ‖v_unit‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
        have hfun : (fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i ⟨k, hk⟩)) =
            (fun ω ↦ Real.exp ((r * ‖v‖) * ∑ i : ιY, v_unit.ofLp i * E ω i ⟨k, hk⟩)) := by
          ext ω
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [v_unit, PiLp.smul_apply, smul_eq_mul]
          field_simp [hv_pos.ne']
        obtain ⟨hint, hce⟩ := hE_subg ⟨k, hk⟩ v_unit hv_unit_norm (r * ‖v‖)
        rw [hfun]
        refine ⟨hint, hce.trans (ae_of_all P fun _ ↦ Real.exp_le_exp.mpr ?_)⟩
        have hvsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
        have hnn : 0 ≤ r ^ 2 * σ ^ 2 / 2 := by positivity
        calc
          (r * ‖v‖) ^ 2 * σ ^ 2 / 2 = (r ^ 2 * σ ^ 2 / 2) * ‖v‖ ^ 2 := by ring
          _ ≤ (r ^ 2 * σ ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hvsq hnn
          _ = r ^ 2 * σ ^ 2 / 2 := mul_one _
  · have hpt : ∀ ω, (if hk' : k < N then ∑ i : ιY, v.ofLp i * E ω i ⟨k, hk'⟩ else 0) =
        0 := fun ω ↦ by simp [hk]
    refine ⟨?_, fun r ↦ ?_⟩
    · dsimp only
      simp only [hpt]
      let _ : MeasurableSpace Ω := ℱ (k + 1)
      exact measurable_const
    · dsimp only
      simp only [hpt]
      simp only [mul_zero, Real.exp_zero]
      refine ⟨integrable_const 1, ?_⟩
      rw [condExp_const (ℱ.le k) (1 : ℝ)]
      exact ae_of_all P fun _ ↦ Real.one_le_exp (by positivity)

private lemma measureReal_one_sided_bilinear_gt_le {Ω ιY : Type*} {N : ℕ}
    [Fintype ιY]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → Matrix ιY (Fin N) ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hE_meas : ∀ (k : Fin N) (i : ιY), Measurable[ℱ (k + 1)] (fun ω ↦ E ω i k))
    (hE_subg : ∀ (k : Fin N) (v : EuclideanSpace ℝ ιY), ‖v‖ = 1 →
      ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k)) P ∧
        P[fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k) | ℱ k] ≤ᵐ[P]
          fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))
    {u : EuclideanSpace ℝ (Fin N)} {V_inv : ℝ} (hV : 0 < V_inv) (hu : ‖u‖ ^ 2 ≤ V_inv⁻¹)
    {v : EuclideanSpace ℝ ιY} (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k} ≤
      Real.exp (- t ^ 2 * V_inv / (2 * σ ^ 2)) := by
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun k _ ↦ WithLp.toLp 2 (fun _ ↦ if hk : k < N then u.ofLp ⟨k, hk⟩ else 0)
  let η : ℕ → Ω → ℝ :=
    fun k ω ↦ if hk : k < N then ∑ i : ιY, v.ofLp i * E ω i ⟨k, hk⟩ else 0
  have hX : StronglyAdapted ℱ X := fun k ↦ stronglyMeasurable_const
  have hη : ProbabilityTheory.IsCondSubgaussian ℱ P η σ :=
    isCondSubgaussian_linear_proj hE_meas hE_subg hv
  let θ : ℝ := t * V_inv / σ ^ 2
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ θ)
  have hint : Integrable (ProbabilityTheory.selfNormExpWeight X η σ N z) P :=
    ProbabilityTheory.integrable_selfNormExpWeight hX hη N z
  have hint_le : ∫ ω, ProbabilityTheory.selfNormExpWeight X η σ N z ω ∂P ≤ 1 :=
    ProbabilityTheory.integral_selfNormExpWeight_le_one hX hη N z
  have hinner_sum : ∀ ω, ⟪z, ProbabilityTheory.selfNormWeightedSum X η N ω⟫_ℝ =
      θ * ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k := by
    intro ω
    rw [ProbabilityTheory.selfNormWeightedSum_def, inner_sum, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, z, X, η, k.isLt]
    ring
  have hsq_sum : ∀ ω, ∑ k ∈ Finset.range N, ⟪z, X k ω⟫_ℝ ^ 2 = θ ^ 2 * ‖u‖ ^ 2 := by
    intro ω
    rw [← Fin.sum_univ_eq_sum_range, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, z, X, k.isLt]
    ring
  let C : ℝ := Real.exp (t ^ 2 * V_inv / (2 * σ ^ 2))
  have hC_pos : 0 < C := Real.exp_pos _
  have hsub : {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k} ⊆
      {ω | C ≤ ProbabilityTheory.selfNormExpWeight X η σ N z ω} := by
    intro ω hω
    change C ≤ ProbabilityTheory.selfNormExpWeight X η σ N z ω
    rw [ProbabilityTheory.selfNormExpWeight_def, hinner_sum ω, hsq_sum ω]
    apply Real.exp_le_exp.mpr
    have hθ_pos : 0 ≤ θ := by positivity
    have h1 : θ * t ≤ θ * ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k :=
      mul_le_mul_of_nonneg_left (le_of_lt hω) hθ_pos
    have h2 : σ ^ 2 * (θ ^ 2 * ‖u‖ ^ 2) / 2 ≤ σ ^ 2 * (θ ^ 2 * V_inv⁻¹) / 2 := by
      gcongr
    have hid : t ^ 2 * V_inv / (2 * σ ^ 2) = θ * t - σ ^ 2 * (θ ^ 2 * V_inv⁻¹) / 2 := by
      dsimp only [θ]
      field_simp [hσ.ne', hV.ne']
      ring
    linarith
  have hmarkov : C * P.real {ω | C ≤ ProbabilityTheory.selfNormExpWeight X η σ N z ω} ≤
      ∫ ω, ProbabilityTheory.selfNormExpWeight X η σ N z ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ ProbabilityTheory.selfNormExpWeight_nonneg X η σ N z ω) hint C
  have hprob : C * P.real {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) hC_pos.le).trans
      (hmarkov.trans hint_le)
  calc
    P.real {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k}
        ≤ 1 / C := (le_div_iff₀' hC_pos).mpr hprob
    _ = Real.exp (- t ^ 2 * V_inv / (2 * σ ^ 2)) := by
        dsimp only [C]
        rw [one_div, ← Real.exp_neg]
        congr 1
        ring

private lemma measureReal_abs_bilinear_gt_le {Ω ιY ιU : Type*} {N : ℕ}
    [Fintype ιY] [Fintype ιU] [DecidableEq ιU]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → Matrix ιY (Fin N) ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hE_meas : ∀ (k : Fin N) (i : ιY), Measurable[ℱ (k + 1)] (fun ω ↦ E ω i k))
    (hE_subg : ∀ (k : Fin N) (v : EuclideanSpace ℝ ιY), ‖v‖ = 1 →
      ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k)) P ∧
        P[fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k) | ℱ k] ≤ᵐ[P]
          fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))
    (W : Matrix (Fin N) ιU ℝ) {V_inv : ℝ} (hV : 0 < V_inv) (hW : ‖W‖ ^ 2 ≤ V_inv⁻¹)
    (v : EuclideanSpace ℝ ιY) (hv : ‖v‖ ≤ 1)
    (w : EuclideanSpace ℝ ιU) (hw : ‖w‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < |⟪v, (E ω * W).toEuclideanLin w⟫_ℝ|} ≤
      2 * Real.exp (- t ^ 2 * V_inv / (2 * σ ^ 2)) := by
  classical
  let u : EuclideanSpace ℝ (Fin N) := W.toEuclideanLin w
  have hu_sq : ‖u‖ ^ 2 ≤ V_inv⁻¹ := by
    have hu_le : ‖u‖ ≤ ‖W‖ :=
      (Matrix.norm_toEuclideanLin_le W w).trans (mul_le_of_le_one_right (norm_nonneg W) hw)
    exact (pow_le_pow_left₀ (norm_nonneg _) hu_le 2).trans hW
  have hsum_eq : ∀ (v' : EuclideanSpace ℝ ιY) (ω : Ω),
      ⟪v', (E ω * W).toEuclideanLin w⟫_ℝ =
        ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v'.ofLp i * E ω i k := by
    intro v' ω
    rw [Matrix.mul_toEuclideanLin_apply]
    change ⟪v', (E ω).toEuclideanLin u⟫_ℝ =
      ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v'.ofLp i * E ω i k
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hneg_norm : ‖-v‖ ≤ 1 := by simpa only [norm_neg] using hv
  have hpos_bd := measureReal_one_sided_bilinear_gt_le hσ hE_meas hE_subg hV hu_sq hv ht
  have hneg_bd := measureReal_one_sided_bilinear_gt_le hσ hE_meas hE_subg hV hu_sq hneg_norm ht
  have hsub : {ω | t < |⟪v, (E ω * W).toEuclideanLin w⟫_ℝ|} ⊆
      {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k} ∪
      {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, (-v).ofLp i * E ω i k} := by
    intro ω hω
    change t < |⟪v, (E ω * W).toEuclideanLin w⟫_ℝ| at hω
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl (by
        change t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k
        rw [← hsum_eq v ω]; exact h1)
    · exact Or.inr (by
        change t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, (-v).ofLp i * E ω i k
        rw [← hsum_eq (-v) ω, inner_neg_left]; exact h2)
  calc
    P.real {ω | t < |⟪v, (E ω * W).toEuclideanLin w⟫_ℝ|}
        ≤ P.real ({ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k} ∪
            {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, (-v).ofLp i * E ω i k}) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, v.ofLp i * E ω i k} +
          P.real {ω | t < ∑ k : Fin N, u.ofLp k * ∑ i : ιY, (-v).ofLp i * E ω i k} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (- t ^ 2 * V_inv / (2 * σ ^ 2)) +
          Real.exp (- t ^ 2 * V_inv / (2 * σ ^ 2)) := add_le_add hpos_bd hneg_bd
    _ = 2 * Real.exp (- t ^ 2 * V_inv / (2 * σ ^ 2)) := (two_mul _).symm

private lemma two_mul_nine_pow_le_exp_three_mul {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) * (9 : ℝ) ^ k ≤ Real.exp (3 * (k : ℝ)) := by
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hexp3 : (9 : ℝ) ≤ Real.exp 3 := by
    have hpow : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1 3
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    exact le_trans (by norm_num) hpow
  have hexp6 : (162 : ℝ) ≤ Real.exp 6 := by
    have hpow : (5 / 2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) hexp1 6
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    exact le_trans (by norm_num) hpow
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  calc
    (2 : ℝ) * (9 : ℝ) ^ (r + 2) = 162 * (9 : ℝ) ^ r := by rw [pow_add]; norm_num; ring
    _ ≤ Real.exp 6 * (Real.exp 3) ^ r := by gcongr
    _ = Real.exp (3 * ((r + 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring

private lemma measurable_l2_opNorm_matrix_mul_right {Ω ιY ιU ιN : Type*}
    [Fintype ιY] [Fintype ιU] [DecidableEq ιU] [Fintype ιN]
    {mΩ : MeasurableSpace Ω} {E : Ω → Matrix ιY ιN ℝ}
    (hE : ∀ i j, Measurable (fun ω ↦ E ω i j)) (W : Matrix ιN ιU ℝ) :
    Measurable (fun ω ↦ ‖E ω * W‖) := by
  classical
  let L : (ιY → ιU → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ ιU →L[ℝ] EuclideanSpace ℝ ιY) :=
    { toFun := fun f ↦ ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ιY) (n := ιU)).trans
        LinearMap.toContinuousLinearMap) (Matrix.of f)
      map_add' := fun f g ↦ by
        change ((Matrix.toEuclideanLin).trans LinearMap.toContinuousLinearMap)
          (Matrix.of (f + g)) = _
        rw [show Matrix.of (f + g) = Matrix.of f + Matrix.of g from rfl, map_add]
      map_smul' := fun r f ↦ by
        change ((Matrix.toEuclideanLin).trans LinearMap.toContinuousLinearMap)
          (Matrix.of (r • f)) = _
        rw [show Matrix.of (r • f) = r • Matrix.of f from rfl, map_smul, RingHom.id_apply] }
  have hL_cont : Continuous fun f : ιY → ιU → ℝ ↦ ‖L f‖ :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  have hEW_meas : Measurable (fun (ω : Ω) (i : ιY) (j : ιU) ↦ (E ω * W) i j) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (hE i k).mul_const (W k j)
  have hcomp : (fun ω ↦ ‖E ω * W‖) = fun ω ↦ ‖L (fun i j ↦ (E ω * W) i j)‖ := by
    ext ω
    rw [Matrix.l2_opNorm_def]
    rfl
  rw [hcomp]
  exact hL_cont.measurable.comp hEW_meas

/-- Fixed-design probabilistic error bound: for deterministic
$Z, U, R$ with $C_{\mathrm{int}} > 0$ and $\|R M_Z\|_2 \le \sqrt{N} \varepsilon_\psi$, and
adapted conditionally $\sigma$-sub-Gaussian noise columns $E_k$, with explicit constant
$c = 2\sqrt{6}$, for every $\delta \in (0, 1)$,
$\mathbb{P}\bigl(\|\widehat B - B_\star\|_2 \le
2\sqrt{6}\,\sigma\sqrt{\frac{m + q + \log(1/\delta)}{N C_{\mathrm{int}}}} +
\frac{\varepsilon_\psi}{\sqrt{C_{\mathrm{int}}}}\bigr) \ge 1 - \delta$. -/
theorem fixedDesign_subgaussian_bound {Ω : Type*} {N : ℕ} [NeZero N]
    [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιY]
    [Nonempty ιU] [Nonempty ιY]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ιZ (Fin N) ℝ) (U : Matrix ιU (Fin N) ℝ) (R : Matrix ιY (Fin N) ℝ)
    (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ)
    (E : Ω → Matrix ιY (Fin N) ℝ)
    (hcint : 0 < cint Z U) {eps_psi σ δ : ℝ}
    (hR : ‖R * stateProjCompl Z‖ ≤ Real.sqrt N * eps_psi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : 0 ≤ σ)
    (hE_meas : ∀ (k : Fin N) (i : ιY), Measurable[ℱ (k + 1)] (fun ω ↦ E ω i k))
    (hE_subg : ∀ (k : Fin N) (v : EuclideanSpace ℝ ιY), ‖v‖ = 1 →
      ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k)) P ∧
        P[fun ω ↦ Real.exp (r * ∑ i : ιY, v.ofLp i * E ω i k) | ℱ k] ≤ᵐ[P]
          fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2)) :
    let Y := fun ω ↦ A_star * Z + B_star * U + R + E ω
    let m : ℕ := Fintype.card ιU
    let q : ℕ := Fintype.card ιY
    1 - δ ≤ P.real {ω | ‖bHat Z U (Y ω) - B_star‖ ≤
      (2 * Real.sqrt 6) * σ * Real.sqrt ((m + q + Real.log (1 / δ)) / (N * cint Z U)) +
        eps_psi / Real.sqrt (cint Z U)} := by
  classical
  intro Y m q
  let W : Matrix (Fin N) ιU ℝ :=
    stateProjCompl Z * (residualInput Z U)ᵀ * (residualInput Z U * (residualInput Z U)ᵀ)⁻¹
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hE_mΩ : ∀ i j, Measurable (fun ω ↦ E ω i j) :=
    fun i k ↦ (hE_meas k i).mono (ℱ.le (k + 1)) le_rfl
  have hEW_meas : Measurable (fun ω ↦ ‖E ω * W‖) :=
    measurable_l2_opNorm_matrix_mul_right hE_mΩ W
  have hR' : ‖R * stateProjCompl Z‖ ≤ Real.sqrt (Fintype.card (Fin N)) * eps_psi := by
    simpa only [Fintype.card_fin] using hR
  have hbias_le : ‖R * W‖ ≤ eps_psi / Real.sqrt (cint Z U) := by
    simpa only [W, Matrix.mul_assoc] using l2_opNorm_residual_bias_le Z U R hcint hR'
  have herr_sub : ∀ ω,
      bHat Z U (Y ω) - B_star = R * W + E ω * W := fun ω ↦ by
    have h1 := bHat_sub_eq Z U (Y ω) A_star B_star R (E ω) rfl hcint
    simpa only [W, Matrix.add_mul, Matrix.mul_assoc] using h1
  let B_noise : ℝ :=
    (2 * Real.sqrt 6) * σ * Real.sqrt ((m + q + Real.log (1 / δ)) / (N * cint Z U))
  have hgood_sub : {ω | ‖E ω * W‖ ≤ B_noise} ⊆
      {ω | ‖bHat Z U (Y ω) - B_star‖ ≤ B_noise + eps_psi / Real.sqrt (cint Z U)} := by
    intro ω hω
    change ‖bHat Z U (Y ω) - B_star‖ ≤ B_noise + eps_psi / Real.sqrt (cint Z U)
    rw [herr_sub ω]
    have htri := norm_add_le (R * W) (E ω * W)
    have hω' : ‖E ω * W‖ ≤ B_noise := hω
    linarith
  have hbad_meas : MeasurableSet {ω | B_noise < ‖E ω * W‖} :=
    measurableSet_lt measurable_const hEW_meas
  have hbad_le : P.real {ω | B_noise < ‖E ω * W‖} ≤ δ := by
    rcases hσ.eq_or_lt with rfl | hσ_pos
    · have hzero_entry : ∀ (i : ιY) (k : Fin N), ∀ᵐ ω ∂P, E ω i k = 0 := by
        intro i k
        let v_i : EuclideanSpace ℝ ιY := EuclideanSpace.single i 1
        have hv_norm : ‖v_i‖ = 1 := by simp [v_i]
        let η_i : ℕ → Ω → ℝ :=
          fun j ω ↦ if hj : j < N then ∑ r : ιY, v_i.ofLp r * E ω r ⟨j, hj⟩ else 0
        have hcsg : ProbabilityTheory.IsCondSubgaussian ℱ P η_i 0 :=
          isCondSubgaussian_linear_proj hE_meas hE_subg (by rw [hv_norm])
        have hae := hcsg.ae_eq_zero_of_sigma_eq_zero k
        filter_upwards [hae] with ω hω
        simpa [η_i, k.isLt, v_i] using hω
      have hzero_all : ∀ᵐ ω ∂P, ∀ i k, E ω i k = 0 :=
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hzero_entry i k
      have hbad_null : P {ω | B_noise < ‖E ω * W‖} = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hzero_all)
        intro ω hω hE0
        have hEm : E ω = 0 := by ext i k; exact hE0 i k
        have hB0 : B_noise = 0 := by simp [B_noise]
        change B_noise < ‖E ω * W‖ at hω
        rw [hEm, Matrix.zero_mul, norm_zero, hB0] at hω
        exact lt_irrefl 0 hω
      rw [Measure.real, hbad_null, ENNReal.toReal_zero]
      exact hδ0.le
    · obtain ⟨Ny, hNy_sub, hNy_cov, hNy_card⟩ :=
        exists_quarter_cover_closedBall (E := EuclideanSpace ℝ ιY)
      obtain ⟨Nu, hNu_sub, hNu_cov, hNu_card⟩ :=
        exists_quarter_cover_closedBall (E := EuclideanSpace ℝ ιU)
      rw [finrank_euclideanSpace] at hNy_card hNu_card
      have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      let t₀ : ℝ := Real.sqrt 6 * σ * Real.sqrt ((m + q + Real.log (1 / δ)) / (N * cint Z U))
      have ht₀_pos : 0 < t₀ := by positivity
      have hB_eq : B_noise = 2 * t₀ := by
        dsimp only [B_noise, t₀]
        ring
      have hbad_sub : {ω | B_noise < ‖E ω * W‖} ⊆
          ⋃ p ∈ Ny ×ˢ Nu, {ω | t₀ < |⟪p.1, (E ω * W).toEuclideanLin p.2⟫_ℝ|} := by
        intro ω hω
        change B_noise < ‖E ω * W‖ at hω
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_product, Set.mem_ofPred_eq, not_exists,
          not_lt] at hnot
        have hnorm_le := l2_opNorm_le_two_mul_net_sup (E ω * W) hNy_cov hNu_sub hNu_cov
          ht₀_pos.le (fun v hv w hw ↦ hnot (v, w) ⟨hv, hw⟩)
        rw [← hB_eq] at hnorm_le
        exact not_lt_of_ge hnorm_le hω
      have hW_sq : ‖W‖ ^ 2 ≤ ((N : ℝ) * cint Z U)⁻¹ := by
        have hW_norm := l2_opNorm_residual_pinv Z U hcint
        simp only [Fintype.card_fin] at hW_norm
        dsimp only [W]
        rw [hW_norm, inv_pow, Real.sq_sqrt (by positivity)]
      have hV_pos : 0 < (N : ℝ) * cint Z U := by positivity
      have hpair_bd : ∀ p ∈ Ny ×ˢ Nu,
          P.real {ω | t₀ < |⟪p.1, (E ω * W).toEuclideanLin p.2⟫_ℝ|} ≤
            2 * Real.exp (- t₀ ^ 2 * ((N : ℝ) * cint Z U) / (2 * σ ^ 2)) := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact measureReal_abs_bilinear_gt_le hσ_pos hE_meas hE_subg W hV_pos hW_sq
          p.1 (hNy_sub p.1 hp1) p.2 (hNu_sub p.2 hp2) ht₀_pos
      have hexp_eval :
          - t₀ ^ 2 * ((N : ℝ) * cint Z U) / (2 * σ ^ 2) =
            -(3 * ((m : ℝ) + q + Real.log (1 / δ))) := by
        have harg_nn : 0 ≤ ((m : ℝ) + q + Real.log (1 / δ)) / ((N : ℝ) * cint Z U) := by
          positivity
        have ht₀_sq : t₀ ^ 2 =
            6 * σ ^ 2 * (((m : ℝ) + q + Real.log (1 / δ)) / ((N : ℝ) * cint Z U)) := by
          dsimp only [t₀]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt harg_nn]
        rw [ht₀_sq]
        field_simp [hσ_pos.ne', hV_pos.ne']
        ring
      have hmq_ge : 2 ≤ q + m := by
        have h1 : 1 ≤ q := Fintype.card_pos
        have h2 : 1 ≤ m := Fintype.card_pos
        omega
      have hconst_bd :
          ((Ny.card : ℝ) * (Nu.card : ℝ)) *
            (2 * Real.exp (- t₀ ^ 2 * ((N : ℝ) * cint Z U) / (2 * σ ^ 2))) ≤ δ := by
        have hcard_prod : (Ny.card : ℝ) * (Nu.card : ℝ) ≤ (9 : ℝ) ^ (q + m) := by
          have h1 : (Ny.card : ℝ) ≤ (9 : ℝ) ^ q := by exact_mod_cast hNy_card
          have h2 : (Nu.card : ℝ) ≤ (9 : ℝ) ^ m := by exact_mod_cast hNu_card
          calc
            (Ny.card : ℝ) * (Nu.card : ℝ) ≤ (9 : ℝ) ^ q * (9 : ℝ) ^ m :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = (9 : ℝ) ^ (q + m) := (pow_add 9 q m).symm
        have hexp_split :
            Real.exp (-(3 * ((m : ℝ) + q + Real.log (1 / δ)))) =
              Real.exp (-(3 * ((q + m : ℕ) : ℝ))) * Real.exp (-(3 * Real.log (1 / δ))) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        have hnine : (2 : ℝ) * (9 : ℝ) ^ (q + m) * Real.exp (-(3 * ((q + m : ℕ) : ℝ))) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact two_mul_nine_pow_le_exp_three_mul hmq_ge
        have hdelta : Real.exp (-(3 * Real.log (1 / δ))) ≤ δ := by
          have hle : -(3 * Real.log (1 / δ)) ≤ -(Real.log (1 / δ)) := by linarith
          calc
            Real.exp (-(3 * Real.log (1 / δ))) ≤ Real.exp (-(Real.log (1 / δ))) :=
              Real.exp_le_exp.mpr hle
            _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
        calc
          ((Ny.card : ℝ) * (Nu.card : ℝ)) *
              (2 * Real.exp (- t₀ ^ 2 * ((N : ℝ) * cint Z U) / (2 * σ ^ 2)))
              ≤ (9 : ℝ) ^ (q + m) *
                  (2 * Real.exp (- t₀ ^ 2 * ((N : ℝ) * cint Z U) / (2 * σ ^ 2))) :=
                mul_le_mul_of_nonneg_right hcard_prod (by positivity)
          _ = ((2 : ℝ) * (9 : ℝ) ^ (q + m) * Real.exp (-(3 * ((q + m : ℕ) : ℝ)))) *
                Real.exp (-(3 * Real.log (1 / δ))) := by
              rw [hexp_eval, hexp_split]; ring
          _ ≤ 1 * δ := mul_le_mul hnine hdelta (Real.exp_pos _).le zero_le_one
          _ = δ := one_mul δ
      calc
        P.real {ω | B_noise < ‖E ω * W‖}
            ≤ P.real (⋃ p ∈ Ny ×ˢ Nu,
                {ω | t₀ < |⟪p.1, (E ω * W).toEuclideanLin p.2⟫_ℝ|}) :=
              measureReal_mono hbad_sub (measure_ne_top P _)
        _ ≤ ∑ p ∈ Ny ×ˢ Nu,
              P.real {ω | t₀ < |⟪p.1, (E ω * W).toEuclideanLin p.2⟫_ℝ|} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ Ny ×ˢ Nu,
              (2 * Real.exp (- t₀ ^ 2 * ((N : ℝ) * cint Z U) / (2 * σ ^ 2))) :=
            Finset.sum_le_sum fun p hp ↦ hpair_bd p hp
        _ = ((Ny.card : ℝ) * (Nu.card : ℝ)) *
              (2 * Real.exp (- t₀ ^ 2 * ((N : ℝ) * cint Z U) / (2 * σ ^ 2))) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ δ := hconst_bd
  have hcompl_eq : {ω | ‖E ω * W‖ ≤ B_noise} = {ω | B_noise < ‖E ω * W‖}ᶜ := by
    ext ω
    simp [not_lt]
  have hgood_ge : 1 - δ ≤ P.real {ω | ‖E ω * W‖ ≤ B_noise} := by
    rw [hcompl_eq, measureReal_compl hbad_meas, probReal_univ]
    linarith
  exact hgood_ge.trans (measureReal_mono hgood_sub (measure_ne_top P _))

end FixedDesignBound

end Papers.arxiv_2605_17966
