module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29466.JointLeverage

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Matrix Random Variable Mean, Norm, and Variance Envelope Bounds

This module formalizes, under standard Lean axioms, Lemmas 8–10 of Section 2.4 of Neophytos
Charalambides, Mert Pilanci, and Alfred O. Hero, *Approximate Matrix Multiplication through Joint
Leverage Score Sampling* (`arXiv:2610.29466v1`,
`latex_version.tex`, lines 520–681).

## Main declarations

- **Matrix random variable and sketch-difference identity (`\eqref{def_mrv}`)**:
  `Papers.arxiv_2610_29466.jlsRandomVar`,
  `Papers.arxiv_2610_29466.avg_jlsRandomVar_eq_gram_diff`.
- **Lemma 8**: `Papers.arxiv_2610_29466.lem_1_mean`,
  `Papers.arxiv_2610_29466.beta_le_one_of_le_jointLeveragePMF`,
  `Papers.arxiv_2610_29466.lem_1_norm`.
- **Lemma 9**: `Papers.arxiv_2610_29466.alphaRatio`,
  `Papers.arxiv_2610_29466.phiTilde`, `Papers.arxiv_2610_29466.phiBar`,
  `Papers.arxiv_2610_29466.lem_2_right`, `Papers.arxiv_2610_29466.lem_2_left`.
- **Repaired Lemma 10 and counterexample**:
  `Papers.arxiv_2610_29466.lambdaMax_phiTilde_le_sup`,
  `Papers.arxiv_2610_29466.lambdaMax_phiBar_le_sup`,
  `Papers.arxiv_2610_29466.lambdaMax_phiTilde_le_tau`,
  `Papers.arxiv_2610_29466.lambdaMax_phiBar_le_tau`,
  `Papers.arxiv_2610_29466.lambdaMax_phiTilde_le_muDimBound`,
  `Papers.arxiv_2610_29466.lambdaMax_phiBar_le_muDimBound`,
  `Papers.arxiv_2610_29466.lem_3_original_counterexample`.

## Source correspondence

- `latex_version.tex`, Subsection `\label{guar_sec}`,
  `\eqref{def_mrv}`, Lemma 8, Lemma 9, and repaired Lemma 10
  (`\label{lem_3}`, lines 526–681).

## Formalization Notes

In `arXiv:2610.29466v1` (`latex_version.tex`, lines 641–681), Lemma 10 states
$\lambda_1(\tilde{\Phi}) \le \max_l\{\alpha_l\}\cdot \max_i\{\tilde{\ell}_i\}$ (and analogously
for $\bar{\Phi}$), replacing the sum
$\sum_{j=1}^N \tilde{u}_j^\top \tilde{u}_j = U_B^\top U_B = I_M$
in its proof by $\max_i \langle x, \tilde{u}_i\rangle^2$. That bound does not hold already for
`N = 2`, `L = M = 1` with `U_A = U_B = ![1/√2, 1/√2]ᵀ`
(`Papers.arxiv_2610_29466.lem_3_original_counterexample`), where
$\lambda_{\max}(\tilde{\Phi}) = 1$ while $(\max_l \alpha_l)(\max_i \tilde{\ell}_i) = 1/2$.
The sharp repaired bounds are $\lambda_{\max}(\tilde{\Phi}) \le \max_l \alpha_l$ and
$\lambda_{\max}(\tilde{\Phi}) \le \tau \le \mu$ (and analogously for $\bar{\Phi}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder

/-! ### Private Algebraic and Spectral Helpers -/

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {m n : ℕ}
    {U : Matrix (Fin m) (Fin n) ℝ} (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, Matrix.conjTranspose_eq_transpose_of_trivial,
      hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma l2_opNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

private lemma row_eq_zero_of_leverageScore_eq_zero {N L : ℕ} {U : Matrix (Fin N) (Fin L) ℝ}
    {i : Fin N} (h : leverageScore U i = 0) : U i = 0 :=
  funext ((leverageScore_eq_zero_iff U i).mp h)

private lemma sum_vecMulVec_eq_transpose_mul {N L M : ℕ}
    (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ) :
    ∑ i : Fin N, Matrix.vecMulVec (U_A i) (U_B i) = U_Aᵀ * U_B := by
  ext a b
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma posSemidef_vecMulVec_self {M : ℕ} (v : Fin M → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  let R : Matrix (Fin 1) (Fin M) ℝ := Matrix.of fun _ j ↦ v j
  have hR : Rᴴ * R = Matrix.vecMulVec v v := by
    ext a b
    simp [R, Matrix.mul_apply, Matrix.vecMulVec_apply]
  exact hR ▸ Matrix.posSemidef_conjTranspose_mul_self R

private lemma posSemidef_finsetSum_real {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  exact Finset.sum_induction f Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero hf

private lemma posSemidef_l2_opNorm_le_of_le {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans hAB)
  rcases isEmpty_or_nonempty (Fin M) with hM | hM
  · have hA0 : A = 0 := Subsingleton.elim _ _
    have hB0 : B = 0 := Subsingleton.elim _ _
    simp [hA0, hB0]
  · rw [← hA.lambdaMax_eq_norm, ← hB.lambdaMax_eq_norm]
    have hA_symm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
    have hB_symm : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
    rw [hA_symm.lambdaMax_le_iff_le_smul_one]
    exact hAB.trans ((hB_symm.lambdaMax_le_iff_le_smul_one B.lambdaMax).mp le_rfl)

private lemma lambdaMax_le_trace_of_posSemidef {M : ℕ} {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P.PosSemidef) : P.lambdaMax ≤ P.trace := by
  rcases isEmpty_or_nonempty (Fin M) with hM | hM
  · simp
  · obtain ⟨i, hi⟩ := hP.isHermitian.exists_eigenvalues_eq_lambdaMax
    rw [← hi, hP.isHermitian.trace_eq_sum_eigenvalues]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Finset.single_le_sum (fun j _ ↦ hP.eigenvalues_nonneg j) (Finset.mem_univ i)

private lemma l2_opNorm_vecMulVec {L M : ℕ} (u : Fin L → ℝ) (v : Fin M → ℝ) :
    ‖Matrix.vecMulVec u v‖ ≤ Real.sqrt ((∑ a : Fin L, u a ^ 2) * (∑ b : Fin M, v b ^ 2)) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  change ‖(Matrix.vecMulVec u v).toEuclideanLin x‖ ≤
    Real.sqrt ((∑ a : Fin L, u a ^ 2) * (∑ b : Fin M, v b ^ 2)) * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have hnorm_sq :
      ‖(Matrix.vecMulVec u v).toEuclideanLin x‖ ^ 2 =
        (∑ a : Fin L, u a ^ 2) * (∑ b : Fin M, v b * x b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (a : Fin L) :
        ‖((Matrix.vecMulVec u v).toEuclideanLin x) a‖ ^ 2 =
          u a ^ 2 * (∑ b : Fin M, v b * x b) ^ 2 := by
      have hcoord : ((Matrix.vecMulVec u v).toEuclideanLin x) a =
          u a * (∑ b : Fin M, v b * x b) := by
        simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.vecMulVec_apply,
          Finset.mul_sum, mul_assoc]
      rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hterm, ← Finset.sum_mul]
  have hcs : (∑ b : Fin M, v b * x b) ^ 2 ≤ (∑ b : Fin M, v b ^ 2) * ‖x‖ ^ 2 := by
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun b ↦ x b)
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hcs'
  rw [hnorm_sq, mul_pow, Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### 1. Matrix Random Variable, Mean/Norm Bounds, and Variance Envelopes -/

section VarianceAndNormBounds

/-- Matrix random variable `X_i = U_Aᵀ * U_B - (pHat i)⁻¹ • (ū_iᵀ ⊗ ũ_i)` associated with
sampling row pair `i : Fin N` under approximate probabilities `pHat`. -/
def jlsRandomVar {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ)
    (pHat : Fin N → ℝ) (i : Fin N) : Matrix (Fin L) (Fin M) ℝ :=
  U_Aᵀ * U_B - (pHat i)⁻¹ • Matrix.vecMulVec (U_A i) (U_B i)

/-- Definitional expansion of `jlsRandomVar`. -/
theorem jlsRandomVar_def {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (pHat : Fin N → ℝ) (i : Fin N) :
    jlsRandomVar U_A U_B pHat i =
      U_Aᵀ * U_B - (pHat i)⁻¹ • Matrix.vecMulVec (U_A i) (U_B i) := by
  rfl

@[simp, grind =]
theorem jlsRandomVar_apply {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (pHat : Fin N → ℝ) (i : Fin N) (a : Fin L) (b : Fin M) :
    jlsRandomVar U_A U_B pHat i a b =
      (U_Aᵀ * U_B) a b - (pHat i)⁻¹ * (U_A i a * U_B i b) := by
  simp [jlsRandomVar_def, Matrix.vecMulVec_apply]

/-- Transposing `jlsRandomVar U_A U_B pHat i` swaps `U_A` and `U_B`. -/
theorem jlsRandomVar_transpose {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (pHat : Fin N → ℝ) (i : Fin N) :
    (jlsRandomVar U_A U_B pHat i)ᵀ = jlsRandomVar U_B U_A pHat i := by
  ext b a
  simp only [Matrix.transpose_apply, jlsRandomVar_apply, Matrix.mul_apply]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by ring
  · ring

/-- Empirical average identity: for `r > 0` and `pHat ≥ 0`, the sample average of `jlsRandomVar`
over `idx : Fin r → Fin N` equals the sketched Gram error
`D_Π̂ = U_Aᵀ * U_B - (jlsSketch pHat idx * U_A)ᵀ * (jlsSketch pHat idx * U_B)`. -/
theorem avg_jlsRandomVar_eq_gram_diff {N L M r : ℕ} (hr : 0 < r)
    (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ)
    {pHat : Fin N → ℝ} (hp : ∀ i, 0 ≤ pHat i) (idx : Fin r → Fin N) :
    (r : ℝ)⁻¹ • ∑ t : Fin r, jlsRandomVar U_A U_B pHat (idx t) =
      U_Aᵀ * U_B - (jlsSketch pHat idx * U_A)ᵀ * (jlsSketch pHat idx * U_B) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hsketch : (jlsSketch pHat idx * U_A)ᵀ * (jlsSketch pHat idx * U_B) =
      ∑ t : Fin r, (((r : ℝ) * pHat (idx t))⁻¹ : ℝ) •
        Matrix.vecMulVec (U_A (idx t)) (U_B (idx t)) := by
    rw [← jlsEstimator_def, jlsEstimator_eq_crEstimator, crEstimator_eq_sum U_A U_B hp idx]
  rw [hsketch]
  simp_rw [jlsRandomVar_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hr0,
    one_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_smul, mul_inv]

private lemma vecMulVec_eq_zero_of_pHat_eq_zero {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) {pHat : PMF (Fin N)}
    {β : ℝ} (hβ : 0 < β) (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    {i : Fin N} (hpi : (pHat i).toReal = 0) :
    Matrix.vecMulVec (U_A i) (U_B i) = 0 := by
  have hle : β * (jointLeveragePMF hτ i).toReal ≤ 0 := hpi ▸ hpHat i
  have hpmf0 : (jointLeveragePMF hτ i).toReal = 0 := by
    nlinarith [ENNReal.toReal_nonneg (a := jointLeveragePMF hτ i)]
  rw [jointLeveragePMF_toReal, div_eq_zero_iff] at hpmf0
  have hjls0 : jointLeverageScore U_A U_B i i = 0 := hpmf0.resolve_right hτ.ne'
  rcases (jointLeverageScore_eq_zero_iff U_A U_B i i).mp hjls0 with hA0 | hB0
  · rw [row_eq_zero_of_leverageScore_eq_zero hA0]
    ext a b
    simp [Matrix.vecMulVec_apply]
  · rw [row_eq_zero_of_leverageScore_eq_zero hB0]
    ext a b
    simp [Matrix.vecMulVec_apply]

private lemma sum_pHat_toReal {N : ℕ} (pHat : PMF (Fin N)) :
    ∑ i : Fin N, (pHat i).toReal = 1 := by
  simpa using PMF.integral_eq_sum pHat (fun _ : Fin N ↦ (1 : ℝ)) |>.symm.trans (by simp)

private lemma sum_pHat_smul_inv_vecMulVec {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) (pHat : PMF (Fin N))
    {β : ℝ} (hβ : 0 < β) (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal) :
    ∑ i : Fin N, (pHat i).toReal • (((pHat i).toReal)⁻¹ • Matrix.vecMulVec (U_A i) (U_B i)) =
      U_Aᵀ * U_B := by
  rw [← sum_vecMulVec_eq_transpose_mul U_A U_B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : (pHat i).toReal = 0
  · rw [vecMulVec_eq_zero_of_pHat_eq_zero hτ hβ hpHat hpi, smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]

/-- **Unbiasedness of `jlsRandomVar`**: under any approximate sampling PMF `pHat` satisfying
`β * π_i ≤ pHat_i` with `β > 0`, the expectation of `jlsRandomVar` under `pHat` is `0`. -/
theorem lem_1_mean {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ} {U_B : Matrix (Fin N) (Fin M) ℝ}
    (hτ : 0 < tauJointScore U_A U_B) (pHat : PMF (Fin N)) {β : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal) :
    ∫ i, jlsRandomVar U_A U_B (fun j ↦ (pHat j).toReal) i ∂pHat.toMeasure = 0 := by
  let _ : CompleteSpace (Matrix (Fin L) (Fin M) ℝ) := FiniteDimensional.completeSpace ℝ _
  rw [PMF.integral_eq_sum]
  simp_rw [jlsRandomVar_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_pHat_toReal pHat, one_smul, sum_pHat_smul_inv_vecMulVec hτ pHat hβ hpHat, sub_self]

/-- Any misestimation factor `β` satisfying `β * π_i ≤ pHat_i` for all `i` automatically satisfies
`β ≤ 1`. -/
theorem beta_le_one_of_le_jointLeveragePMF {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) {pHat : PMF (Fin N)}
    {β : ℝ} (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal) : β ≤ 1 := by
  have hsum : ∑ i : Fin N, β * (jointLeveragePMF hτ i).toReal ≤ ∑ i : Fin N, (pHat i).toReal :=
    Finset.sum_le_sum fun i _ ↦ hpHat i
  rw [← Finset.mul_sum, sum_pHat_toReal (jointLeveragePMF hτ), sum_pHat_toReal pHat, mul_one]
    at hsum
  exact hsum

/-- **Deterministic spectral-norm bound on `jlsRandomVar`**: for `U_Aᵀ * U_A = 1`, `U_Bᵀ * U_B = 1`,
`0 < tauJointScore U_A U_B`, and `β * π_i ≤ pHat_i` with `β > 0`, every index `i` satisfies
`‖jlsRandomVar U_A U_B pHat i‖ ≤ 1 + muDimBound L M / β`. -/
theorem lem_1_norm {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ} {U_B : Matrix (Fin N) (Fin M) ℝ}
    (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1) (hτ : 0 < tauJointScore U_A U_B)
    (pHat : PMF (Fin N)) {β : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal) (i : Fin N) :
    ‖jlsRandomVar U_A U_B (fun j ↦ (pHat j).toReal) i‖ ≤ 1 + muDimBound L M / β := by
  rw [jlsRandomVar_def]
  have hnorm_AB : ‖U_Aᵀ * U_B‖ ≤ 1 := by
    calc ‖U_Aᵀ * U_B‖ ≤ ‖U_Aᵀ‖ * ‖U_B‖ := Matrix.l2_opNorm_mul U_Aᵀ U_B
      _ = ‖U_A‖ * ‖U_B‖ := by rw [l2_opNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul (l2_opNorm_le_one_of_transpose_mul_self_eq_one hUA)
          (l2_opNorm_le_one_of_transpose_mul_self_eq_one hUB) (norm_nonneg U_B) zero_le_one
      _ = 1 := one_mul 1
  have hnorm_uv : ‖Matrix.vecMulVec (U_A i) (U_B i)‖ ≤ jointLeverageScore U_A U_B i i := by
    simpa only [jointLeverageScore_def, leverageScore_def, Real.norm_eq_abs, sq_abs] using
      l2_opNorm_vecMulVec (U_A i) (U_B i)
  have hscale : ‖((pHat i).toReal)⁻¹ • Matrix.vecMulVec (U_A i) (U_B i)‖ ≤
      muDimBound L M / β := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    by_cases hpi : (pHat i).toReal = 0
    · rw [hpi]
      norm_num
      exact div_nonneg (muDimBound_nonneg L M) hβ.le
    · have hpi_pos : 0 < (pHat i).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpi)
      have hjls_le : jointLeverageScore U_A U_B i i ≤
          (tauJointScore U_A U_B / β) * (pHat i).toReal := by
        have h1 := hpHat i
        rw [jointLeveragePMF_toReal] at h1
        have h2 : β * jointLeverageScore U_A U_B i i ≤
            tauJointScore U_A U_B * (pHat i).toReal := by
          have := mul_le_mul_of_nonneg_right h1 hτ.le
          rwa [mul_assoc, div_mul_cancel₀ _ hτ.ne', mul_comm (pHat i).toReal] at this
        calc jointLeverageScore U_A U_B i i
            = (β * jointLeverageScore U_A U_B i i) / β := by field_simp [hβ.ne']
          _ ≤ (tauJointScore U_A U_B * (pHat i).toReal) / β :=
              div_le_div_of_nonneg_right h2 hβ.le
          _ = (tauJointScore U_A U_B / β) * (pHat i).toReal := by ring
      have hratio : ((pHat i).toReal)⁻¹ * ‖Matrix.vecMulVec (U_A i) (U_B i)‖ ≤
          tauJointScore U_A U_B / β := by
        calc ((pHat i).toReal)⁻¹ * ‖Matrix.vecMulVec (U_A i) (U_B i)‖
            ≤ ((pHat i).toReal)⁻¹ * jointLeverageScore U_A U_B i i :=
              mul_le_mul_of_nonneg_left hnorm_uv (inv_nonneg.mpr hpi_pos.le)
          _ ≤ ((pHat i).toReal)⁻¹ * ((tauJointScore U_A U_B / β) * (pHat i).toReal) :=
              mul_le_mul_of_nonneg_left hjls_le (inv_nonneg.mpr hpi_pos.le)
          _ = tauJointScore U_A U_B / β := by field_simp [hpi_pos.ne']
      exact hratio.trans
        (div_le_div_of_nonneg_right (tauJointScore_le_muDimBound hUA hUB) hβ.le)
  exact (norm_sub_le _ _).trans (add_le_add hnorm_AB hscale)

/-- Leverage-score ratio `α_i = √(ℓ_A(i) / ℓ_B(i))` (with totalized real division returning `0`
when `ℓ_B(i) = 0`). -/
def alphaRatio {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) : ℝ :=
  Real.sqrt (leverageScore U_A i / leverageScore U_B i)

/-- Definitional expansion of `alphaRatio`. -/
theorem alphaRatio_def {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) :
    alphaRatio U_A U_B i = Real.sqrt (leverageScore U_A i / leverageScore U_B i) := by
  rfl

/-- Every leverage-score ratio `alphaRatio` is nonnegative. -/
theorem alphaRatio_nonneg {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) : 0 ≤ alphaRatio U_A U_B i :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem alphaRatio_zero_left {N L M : ℕ} (U_B : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) :
    alphaRatio (0 : Matrix (Fin N) (Fin L) ℝ) U_B i = 0 := by
  simp [alphaRatio_def]

@[simp, grind =]
theorem alphaRatio_zero_right {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (i : Fin N) :
    alphaRatio U_A (0 : Matrix (Fin N) (Fin M) ℝ) i = 0 := by
  simp [alphaRatio_def]

@[simp, grind =]
theorem alphaRatio_one {N : ℕ} (i : Fin N) :
    alphaRatio (1 : Matrix (Fin N) (Fin N) ℝ) (1 : Matrix (Fin N) (Fin N) ℝ) i = 1 := by
  simp [alphaRatio_def]

/-- Self-pairing bound: `alphaRatio U U i ≤ 1` for every `U` and `i`. -/
theorem alphaRatio_self_le_one {N L : ℕ} (U : Matrix (Fin N) (Fin L) ℝ) (i : Fin N) :
    alphaRatio U U i ≤ 1 := by
  rw [alphaRatio_def]
  by_cases h0 : leverageScore U i = 0
  · simp [h0]
  · rw [div_self h0, Real.sqrt_one]

/-- Multiplying `alphaRatio U_A U_B i` by `leverageScore U_B i` recovers `jointLeverageScore`. -/
theorem alphaRatio_mul_leverageScore_right {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) :
    alphaRatio U_A U_B i * leverageScore U_B i = jointLeverageScore U_A U_B i i := by
  rw [alphaRatio_def, jointLeverageScore_def]
  by_cases hB : leverageScore U_B i = 0
  · simp [hB]
  · have hB_pos : 0 < leverageScore U_B i :=
      lt_of_le_of_ne (leverageScore_nonneg U_B i) (Ne.symm hB)
    nth_rw 2 [← Real.sqrt_sq hB_pos.le]
    rw [← Real.sqrt_mul (div_nonneg (leverageScore_nonneg U_A i) hB_pos.le)]
    congr 1
    field_simp [hB_pos.ne']

/-- Variance-envelope matrix `Φ̃ = ∑ l, α_l • (ũ_lᵀ ⊗ ũ_l)` of size `M × M`. -/
def phiTilde {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  ∑ l : Fin N, alphaRatio U_A U_B l • Matrix.vecMulVec (U_B l) (U_B l)

/-- Definitional expansion of `phiTilde`. -/
theorem phiTilde_def {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    phiTilde U_A U_B = ∑ l : Fin N, alphaRatio U_A U_B l • Matrix.vecMulVec (U_B l) (U_B l) := by
  rfl

@[simp, grind =]
theorem phiTilde_apply {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) (a b : Fin M) :
    phiTilde U_A U_B a b = ∑ l : Fin N, alphaRatio U_A U_B l * (U_B l a * U_B l b) := by
  simp [phiTilde_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem phiTilde_zero_left {N L M : ℕ} (U_B : Matrix (Fin N) (Fin M) ℝ) :
    phiTilde (0 : Matrix (Fin N) (Fin L) ℝ) U_B = 0 := by
  ext a b
  simp

@[simp, grind =]
theorem phiTilde_zero_right {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) :
    phiTilde U_A (0 : Matrix (Fin N) (Fin M) ℝ) = 0 := by
  ext a b
  simp

/-- Dual variance-envelope matrix `Φ̄ = phiTilde U_B U_A` of size `L × L`. -/
def phiBar {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  phiTilde U_B U_A

/-- Definitional expansion of `phiBar`. -/
theorem phiBar_def {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ) :
    phiBar U_A U_B = phiTilde U_B U_A := by
  rfl

@[simp, grind =]
theorem phiBar_apply {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ)
    (a b : Fin L) :
    phiBar U_A U_B a b = ∑ l : Fin N, alphaRatio U_B U_A l * (U_A l a * U_A l b) := by
  simp [phiBar_def]

@[simp, grind =]
theorem phiBar_zero_left {N L M : ℕ} (U_B : Matrix (Fin N) (Fin M) ℝ) :
    phiBar (0 : Matrix (Fin N) (Fin L) ℝ) U_B = 0 := by
  simp [phiBar_def]

@[simp, grind =]
theorem phiBar_zero_right {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ) :
    phiBar U_A (0 : Matrix (Fin N) (Fin M) ℝ) = 0 := by
  simp [phiBar_def]

/-- `phiTilde U_A U_B` is symmetric. -/
theorem isSymm_phiTilde {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : (phiTilde U_A U_B).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, phiTilde_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- `phiTilde U_A U_B` is positive semidefinite. -/
theorem posSemidef_phiTilde {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : (phiTilde U_A U_B).PosSemidef := by
  rw [phiTilde_def]
  exact posSemidef_finsetSum_real fun l _ ↦
    (posSemidef_vecMulVec_self (U_B l)).smul (alphaRatio_nonneg U_A U_B l)

/-- The trace of `phiTilde U_A U_B` equals `tauJointScore U_A U_B`. -/
theorem trace_phiTilde_eq_tauJointScore {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    (phiTilde U_A U_B).trace = tauJointScore U_A U_B := by
  rw [Matrix.trace, tauJointScore_def]
  simp_rw [Matrix.diag_apply, phiTilde_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum]
  have hlev : ∑ j : Fin M, U_B l j * U_B l j = leverageScore U_B l := by
    rw [leverageScore_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hlev, alphaRatio_mul_leverageScore_right]

/-- `phiBar U_A U_B` is symmetric. -/
theorem isSymm_phiBar {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : (phiBar U_A U_B).IsSymm :=
  isSymm_phiTilde U_B U_A

/-- `phiBar U_A U_B` is positive semidefinite. -/
theorem posSemidef_phiBar {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : (phiBar U_A U_B).PosSemidef :=
  posSemidef_phiTilde U_B U_A

/-- The trace of `phiBar U_A U_B` equals `tauJointScore U_A U_B`. -/
theorem trace_phiBar_eq_tauJointScore {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    (phiBar U_A U_B).trace = tauJointScore U_A U_B :=
  (trace_phiTilde_eq_tauJointScore U_B U_A).trans (tauJointScore_comm U_B U_A)

/-- **Right matrix-variance bound for `jlsRandomVar`**: for `U_Aᵀ * U_A = 1`, `U_Bᵀ * U_B = 1`,
`0 < tauJointScore U_A U_B`, and `β * π_i ≤ pHat_i` (`β > 0`),
`‖E[Xᵀ * X]‖ ≤ (τ / β) * λ_max(Φ̃) + 1`. -/
theorem lem_2_right {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hτ : 0 < tauJointScore U_A U_B) (pHat : PMF (Fin N)) {β : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal) :
    let X := jlsRandomVar U_A U_B (fun j ↦ (pHat j).toReal)
    ‖∫ i, (X i)ᵀ * (X i) ∂pHat.toMeasure‖ ≤
      (tauJointScore U_A U_B / β) * (phiTilde U_A U_B).lambdaMax + 1 := by
  intro X
  let p : Fin N → ℝ := fun j ↦ (pHat j).toReal
  let C : Matrix (Fin L) (Fin M) ℝ := U_Aᵀ * U_B
  let Υ : Matrix (Fin M) (Fin M) ℝ := Cᵀ * C
  let R : Fin N → Matrix (Fin L) (Fin M) ℝ := fun i ↦ Matrix.vecMulVec (U_A i) (U_B i)
  let _ : CompleteSpace (Matrix (Fin M) (Fin M) ℝ) := FiniteDimensional.completeSpace ℝ _
  have hint_eq : ∫ i, (X i)ᵀ * (X i) ∂pHat.toMeasure = ∑ i : Fin N, p i • ((X i)ᵀ * (X i)) :=
    PMF.integral_eq_sum pHat _
  have hE_psd : (∑ i : Fin N, p i • ((X i)ᵀ * (X i))).PosSemidef := by
    refine posSemidef_finsetSum_real fun i _ ↦ ?_
    have hXi_psd : ((X i)ᵀ * X i).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (X i)
    exact hXi_psd.smul ENNReal.toReal_nonneg
  have hRtR (i : Fin N) :
      (R i)ᵀ * R i = leverageScore U_A i • Matrix.vecMulVec (U_B i) (U_B i) := by
    ext a b
    simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, leverageScore_def, Real.norm_eq_abs, sq_abs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hexpand (i : Fin N) :
      p i • ((X i)ᵀ * (X i)) =
        p i • Υ - p i • ((p i)⁻¹ • (Cᵀ * R i)) - p i • ((p i)⁻¹ • ((R i)ᵀ * C)) +
          ((p i)⁻¹ * leverageScore U_A i) • Matrix.vecMulVec (U_B i) (U_B i) := by
    have hXi : (X i)ᵀ * (X i) =
        Υ - (p i)⁻¹ • (Cᵀ * R i) - (p i)⁻¹ • ((R i)ᵀ * C) +
          ((p i)⁻¹ * (p i)⁻¹) • ((R i)ᵀ * R i) := by
      have hXeq : X i = C - (p i)⁻¹ • R i := by
        dsimp only [X, C, p, R]
        rw [jlsRandomVar_def]
      rw [hXeq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      change Υ - (p i)⁻¹ • (Cᵀ * R i) -
          ((p i)⁻¹ • ((R i)ᵀ * C) - ((p i)⁻¹ * (p i)⁻¹) • ((R i)ᵀ * R i)) =
        Υ - (p i)⁻¹ • (Cᵀ * R i) - (p i)⁻¹ • ((R i)ᵀ * C) +
          ((p i)⁻¹ * (p i)⁻¹) • ((R i)ᵀ * R i)
      abel
    have hinv_sq : p i * ((p i)⁻¹ * (p i)⁻¹) = (p i)⁻¹ := by
      by_cases hpi : p i = 0
      · simp [hpi]
      · field_simp [hpi]
    rw [hXi, smul_add, smul_sub, smul_sub, hRtR i, smul_smul, smul_smul,
      smul_smul (p i) ((p i)⁻¹ * (p i)⁻¹), hinv_sq, smul_smul]
  have hsum_R : ∑ i : Fin N, p i • ((p i)⁻¹ • R i) = C :=
    sum_pHat_smul_inv_vecMulVec hτ pHat hβ hpHat
  have hE_eq :
      ∑ i : Fin N, p i • ((X i)ᵀ * (X i)) =
        (∑ i : Fin N, ((p i)⁻¹ * leverageScore U_A i) • Matrix.vecMulVec (U_B i) (U_B i)) - Υ := by
    rw [Finset.sum_congr rfl fun i _ ↦ hexpand i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_smul, sum_pHat_toReal pHat, one_smul]
    have hc1 : ∑ i : Fin N, p i • ((p i)⁻¹ • (Cᵀ * R i)) = Υ := by
      calc ∑ i : Fin N, p i • ((p i)⁻¹ • (Cᵀ * R i))
          = ∑ i : Fin N, Cᵀ * (p i • ((p i)⁻¹ • R i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.mul_smul]
        _ = Cᵀ * ∑ i : Fin N, p i • ((p i)⁻¹ • R i) := by rw [← Matrix.mul_sum]
        _ = Υ := by rw [hsum_R]
    have hc2 : ∑ i : Fin N, p i • ((p i)⁻¹ • ((R i)ᵀ * C)) = Υ := by
      calc ∑ i : Fin N, p i • ((p i)⁻¹ • ((R i)ᵀ * C))
          = ∑ i : Fin N, (p i • ((p i)⁻¹ • R i))ᵀ * C :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [Matrix.smul_mul, Matrix.transpose_smul]
        _ = (∑ i : Fin N, p i • ((p i)⁻¹ • R i))ᵀ * C := by
            rw [← Matrix.sum_mul, ← Matrix.transpose_sum]
        _ = Υ := by rw [hsum_R]
    rw [hc1, hc2]
    abel
  have hterm_le (i : Fin N) :
      ((p i)⁻¹ * leverageScore U_A i) • Matrix.vecMulVec (U_B i) (U_B i) ≤
        ((tauJointScore U_A U_B / β) * alphaRatio U_A U_B i) •
          Matrix.vecMulVec (U_B i) (U_B i) := by
    by_cases hB0 : leverageScore U_B i = 0
    · have hzero : Matrix.vecMulVec (U_B i) (U_B i) = 0 := by
        ext a b
        simp [row_eq_zero_of_leverageScore_eq_zero hB0, Matrix.vecMulVec_apply]
      rw [hzero, smul_zero, smul_zero]
    · have hB_pos : 0 < leverageScore U_B i :=
        lt_of_le_of_ne (leverageScore_nonneg U_B i) (Ne.symm hB0)
      have hcoeff : (p i)⁻¹ * leverageScore U_A i ≤
          (tauJointScore U_A U_B / β) * alphaRatio U_A U_B i := by
        by_cases hA0 : leverageScore U_A i = 0
        · rw [hA0, mul_zero]
          exact mul_nonneg (div_nonneg hτ.le hβ.le) (alphaRatio_nonneg U_A U_B i)
        · have hA_pos : 0 < leverageScore U_A i :=
            lt_of_le_of_ne (leverageScore_nonneg U_A i) (Ne.symm hA0)
          have hjls_pos : 0 < jointLeverageScore U_A U_B i i := by
            rw [jointLeverageScore_def]
            exact Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)
          have hpi_ge : β * (jointLeverageScore U_A U_B i i / tauJointScore U_A U_B) ≤ p i := by
            simpa only [jointLeveragePMF_toReal] using hpHat i
          have hinv_le : (p i)⁻¹ ≤
              (β * (jointLeverageScore U_A U_B i i / tauJointScore U_A U_B))⁻¹ :=
            inv_anti₀ (mul_pos hβ (div_pos hjls_pos hτ)) hpi_ge
          calc (p i)⁻¹ * leverageScore U_A i
              ≤ (β * (jointLeverageScore U_A U_B i i / tauJointScore U_A U_B))⁻¹ *
                  leverageScore U_A i :=
                mul_le_mul_of_nonneg_right hinv_le hA_pos.le
            _ = (tauJointScore U_A U_B / β) *
                  (leverageScore U_A i / jointLeverageScore U_A U_B i i) := by
                rw [div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
                ring
            _ = (tauJointScore U_A U_B / β) * alphaRatio U_A U_B i := by
                congr 1
                rw [jointLeverageScore_eq_sqrt_mul_sqrt, alphaRatio_def,
                  Real.sqrt_div hA_pos.le]
                have hsqA : 0 < Real.sqrt (leverageScore U_A i) := Real.sqrt_pos.mpr hA_pos
                have hsqB : 0 < Real.sqrt (leverageScore U_B i) := Real.sqrt_pos.mpr hB_pos
                calc leverageScore U_A i /
                      (Real.sqrt (leverageScore U_A i) * Real.sqrt (leverageScore U_B i))
                    = Real.sqrt (leverageScore U_A i) ^ 2 /
                        (Real.sqrt (leverageScore U_A i) * Real.sqrt (leverageScore U_B i)) := by
                      rw [Real.sq_sqrt hA_pos.le]
                  _ = Real.sqrt (leverageScore U_A i) / Real.sqrt (leverageScore U_B i) := by
                      field_simp [hsqA.ne', hsqB.ne']
      rw [Matrix.le_iff, ← sub_smul]
      exact (posSemidef_vecMulVec_self (U_B i)).smul (sub_nonneg.mpr hcoeff)
  have hsum_le :
      ∑ i : Fin N, ((p i)⁻¹ * leverageScore U_A i) • Matrix.vecMulVec (U_B i) (U_B i) ≤
        (tauJointScore U_A U_B / β) • phiTilde U_A U_B := by
    rw [phiTilde_def, Finset.smul_sum]
    simp_rw [smul_smul]
    exact Finset.sum_le_sum fun i _ ↦ hterm_le i
  have hE_le :
      ∑ i : Fin N, p i • ((X i)ᵀ * (X i)) ≤ (tauJointScore U_A U_B / β) • phiTilde U_A U_B - Υ := by
    rw [hE_eq]
    exact sub_le_sub_right hsum_le Υ
  have hnorm_E : ‖∑ i : Fin N, p i • ((X i)ᵀ * (X i))‖ ≤
      ‖(tauJointScore U_A U_B / β) • phiTilde U_A U_B - Υ‖ :=
    posSemidef_l2_opNorm_le_of_le hE_psd hE_le
  have hnorm_Upsilon : ‖Υ‖ ≤ 1 := by
    have hC : ‖C‖ ≤ 1 := by
      calc ‖C‖ ≤ ‖U_Aᵀ‖ * ‖U_B‖ := Matrix.l2_opNorm_mul U_Aᵀ U_B
        _ = ‖U_A‖ * ‖U_B‖ := by rw [l2_opNorm_transpose]
        _ ≤ 1 * 1 := mul_le_mul (l2_opNorm_le_one_of_transpose_mul_self_eq_one hUA)
            (l2_opNorm_le_one_of_transpose_mul_self_eq_one hUB) (norm_nonneg U_B) zero_le_one
        _ = 1 := one_mul 1
    calc ‖Υ‖ = ‖C‖ * ‖C‖ := by
          simpa only [Υ, Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.l2_opNorm_conjTranspose_mul_self C
      _ ≤ 1 * 1 := mul_le_mul hC hC (norm_nonneg C) zero_le_one
      _ = 1 := one_mul 1
  have hnorm_phi :
      ‖(tauJointScore U_A U_B / β) • phiTilde U_A U_B‖ =
        (tauJointScore U_A U_B / β) * (phiTilde U_A U_B).lambdaMax := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ.le hβ.le),
      (posSemidef_phiTilde U_A U_B).lambdaMax_eq_norm]
  rw [hint_eq]
  exact hnorm_E.trans ((norm_sub_le _ _).trans (by rw [hnorm_phi]; linarith))

/-- **Left matrix-variance bound for `jlsRandomVar`**: for `U_Aᵀ * U_A = 1`, `U_Bᵀ * U_B = 1`,
`0 < tauJointScore U_A U_B`, and `β * π_i ≤ pHat_i` (`β > 0`),
`‖E[X * Xᵀ]‖ ≤ (τ / β) * λ_max(Φ̄) + 1`. -/
theorem lem_2_left {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hτ : 0 < tauJointScore U_A U_B) (pHat : PMF (Fin N)) {β : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal) :
    let X := jlsRandomVar U_A U_B (fun j ↦ (pHat j).toReal)
    ‖∫ i, (X i) * (X i)ᵀ ∂pHat.toMeasure‖ ≤
      (tauJointScore U_A U_B / β) * (phiBar U_A U_B).lambdaMax + 1 := by
  intro X
  have hτ' : 0 < tauJointScore U_B U_A := by rwa [tauJointScore_comm]
  have hpHat' : ∀ i, β * (jointLeveragePMF hτ' i).toReal ≤ (pHat i).toReal := by
    intro i
    have hEq : (jointLeveragePMF hτ' i).toReal = (jointLeveragePMF hτ i).toReal := by
      simp only [jointLeveragePMF_toReal, jointLeverageScore_comm, tauJointScore_comm]
    simpa only [hEq] using hpHat i
  have hright := lem_2_right hUB hUA hτ' pHat hβ hpHat'
  have hswap :
      (fun i : Fin N ↦ (X i) * (X i)ᵀ) =
        fun i : Fin N ↦
          (jlsRandomVar U_B U_A (fun j ↦ (pHat j).toReal) i)ᵀ *
            jlsRandomVar U_B U_A (fun j ↦ (pHat j).toReal) i := by
    funext i
    dsimp only [X]
    rw [← jlsRandomVar_transpose, Matrix.transpose_transpose]
  rw [hswap]
  simpa only [tauJointScore_comm, phiBar_def] using hright

/-! ### 2. Spectral Bounds for `phiTilde` and `phiBar` -/

/-- **Spectral bound for `phiTilde` via maximum leverage-score ratio**: for `0 < N` and
`U_Bᵀ * U_B = 1`, `(phiTilde U_A U_B).lambdaMax ≤ Finset.univ.sup' _ (alphaRatio U_A U_B)`. -/
theorem lambdaMax_phiTilde_le_sup {N L M : ℕ} (hN : 0 < N) {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUB : U_Bᵀ * U_B = 1) :
    (phiTilde U_A U_B).lambdaMax ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (alphaRatio U_A U_B) := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  let αmax : ℝ := Finset.univ.sup' hne (alphaRatio U_A U_B)
  change (phiTilde U_A U_B).lambdaMax ≤ αmax
  rcases isEmpty_or_nonempty (Fin M) with hM | hM
  · rw [lambdaMax_empty]
    exact (alphaRatio_nonneg U_A U_B ⟨0, hN⟩).trans (Finset.le_sup' _ (Finset.mem_univ _))
  · rw [(isSymm_phiTilde U_A U_B).lambdaMax_le_iff_le_smul_one]
    have hsum : phiTilde U_A U_B ≤ ∑ l : Fin N, αmax • Matrix.vecMulVec (U_B l) (U_B l) := by
      rw [phiTilde_def]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Matrix.le_iff, ← sub_smul]
      exact (posSemidef_vecMulVec_self (U_B l)).smul
        (sub_nonneg.mpr (Finset.le_sup' (alphaRatio U_A U_B) (Finset.mem_univ l)))
    have hId : ∑ l : Fin N, αmax • Matrix.vecMulVec (U_B l) (U_B l) =
        αmax • (1 : Matrix (Fin M) (Fin M) ℝ) := by
      rw [← Finset.smul_sum, sum_vecMulVec_eq_transpose_mul, hUB]
    exact hsum.trans_eq hId

/-- **Spectral bound for `phiBar` via maximum leverage-score ratio**: for `0 < N` and
`U_Aᵀ * U_A = 1`, `(phiBar U_A U_B).lambdaMax ≤ Finset.univ.sup' _ (alphaRatio U_B U_A)`. -/
theorem lambdaMax_phiBar_le_sup {N L M : ℕ} (hN : 0 < N) {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) :
    (phiBar U_A U_B).lambdaMax ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (alphaRatio U_B U_A) := by
  rw [phiBar_def]
  exact lambdaMax_phiTilde_le_sup hN hUA

/-- Trace bound for `phiTilde`: `(phiTilde U_A U_B).lambdaMax ≤ tauJointScore U_A U_B`. -/
theorem lambdaMax_phiTilde_le_tau {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    (phiTilde U_A U_B).lambdaMax ≤ tauJointScore U_A U_B :=
  (lambdaMax_le_trace_of_posSemidef (posSemidef_phiTilde U_A U_B)).trans_eq
    (trace_phiTilde_eq_tauJointScore U_A U_B)

/-- Trace bound for `phiBar`: `(phiBar U_A U_B).lambdaMax ≤ tauJointScore U_A U_B`. -/
theorem lambdaMax_phiBar_le_tau {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    (phiBar U_A U_B).lambdaMax ≤ tauJointScore U_A U_B :=
  (lambdaMax_le_trace_of_posSemidef (posSemidef_phiBar U_A U_B)).trans_eq
    (trace_phiBar_eq_tauJointScore U_A U_B)

/-- Dimension bound for `phiTilde`: if `U_Aᵀ * U_A = 1` and `U_Bᵀ * U_B = 1`, then
`(phiTilde U_A U_B).lambdaMax ≤ muDimBound L M`. -/
theorem lambdaMax_phiTilde_le_muDimBound {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1) :
    (phiTilde U_A U_B).lambdaMax ≤ muDimBound L M :=
  (lambdaMax_phiTilde_le_tau U_A U_B).trans (tauJointScore_le_muDimBound hUA hUB)

/-- Dimension bound for `phiBar`: if `U_Aᵀ * U_A = 1` and `U_Bᵀ * U_B = 1`, then
`(phiBar U_A U_B).lambdaMax ≤ muDimBound L M`. -/
theorem lambdaMax_phiBar_le_muDimBound {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1) :
    (phiBar U_A U_B).lambdaMax ≤ muDimBound L M :=
  (lambdaMax_phiBar_le_tau U_A U_B).trans (tauJointScore_le_muDimBound hUA hUB)

/-- Counterexample on `(N, L, M) = (2, 1, 1)` showing that the product `(max_l α_l) * (max_i ℓ̃_i)`
does not bound `λ_max(Φ̃)` in general even for identical orthonormal column vectors
`U_A = U_B = ![1 / √2, 1 / √2]ᵀ`: here `Uᵀ * U = 1`, `τ = 1`, and `λ_max(Φ̃) = 1`, whereas
`(max_l α_l) * (max_i ℓ̃_i) = 1 / 2 < 1`. -/
theorem lem_3_original_counterexample :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
    Uᵀ * U = 1 ∧ ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 ∧
      0 < tauJointScore U U ∧
      (phiTilde U U).lambdaMax = 1 ∧
      Finset.univ.sup' Finset.univ_nonempty (alphaRatio U U) *
        Finset.univ.sup' Finset.univ_nonempty (leverageScore U) = 1 / 2 ∧
      Finset.univ.sup' Finset.univ_nonempty (alphaRatio U U) *
        Finset.univ.sup' Finset.univ_nonempty (leverageScore U) < (phiTilde U U).lambdaMax := by
  intro U
  have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hUgram : Uᵀ * U = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, hsq2]
    norm_num
  have hlev (i : Fin 2) : leverageScore U i = 1 / 2 := by
    rw [leverageScore_def, Fin.sum_univ_one]
    simp only [U, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
    rw [sq, hsq2]
  have htau : tauJointScore U U = 1 := by
    rw [tauJointScore_self hUgram]
    norm_num
  have halpha (i : Fin 2) : alphaRatio U U i = 1 := by
    simp [alphaRatio_def, hlev i]
  have hphi : phiTilde U U = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [phiTilde_apply, halpha, Fin.sum_univ_two, Matrix.one_apply_eq, U, Matrix.of_apply,
      one_mul, hsq2]
    norm_num
  have hsup_alpha : Finset.univ.sup' Finset.univ_nonempty (alphaRatio U U) = 1 := by
    simp [halpha]
  have hsup_lev : Finset.univ.sup' Finset.univ_nonempty (leverageScore U) = 1 / 2 := by
    simp [hlev]
  refine ⟨hUgram, l2_opNorm_one, by rw [htau]; norm_num, by rw [hphi, lambdaMax_one], ?_, ?_⟩
  · rw [hsup_alpha, hsup_lev, one_mul]
  · rw [hphi, lambdaMax_one, hsup_alpha, hsup_lev]
    norm_num

end VarianceAndNormBounds

end Papers.arxiv_2610_29466

end
