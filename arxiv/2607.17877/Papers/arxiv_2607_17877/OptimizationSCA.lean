module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.Defs
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Successive Convex Approximation, KKT Block Projection, and Algorithm 2

Formalization of the first-order proximal SCA surrogate (`eq:sca-local-model`), block subproblem
`\mathcal{P}_{2,k}^t` (`eq:sca-block-subproblem`), Lemma 1 (`lem: opt solution SCA`,
`eq:sca-projection-center`–`eq:sca-projection-active`), backtracking line-search acceptance
condition (`eq:line-search-condition`), and Algorithm 2 (`alg:statistical-rmt-mcr2`) from Section 5
of Hongru Li et al., *Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*,
`arXiv:2607.17877v1`, using standard Lean axioms only.

## Main declarations

1. **Frobenius norm squared and SCA proximal surrogate**:
   `frobeniusNormSq`, `scaSurrogate`, `scaProjCenter`, `scaSurrogate_eq_sq_dist`.
2. **Projection family and matrix positivity**:
   `scaProjCandidate`, `posDef_one_add_smul_cov`, `scaProjCandidate_zero`, `scaProjCandidate_mul`.
3. **Lemma 1 (`lem: opt solution SCA`) — KKT optimality, multiplier uniqueness, and block update**:
   `frobeniusNormSq_sub_proj_le_of_kkt`, `scaSurrogate_le_of_kkt`, `existsUnique_sca_multiplier`,
   `scaOptimalMultiplier`, `scaBlockUpdate`, `scaBlockUpdate_feasible`, `scaBlockUpdate_kkt`,
   `scaBlockUpdate_isMax`, `scaBlockUpdate_unique`, `scaBlockUpdate_ascent_ineq`,
   `scaBlockUpdate_eq_self_iff_stationary`.
4. **Block replacement, backtracking line search, and Algorithm 2**:
   `replaceBlockPrecoder`, `replaceBlockPrecoder_isFeasiblePrecoder`, `lineSearchHolds`,
   `lineSearchHolds_of_lSmooth`, `alg2Backtrack`, `alg2BacktrackFuel`, `alg2Sweep`, `alg2Iterate`,
   `alg2Iterate_isFeasiblePrecoder`, `alg2Iterate_monotone`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Real
open scoped BigOperators ComplexOrder Matrix MatrixOrder

/-! ### 1. Frobenius Norm Squared and SCA Proximal Surrogate -/

/-- Squared Frobenius norm `‖A‖_F² = Re Tr(Aᴴ A)` of a complex matrix. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  (Aᴴ * A).trace.re

/-- Definitional equality for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] :
    (frobeniusNormSq (m := m) (n := n)) = fun A ↦ (Aᴴ * A).trace.re := by rfl

/-- Evaluation formula for `frobeniusNormSq`. -/
@[simp]
theorem frobeniusNormSq_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = (Aᴴ * A).trace.re := by rfl

/-- The squared Frobenius norm is nonnegative. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Matrix.re_trace_conjTranspose_mul_self_nonneg A

/-- The squared Frobenius norm vanishes iff the matrix is zero. -/
theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = 0 ↔ A = 0 :=
  Matrix.re_trace_conjTranspose_mul_self_eq_zero_iff A

private lemma re_trace_conjTranspose_mul_comm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
  have h : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma frobeniusNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq (-A) = frobeniusNormSq A := by
  simp [frobeniusNormSq_apply]

private lemma frobeniusNormSq_add {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobeniusNormSq (A + B) =
      frobeniusNormSq A + 2 * (Aᴴ * B).trace.re + frobeniusNormSq B := by
  simp only [frobeniusNormSq_apply, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, Complex.add_re]
  rw [re_trace_conjTranspose_mul_comm A B]
  ring

private lemma frobeniusNormSq_sub {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobeniusNormSq (A - B) =
      frobeniusNormSq A - 2 * (Aᴴ * B).trace.re + frobeniusNormSq B := by
  have h := frobeniusNormSq_add A (-B)
  rw [sub_eq_add_neg, h, frobeniusNormSq_neg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  ring

private lemma frobeniusNormSq_real_smul {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (A : Matrix m n ℂ) : frobeniusNormSq ((r : ℂ) • A) = r ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq_apply, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

private lemma re_trace_conjTranspose_mul_real_smul {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (A B : Matrix m n ℂ) : (Aᴴ * ((r : ℂ) • B)).trace.re = r * (Aᴴ * B).trace.re := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- First-order proximal SCA surrogate `\widetilde{\overline{\Delta}}_k(F_k | V, \mu)` from
`\eqref{eq:sca-local-model}`. -/
def scaSurrogate {N_t_k d_k : ℕ} (c₀ : ℝ)
    (V_k G_k F_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (μ : ℝ) : ℝ :=
  c₀ + 2 * (G_kᴴ * (F_k - V_k)).trace.re - μ⁻¹ * frobeniusNormSq (F_k - V_k)

/-- Definitional equality for `scaSurrogate`. -/
theorem scaSurrogate_def {N_t_k d_k : ℕ} (c₀ : ℝ)
    (V_k G_k F_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (μ : ℝ) :
    scaSurrogate c₀ V_k G_k F_k μ =
      c₀ + 2 * (G_kᴴ * (F_k - V_k)).trace.re - μ⁻¹ * frobeniusNormSq (F_k - V_k) := by rfl

/-- Evaluation formula for `scaSurrogate`. -/
@[simp]
theorem scaSurrogate_apply {N_t_k d_k : ℕ} (c₀ : ℝ)
    (V_k G_k F_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (μ : ℝ) :
    scaSurrogate c₀ V_k G_k F_k μ =
      c₀ + 2 * (G_kᴴ * (F_k - V_k)).trace.re - μ⁻¹ * frobeniusNormSq (F_k - V_k) := by rfl

/-- Evaluating the SCA surrogate at the current iterate `F_k = V_k` recovers the constant `c₀`. -/
theorem scaSurrogate_self {N_t_k d_k : ℕ} (c₀ : ℝ)
    (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (μ : ℝ) :
    scaSurrogate c₀ V_k G_k V_k μ = c₀ := by
  simp [scaSurrogate_apply]

/-- Unconstrained gradient-ascent projection center `Z_k = V_k + μ G_k` from
`\eqref{eq:sca-projection-center}`. -/
def scaProjCenter {N_t_k d_k : ℕ} (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (μ : ℝ) :
    Matrix (Fin N_t_k) (Fin d_k) ℂ :=
  V_k + (μ : ℂ) • G_k

/-- Definitional equality for `scaProjCenter`. -/
theorem scaProjCenter_def {N_t_k d_k : ℕ} (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (μ : ℝ) :
    scaProjCenter V_k G_k μ = V_k + (μ : ℂ) • G_k := by rfl

/-- Entrywise evaluation of `scaProjCenter`. -/
@[simp]
theorem scaProjCenter_apply {N_t_k d_k : ℕ} (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (μ : ℝ)
    (i : Fin N_t_k) (j : Fin d_k) :
    scaProjCenter V_k G_k μ i j = V_k i j + (μ : ℂ) * G_k i j := by rfl

/-- Completing the square for the proximal SCA surrogate (`\eqref{eq:sca-local-model}`):
maximizing `scaSurrogate` over `F_k` is equivalent to minimizing `‖F_k - Z_k‖_F²`. -/
theorem scaSurrogate_eq_sq_dist {N_t_k d_k : ℕ} (c₀ : ℝ)
    (V_k G_k F_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) {μ : ℝ} (hμ : μ ≠ 0) :
    scaSurrogate c₀ V_k G_k F_k μ =
      c₀ + μ * frobeniusNormSq G_k - μ⁻¹ * frobeniusNormSq (F_k - scaProjCenter V_k G_k μ) := by
  have hsub : F_k - scaProjCenter V_k G_k μ = (F_k - V_k) - (μ : ℂ) • G_k := by
    rw [scaProjCenter_def, sub_add_eq_sub_sub]
  rw [scaSurrogate_apply, hsub, frobeniusNormSq_sub (F_k - V_k) ((μ : ℂ) • G_k),
    frobeniusNormSq_real_smul, re_trace_conjTranspose_mul_real_smul,
    re_trace_conjTranspose_mul_comm G_k (F_k - V_k)]
  field_simp [hμ]
  ring

/-! ### 2. Projection Family and Positivity -/

/-- Candidate KKT projection `Z_k (I + λ Σ^{(kk)})⁻¹` from `\eqref{eq:sca-projection-solution}`. -/
def scaProjCandidate {N_t_k d_k : ℕ}
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (lam : ℝ) :
    Matrix (Fin N_t_k) (Fin d_k) ℂ :=
  Z_k * (1 + (lam : ℂ) • Sigma_kk)⁻¹

/-- Definitional equality for `scaProjCandidate`. -/
theorem scaProjCandidate_def {N_t_k d_k : ℕ}
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (lam : ℝ) :
    scaProjCandidate Z_k Sigma_kk lam = Z_k * (1 + (lam : ℂ) • Sigma_kk)⁻¹ := by rfl

/-- Entrywise evaluation of `scaProjCandidate`. -/
@[simp]
theorem scaProjCandidate_apply {N_t_k d_k : ℕ}
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (lam : ℝ) (i : Fin N_t_k) (j : Fin d_k) :
    scaProjCandidate Z_k Sigma_kk lam i j = (Z_k * (1 + (lam : ℂ) • Sigma_kk)⁻¹) i j := by rfl

private lemma posSemidef_real_smul_cov {d_k : ℕ} {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ}
    (hS : Sigma_kk.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((lam : ℂ) • Sigma_kk).PosSemidef := by
  have h : (lam : ℂ) • Sigma_kk = lam • Sigma_kk := by ext i j; simp [Complex.real_smul]
  rw [h]; exact hS.smul hlam

/-- For positive semidefinite `Σ^{(kk)}` and `λ ≥ 0`, `I + λ Σ^{(kk)}` is positive definite. -/
theorem posDef_one_add_smul_cov {d_k : ℕ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + (lam : ℂ) • Sigma_kk).PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_real_smul_cov hS hlam)

/-- At multiplier `λ = 0`, the projection candidate reduces to the unconstrained center `Z_k`. -/
@[simp]
theorem scaProjCandidate_zero {N_t_k d_k : ℕ}
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) :
    scaProjCandidate Z_k Sigma_kk 0 = Z_k := by
  simp [scaProjCandidate_def]

/-- Right-multiplying `scaProjCandidate Z_k Sigma_kk lam` by `I + λ Σ^{(kk)}` recovers `Z_k`. -/
theorem scaProjCandidate_mul {N_t_k d_k : ℕ}
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    scaProjCandidate Z_k Sigma_kk lam * (1 + (lam : ℂ) • Sigma_kk) = Z_k := by
  have hdet : IsUnit (1 + (lam : ℂ) • Sigma_kk).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_smul_cov hS hlam).isUnit
  rw [scaProjCandidate_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-! ### 3. Lemma 1 (`lem: opt solution SCA`) — KKT Optimality and Multiplier Existence -/

private lemma deviceAvgPower_add {N_t_k d_k : ℕ}
    (A B : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.IsHermitian) :
    deviceAvgPower (A + B) Sigma_kk =
      deviceAvgPower A Sigma_kk + 2 * (Bᴴ * (A * Sigma_kk)).trace.re +
        deviceAvgPower B Sigma_kk := by
  have hcross : (B * Sigma_kk * Aᴴ).trace.re = (A * Sigma_kk * Bᴴ).trace.re := by
    have hconj : (B * Sigma_kk * Aᴴ).trace = star (A * Sigma_kk * Bᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hS.eq, Matrix.mul_assoc]
    rw [hconj, Complex.star_def, Complex.conj_re]
  have hcyc : (Bᴴ * (A * Sigma_kk)).trace = (A * Sigma_kk * Bᴴ).trace :=
    Matrix.trace_mul_comm Bᴴ (A * Sigma_kk)
  simp only [deviceAvgPower_apply, Matrix.add_mul, Matrix.conjTranspose_add, Matrix.mul_add,
    Matrix.trace_add, Complex.add_re]
  rw [hcross, hcyc]
  ring

/-- **Strong KKT Pythagorean inequality for Lemma 1 (`lem: opt solution SCA`)**:
for any `λ ≥ 0` whose candidate `F_star = Z_k (I + λ Σ^{(kk)})⁻¹` satisfies complementary slackness
`\eqref{eq:sca-projection-complementary}`, every feasible precoder `F` satisfies
`‖F - F_star‖_F² + ‖F_star - Z_k‖_F² ≤ ‖F - Z_k‖_F²`. -/
theorem frobeniusNormSq_sub_proj_le_of_kkt {N_t_k d_k : ℕ} {P_k : ℝ}
    {Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcomp : lam * (deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk -
      (N_t_k : ℝ) * P_k) = 0)
    {F : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    (hF : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F) :
    frobeniusNormSq (F - scaProjCandidate Z_k Sigma_kk lam) +
      frobeniusNormSq (scaProjCandidate Z_k Sigma_kk lam - Z_k) ≤
      frobeniusNormSq (F - Z_k) := by
  set F_star := scaProjCandidate Z_k Sigma_kk lam
  set D := F - F_star
  have hmul : F_star + (lam : ℂ) • (F_star * Sigma_kk) = Z_k := by
    simpa [F_star, Matrix.mul_add, Matrix.mul_smul] using scaProjCandidate_mul Z_k hS hlam
  have hdiff : F_star - Z_k = -((lam : ℂ) • (F_star * Sigma_kk)) := by rw [← hmul]; abel
  have hsplit : F - Z_k = D + (F_star - Z_k) := by simp [D]
  have hpow : deviceAvgPower F Sigma_kk =
      deviceAvgPower F_star Sigma_kk + 2 * (Dᴴ * (F_star * Sigma_kk)).trace.re +
        deviceAvgPower D Sigma_kk := by
    have hF_eq : F = F_star + D := by simp [D]
    conv_lhs => rw [hF_eq]
    exact deviceAvgPower_add F_star D hS.isHermitian
  have hinner : 2 * (Dᴴ * (F_star - Z_k)).trace.re =
      lam * (deviceAvgPower F_star Sigma_kk - (N_t_k : ℝ) * P_k) +
        lam * ((N_t_k : ℝ) * P_k - deviceAvgPower F Sigma_kk) +
        lam * deviceAvgPower D Sigma_kk := by
    rw [hdiff, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re,
      re_trace_conjTranspose_mul_real_smul, hpow]
    ring
  rw [isFeasibleBlockPrecoder_def] at hF
  have hterm2 : 0 ≤ lam * ((N_t_k : ℝ) * P_k - deviceAvgPower F Sigma_kk) :=
    mul_nonneg hlam (sub_nonneg.mpr hF)
  have hterm3 : 0 ≤ lam * deviceAvgPower D Sigma_kk :=
    mul_nonneg hlam (deviceAvgPower_nonneg D hS)
  rw [hsplit, frobeniusNormSq_add]
  linarith

/-- Projection distance optimality from the KKT conditions of Lemma 1. -/
theorem frobeniusNormSq_sub_proj_min_of_kkt {N_t_k d_k : ℕ} {P_k : ℝ}
    {Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcomp : lam * (deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk -
      (N_t_k : ℝ) * P_k) = 0)
    {F : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    (hF : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F) :
    frobeniusNormSq (scaProjCandidate Z_k Sigma_kk lam - Z_k) ≤ frobeniusNormSq (F - Z_k) := by
  have h := frobeniusNormSq_sub_proj_le_of_kkt hS hlam hcomp hF
  linarith [frobeniusNormSq_nonneg (F - scaProjCandidate Z_k Sigma_kk lam)]

/-- Strict uniqueness of the KKT projection minimizer among feasible precoders. -/
theorem frobeniusNormSq_sub_proj_eq_iff_of_kkt {N_t_k d_k : ℕ} {P_k : ℝ}
    {Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcomp : lam * (deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk -
      (N_t_k : ℝ) * P_k) = 0)
    {F : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    (hF : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F) :
    frobeniusNormSq (F - Z_k) = frobeniusNormSq (scaProjCandidate Z_k Sigma_kk lam - Z_k) ↔
      F = scaProjCandidate Z_k Sigma_kk lam := by
  constructor
  · intro heq
    have hle := frobeniusNormSq_sub_proj_le_of_kkt hS hlam hcomp hF
    have h0 : frobeniusNormSq (F - scaProjCandidate Z_k Sigma_kk lam) = 0 :=
      le_antisymm (by linarith) (frobeniusNormSq_nonneg _)
    exact sub_eq_zero.mp ((frobeniusNormSq_eq_zero_iff _).mp h0)
  · rintro rfl; rfl

/-- **SCA surrogate optimality from KKT conditions (Lemma 1)**:
for `μ > 0` and a KKT multiplier `λ ≥ 0`, `F_star = scaProjCandidate (scaProjCenter V_k G_k μ) ...`
maximizes `scaSurrogate c₀ V_k G_k · μ` over all feasible precoders, with equality iff
`F = F_star`. -/
theorem scaSurrogate_le_of_kkt {N_t_k d_k : ℕ} {P_k : ℝ} (c₀ : ℝ)
    {V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hcomp : lam * (deviceAvgPower
      (scaProjCandidate (scaProjCenter V_k G_k μ) Sigma_kk lam) Sigma_kk -
      (N_t_k : ℝ) * P_k) = 0)
    {F : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    (hF : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F) :
    scaSurrogate c₀ V_k G_k F μ ≤
        scaSurrogate c₀ V_k G_k (scaProjCandidate (scaProjCenter V_k G_k μ) Sigma_kk lam) μ ∧
      (scaSurrogate c₀ V_k G_k F μ =
          scaSurrogate c₀ V_k G_k (scaProjCandidate (scaProjCenter V_k G_k μ) Sigma_kk lam) μ ↔
        F = scaProjCandidate (scaProjCenter V_k G_k μ) Sigma_kk lam) := by
  set Z_k := scaProjCenter V_k G_k μ
  set F_star := scaProjCandidate Z_k Sigma_kk lam
  have hμ_inv : 0 < μ⁻¹ := inv_pos.mpr hμ
  rw [scaSurrogate_eq_sq_dist c₀ V_k G_k F hμ.ne',
    scaSurrogate_eq_sq_dist c₀ V_k G_k F_star hμ.ne']
  constructor
  · have hmin := frobeniusNormSq_sub_proj_min_of_kkt hS hlam hcomp hF
    nlinarith
  · constructor
    · intro heq
      have hdist : frobeniusNormSq (F - Z_k) = frobeniusNormSq (F_star - Z_k) :=
        mul_left_cancel₀ hμ_inv.ne' (by linarith)
      exact (frobeniusNormSq_sub_proj_eq_iff_of_kkt hS hlam hcomp hF).mp hdist
    · rintro rfl; rfl

private lemma deviceAvgPower_scaProjCandidate_eq_sum {N_t_k d_k : ℕ}
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let hH := hS.isHermitian
    let U : Matrix (Fin d_k) (Fin d_k) ℂ := hH.eigenvectorUnitary.1
    let W : Matrix (Fin N_t_k) (Fin d_k) ℂ := Z_k * U
    deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk =
      ∑ i : Fin d_k, (∑ r : Fin N_t_k, ‖W r i‖ ^ 2) *
        (hH.eigenvalues i / (1 + lam * hH.eigenvalues i) ^ 2) := by
  intro hH U W
  set d : Fin d_k → ℝ := hH.eigenvalues
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hS.eigenvalues_nonneg i
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hmul_U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hspec : Sigma_kk = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  set D_lam : Matrix (Fin d_k) (Fin d_k) ℂ :=
    Matrix.diagonal (fun i ↦ ((1 + lam * d i : ℝ) : ℂ))
  set D_inv : Matrix (Fin d_k) (Fin d_k) ℂ :=
    Matrix.diagonal (fun i ↦ (((1 + lam * d i)⁻¹ : ℝ) : ℂ))
  have hone_add : 1 + (lam : ℂ) • Sigma_kk = U * D_lam * Uᴴ := by
    calc 1 + (lam : ℂ) • Sigma_kk
        = U * 1 * Uᴴ + (lam : ℂ) • (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) := by
            rw [Matrix.mul_one, hU_mul, hspec]
      _ = U * (1 + (lam : ℂ) • Matrix.diagonal (fun i ↦ (d i : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * D_lam * Uᴴ := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [D_lam, hij]
  have hD_mul : D_inv * D_lam = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : (0 : ℝ) < 1 + lam * d i := by nlinarith [hd_nonneg i]
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
      exact_mod_cast inv_mul_cancel₀ hpos.ne'
    · simp [hij]
  have hinv_eq : (1 + (lam : ℂ) • Sigma_kk)⁻¹ = U * D_inv * Uᴴ := by
    apply Matrix.inv_eq_left_inv
    calc (U * D_inv * Uᴴ) * (1 + (lam : ℂ) • Sigma_kk)
        = (U * D_inv * Uᴴ) * (U * D_lam * Uᴴ) := by rw [hone_add]
      _ = U * (D_inv * (Uᴴ * U) * D_lam) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D_inv * D_lam) * Uᴴ := by rw [hmul_U, Matrix.mul_one]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hU_mul]
  have hD_inv_H : D_invᴴ = D_inv := by
    ext i j
    by_cases hij : i = j <;> simp [D_inv, Matrix.conjTranspose_apply, hij, eq_comm]
  have hprod : scaProjCandidate Z_k Sigma_kk lam * Sigma_kk *
      (scaProjCandidate Z_k Sigma_kk lam)ᴴ =
      W * Matrix.diagonal (fun i ↦ ((d i / (1 + lam * d i) ^ 2 : ℝ) : ℂ)) * Wᴴ := by
    have hF : scaProjCandidate Z_k Sigma_kk lam = W * D_inv * Uᴴ := by
      rw [scaProjCandidate_def, hinv_eq]; simp only [W, Matrix.mul_assoc]
    have hFH : (scaProjCandidate Z_k Sigma_kk lam)ᴴ = U * D_inv * Wᴴ := by
      rw [hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD_inv_H, Matrix.mul_assoc]
    calc scaProjCandidate Z_k Sigma_kk lam * Sigma_kk * (scaProjCandidate Z_k Sigma_kk lam)ᴴ
        = (W * D_inv * Uᴴ) * (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) *
            (U * D_inv * Wᴴ) := by rw [hFH, hF, hspec]
      _ = W * (D_inv * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
            (Uᴴ * U) * D_inv) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (D_inv * Matrix.diagonal (fun i ↦ (d i : ℂ)) * D_inv) * Wᴴ := by
            rw [hmul_U, Matrix.mul_one, Matrix.mul_one]
      _ = W * Matrix.diagonal (fun i ↦ ((d i / (1 + lam * d i) ^ 2 : ℝ) : ℂ)) * Wᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
              congr 1; rw [div_eq_mul_inv, ← inv_pow]; ring
            · simp [hij]
  rw [deviceAvgPower_apply, hprod, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum]
  calc ∑ r : Fin N_t_k,
        ((W * Matrix.diagonal (fun i ↦ ((d i / (1 + lam * d i) ^ 2 : ℝ) : ℂ)) * Wᴴ) r r).re
      = ∑ r : Fin N_t_k, ∑ i : Fin d_k, ‖W r i‖ ^ 2 * (d i / (1 + lam * d i) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
          have hmul_c : W r i * ((d i / (1 + lam * d i) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (W r i) =
              ((d i / (1 + lam * d i) ^ 2 : ℝ) : ℂ) * (W r i * starRingEnd ℂ (W r i)) := by ring
          rw [hmul_c, Complex.re_ofReal_mul, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq, mul_comm]
    _ = ∑ i : Fin d_k, (∑ r : Fin N_t_k, ‖W r i‖ ^ 2) * (d i / (1 + lam * d i) ^ 2) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm

private lemma spectralPowerSum_strictAntiOn {d_k : ℕ} (w d : Fin d_k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i) (hpos : ∃ i₀, 0 < w i₀ * d i₀) :
    StrictAntiOn (fun lam : ℝ ↦ ∑ i : Fin d_k, w i * (d i / (1 + lam * d i) ^ 2)) (Set.Ici 0) := by
  intro a ha b hb hab
  obtain ⟨i₀, hi₀⟩ := hpos
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin d_k)),
      w i * (d i / (1 + b * d i) ^ 2) ≤ w i * (d i / (1 + a * d i) ^ 2) := fun i _ ↦ by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have ha_pos : 0 < 1 + a * d i := by nlinarith [Set.mem_Ici.mp ha, hd i]
    have hba : 1 + a * d i ≤ 1 + b * d i := by nlinarith [hd i]
    exact div_le_div_of_nonneg_left (hd i) (sq_pos_of_pos ha_pos)
      (pow_le_pow_left₀ ha_pos.le hba 2)
  have hlt : w i₀ * (d i₀ / (1 + b * d i₀) ^ 2) < w i₀ * (d i₀ / (1 + a * d i₀) ^ 2) := by
    have hwi₀ : 0 < w i₀ := lt_of_le_of_ne (hw i₀) fun h ↦ by
      rw [← h, zero_mul] at hi₀; exact lt_irrefl _ hi₀
    have hdi₀ : 0 < d i₀ := lt_of_le_of_ne (hd i₀) fun h ↦ by
      rw [← h, mul_zero] at hi₀; exact lt_irrefl _ hi₀
    apply mul_lt_mul_of_pos_left _ hwi₀
    have ha_pos : 0 < 1 + a * d i₀ := by nlinarith [Set.mem_Ici.mp ha]
    have hba : 1 + a * d i₀ < 1 + b * d i₀ := by nlinarith
    exact div_lt_div_of_pos_left hdi₀ (sq_pos_of_pos ha_pos)
      (pow_lt_pow_left₀ hba ha_pos.le (by norm_num))
  exact Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩

private lemma spectralPowerSum_continuousOn {d_k : ℕ} (w d : Fin d_k → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ContinuousOn (fun lam : ℝ ↦ ∑ i : Fin d_k, w i * (d i / (1 + lam * d i) ^ 2)) (Set.Ici 0) := by
  have hterm : ∀ i : Fin d_k, ContinuousOn (fun lam : ℝ ↦ w i * (d i / (1 + lam * d i) ^ 2))
      (Set.Ici 0) := fun i ↦ by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.div continuousOn_const ?_ fun lam hlam ↦ ?_
    · exact ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 2)
    · have hpos : 0 < 1 + lam * d i := by nlinarith [Set.mem_Ici.mp hlam, hd i]
      exact (sq_pos_of_pos hpos).ne'
  have hfin : ∀ t : Finset (Fin d_k),
      ContinuousOn (fun lam : ℝ ↦ ∑ i ∈ t, w i * (d i / (1 + lam * d i) ^ 2)) (Set.Ici 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      have heq : (fun lam : ℝ ↦ ∑ i ∈ insert a s, w i * (d i / (1 + lam * d i) ^ 2)) =
          (fun lam : ℝ ↦ w a * (d a / (1 + lam * d a) ^ 2)) +
            fun lam : ℝ ↦ ∑ i ∈ s, w i * (d i / (1 + lam * d i) ^ 2) :=
        funext fun lam ↦ Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  exact hfin Finset.univ

private lemma spectralPowerSum_le_div {d_k : ℕ} (w d : Fin d_k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i) {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : Fin d_k, w i * (d i / (1 + lam * d i) ^ 2) ≤ (∑ i : Fin d_k, w i) / lam := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : 0 < (1 + lam * d i) ^ 2 := sq_pos_of_pos (by nlinarith [hd i])
  have hle : d i / (1 + lam * d i) ^ 2 ≤ 1 / lam := by
    rw [div_le_div_iff₀ h1 hlam]; nlinarith [hd i, sq_nonneg (lam * d i)]
  exact (mul_le_mul_of_nonneg_left hle (hw i)).trans_eq (by ring)

/-- **Existence and uniqueness of the KKT Lagrange multiplier (Lemma 1,
`lem: opt solution SCA`)**:
for positive semidefinite `Σ^{(kk)}`, `N_{t,k} > 0`, and `P_k > 0`, there exists a unique
`λ ≥ 0` such that `F_star = Z_k (I + λ Σ^{(kk)})⁻¹` is feasible and satisfies the complementary
slackness condition `\eqref{eq:sca-projection-complementary}`. -/
theorem existsUnique_sca_multiplier {N_t_k d_k : ℕ} (P_k : ℝ)
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef)
    (hN : 0 < N_t_k) (hP : 0 < P_k) :
    ∃! lam : ℝ, 0 ≤ lam ∧
      IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk (scaProjCandidate Z_k Sigma_kk lam) ∧
      lam * (deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk -
        (N_t_k : ℝ) * P_k) = 0 := by
  set hH := hS.isHermitian
  set U : Matrix (Fin d_k) (Fin d_k) ℂ := hH.eigenvectorUnitary.1
  set W : Matrix (Fin N_t_k) (Fin d_k) ℂ := Z_k * U
  set w : Fin d_k → ℝ := fun i ↦ ∑ r : Fin N_t_k, ‖W r i‖ ^ 2
  set d : Fin d_k → ℝ := hH.eigenvalues
  set g : ℝ → ℝ := fun lam ↦ ∑ i : Fin d_k, w i * (d i / (1 + lam * d i) ^ 2)
  have hw : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hd : ∀ i, 0 ≤ d i := fun i ↦ hS.eigenvalues_nonneg i
  have hNP : 0 < (N_t_k : ℝ) * P_k := mul_pos (Nat.cast_pos.mpr hN) hP
  have hg_eq : ∀ lam, 0 ≤ lam →
      deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk = g lam :=
    fun lam hlam ↦ deviceAvgPower_scaProjCandidate_eq_sum Z_k hS hlam
  have hg0 : g 0 = deviceAvgPower Z_k Sigma_kk := by
    rw [← hg_eq 0 le_rfl, scaProjCandidate_zero]
  have exists_pos_term : ∀ lam, 0 ≤ lam → 0 < g lam → ∃ i₀, 0 < w i₀ * d i₀ := by
    intro lam hlam hpos
    by_contra hnone
    push Not at hnone
    have hle0 : g lam ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      have hwd : w i * d i = 0 := le_antisymm (hnone i) (mul_nonneg (hw i) (hd i))
      have : w i * (d i / (1 + lam * d i) ^ 2) = (w i * d i) / (1 + lam * d i) ^ 2 := by ring
      rw [this, hwd, zero_div]
    linarith
  by_cases hfeasZ : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk Z_k
  · refine ⟨0, ⟨le_rfl, by simpa using hfeasZ, by ring⟩, ?_⟩
    rintro lam ⟨hlam, _, hcomp⟩
    by_contra hne
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hne)
    have hact : g lam = (N_t_k : ℝ) * P_k := by
      have hzero := (mul_eq_zero.mp hcomp).resolve_left hlam_pos.ne'
      linarith [hg_eq lam hlam]
    have hstrict := spectralPowerSum_strictAntiOn w d hw hd
      (exists_pos_term lam hlam (by linarith))
    have hlt : g lam < g 0 := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlam) hlam_pos
    have hZ_le : g 0 ≤ (N_t_k : ℝ) * P_k := by
      rw [hg0]; rw [isFeasibleBlockPrecoder_def] at hfeasZ; exact hfeasZ
    linarith
  · have hZ_gt : (N_t_k : ℝ) * P_k < g 0 := by
      rw [hg0]; rw [isFeasibleBlockPrecoder_def] at hfeasZ; exact lt_of_not_ge hfeasZ
    have hstrict := spectralPowerSum_strictAntiOn w d hw hd
      (exists_pos_term 0 le_rfl (lt_trans hNP hZ_gt))
    set Wsum : ℝ := ∑ i : Fin d_k, w i
    have hWsum : 0 ≤ Wsum := Finset.sum_nonneg fun i _ ↦ hw i
    set lam_hi : ℝ := (Wsum + 1) / ((N_t_k : ℝ) * P_k)
    have hlam_hi_pos : 0 < lam_hi := div_pos (by linarith) hNP
    have hg_hi : g lam_hi ≤ (N_t_k : ℝ) * P_k := by
      have h1 := spectralPowerSum_le_div w d hw hd hlam_hi_pos
      have h2 : Wsum / lam_hi ≤ (N_t_k : ℝ) * P_k := by
        rw [div_le_iff₀ hlam_hi_pos]
        have hmul : (N_t_k : ℝ) * P_k * lam_hi = Wsum + 1 := by
          dsimp [lam_hi]; field_simp [hNP.ne']
        linarith
      exact h1.trans h2
    have hcont : ContinuousOn g (Set.Icc 0 lam_hi) :=
      (spectralPowerSum_continuousOn w d hd).mono (fun x hx ↦ Set.mem_Ici.mpr hx.1)
    obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
      intermediate_value_Icc' hlam_hi_pos.le hcont ⟨hg_hi, hZ_gt.le⟩
    refine ⟨lam, ⟨hlam_mem.1, ?_, ?_⟩, ?_⟩
    · rw [isFeasibleBlockPrecoder_def, hg_eq lam hlam_mem.1, hlam_eq]
    · rw [hg_eq lam hlam_mem.1, hlam_eq, sub_self, mul_zero]
    · rintro lam' ⟨hlam', hfeas', hcomp'⟩
      have hlam'_ne : lam' ≠ 0 := by
        rintro rfl; rw [scaProjCandidate_zero] at hfeas'; exact hfeasZ hfeas'
      have hact' : g lam' = (N_t_k : ℝ) * P_k := by
        have hzero := (mul_eq_zero.mp hcomp').resolve_left hlam'_ne
        linarith [hg_eq lam' hlam']
      exact hstrict.injOn (Set.mem_Ici.mpr hlam') (Set.mem_Ici.mpr hlam_mem.1)
        (hact'.trans hlam_eq.symm)

/-- The unique optimal KKT Lagrange multiplier `λ_k ≥ 0` of Lemma 1 (`lem: opt solution SCA`). -/
def scaOptimalMultiplier {N_t_k d_k : ℕ} (P_k : ℝ)
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k) : ℝ :=
  Classical.choose (existsUnique_sca_multiplier P_k Z_k hS hN hP).exists

/-- Nonnegativity, feasibility, and complementary slackness for `scaOptimalMultiplier`. -/
theorem scaOptimalMultiplier_spec {N_t_k d_k : ℕ} (P_k : ℝ)
    (Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ}
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k) :
    let lam := scaOptimalMultiplier P_k Z_k Sigma_kk hS hN hP
    0 ≤ lam ∧
      IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk (scaProjCandidate Z_k Sigma_kk lam) ∧
      lam * (deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk -
        (N_t_k : ℝ) * P_k) = 0 :=
  Classical.choose_spec (existsUnique_sca_multiplier P_k Z_k hS hN hP).exists

/-- If `Z_k` is already feasible, then the unique KKT multiplier is `λ_k = 0`. -/
theorem scaOptimalMultiplier_eq_zero_of_feasible {N_t_k d_k : ℕ} (P_k : ℝ)
    {Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ}
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k)
    (hZ : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk Z_k) :
    scaOptimalMultiplier P_k Z_k Sigma_kk hS hN hP = 0 :=
  (existsUnique_sca_multiplier P_k Z_k hS hN hP).unique
    (scaOptimalMultiplier_spec P_k Z_k hS hN hP) ⟨le_rfl, by simpa using hZ, by ring⟩

/-- If `Z_k` is infeasible, then `λ_k > 0` and the power constraint is active
(`\eqref{eq:sca-projection-active}`). -/
theorem scaOptimalMultiplier_pos_and_active_of_not_feasible {N_t_k d_k : ℕ} (P_k : ℝ)
    {Z_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ}
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k)
    (hZ : ¬ IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk Z_k) :
    let lam := scaOptimalMultiplier P_k Z_k Sigma_kk hS hN hP
    0 < lam ∧ deviceAvgPower (scaProjCandidate Z_k Sigma_kk lam) Sigma_kk = (N_t_k : ℝ) * P_k := by
  obtain ⟨hlam, hfeas, hcomp⟩ := scaOptimalMultiplier_spec P_k Z_k hS hN hP
  have hne : scaOptimalMultiplier P_k Z_k Sigma_kk hS hN hP ≠ 0 := by
    intro h0; rw [h0, scaProjCandidate_zero] at hfeas; exact hZ hfeas
  exact ⟨lt_of_le_of_ne hlam (Ne.symm hne),
    sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_left hne)⟩

/-- Optimal block precoder update `F_k⋆` solving `\eqref{eq: local update Vk}` via Lemma 1. -/
def scaBlockUpdate {N_t_k d_k : ℕ} (P_k : ℝ)
    (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (μ : ℝ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k) :
    Matrix (Fin N_t_k) (Fin d_k) ℂ :=
  scaProjCandidate (scaProjCenter V_k G_k μ) Sigma_kk
    (scaOptimalMultiplier P_k (scaProjCenter V_k G_k μ) Sigma_kk hS hN hP)

/-- Definitional equality for `scaBlockUpdate`. -/
theorem scaBlockUpdate_def {N_t_k d_k : ℕ} (P_k : ℝ)
    (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (μ : ℝ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k) :
    scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP =
      scaProjCandidate (scaProjCenter V_k G_k μ) Sigma_kk
        (scaOptimalMultiplier P_k (scaProjCenter V_k G_k μ) Sigma_kk hS hN hP) := by rfl

/-- `scaBlockUpdate` is always block-feasible. -/
theorem scaBlockUpdate_feasible {N_t_k d_k : ℕ} (P_k : ℝ)
    (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (μ : ℝ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k) :
    IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk
      (scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP) :=
  (scaOptimalMultiplier_spec P_k (scaProjCenter V_k G_k μ) hS hN hP).2.1

/-- `scaBlockUpdate` satisfies the KKT stationarity and complementary slackness conditions of
Lemma 1 (`\eqref{eq:sca-projection-solution}`–`\eqref{eq:sca-projection-complementary}`). -/
theorem scaBlockUpdate_kkt {N_t_k d_k : ℕ} (P_k : ℝ)
    (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (μ : ℝ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k) :
    let lam := scaOptimalMultiplier P_k (scaProjCenter V_k G_k μ) Sigma_kk hS hN hP
    let F_star := scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP
    0 ≤ lam ∧
      F_star * (1 + (lam : ℂ) • Sigma_kk) = scaProjCenter V_k G_k μ ∧
      IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F_star ∧
      lam * (deviceAvgPower F_star Sigma_kk - (N_t_k : ℝ) * P_k) = 0 := by
  obtain ⟨hlam, hfeas, hcomp⟩ := scaOptimalMultiplier_spec P_k (scaProjCenter V_k G_k μ) hS hN hP
  exact ⟨hlam, scaProjCandidate_mul _ hS hlam, hfeas, hcomp⟩

/-- `scaBlockUpdate` maximizes the proximal SCA surrogate over all feasible block precoders. -/
theorem scaBlockUpdate_isMax {N_t_k d_k : ℕ} (P_k c₀ : ℝ)
    (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k)
    {F : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    (hF : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F) :
    scaSurrogate c₀ V_k G_k F μ ≤
      scaSurrogate c₀ V_k G_k (scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP) μ := by
  obtain ⟨hlam, _, hcomp⟩ := scaOptimalMultiplier_spec P_k (scaProjCenter V_k G_k μ) hS hN hP
  exact (scaSurrogate_le_of_kkt c₀ hS hμ hlam hcomp hF).1

/-- `scaBlockUpdate` is the unique maximizer of the proximal SCA surrogate over feasible block
precoders. -/
theorem scaBlockUpdate_unique {N_t_k d_k : ℕ} (P_k c₀ : ℝ)
    (V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k)
    {F : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    (hF : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F)
    (hmax : ∀ F', IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F' →
      scaSurrogate c₀ V_k G_k F' μ ≤ scaSurrogate c₀ V_k G_k F μ) :
    F = scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP := by
  obtain ⟨hlam, hfeas_star, hcomp⟩ :=
    scaOptimalMultiplier_spec P_k (scaProjCenter V_k G_k μ) hS hN hP
  have ⟨hle, hiff⟩ := scaSurrogate_le_of_kkt c₀ hS hμ hlam hcomp hF
  exact hiff.mp (le_antisymm hle (hmax _ hfeas_star))

/-- **First-order ascent inequality for the SCA block update**:
at a feasible point `V_k` with `μ > 0`, the directional derivative along `F_star - V_k` satisfies
`2 Re Tr(G_kᴴ (F_star - V_k)) ≥ μ⁻¹ ‖F_star - V_k‖_F² ≥ 0`. -/
theorem scaBlockUpdate_ascent_ineq {N_t_k d_k : ℕ} (P_k : ℝ)
    {V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k)
    (hV : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk V_k) :
    let F_star := scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP
    0 ≤ μ⁻¹ * frobeniusNormSq (F_star - V_k) ∧
      μ⁻¹ * frobeniusNormSq (F_star - V_k) ≤ 2 * (G_kᴴ * (F_star - V_k)).trace.re := by
  set F_star := scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP
  have hmax := scaBlockUpdate_isMax P_k 0 V_k G_k hμ hS hN hP hV
  rw [scaSurrogate_self, scaSurrogate_apply, zero_add] at hmax
  exact ⟨mul_nonneg (inv_nonneg.mpr hμ.le) (frobeniusNormSq_nonneg _), by linarith⟩

/-- **Stationarity characterization of fixed points of the SCA block update**:
at a feasible point `V_k` with `μ > 0`, `scaBlockUpdate ... = V_k` iff `V_k` satisfies the
first-order optimality condition `Re Tr(G_kᴴ (F - V_k)) ≤ 0` for all feasible `F`. -/
theorem scaBlockUpdate_eq_self_iff_stationary {N_t_k d_k : ℕ} (P_k : ℝ)
    {V_k G_k : Matrix (Fin N_t_k) (Fin d_k) ℂ}
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t_k) (hP : 0 < P_k)
    (hV : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk V_k) :
    scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP = V_k ↔
      ∀ F, IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk F →
        (G_kᴴ * (F - V_k)).trace.re ≤ 0 := by
  set Z_k := scaProjCenter V_k G_k μ
  set F_star := scaBlockUpdate P_k V_k G_k Sigma_kk μ hS hN hP
  constructor
  · intro hfix F hF
    obtain ⟨hlam, _, hcomp⟩ := scaOptimalMultiplier_spec P_k Z_k hS hN hP
    have hpyth := frobeniusNormSq_sub_proj_le_of_kkt hS hlam hcomp hF
    change frobeniusNormSq (F - F_star) + frobeniusNormSq (F_star - Z_k) ≤
      frobeniusNormSq (F - Z_k) at hpyth
    rw [hfix] at hpyth
    have hVZ : V_k - Z_k = -((μ : ℂ) • G_k) := by simp [Z_k, scaProjCenter_def]
    have hFZ : F - Z_k = (F - V_k) - (μ : ℂ) • G_k := by
      dsimp only [Z_k]; rw [scaProjCenter_def, sub_add_eq_sub_sub]
    rw [hVZ, hFZ, frobeniusNormSq_neg, frobeniusNormSq_sub (F - V_k) ((μ : ℂ) • G_k),
      frobeniusNormSq_real_smul, re_trace_conjTranspose_mul_real_smul,
      re_trace_conjTranspose_mul_comm G_k (F - V_k)] at hpyth
    nlinarith
  · intro hstat
    have hdir := hstat F_star (scaBlockUpdate_feasible P_k V_k G_k μ hS hN hP)
    have ⟨_, hasc⟩ := scaBlockUpdate_ascent_ineq P_k (G_k := G_k) hμ hS hN hP hV
    have hfn : frobeniusNormSq (F_star - V_k) = 0 := by
      have hge := frobeniusNormSq_nonneg (F_star - V_k)
      have hinv : 0 < μ⁻¹ := inv_pos.mpr hμ
      nlinarith
    exact sub_eq_zero.mp ((frobeniusNormSq_eq_zero_iff _).mp hfn)

/-! ### 4. Block Replacement, Backtracking Line Search, and Algorithm 2 -/

/-- Replace only block `k` of a multi-device precoder tuple `V` with `F_k`. -/
def replaceBlockPrecoder {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (k : Fin K)
    (F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ :=
  Function.update V k F_k

/-- Definitional equality for `replaceBlockPrecoder`. -/
theorem replaceBlockPrecoder_def {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (k : Fin K)
    (F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    replaceBlockPrecoder V k F_k = Function.update V k F_k := by rfl

/-- Evaluating `replaceBlockPrecoder` at the updated block `k` returns `F_k`. -/
@[simp]
theorem replaceBlockPrecoder_same {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (k : Fin K)
    (F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    replaceBlockPrecoder V k F_k k = F_k := by
  simp [replaceBlockPrecoder_def]

/-- Evaluating `replaceBlockPrecoder` at any other block `l ≠ k` returns `V l`. -/
@[simp]
theorem replaceBlockPrecoder_ne {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) {k l : Fin K} (h : l ≠ k)
    (F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    replaceBlockPrecoder V k F_k l = V l := by
  simp [replaceBlockPrecoder_def, h]

/-- Replacing block `k` of a feasible precoder with a block-feasible precoder preserves joint
feasibility. -/
theorem replaceBlockPrecoder_isFeasiblePrecoder {K : ℕ} {N_t d : Fin K → ℕ}
    {P : Fin K → ℝ} {SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ}
    {V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hV : IsFeasiblePrecoder N_t P SigmaTot V) (k : Fin K)
    {F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hF : IsFeasibleBlockPrecoder (N_t k) (P k) (blockDiagFeatCov SigmaTot k) F_k) :
    IsFeasiblePrecoder N_t P SigmaTot (replaceBlockPrecoder V k F_k) := by
  rw [isFeasiblePrecoder_def] at hV ⊢
  intro l
  by_cases hlk : l = k
  · subst hlk; simpa using hF
  · simpa [hlk] using hV l

/-- Backtracking line-search acceptance condition `\eqref{eq:line-search-condition}`:
`obj (V_+) ≥ obj V + (c_ls / μ) ‖F_k - V_k‖_F²`. -/
def lineSearchHolds {K : ℕ} {N_t d : Fin K → ℕ}
    (obj : (∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) → ℝ)
    (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (k : Fin K)
    (F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (μ c_ls : ℝ) : Prop :=
  obj V + (c_ls / μ) * frobeniusNormSq (F_k - V k) ≤ obj (replaceBlockPrecoder V k F_k)

/-- Definitional equality for `lineSearchHolds`. -/
theorem lineSearchHolds_def {K : ℕ} {N_t d : Fin K → ℕ}
    (obj : (∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) → ℝ)
    (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (k : Fin K)
    (F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (μ c_ls : ℝ) :
    lineSearchHolds obj V k F_k μ c_ls =
      (obj V + (c_ls / μ) * frobeniusNormSq (F_k - V k) ≤
        obj (replaceBlockPrecoder V k F_k)) := by rfl

/-- Characterization of `lineSearchHolds`. -/
@[simp]
theorem lineSearchHolds_iff {K : ℕ} {N_t d : Fin K → ℕ}
    (obj : (∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) → ℝ)
    (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (k : Fin K)
    (F_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (μ c_ls : ℝ) :
    lineSearchHolds obj V k F_k μ c_ls ↔
      obj V + (c_ls / μ) * frobeniusNormSq (F_k - V k) ≤
        obj (replaceBlockPrecoder V k F_k) := by rfl

/-- Sufficient decrease for `L`-smooth block objectives: if `obj` satisfies the quadratic lower
bound with Lipschitz constant `L > 0` along block `k`, then for every stepsize
`0 < μ ≤ 2 * (1 - c_ls) / L`, the SCA update `F_star = scaBlockUpdate ...` satisfies
`lineSearchHolds obj V k F_star μ c_ls`. -/
theorem lineSearchHolds_of_lSmooth {K : ℕ} {N_t d : Fin K → ℕ}
    {obj : (∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) → ℝ}
    {V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ} (k : Fin K)
    {P_k : ℝ} {Sigma_kk : Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hS : Sigma_kk.PosSemidef) (hN : 0 < N_t k) (hP : 0 < P_k)
    (hV : IsFeasibleBlockPrecoder (N_t k) P_k Sigma_kk (V k))
    {G_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ} {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ F, IsFeasibleBlockPrecoder (N_t k) P_k Sigma_kk F →
      obj V + 2 * (G_kᴴ * (F - V k)).trace.re - (L / 2) * frobeniusNormSq (F - V k) ≤
        obj (replaceBlockPrecoder V k F))
    {μ c_ls : ℝ} (hμ : 0 < μ) (hμ_le : μ ≤ 2 * (1 - c_ls) / L) :
    lineSearchHolds obj V k
      (scaBlockUpdate P_k (V k) G_k Sigma_kk μ hS hN hP) μ c_ls := by
  set F_star := scaBlockUpdate P_k (V k) G_k Sigma_kk μ hS hN hP
  have hdesc := hsmooth F_star (scaBlockUpdate_feasible P_k (V k) G_k μ hS hN hP)
  have ⟨_, hasc⟩ := scaBlockUpdate_ascent_ineq P_k (G_k := G_k) hμ hS hN hP hV
  have hcoeff : c_ls / μ ≤ μ⁻¹ - L / 2 := by
    have hmul : μ * L ≤ 2 * (1 - c_ls) := (le_div_iff₀ hL).mp hμ_le
    rw [div_le_iff₀ hμ]
    have h1 : (μ⁻¹ - L / 2) * μ = 1 - μ * L / 2 := by field_simp [hμ.ne']
    linarith
  have hstep : (c_ls / μ) * frobeniusNormSq (F_star - V k) ≤
      (μ⁻¹ - L / 2) * frobeniusNormSq (F_star - V k) :=
    mul_le_mul_of_nonneg_right hcoeff (frobeniusNormSq_nonneg _)
  rw [lineSearchHolds_iff]
  linarith

private lemma exists_backtrack_pow_le {μ₀ μ_m τ : ℝ} (hμ₀ : 0 < μ₀) (hμ_m : 0 < μ_m)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) : ∃ n : ℕ, τ ^ (n + 1) * μ₀ ≤ μ_m := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hμ_m hμ₀) hτ₁
  refine ⟨n, ?_⟩
  have hle : τ ^ n * μ₀ ≤ μ_m := ((lt_div_iff₀ hμ₀).mp hn).le
  have hstep : τ ^ (n + 1) * μ₀ ≤ τ ^ n * μ₀ := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hτ₀.le n) hτ₁.le) hμ₀.le
  exact hstep.trans hle

/-- Natural termination bound for the `repeat ... until accepted or μ ≤ μ_m` loop of Algorithm 2:
the smallest `fuel ≥ 1` such that `τ ^ fuel * μ₀ ≤ μ_m`. -/
def alg2BacktrackFuel (μ₀ μ_m τ : ℝ) (hμ₀ : 0 < μ₀) (hμ_m : 0 < μ_m)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) : ℕ :=
  Nat.find (exists_backtrack_pow_le hμ₀ hμ_m hτ₀ hτ₁) + 1

/-- `alg2BacktrackFuel` is at least `1` and satisfies `τ ^ fuel * μ₀ ≤ μ_m`. -/
theorem alg2BacktrackFuel_spec {μ₀ μ_m τ : ℝ} (hμ₀ : 0 < μ₀) (hμ_m : 0 < μ_m)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    1 ≤ alg2BacktrackFuel μ₀ μ_m τ hμ₀ hμ_m hτ₀ hτ₁ ∧
      τ ^ alg2BacktrackFuel μ₀ μ_m τ hμ₀ hμ_m hτ₀ hτ₁ * μ₀ ≤ μ_m :=
  ⟨Nat.succ_pos _, Nat.find_spec (exists_backtrack_pow_le hμ₀ hμ_m hτ₀ hτ₁)⟩

section Alg2

variable {K : ℕ} {N_t d : Fin K → ℕ}
  (P : Fin K → ℝ) (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
  (hS : SigmaTot.PosSemidef) (hN : ∀ k, 0 < N_t k) (hP : ∀ k, 0 < P k)
  (obj : (∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) → ℝ)

/-- Bounded backtracking inner loop for block `k` in Algorithm 2 (`alg:statistical-rmt-mcr2`),
evaluating stepsizes `μ, τ μ, τ² μ, ...` until `lineSearchHolds` holds, `τ μ ≤ μ_m`, or `fuel`
reaches `0`. -/
def alg2Backtrack (k : Fin K) (G_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (μ μ_m τ c_ls : ℝ) :
    ℕ → ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ
  | 0 => V
  | fuel + 1 => by
      classical
      let F_k := scaBlockUpdate (P k) (V k) G_k (blockDiagFeatCov SigmaTot k) μ
        (blockDiagFeatCov_posSemidef hS k) (hN k) (hP k)
      exact if lineSearchHolds obj V k F_k μ c_ls then
        replaceBlockPrecoder V k F_k
      else if τ * μ ≤ μ_m then
        V
      else
        alg2Backtrack k G_k V (τ * μ) μ_m τ c_ls fuel

/-- Once `fuel ≥ 1` satisfies `τ ^ fuel * μ ≤ μ_m`, increasing `fuel` does not change the output of
`alg2Backtrack`: the backtracking loop terminates naturally via `τ * μ ≤ μ_m`. -/
theorem alg2Backtrack_eq_of_sufficient_fuel
    (k : Fin K) (G_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (μ_m τ c_ls : ℝ) :
    ∀ (fuel : ℕ) (μ : ℝ) (extra : ℕ), 1 ≤ fuel → τ ^ fuel * μ ≤ μ_m →
      alg2Backtrack P SigmaTot hS hN hP obj k G_k V μ μ_m τ c_ls (fuel + extra) =
        alg2Backtrack P SigmaTot hS hN hP obj k G_k V μ μ_m τ c_ls fuel
  | 0, _, _, h1, _ => absurd h1 (by decide)
  | 1, μ, extra, _, hbound => by
      have hμ : τ * μ ≤ μ_m := by simpa using hbound
      have hsucc : 1 + extra = extra + 1 := Nat.add_comm 1 extra
      rw [hsucc]
      conv_lhs => rw [alg2Backtrack]
      conv_rhs => rw [alg2Backtrack]
      simp only [hμ, ↓reduceIte]
  | fuel + 2, μ, extra, _, hbound => by
      have hsucc : fuel + 2 + extra = (fuel + 1 + extra) + 1 := by omega
      rw [hsucc]
      conv_lhs => rw [alg2Backtrack]
      conv_rhs => rw [alg2Backtrack]
      split_ifs with hls hmin
      · rfl
      · rfl
      · refine alg2Backtrack_eq_of_sufficient_fuel k G_k V μ_m τ c_ls
          (fuel + 1) (τ * μ) extra (Nat.succ_pos _) ?_
        have hpow : τ ^ (fuel + 1) * (τ * μ) = τ ^ (fuel + 2) * μ := by rw [pow_succ]; ring
        rw [hpow]; exact hbound

/-- `alg2Backtrack` preserves joint precoder feasibility for every `fuel`. -/
theorem alg2Backtrack_isFeasiblePrecoder
    (k : Fin K) (G_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ}
    (hV : IsFeasiblePrecoder N_t P SigmaTot V) (μ_m τ c_ls : ℝ) :
    ∀ (fuel : ℕ) (μ : ℝ),
      IsFeasiblePrecoder N_t P SigmaTot
        (alg2Backtrack P SigmaTot hS hN hP obj k G_k V μ μ_m τ c_ls fuel)
  | 0, _ => hV
  | fuel + 1, μ => by
      simp only [alg2Backtrack]
      split_ifs
      · exact replaceBlockPrecoder_isFeasiblePrecoder hV k
          (scaBlockUpdate_feasible (P k) (V k) G_k μ (blockDiagFeatCov_posSemidef hS k)
            (hN k) (hP k))
      · exact hV
      · exact alg2Backtrack_isFeasiblePrecoder k G_k hV μ_m τ c_ls fuel (τ * μ)

/-- `alg2Backtrack` is monotonically nondecreasing in `obj` whenever `μ > 0`, `τ > 0`, and
`c_ls ≥ 0`. -/
theorem alg2Backtrack_monotone
    (k : Fin K) (G_k : Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (μ_m : ℝ)
    {τ c_ls : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c_ls) :
    ∀ (fuel : ℕ) {μ : ℝ}, 0 < μ →
      obj V ≤ obj (alg2Backtrack P SigmaTot hS hN hP obj k G_k V μ μ_m τ c_ls fuel)
  | 0, _, _ => le_rfl
  | fuel + 1, μ, hμ => by
      simp only [alg2Backtrack]
      split_ifs with hls
      · have hinc : 0 ≤ (c_ls / μ) * frobeniusNormSq
            (scaBlockUpdate (P k) (V k) G_k (blockDiagFeatCov SigmaTot k) μ
              (blockDiagFeatCov_posSemidef hS k) (hN k) (hP k) - V k) :=
          mul_nonneg (div_nonneg hc hμ.le) (frobeniusNormSq_nonneg _)
        rw [lineSearchHolds_iff] at hls
        linarith
      · exact le_rfl
      · exact alg2Backtrack_monotone k G_k V μ_m hτ hc fuel (mul_pos hτ hμ)

variable (grad : (∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) →
    ∀ k : Fin K, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
  (μ₀ μ_m τ c_ls : ℝ) (hμ₀ : 0 < μ₀) (hμ_m : 0 < μ_m) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)

/-- One Gauss–Seidel block-coordinate sweep across `k = 0, ..., K - 1` in Algorithm 2
(`alg:statistical-rmt-mcr2`). -/
def alg2Sweep (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) :
    ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ :=
  Fin.foldl K (fun V_cur k ↦
    alg2Backtrack P SigmaTot hS hN hP obj k (grad V_cur k) V_cur μ₀ μ_m τ c_ls
      (alg2BacktrackFuel μ₀ μ_m τ hμ₀ hμ_m hτ₀ hτ₁)) V

/-- `t`-th outer iterate of Algorithm 2 (`alg:statistical-rmt-mcr2`). -/
def alg2Iterate (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) :
    ℕ → ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ
  | 0 => V₀
  | t + 1 =>
    alg2Sweep P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁
      (alg2Iterate V₀ t)

private lemma fin_foldl_invariant {α : Type*} (Inv : α → Prop) :
    ∀ (n : ℕ) (f : α → Fin n → α) (x : α), Inv x → (∀ y k, Inv y → Inv (f y k)) →
      Inv (Fin.foldl n f x)
  | 0, _, _, hx, _ => by simpa using hx
  | n + 1, f, x, hx, hf => by
      rw [Fin.foldl_succ_last]
      exact hf _ _ (fin_foldl_invariant Inv n (fun y i ↦ f y i.castSucc) x hx
        (fun y i hy ↦ hf y i.castSucc hy))

private lemma fin_foldl_monotone {α : Type*} (φ : α → ℝ) :
    ∀ (n : ℕ) (f : α → Fin n → α) (x : α), (∀ y k, φ y ≤ φ (f y k)) →
      φ x ≤ φ (Fin.foldl n f x)
  | 0, _, _, _ => by simp
  | n + 1, f, x, hf => by
      rw [Fin.foldl_succ_last]
      exact (fin_foldl_monotone φ n (fun y i ↦ f y i.castSucc) x
        (fun y i ↦ hf y i.castSucc)).trans (hf _ _)

/-- A single sweep of Algorithm 2 preserves joint precoder feasibility. -/
theorem alg2Sweep_isFeasiblePrecoder {V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ}
    (hV : IsFeasiblePrecoder N_t P SigmaTot V) :
    IsFeasiblePrecoder N_t P SigmaTot
      (alg2Sweep P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V) :=
  fin_foldl_invariant (IsFeasiblePrecoder N_t P SigmaTot) K _ V hV fun _ k hcur ↦
    alg2Backtrack_isFeasiblePrecoder P SigmaTot hS hN hP obj k _ hcur μ_m τ c_ls _ μ₀

/-- A single sweep of Algorithm 2 monotonically increases `obj` when `c_ls ≥ 0`. -/
theorem alg2Sweep_monotone (hc : 0 ≤ c_ls) (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) :
    obj V ≤
      obj (alg2Sweep P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V) :=
  fin_foldl_monotone obj K _ V fun V_cur k ↦
    alg2Backtrack_monotone P SigmaTot hS hN hP obj k (grad V_cur k) V_cur μ_m hτ₀ hc _ hμ₀

/-- Every iterate of Algorithm 2 stays inside the feasible precoder set `IsFeasiblePrecoder`. -/
theorem alg2Iterate_isFeasiblePrecoder {V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ}
    (hV₀ : IsFeasiblePrecoder N_t P SigmaTot V₀) :
    ∀ t : ℕ, IsFeasiblePrecoder N_t P SigmaTot
      (alg2Iterate P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t)
  | 0 => hV₀
  | t + 1 =>
      alg2Sweep_isFeasiblePrecoder P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁
        (alg2Iterate_isFeasiblePrecoder hV₀ t)

/-- Successive outer iterates of Algorithm 2 monotonically increase the objective `obj` whenever
`0 ≤ c_ls`, `0 < μ₀`, `0 < μ_m`, and `τ ∈ (0, 1)`. -/
theorem alg2Iterate_monotone (hc : 0 ≤ c_ls)
    (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (t : ℕ) :
    obj (alg2Iterate P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t) ≤
      obj (alg2Iterate P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ (t + 1)) :=
  alg2Sweep_monotone P SigmaTot hS hN hP obj grad μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ hc _

end Alg2

end

end Papers.arxiv_2607_17877

end
