module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConditionBound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2610_14620.Algorithms
public import Papers.arxiv_2610_14620.Spectrum

/-!
# Lanczos Convergence, Dimension-Independent Complexity, and Submatrix Containment

Fourth-kind Chebyshev polynomial estimates, the Krylov variational bound for Lanczos, the
gap-independent Lanczos convergence theorem (`thm:gap_indep`), the dimension-independent sparse
eigenvalue approximation guarantee (`prop:informal_introduction`), and Krylov containment for
unsparsified submatrix selection (`alg:greedy`) for `arXiv:2610.14620`.

## Main declarations

- **Chebyshev fourth-kind bounds**: `one_sub_mul_W_sq_le_two`, `W_eval_half_add_inv`,
  `two_mul_le_log_one_add_div_one_sub`, `eps_div_mul_W_filter_one_sq_ge`.
- **Lanczos variational bounds**: `abs_lanczosOutput_le`, `lanczosOutput_variational_bound`.
- **Main convergence & complexity theorems**: `thm_gap_indep`, `prop_informal_introduction`.
- **Submatrix Krylov containment**: `krylovSubspace_subset_support_greedySupportSeq`,
  `abs_lanczos_le_greedySubmatrix`, `abs_greedySubmatrix_le`,
  `abs_sub_abs_greedySubmatrix_le_lanczos`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 2.1 (`prop:informal_introduction`, `alg:greedy`, L151--198):
    `prop_informal_introduction`, `krylovSubspace_subset_support_greedySupportSeq`,
    `abs_lanczos_le_greedySubmatrix`, `abs_greedySubmatrix_le`,
    `abs_sub_abs_greedySubmatrix_le_lanczos`.
  - Section 4.1 (`thm:gap_indep`, L679--779): `one_sub_mul_W_sq_le_two`, `W_eval_half_add_inv`,
    `two_mul_le_log_one_add_div_one_sub`, `eps_div_mul_W_filter_one_sq_ge`,
    `abs_lanczosOutput_le`, `lanczosOutput_variational_bound`, `thm_gap_indep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Fourth-Kind Chebyshev Polynomial Estimates -/

section ChebyshevEstimates

/-- Uniform weighted bound `(1 - x) * W_q(x) ^ 2 ≤ 2` on `[-1, 1]` for Chebyshev polynomials
of the fourth kind. -/
theorem one_sub_mul_W_sq_le_two (q : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x) * (Polynomial.Chebyshev.W ℝ q).eval x ^ 2 ≤ 2 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hmonic := Polynomial.Chebyshev.abs_sqrt_one_sub_mul_eval_monicChebyshevW_le q hx
  have hscale := congrArg (Polynomial.eval x)
    (Polynomial.Chebyshev.C_two_pow_mul_monicChebyshevW ℝ q)
  simp only [eval_mul, eval_C] at hscale
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have habs : |Real.sqrt (1 - x) * (Polynomial.Chebyshev.W ℝ q).eval x| ≤ Real.sqrt 2 := by
    rw [← hscale, show Real.sqrt (1 - x) * ((2 : ℝ) ^ q *
        (Polynomial.Chebyshev.monicChebyshevW ℝ q).eval x) =
      (2 : ℝ) ^ q * (Real.sqrt (1 - x) *
        (Polynomial.Chebyshev.monicChebyshevW ℝ q).eval x) by ring,
      abs_mul, abs_of_pos h2q]
    calc
      (2 : ℝ) ^ q * |Real.sqrt (1 - x) * (Polynomial.Chebyshev.monicChebyshevW ℝ q).eval x|
          ≤ (2 : ℝ) ^ q * (Real.sqrt 2 * ((2 : ℝ) ^ q)⁻¹) :=
            mul_le_mul_of_nonneg_left hmonic h2q.le
      _ = Real.sqrt 2 := by field_simp [h2q.ne']
  have hsq : (Real.sqrt (1 - x) * (Polynomial.Chebyshev.W ℝ q).eval x) ^ 2 ≤
      Real.sqrt 2 ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sqrt (1 - x) *
      (Polynomial.Chebyshev.W ℝ q).eval x), Real.sqrt_nonneg 2]) habs
  rw [mul_pow, Real.sq_sqrt h1x, Real.sq_sqrt zero_le_two] at hsq
  exact hsq

/-- Hyperbolic evaluation identity for fourth-kind Chebyshev polynomials: for `1 < s`,
`W_q ((s ^ 2 + s⁻¹ ^ 2) / 2) = (s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) / (s - s⁻¹)`. -/
theorem W_eval_half_add_inv (q : ℕ) {s : ℝ} (hs : 1 < s) :
    (Polynomial.Chebyshev.W ℝ q).eval ((s ^ 2 + s⁻¹ ^ 2) / 2) =
      (s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) / (s - s⁻¹) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hsinv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hsub_ne : s - s⁻¹ ≠ 0 := sub_ne_zero.mpr (hsinv_lt.trans hs).ne'
  induction q using Nat.twoStepInduction with
  | zero =>
    simp [div_self hsub_ne]
  | one =>
    rw [Polynomial.Chebyshev.W_one, eval_add, eval_mul, eval_ofNat, eval_X, eval_one,
      eq_div_iff hsub_ne]
    simp only [inv_pow]
    field_simp [hs_ne]
    ring
  | more k ih0 ih1 =>
    rw [Polynomial.Chebyshev.W_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, ih0, ih1,
      eq_div_iff hsub_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hsub_ne, div_mul_cancel₀ _ hsub_ne]
    have hexp1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    have hexp2 : 2 * (k + 2) + 1 = 2 * k + 5 := by ring
    rw [hexp1, hexp2]
    simp only [inv_pow]
    field_simp [hs_ne]
    ring

/-- Elementary logarithmic lower bound `2 * s ≤ Real.log ((1 + s) / (1 - s))` for `s ∈ [0, 1)`. -/
theorem two_mul_le_log_one_add_div_one_sub {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp
  · have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hsp : 0 < 1 + s := by linarith
    have hx : 1 ≤ s⁻¹ := (one_le_inv₀ hs_pos).mpr hs.2.le
    have hcontr := Real.sub_one_div_add_one_le_exp_neg_two_div hx
    have hrat : (s⁻¹ - 1) / (s⁻¹ + 1) = (1 - s) / (1 + s) := by
      field_simp [hs_pos.ne']
    have harg : -2 / s⁻¹ = -2 * s := by field_simp [hs_pos.ne']
    rw [hrat, harg] at hcontr
    have hexp_le : Real.exp (2 * s) ≤ (1 + s) / (1 - s) := by
      have hpos : 0 < (1 - s) / (1 + s) := div_pos hs1 hsp
      have hinv := inv_anti₀ hpos hcontr
      rw [show (-2 : ℝ) * s = -(2 * s) by ring, Real.exp_neg, inv_inv, inv_div] at hinv
      exact hinv
    exact (Real.le_log_iff_exp_le (div_pos hsp hs1)).mpr hexp_le

/-- Filter polynomial degree, positivity at `1`, and `(1 - c₁) / c₁` lower bound for the
fourth-kind Chebyshev filter used in `thm:gap_indep`. -/
theorem eps_div_mul_W_filter_one_sq_ge {ε c₁ : ℝ} {q : ℕ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hc₁ : c₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hq : (1 / Real.sqrt (8 * ε)) * Real.log (4 / c₁) ≤ q) :
    let p := (Polynomial.Chebyshev.W ℝ q).comp
      (Polynomial.C (2 / (2 - ε)) * Polynomial.X + Polynomial.C (ε / (2 - ε)))
    p.natDegree ≤ q ∧ 0 < p.eval 1 ∧ (1 - c₁) / c₁ ≤ (ε / (2 - ε)) * p.eval 1 ^ 2 := by
  intro p
  have h2ε : 0 < 2 - ε := by linarith [hε.2]
  have hdeg : p.natDegree ≤ q := by
    have hlin_deg :
        (Polynomial.C (2 / (2 - ε)) * Polynomial.X + Polynomial.C (ε / (2 - ε))).natDegree ≤
          1 := by
      refine (natDegree_add_le _ _).trans ?_
      have h1 := (natDegree_C_mul_le (2 / (2 - ε)) Polynomial.X).trans_eq natDegree_X
      simp [h1]
    exact natDegree_comp_le.trans (by
      rw [Polynomial.Chebyshev.natDegree_W]
      exact (Nat.mul_le_mul_left q hlin_deg).trans_eq (mul_one q))
  set r : ℝ := Real.sqrt (ε / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [hε.1])
  have hr_sq : r ^ 2 = ε / 2 := Real.sq_sqrt (by linarith [hε.1])
  have hr_lt : r < 1 := (sq_lt_sq₀ hr_pos.le zero_le_one).mp (by linarith [hr_sq, hε.2])
  have hr1 : 0 < 1 - r := sub_pos.mpr hr_lt
  have hrp : 0 < 1 + r := by linarith
  set α : ℝ := (1 + r) / (1 - r)
  have hα_gt : 1 < α := (one_lt_div hr1).mpr (by linarith)
  set s : ℝ := Real.sqrt α
  have hs_sq : s ^ 2 = α := Real.sq_sqrt (zero_le_one.trans hα_gt.le)
  have hs_gt : 1 < s :=
    (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp (by linarith [hs_sq, hα_gt])
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hsinv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt
  have hsub_pos : 0 < s - s⁻¹ := sub_pos.mpr (hsinv_lt.trans hs_gt)
  have harg : (2 / (2 - ε)) * 1 + ε / (2 - ε) = (s ^ 2 + s⁻¹ ^ 2) / 2 := by
    rw [inv_pow, hs_sq]; dsimp only [α]
    have hdiv : ((1 + r) / (1 - r) + ((1 + r) / (1 - r))⁻¹) / 2 =
        (1 + r ^ 2) / ((1 - r) * (1 + r)) := by
      rw [inv_div]; field_simp [hr1.ne', hrp.ne']; ring
    rw [hdiv, show (1 - r) * (1 + r) = 1 - r ^ 2 by ring, hr_sq]
    have hne : 1 - ε / 2 ≠ 0 := by linarith
    field_simp [h2ε.ne', hne]
  have hp_eval : p.eval 1 = (s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) / (s - s⁻¹) := by
    dsimp only [p]
    rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, harg, W_eval_half_add_inv q hs_gt]
  have hp_pos : 0 < p.eval 1 := by
    rw [hp_eval]
    have h1 : 1 < s ^ (2 * q + 1) := one_lt_pow₀ hs_gt (Nat.succ_ne_zero _)
    have h2 : s⁻¹ ^ (2 * q + 1) < 1 :=
      pow_lt_one₀ (inv_nonneg.mpr hs_pos.le) hsinv_lt (Nat.succ_ne_zero _)
    exact div_pos (sub_pos.mpr (h2.trans h1)) hsub_pos
  have hcoef : ε / (2 - ε) = (s - s⁻¹) ^ 2 / 4 := by
    have hsq_sub : (s - s⁻¹) ^ 2 = s ^ 2 + s⁻¹ ^ 2 - 2 := by field_simp [hs_pos.ne']; ring
    have harg2 : s ^ 2 + s⁻¹ ^ 2 = 2 * ((2 / (2 - ε)) * 1 + ε / (2 - ε)) := by linarith [harg]
    rw [hsq_sub, harg2]; field_simp [h2ε.ne']; ring
  have hprod : (ε / (2 - ε)) * p.eval 1 ^ 2 =
      (1 / 4) * (s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) ^ 2 := by
    have hne2 : (s - s⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hsub_pos.ne'
    rw [hcoef, hp_eval, div_pow]
    calc
      (s - s⁻¹) ^ 2 / 4 * ((s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) ^ 2 / (s - s⁻¹) ^ 2)
          = (1 / 4) * (s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) ^ 2 *
              ((s - s⁻¹) ^ 2 / (s - s⁻¹) ^ 2) := by ring
      _ = (1 / 4) * (s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) ^ 2 := by rw [div_self hne2, mul_one]
  have hlog_r : 2 * r ≤ Real.log α := two_mul_le_log_one_add_div_one_sub ⟨hr_pos.le, hr_lt⟩
  have hsqrt8 : Real.sqrt (8 * ε) = 4 * r := by
    rw [show 8 * ε = 16 * (ε / 2) by ring, Real.sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt8_pos : 0 < Real.sqrt (8 * ε) := Real.sqrt_pos.mpr (by linarith [hε.1])
  have hlog_bd : Real.log (4 / c₁) ≤ 2 * (q : ℝ) * Real.log α := by
    have h1 : Real.log (4 / c₁) ≤ Real.sqrt (8 * ε) * q := by
      have hmul := mul_le_mul_of_nonneg_left hq hsqrt8_pos.le
      rwa [one_div, mul_inv_cancel_left₀ hsqrt8_pos.ne'] at hmul
    rw [hsqrt8] at h1; nlinarith [h1, hlog_r, Nat.cast_nonneg (α := ℝ) q]
  have hsc₁_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁.1
  have htarget : 2 / Real.sqrt c₁ ≤ s ^ (2 * q + 1) := by
    have hlog2 : Real.log (4 / c₁) = 2 * Real.log (2 / Real.sqrt c₁) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, div_pow,
        Real.sq_sqrt hc₁.1.le]
      norm_num
    have hlog_alpha : Real.log α = 2 * Real.log s := by
      rw [← hs_sq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.log_pow]
    have hlog_pow : Real.log (2 / Real.sqrt c₁) ≤ Real.log (s ^ (2 * q)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      rw [hlog2, hlog_alpha] at hlog_bd
      linarith
    have h2q_le : 2 / Real.sqrt c₁ ≤ s ^ (2 * q) :=
      (Real.log_le_log_iff (div_pos two_pos hsc₁_pos) (pow_pos hs_pos _)).mp hlog_pow
    exact h2q_le.trans (by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hs_pos.le _) hs_gt.le)
  have hinv_bd : s⁻¹ ^ (2 * q + 1) ≤ Real.sqrt c₁ / 2 := by
    rw [inv_pow]
    have h1 := inv_anti₀ (div_pos two_pos hsc₁_pos) htarget
    rwa [inv_div] at h1
  have hdiff_nn : 0 ≤ 2 / Real.sqrt c₁ - Real.sqrt c₁ / 2 := by
    have hsc1_le : Real.sqrt c₁ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hc₁.2
    have h1 : 2 ≤ 2 / Real.sqrt c₁ := (le_div_iff₀ hsc₁_pos).mpr (by linarith)
    linarith
  have hsq_lb : (2 / Real.sqrt c₁ - Real.sqrt c₁ / 2) ^ 2 ≤
      (s ^ (2 * q + 1) - s⁻¹ ^ (2 * q + 1)) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hfinal : (1 - c₁) / c₁ ≤ (1 / 4) * (2 / Real.sqrt c₁ - Real.sqrt c₁ / 2) ^ 2 := by
    have heq : (1 / 4) * (2 / Real.sqrt c₁ - Real.sqrt c₁ / 2) ^ 2 =
        1 / c₁ - 1 / 2 + c₁ / 16 := by
      have hsqc : Real.sqrt c₁ ^ 2 = c₁ := Real.sq_sqrt hc₁.1.le
      field_simp [hsc₁_pos.ne', hc₁.1.ne']; rw [hsqc]; ring
    rw [heq, show (1 - c₁) / c₁ = 1 / c₁ - 1 by field_simp [hc₁.1.ne']]
    linarith [hc₁.1]
  refine ⟨hdeg, hp_pos, hfinal.trans ?_⟩
  rw [hprod]
  exact mul_le_mul_of_nonneg_left hsq_lb (by norm_num)

end ChebyshevEstimates

/-! ### 2. Lanczos Krylov Variational Bound -/

section LanczosVariational

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma toEuclideanLin_lanczosQ_mul_self (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ)
    (w₁ w₂ : EuclideanSpace 𝕜 (Fin (lanczosEffDim A x₀ q))) :
    ⟪(lanczosMatrixQ A x₀ q).toEuclideanLin w₁,
      (lanczosMatrixQ A x₀ q).toEuclideanLin w₂⟫_𝕜 = ⟪w₁, w₂⟫_𝕜 := by
  have hdim : Module.finrank 𝕜
      (Module.End.krylovSubspace A.toEuclideanLin x₀ (lanczosEffDim A x₀ q)) =
      lanczosEffDim A x₀ q :=
    Matrix.krylovSubspace_finrank_eq_of_le A x₀ (lanczosEffDim_le_krylovBreakdownIdx A x₀ q)
  have hQQ : (lanczosMatrixQ A x₀ q)ᴴ * lanczosMatrixQ A x₀ q = 1 := by
    rw [lanczosMatrixQ_def]
    exact Matrix.conjTranspose_lanczosQ_mul_self hA hdim
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change ⟪w₁, ((lanczosMatrixQ A x₀ q)ᴴ).toEuclideanLin
    ((lanczosMatrixQ A x₀ q).toEuclideanLin w₂)⟫_𝕜 = _
  rw [← LinearMap.comp_apply]
  change ⟪w₁, ((Matrix.toLpLin 2 2 (lanczosMatrixQ A x₀ q)ᴴ) ∘ₗ
    (Matrix.toLpLin 2 2 (lanczosMatrixQ A x₀ q))) w₂⟫_𝕜 = _
  rw [← Matrix.toLpLin_mul_same, hQQ, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inner_toEuclideanLin_lanczosQ_A (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ)
    (w : EuclideanSpace 𝕜 (Fin (lanczosEffDim A x₀ q))) :
    ⟪(lanczosMatrixQ A x₀ q).toEuclideanLin w,
      A.toEuclideanLin ((lanczosMatrixQ A x₀ q).toEuclideanLin w)⟫_𝕜 =
      ⟪w, (lanczosMatrixT A x₀ q).toEuclideanLin w⟫_𝕜 := by
  have hdim : Module.finrank 𝕜
      (Module.End.krylovSubspace A.toEuclideanLin x₀ (lanczosEffDim A x₀ q)) =
      lanczosEffDim A x₀ q :=
    Matrix.krylovSubspace_finrank_eq_of_le A x₀ (lanczosEffDim_le_krylovBreakdownIdx A x₀ q)
  have hQT : (lanczosMatrixQ A x₀ q)ᴴ * A * lanczosMatrixQ A x₀ q = lanczosMatrixT A x₀ q := by
    rw [lanczosMatrixQ_def, lanczosMatrixT_def]
    exact Matrix.conjTranspose_lanczosQ_mul_mul hA hdim
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change ⟪w, ((lanczosMatrixQ A x₀ q)ᴴ).toEuclideanLin
    (A.toEuclideanLin ((lanczosMatrixQ A x₀ q).toEuclideanLin w))⟫_𝕜 = _
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  change ⟪w, (Matrix.toLpLin 2 2 (lanczosMatrixQ A x₀ q)ᴴ ∘ₗ
    (Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 (lanczosMatrixQ A x₀ q))) w⟫_𝕜 = _
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hQT]

private lemma isLanczosOutput_norm_and_rayleigh {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {x₀ : EuclideanSpace 𝕜 ι} {q : ℕ} {lamHat : ℝ} {vHat : EuclideanSpace 𝕜 ι}
    (hout : IsLanczosOutput A hA x₀ q lamHat vHat) :
    ‖vHat‖ = 1 ∧ RCLike.re ⟪vHat, A.toEuclideanLin vHat⟫_𝕜 = lamHat := by
  rw [isLanczosOutput_def] at hout
  obtain ⟨vTilde, hvTilde_lead, rfl⟩ := hout
  have hvTilde_eig := ((isLeadingEigenpair_def _ _ _ _).mp hvTilde_lead).1
  rw [isEigenpair_def] at hvTilde_eig
  obtain ⟨hvT_norm, hvT_eig⟩ := hvTilde_eig
  have hvHat_eq : WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp) =
      (lanczosMatrixQ A x₀ q).toEuclideanLin vTilde := rfl
  rw [hvHat_eq]
  have hnorm_sq : ‖(lanczosMatrixQ A x₀ q).toEuclideanLin vTilde‖ ^ 2 = 1 := by
    have hc := congrArg RCLike.re (toEuclideanLin_lanczosQ_mul_self A hA x₀ q vTilde vTilde)
    simpa [inner_self_eq_norm_sq_to_K, hvT_norm] using hc
  have hnorm : ‖(lanczosMatrixQ A x₀ q).toEuclideanLin vTilde‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm_sq)
  have hray : RCLike.re ⟪(lanczosMatrixQ A x₀ q).toEuclideanLin vTilde,
      A.toEuclideanLin ((lanczosMatrixQ A x₀ q).toEuclideanLin vTilde)⟫_𝕜 = lamHat := by
    rw [inner_toEuclideanLin_lanczosQ_A A hA x₀ q vTilde, hvT_eig, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hvT_norm]
    simp
  exact ⟨hnorm, hray⟩

/-- Every Lanczos eigenvalue estimate `lamHat` satisfies `|lamHat| ≤ |l₁|`. -/
theorem abs_lanczosOutput_le {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    {x₀ : EuclideanSpace 𝕜 ι} {q : ℕ} {lamHat : ℝ} {vHat : EuclideanSpace 𝕜 ι}
    (hout : IsLanczosOutput A hA x₀ q lamHat vHat) :
    |lamHat| ≤ |l₁| := by
  obtain ⟨hvHat_norm, hvHat_ray⟩ := isLanczosOutput_norm_and_rayleigh hout
  have hbd := abs_re_inner_toEuclideanLin_le hl₁ vHat
  rw [hvHat_ray, hvHat_norm, one_pow, mul_one] at hbd
  exact hbd

private lemma aeval_mem_span_lanczosVec (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ q) :
    Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x₀ ∈
      Submodule.span 𝕜
        (Set.range fun r : Fin (lanczosEffDim A x₀ q) ↦ Matrix.lanczosVec A x₀ r) := by
  let k := lanczosEffDim A x₀ q
  have hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin x₀ k) = k :=
    Matrix.krylovSubspace_finrank_eq_of_le A x₀ (lanczosEffDim_le_krylovBreakdownIdx A x₀ q)
  rw [Matrix.span_lanczosVec_eq_krylovSubspace hA hdim]
  have hp_deg : p.map (algebraMap ℝ 𝕜) ∈ Polynomial.degreeLT 𝕜 (q + 1) := by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_map_le).trans_lt
      (p.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)))
  have hy_mem : Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin x₀ (q + 1) :=
    Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨p.map (algebraMap ℝ 𝕜), hp_deg, rfl⟩
  rcases le_total (q + 1) (Matrix.krylovBreakdownIdx A x₀) with hle | hge
  · simpa [k, lanczosEffDim_def, min_eq_left hle] using hy_mem
  · have hsub1 : Module.End.krylovSubspace A.toEuclideanLin x₀ (q + 1) =
        Module.End.krylovSubmodule A.toEuclideanLin x₀ :=
      Matrix.krylovSubspace_eq_krylovSubmodule_of_le A x₀ hge
    have hsub2 : Module.End.krylovSubspace A.toEuclideanLin x₀ k =
        Module.End.krylovSubmodule A.toEuclideanLin x₀ := by
      simp only [k, lanczosEffDim_def, min_eq_right hge]
      exact Matrix.krylovSubspace_eq_krylovSubmodule_of_le A x₀ le_rfl
    rwa [hsub2, ← hsub1]

private lemma toEuclideanLin_lanczosMatrixQ_eq_sum (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (q : ℕ) (w : EuclideanSpace 𝕜 (Fin (lanczosEffDim A x₀ q))) :
    (lanczosMatrixQ A x₀ q).toEuclideanLin w =
      ∑ r : Fin (lanczosEffDim A x₀ q), w.ofLp r • Matrix.lanczosVec A x₀ r := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    lanczosMatrixQ_def, Matrix.lanczosQ_apply]
  change ∑ r : Fin (lanczosEffDim A x₀ q), (Matrix.lanczosVec A x₀ r).ofLp i * w.ofLp r =
    (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)
      (∑ r : Fin (lanczosEffDim A x₀ q), w.ofLp r • Matrix.lanczosVec A x₀ r)) i
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [mul_comm]

private lemma abs_re_inner_aeval_le_of_isLanczosOutput {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {x₀ : EuclideanSpace 𝕜 ι} {q : ℕ} {lamHat : ℝ} {vHat : EuclideanSpace 𝕜 ι}
    (hout : IsLanczosOutput A hA x₀ q lamHat vHat) {p : ℝ[X]} (hp : p.natDegree ≤ q) :
    let y := Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x₀
    |RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜| ≤ |lamHat| * ‖y‖ ^ 2 := by
  intro y
  have hy_span := aeval_mem_span_lanczosVec A hA x₀ q hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hy_span
  let w : EuclideanSpace 𝕜 (Fin (lanczosEffDim A x₀ q)) := WithLp.toLp 2 c
  have hQw : (lanczosMatrixQ A x₀ q).toEuclideanLin w = y := by
    dsimp only [y]
    rw [toEuclideanLin_lanczosMatrixQ_eq_sum]
    simpa [w] using hc
  have hw_norm : ‖w‖ ^ 2 = ‖y‖ ^ 2 := by
    have hc_re := congrArg RCLike.re (toEuclideanLin_lanczosQ_mul_self A hA x₀ q w w)
    rw [hQw] at hc_re
    simpa [inner_self_eq_norm_sq_to_K] using hc_re.symm
  have hray : ⟪y, A.toEuclideanLin y⟫_𝕜 = ⟪w, (lanczosMatrixT A x₀ q).toEuclideanLin w⟫_𝕜 := by
    rw [← hQw]; exact inner_toEuclideanLin_lanczosQ_A A hA x₀ q w
  rw [isLanczosOutput_def] at hout
  obtain ⟨vTilde, hvTilde_lead, -⟩ := hout
  have hbd := abs_re_inner_toEuclideanLin_le hvTilde_lead w
  rwa [← hray, hw_norm] at hbd

/-- Variational Rayleigh bound for Lanczos (`paper.tex` L701): for any `IsEigenSystem` of `A` and
any real polynomial `p` of degree at most `q`,
`(1 - |lamHat|) * ∑ p(lam i)^2 * ‖⟪v i, x₀⟫‖^2 ≤ ∑ (1 - lam i) * p(lam i)^2 * ‖⟪v i, x₀⟫‖^2`. -/
theorem lanczosOutput_variational_bound {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {n : ℕ} {lam : Fin n → ℝ} {v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hsys : IsEigenSystem A n lam v) {x₀ : EuclideanSpace 𝕜 ι} {q : ℕ}
    {lamHat : ℝ} {vHat : EuclideanSpace 𝕜 ι}
    (hout : IsLanczosOutput A hA x₀ q lamHat vHat) {p : ℝ[X]} (hp : p.natDegree ≤ q) :
    (1 - |lamHat|) * (∑ i : Fin n, p.eval (lam i) ^ 2 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2) ≤
      ∑ i : Fin n, (1 - lam i) * p.eval (lam i) ^ 2 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2 := by
  have hAb := ((isEigenSystem_def A n lam v).mp hsys).1
  set y := Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x₀
  have hnorm_y := norm_sq_aeval_map_toEuclideanLin_eq_sum A v lam hAb p x₀
  have hray_y := re_inner_aeval_map_toEuclideanLin_eq_sum A v lam hAb p x₀
  have hbd := (abs_le.mp (abs_re_inner_aeval_le_of_isLanczosOutput hout hp)).2
  have hsplit : ∑ i : Fin n, (1 - lam i) * p.eval (lam i) ^ 2 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2 =
      (∑ i : Fin n, p.eval (lam i) ^ 2 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2) -
        (∑ i : Fin n, lam i * p.eval (lam i) ^ 2 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, ← hnorm_y, ← hray_y]
  linarith

end LanczosVariational

/-! ### 3. Gap-Independent Lanczos Convergence (`thm:gap_indep`) -/

section GapIndep

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **Theorem (`thm:gap_indep`)**: For any Hermitian matrix `A` with leading eigenpair `(l₁, v₁)`,
unit-norm starting vector `x₀` satisfying `⟪v₁, x₀⟫_𝕜 ≠ 0`, accuracy `ε ∈ (0, 1)`, and Krylov
depth `q ≥ (1 / √(8ε)) * log(4 / |⟪v₁, x₀⟫|²)`, any Lanczos output `lamHat` at depth `q` satisfies
`(1 - ε) * |l₁| ≤ |lamHat| ≤ |l₁|`. -/
theorem thm_gap_indep {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1) (hov : ⟪v₁, x₀⟫_𝕜 ≠ 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {q : ℕ}
    (hq : (1 / Real.sqrt (8 * ε)) * Real.log (4 / ‖⟪v₁, x₀⟫_𝕜‖ ^ 2) ≤ q)
    {lamHat : ℝ} {vHat : EuclideanSpace 𝕜 ι}
    (hout : IsLanczosOutput A hA x₀ q lamHat vHat) :
    (1 - ε) * |l₁| ≤ |lamHat| ∧ |lamHat| ≤ |l₁| := by
  have hub : |lamHat| ≤ |l₁| := abs_lanczosOutput_le hl₁ hout
  by_cases hl0 : l₁ = 0
  · subst hl0; have h0 : lamHat = 0 := by simpa using hub
    subst h0; simp
  refine ⟨?_, hub⟩
  obtain ⟨hn, lam, v, hsys, hv0, hlam0⟩ := exists_isEigenSystem_of_isLeadingEigenpair hA hl₁
  let n := Fintype.card ι
  let i₀ : Fin n := ⟨0, hn⟩
  have hAb := ((isEigenSystem_def A n lam v).mp hsys).1
  have hanti := ((isEigenSystem_def A n lam v).mp hsys).2
  let c : Fin n → ℝ := fun i ↦ ‖⟪v i, x₀⟫_𝕜‖ ^ 2
  have hc_sum : ∑ i : Fin n, c i = 1 := by simpa [c, hx₀] using v.sum_sq_norm_inner_right x₀
  have hci0 : c i₀ = ‖⟪v₁, x₀⟫_𝕜‖ ^ 2 := by simp [c, hv0, i₀]
  have hci0_pos : 0 < c i₀ := by rw [hci0]; exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hov)
  have hci0_le : c i₀ ≤ 1 := by
    rw [← hc_sum]; exact Finset.single_le_sum (f := c) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  let p : ℝ[X] := (Polynomial.Chebyshev.W ℝ q).comp
    (Polynomial.C (2 / (2 - ε)) * Polynomial.X + Polynomial.C (ε / (2 - ε)))
  obtain ⟨hp_deg, hp1_pos, hp_lb⟩ :=
    eps_div_mul_W_filter_one_sq_ge (q := q) hε ⟨hci0_pos, hci0_le⟩ (by rwa [hci0])
  let pScaled : ℝ[X] := p.comp (Polynomial.C l₁⁻¹ * Polynomial.X)
  have hpS_deg : pScaled.natDegree ≤ q :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hp_deg
      ((natDegree_C_mul_le l₁⁻¹ Polynomial.X).trans_eq natDegree_X)).trans_eq (mul_one q))
  have hbd := abs_re_inner_aeval_le_of_isLanczosOutput hout hpS_deg
  set y := Polynomial.aeval A.toEuclideanLin (pScaled.map (algebraMap ℝ 𝕜)) x₀
  have hnorm_y : ‖y‖ ^ 2 = ∑ i : Fin n, p.eval (lam i / l₁) ^ 2 * c i := by
    rw [norm_sq_aeval_map_toEuclideanLin_eq_sum A v lam hAb pScaled x₀]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pScaled, c, div_eq_inv_mul]
  have hray_y : RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 =
      ∑ i : Fin n, lam i * p.eval (lam i / l₁) ^ 2 * c i := by
    rw [re_inner_aeval_map_toEuclideanLin_eq_sum A v lam hAb pScaled x₀]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pScaled, c, div_eq_inv_mul]
  let μ : Fin n → ℝ := fun i ↦ lam i / l₁
  have hμ_mem : ∀ i : Fin n, μ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    have hle : |lam i| ≤ |l₁| := by rw [← hlam0]; exact hanti (Fin.le_def.mpr (Nat.zero_le i.1))
    rw [Set.mem_Icc, ← abs_le, show μ i = lam i / l₁ from rfl, abs_div]
    exact (div_le_one (abs_pos.mpr hl0)).mpr hle
  have hμ0 : μ i₀ = 1 := by simp [μ, hlam0, i₀, div_self hl0]
  have hvar_ratio : (1 - |lamHat| / |l₁|) * (∑ i : Fin n, p.eval (μ i) ^ 2 * c i) ≤
      ∑ i : Fin n, (1 - μ i) * p.eval (μ i) ^ 2 * c i := by
    have hstep1 : l₁⁻¹ * RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 ≤ (|lamHat| / |l₁|) * ‖y‖ ^ 2 :=
      calc
        l₁⁻¹ * RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜
            ≤ |l₁⁻¹ * RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜| := le_abs_self _
        _ = |l₁|⁻¹ * |RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜| := by rw [abs_mul, abs_inv]
        _ ≤ |l₁|⁻¹ * (|lamHat| * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (|lamHat| / |l₁|) * ‖y‖ ^ 2 := by ring
    have hl_sum : l₁⁻¹ * RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 =
        ∑ i : Fin n, μ i * p.eval (μ i) ^ 2 * c i := by
      rw [hray_y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [μ, div_eq_inv_mul, mul_assoc]
    rw [hl_sum, hnorm_y] at hstep1
    have hsub : ∑ i : Fin n, (1 - μ i) * p.eval (μ i) ^ 2 * c i =
        (∑ i : Fin n, p.eval (μ i) ^ 2 * c i) -
          (∑ i : Fin n, μ i * p.eval (μ i) ^ 2 * c i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub]; linarith
  have h2ε : 0 < 2 - ε := by linarith [hε.2]
  have hterm_le : ∀ i : Fin n, (1 - ε - μ i) * p.eval (μ i) ^ 2 ≤ 2 - ε := fun i ↦ by
    by_cases hi : 1 - ε < μ i
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans h2ε.le
    · push Not at hi
      let t : ℝ := (2 * μ i + ε) / (2 - ε)
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨(le_div_iff₀ h2ε).mpr (by linarith [(hμ_mem i).1]), (div_le_iff₀ h2ε).mpr (by linarith)⟩
      have hp_eq : p.eval (μ i) = (Polynomial.Chebyshev.W ℝ q).eval t := by
        dsimp only [p, t]; rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
        congr 1; field_simp [h2ε.ne']
      have h1t : 1 - ε - μ i = ((2 - ε) / 2) * (1 - t) := by
        dsimp only [t]; field_simp [h2ε.ne']; ring
      rw [hp_eq, h1t, mul_assoc]
      calc
        ((2 - ε) / 2) * ((1 - t) * (Polynomial.Chebyshev.W ℝ q).eval t ^ 2)
            ≤ ((2 - ε) / 2) * 2 :=
              mul_le_mul_of_nonneg_left (one_sub_mul_W_sq_le_two q ht_mem) (by linarith)
        _ = 2 - ε := by ring
  have hmajorant : ∑ i : Fin n, (1 - ε - μ i) * p.eval (μ i) ^ 2 * c i ≤ 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hlead : (1 - ε - μ i₀) * p.eval (μ i₀) ^ 2 * c i₀ = -ε * c i₀ * p.eval 1 ^ 2 := by
      rw [hμ0]; ring
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (1 - ε - μ i) * p.eval (μ i) ^ 2 * c i ≤
        (2 - ε) * (1 - c i₀) := by
      calc
        ∑ i ∈ Finset.univ.erase i₀, (1 - ε - μ i) * p.eval (μ i) ^ 2 * c i
            ≤ ∑ i ∈ Finset.univ.erase i₀, (2 - ε) * c i :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hterm_le i) (sq_nonneg _)
        _ = (2 - ε) * ∑ i ∈ Finset.univ.erase i₀, c i := by rw [← Finset.mul_sum]
        _ = (2 - ε) * (1 - c i₀) := by
              have hs := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)
              rw [show ∑ i ∈ Finset.univ.erase i₀, c i = 1 - c i₀ by linarith]
    have hcross : (2 - ε) * (1 - c i₀) ≤ ε * c i₀ * p.eval 1 ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hp_lb (mul_pos h2ε hci0_pos).le
      have hlhs : (2 - ε) * c i₀ * ((1 - c i₀) / c i₀) = (2 - ε) * (1 - c i₀) := by
        field_simp [hci0_pos.ne']
      have hrhs : (2 - ε) * c i₀ * ((ε / (2 - ε)) * p.eval 1 ^ 2) = ε * c i₀ * p.eval 1 ^ 2 := by
        field_simp [h2ε.ne']
      linarith
    linarith
  have heps_mul : ∑ i : Fin n, (1 - μ i) * p.eval (μ i) ^ 2 * c i ≤
      ε * ∑ i : Fin n, p.eval (μ i) ^ 2 * c i := by
    have hrewrite : ∑ i : Fin n, (1 - ε - μ i) * p.eval (μ i) ^ 2 * c i =
        (∑ i : Fin n, (1 - μ i) * p.eval (μ i) ^ 2 * c i) -
          ε * ∑ i : Fin n, p.eval (μ i) ^ 2 * c i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hS_pos : 0 < ∑ i : Fin n, p.eval (μ i) ^ 2 * c i :=
    lt_of_lt_of_le (by rw [hμ0]; exact mul_pos (sq_pos_of_pos hp1_pos) hci0_pos)
      (Finset.single_le_sum (f := fun i ↦ p.eval (μ i) ^ 2 * c i)
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg (‖⟪v i, x₀⟫_𝕜‖)))
        (Finset.mem_univ i₀))
  have hratio_le : 1 - |lamHat| / |l₁| ≤ ε :=
    le_of_mul_le_mul_right (hvar_ratio.trans heps_mul) hS_pos
  exact (le_div_iff₀ (abs_pos.mpr hl0)).mp (by linarith)

end GapIndep

/-! ### 4. Dimension-Independent Complexity and Submatrix Containment -/

section SparseComplexityAndContainment

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

omit [DecidableEq ι] in
private lemma vecSupport_smul_subset (c : 𝕜) (x : EuclideanSpace 𝕜 ι) :
    vecSupport (c • x) ⊆ vecSupport x := by
  intro i hi
  rw [mem_vecSupport_iff] at hi ⊢
  intro hxi
  exact hi (by simp [hxi])

private lemma vecSupport_sub_subset (x y : EuclideanSpace 𝕜 ι) :
    vecSupport (x - y) ⊆ vecSupport x ∪ vecSupport y := by
  intro i hi
  rw [mem_vecSupport_iff] at hi
  rw [Finset.mem_union, mem_vecSupport_iff, mem_vecSupport_iff]
  by_contra hnone
  push Not at hnone
  exact hi (by simp [hnone.1, hnone.2])

/-- Every Lanczos basis vector `lanczosVec A x₀ t` has support contained in
`greedySupportSeq A (vecSupport x₀) t`. -/
theorem vecSupport_lanczosVec_subset (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι) (t : ℕ) :
    vecSupport (Matrix.lanczosVec A x₀ t) ⊆ greedySupportSeq A (vecSupport x₀) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | t
    · rw [Matrix.lanczosVec_zero, greedySupportSeq_zero]
      exact vecSupport_smul_subset _ _
    · rw [Matrix.lanczosVec_succ]
      refine (vecSupport_smul_subset _ _).trans ?_
      rcases t with _ | m
      · rw [Matrix.lanczosRes_zero, greedySupportSeq_succ]
        have h0 := ih 0 (by omega)
        refine (vecSupport_sub_subset _ _).trans (Finset.union_subset ?_ ?_)
        · exact (vecSupport_toEuclideanLin_subset A h0).trans Finset.Subset.rfl
        · exact (vecSupport_smul_subset _ _).trans
            (h0.trans (subset_supportExpandStep A _))
      · rw [Matrix.lanczosRes_succ, greedySupportSeq_succ]
        have hm := ih m (by omega)
        have hm1 := ih (m + 1) (by omega)
        refine (vecSupport_sub_subset _ _).trans (Finset.union_subset ?_ ?_)
        · refine (vecSupport_sub_subset _ _).trans (Finset.union_subset ?_ ?_)
          · exact vecSupport_toEuclideanLin_subset A hm1
          · exact (vecSupport_smul_subset _ _).trans
              (hm.trans ((greedySupportSeq_mono A _ (by omega)).trans
                (subset_supportExpandStep A _)))
        · exact (vecSupport_smul_subset _ _).trans
            (hm1.trans (subset_supportExpandStep A _))

private lemma geom_sum_succ_mul (s q : ℕ) :
    s * (∑ t ∈ Finset.range q, (s + 1) ^ t) + 1 = (s + 1) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm (s * (s + 1) ^ q) 1, ← add_assoc, ih]
    ring

private lemma pow_three_le_four_mul_two_pow (q : ℕ) : q ^ 3 ≤ 4 * 2 ^ q := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rcases lt_or_ge q 4 with hlt | hge
    · interval_cases q <;> norm_num
    · have hstep : (q + 1) ^ 3 ≤ 2 * q ^ 3 := by
        have h1 : 3 * q ^ 2 + 3 * q + 1 ≤ q ^ 3 := by nlinarith
        linarith
      calc
        (q + 1) ^ 3 ≤ 2 * q ^ 3 := hstep
        _ ≤ 2 * (4 * 2 ^ q) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (q + 1) := by rw [pow_succ]; ring

/-- **Proposition (`prop:informal_introduction`)**: Under `HasMaxColRowNnz A s` and the hypotheses
of `thm:gap_indep` with `q := Nat.ceil ((1 / √(8ε)) * log (4 / |⟪v₁, x₀⟫|²)) + 1` and
`C := vecNnz x₀ * (s + 1) ^ q`, running Lanczos at depth `q - 1` produces `(lamHat, vHat)`
satisfying `(1 - ε) * |l₁| ≤ |lamHat| ≤ |l₁|`, keeps every Lanczos vector supported in
`greedySupportSeq A (vecSupport x₀) t` (`t < q`), accesses at most `C` matrix entries across
iterations `0 .. q - 1` (with at most `C` active columns), and satisfies
`(lanczosEffDim A x₀ (q - 1)) ^ 3 ≤ 4 * C`. -/
theorem prop_informal_introduction {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {s : ℕ}
    (hs : HasMaxColRowNnz A s)
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1) (hov : ⟪v₁, x₀⟫_𝕜 ≠ 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let q := Nat.ceil ((1 / Real.sqrt (8 * ε)) * Real.log (4 / ‖⟪v₁, x₀⟫_𝕜‖ ^ 2)) + 1
    let C := vecNnz x₀ * (s + 1) ^ q
    let lamHat := (lanczosEstimate A hA x₀ (q - 1)).1
    ((1 - ε) * |l₁| ≤ |lamHat| ∧ |lamHat| ≤ |l₁|) ∧
      (∀ t < q, vecSupport (Matrix.lanczosVec A x₀ t) ⊆
        greedySupportSeq A (vecSupport x₀) t) ∧
      (greedySupportSeq A (vecSupport x₀) (q - 1)).card ≤ C ∧
      (∑ t ∈ Finset.range q, ∑ j ∈ greedySupportSeq A (vecSupport x₀) t,
        (@Finset.filter ι (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card) ≤ C ∧
      (lanczosEffDim A x₀ (q - 1)) ^ 3 ≤ 4 * C := by
  intro q C lamHat
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hx₀)
  have hq_sub : (1 / Real.sqrt (8 * ε)) * Real.log (4 / ‖⟪v₁, x₀⟫_𝕜‖ ^ 2) ≤ ((q - 1 : ℕ) : ℝ) := by
    simpa [q] using Nat.le_ceil ((1 / Real.sqrt (8 * ε)) * Real.log (4 / ‖⟪v₁, x₀⟫_𝕜‖ ^ 2))
  have hout := isLanczosOutput_lanczosEstimate A hA hx₀_ne (q - 1)
  have hacc := thm_gap_indep hl₁ hx₀ hov hε hq_sub hout
  have hsupp : ∀ t < q, vecSupport (Matrix.lanczosVec A x₀ t) ⊆
      greedySupportSeq A (vecSupport x₀) t := fun t _ ↦ vecSupport_lanczosVec_subset A x₀ t
  have hcols : (greedySupportSeq A (vecSupport x₀) (q - 1)).card ≤ C :=
    (greedySupportSeq_card_le hs (vecSupport x₀) (q - 1)).trans (by
      rw [← vecNnz_def]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.sub_le q 1)))
  have hcol_nnz : ∀ j : ι,
      (@Finset.filter ι (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card ≤ s :=
    (hasMaxColRowNnz_def A s).mp hs |>.1
  have hacc_cost : (∑ t ∈ Finset.range q, ∑ j ∈ greedySupportSeq A (vecSupport x₀) t,
      (@Finset.filter ι (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card) ≤ C := by
    calc
      ∑ t ∈ Finset.range q, ∑ j ∈ greedySupportSeq A (vecSupport x₀) t,
          (@Finset.filter ι (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card
          ≤ ∑ t ∈ Finset.range q, ∑ _j ∈ greedySupportSeq A (vecSupport x₀) t, s :=
            Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ hcol_nnz j
      _ = ∑ t ∈ Finset.range q, (greedySupportSeq A (vecSupport x₀) t).card * s :=
            Finset.sum_congr rfl fun t _ ↦ by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range q, vecNnz x₀ * (s + 1) ^ t * s :=
            Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_right s (by
              rw [vecNnz_def]; exact greedySupportSeq_card_le hs (vecSupport x₀) t)
      _ = vecNnz x₀ * (s * ∑ t ∈ Finset.range q, (s + 1) ^ t) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ vecNnz x₀ * (s + 1) ^ q :=
            Nat.mul_le_mul_left _ (by linarith [geom_sum_succ_mul s q])
  have hops : (lanczosEffDim A x₀ (q - 1)) ^ 3 ≤ 4 * C := by
    have hx₀_nnz : 1 ≤ vecNnz x₀ := vecNnz_pos_of_ne_zero hx₀_ne
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hA0 : A = 0 := by
        ext i j
        by_contra hij
        have hmem : i ∈ @Finset.filter ι (fun r ↦ A r j ≠ 0)
            (Classical.decPred _) Finset.univ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hij
        have hpos : 0 < (@Finset.filter ι (fun r ↦ A r j ≠ 0)
            (Classical.decPred _) Finset.univ).card := Finset.card_pos.mpr ⟨i, hmem⟩
        have h0 := hcol_nnz j
        omega
      have hbd1 : Matrix.krylovBreakdownIdx A x₀ ≤ 1 := by
        have hAx₀ : Polynomial.aeval A.toEuclideanLin (Polynomial.X : 𝕜[X]) x₀ = 0 := by simp [hA0]
        simpa using Matrix.krylovBreakdownIdx_le_of_aeval_eq_zero A x₀
          Polynomial.X_ne_zero hAx₀
      have heff1 : lanczosEffDim A x₀ (q - 1) ≤ 1 :=
        (lanczosEffDim_le_krylovBreakdownIdx A x₀ (q - 1)).trans hbd1
      have h1 : 1 ≤ vecNnz x₀ * (0 + 1) ^ q := by simpa using hx₀_nnz
      calc
        (lanczosEffDim A x₀ (q - 1)) ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left heff1 3
        _ ≤ 4 * (vecNnz x₀ * (0 + 1) ^ q) := by omega
    · have heff_q : lanczosEffDim A x₀ (q - 1) ≤ q := by
        rw [lanczosEffDim_def]; exact (min_le_left _ _).trans (by omega)
      calc
        (lanczosEffDim A x₀ (q - 1)) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left heff_q 3
        _ ≤ 4 * 2 ^ q := pow_three_le_four_mul_two_pow q
        _ ≤ 4 * (s + 1) ^ q :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.succ_le_succ hs_pos) q)
        _ ≤ 4 * (vecNnz x₀ * (s + 1) ^ q) :=
            Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hx₀_nnz)
  exact ⟨hacc, hsupp, hcols, hacc_cost, hops⟩

/-- Every vector in the Krylov subspace `K_{q+1}(A, x₀)` has support contained in
`greedySupportSeq A (vecSupport x₀) q` (`alg:greedy`, `paper.tex` L194--198). -/
theorem krylovSubspace_subset_support_greedySupportSeq (A : Matrix ι ι 𝕜)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) {y : EuclideanSpace 𝕜 ι}
    (hy : y ∈ Module.End.krylovSubspace A.toEuclideanLin x₀ (q + 1)) :
    vecSupport y ⊆ greedySupportSeq A (vecSupport x₀) q := by
  rw [Module.End.krylovSubspace_def] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨j, hj, rfl⟩
    exact (vecSupport_pow_toEuclideanLin_subset A x₀ j).trans
      (greedySupportSeq_mono A _ (Nat.le_of_lt_succ hj))
  · simp
  · intro u v _ _ hu hv i hi
    rw [mem_vecSupport_iff] at hi
    by_cases hui : u.ofLp i = 0
    · exact hv ((mem_vecSupport_iff v i).mpr fun hvi ↦ hi (by simp [hui, hvi]))
    · exact hu ((mem_vecSupport_iff u i).mpr hui)
  · intro c u _ hu
    exact (vecSupport_smul_subset c u).trans hu

/-- **Krylov comparison against unsparsified submatrix selection (`alg:greedy`)**: at Krylov depth
`q`, the Lanczos estimate `|lamLanc|` never exceeds the leading eigenvalue magnitude `|lamGreedy|`
of the principal submatrix selected by `greedySupportSeq A (vecSupport x₀) q`. -/
theorem abs_lanczos_le_greedySubmatrix {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) {lamLanc lamGreedy : ℝ}
    {vLanc vGreedy : EuclideanSpace 𝕜 ι}
    (hlanc : IsLanczosOutput A hA x₀ q lamLanc vLanc)
    (hgreedy : IsGreedySubmatrixOutput A hA (vecSupport x₀) q lamGreedy vGreedy) :
    |lamLanc| ≤ |lamGreedy| := by
  obtain ⟨hvLanc_norm, hvLanc_ray⟩ := isLanczosOutput_norm_and_rayleigh hlanc
  rw [isLanczosOutput_def] at hlanc
  obtain ⟨vTilde, -, rfl⟩ := hlanc
  let S := greedySupportSeq A (vecSupport x₀) q
  let k := lanczosEffDim A x₀ q
  have hv_mem_span : WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp) ∈
      Submodule.span 𝕜 (Set.range fun r : Fin k ↦ Matrix.lanczosVec A x₀ r) := by
    change (lanczosMatrixQ A x₀ q).toEuclideanLin vTilde ∈ _
    rw [toEuclideanLin_lanczosMatrixQ_eq_sum]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin x₀ k) = k :=
    Matrix.krylovSubspace_finrank_eq_of_le A x₀ (lanczosEffDim_le_krylovBreakdownIdx A x₀ q)
  rw [Matrix.span_lanczosVec_eq_krylovSubspace hA hdim] at hv_mem_span
  have hk_le : k ≤ q + 1 := by
    change lanczosEffDim A x₀ q ≤ q + 1
    rw [lanczosEffDim_def]
    exact min_le_left _ _
  have hv_krylov : WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp) ∈
      Module.End.krylovSubspace A.toEuclideanLin x₀ (q + 1) :=
    Module.End.krylovSubspace_mono A.toEuclideanLin x₀ hk_le hv_mem_span
  have hv_supp : vecSupport (WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp)) ⊆ S :=
    krylovSubspace_subset_support_greedySupportSeq A x₀ q hv_krylov
  have hinner_eq := inner_toEuclideanLin_embedPrincipalSubmatrix_eq_of_support A hv_supp
  have hgreedy_lead := isGreedySubmatrixOutput_isLeadingEigenpair_embedPrincipalSubmatrix hgreedy
  have hbd := abs_re_inner_toEuclideanLin_le hgreedy_lead
    (WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp))
  rw [hinner_eq, hvLanc_ray, hvLanc_norm, one_pow, mul_one] at hbd
  exact hbd

/-- Every unsparsified greedy submatrix eigenvalue estimate `lamGreedy` satisfies
`|lamGreedy| ≤ |l₁|`. -/
theorem abs_greedySubmatrix_le {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (S₀ : Finset ι) (q : ℕ) {lamGreedy : ℝ} {vGreedy : EuclideanSpace 𝕜 ι}
    (hgreedy : IsGreedySubmatrixOutput A hA S₀ q lamGreedy vGreedy) :
    |lamGreedy| ≤ |l₁| := by
  have hlead := isGreedySubmatrixOutput_isLeadingEigenpair_embedPrincipalSubmatrix hgreedy
  have hv_eig := ((isLeadingEigenpair_def _ _ _ _).mp hlead).1
  rw [isEigenpair_def] at hv_eig
  obtain ⟨hv_norm, hv_eq⟩ := hv_eig
  have hsupp : vecSupport vGreedy ⊆ greedySupportSeq A S₀ q :=
    vecSupport_of_isGreedySubmatrixOutput hgreedy
  have hinner_eq := inner_toEuclideanLin_embedPrincipalSubmatrix_eq_of_support A hsupp
  have hray : RCLike.re ⟪vGreedy, A.toEuclideanLin vGreedy⟫_𝕜 = lamGreedy := by
    rw [← hinner_eq, hv_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hbd := abs_re_inner_toEuclideanLin_le hl₁ vGreedy
  rw [hray, hv_norm, one_pow, mul_one] at hbd
  exact hbd

/-- **Eigenvalue accuracy comparison (`paper.tex` L198)**: at Krylov depth `q`, the leading
eigenvalue error `|l₁| - |lamGreedy|` of unsparsified submatrix selection (`alg:greedy`) is at most
the Lanczos error `|l₁| - |lamLanc|`. -/
theorem abs_sub_abs_greedySubmatrix_le_lanczos {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) {lamLanc lamGreedy : ℝ}
    {vLanc vGreedy : EuclideanSpace 𝕜 ι}
    (hlanc : IsLanczosOutput A hA x₀ q lamLanc vLanc)
    (hgreedy : IsGreedySubmatrixOutput A hA (vecSupport x₀) q lamGreedy vGreedy) :
    |l₁| - |lamGreedy| ≤ |l₁| - |lamLanc| := by
  have hgreedy_le := abs_greedySubmatrix_le hl₁ (vecSupport x₀) q hgreedy
  have hlanc_le := (abs_lanczos_le_greedySubmatrix x₀ q hlanc hgreedy).trans hgreedy_le
  rw [← abs_of_nonneg (sub_nonneg.mpr hgreedy_le), ← abs_of_nonneg (sub_nonneg.mpr hlanc_le)]
  exact abs_le_abs (sub_le_sub_left (abs_lanczos_le_greedySubmatrix x₀ q hlanc hgreedy) |l₁|)
    (by linarith only [hgreedy_le, hlanc_le])

end SparseComplexityAndContainment

end Papers.arxiv_2610_14620
