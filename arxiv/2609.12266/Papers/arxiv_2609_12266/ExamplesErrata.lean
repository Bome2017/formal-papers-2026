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

public import Papers.arxiv_2609_12266.Defs
public import Papers.arxiv_2609_12266.SMBackwardError
public import Papers.arxiv_2609_12266.SMForwardError
public import Papers.arxiv_2609_12266.MSMBackwardError
public import Papers.arxiv_2609_12266.MSMForwardError

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Joint Non-Vacuity Witness and Source Discrepancy Counterexamples

This module provides a joint non-vacuity witness showing that all hypotheses of the SM and MSM
error-bound theorems are simultaneously satisfiable on a nontrivial rank-one update, together with
five formal counterexamples witnessing source discrepancies in `arXiv:2609.12266`, proved
strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_12266.msm_sm_joint_nonvacuity_fin_two`: concrete `Fin 2` witness satisfying
  both `IsSMFloatOutput` and `IsMSMFloatOutput` together with all smallness and positivity
  hypotheses.
- `Papers.arxiv_2609_12266.erratum_thm43_missing_c3_smallness`: counterexample to the stated
  `Theorem 4.3` bound (`thm:MSM_FerrBnd`, `eq:MSM_FerrBnd`) when `msmConstC3 * epsM * κ(B) < 1`
  is omitted even though `epsM * msmTildeC3 * κ(B) < 1`.
- `Papers.arxiv_2609_12266.erratum_cor44_c5_gt_c6`: counterexample to the `Corollary 4.4` claim
  `c_5 ≤ c_6`.
- `Papers.arxiv_2609_12266.erratum_lemmaA1_second_order`: counterexample showing failure of the
  first-order inequality `‖ΔB‖ ≤ epsM * smTildeC1 * ‖B‖` (and `epsM * msmTildeC3 * ‖B‖`) from
  `Appendix Lemma A.1` (`lem:C_B_prime`) when $O(\varepsilon_M^2)$ terms are dropped.
- `Papers.arxiv_2609_12266.erratum_thm21_division_bound`: proof that `k₂ = (1 + u)/(1 - u) - 1`
  satisfies `FloatingPoint.IsThetaProd u 2 k₂` while violating both `(1 + u)^2 ≥ |1 + k₂|` and
  `2*u + u^2 ≥ |k₂|` in the intermediate division argument of `Theorem 2.1` (`thm:SM-back-bnd`).
- `Papers.arxiv_2609_12266.erratum_sec43_sm_backward_growthFactor`: family of counterexamples
  showing that `smBackwardGrowthFactor < 1` (`SMbackStabCriterion:eq`) does not imply
  `ω(x_hat) = O(epsM)` without also controlling `(‖A‖ + ‖u‖‖v‖) / ‖B‖`.

## Source correspondence

- `MSM.tex`:
  - `Theorem 2.1` (`thm:SM-back-bnd`, L476–490): `erratum_thm21_division_bound`.
  - `Theorem 4.3` (`thm:MSM_FerrBnd`, `eq:MSM_FerrBnd`, L1747–1757):
    `erratum_thm43_missing_c3_smallness`.
  - `Corollary 4.4` (L1898–1907): `erratum_cor44_c5_gt_c6`.
  - Section 4.3 (`SMbackStabCriterion:eq`, L1925–1929): `erratum_sec43_sm_backward_growthFactor`.
  - `Appendix Lemma A.1` (`lem:C_B_prime`, L2458–2479): `erratum_lemmaA1_second_order`.
-/

public section

namespace Papers.arxiv_2609_12266

open scoped Matrix.Norms.L2Operator

/-! ### Private `Fin 2` linear-algebra and floating-point helpers -/

section Helpers

private lemma norm_toLp_fin_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma toLp_fin_two_ne_zero_of_fst {a b : ℝ} (ha : a ≠ 0) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦
  ha (by simpa using congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0)

private lemma toEuclideanLin_fin_two_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    M.toEuclideanLin (WithLp.toLp 2 ![a, b]) =
      WithLp.toLp 2 ![M 0 0 * a + M 0 1 * b, M 1 0 * a + M 1 1 * b] := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma l2_opNorm_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.diagonal ![a, b]‖ = max a b := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_)
    (max_le ?_ ?_)
  · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  · simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0
  · simpa [Real.norm_eq_abs, abs_of_nonneg hb] using norm_le_pi_norm ![a, b] 1

private lemma l2_opNorm_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1, l2_opNorm_diagonal_fin_two zero_le_one zero_le_one, max_self]

private lemma isUnit_diagonal_fin_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (Matrix.diagonal ![a, b]) := by
  refine ⟨⟨Matrix.diagonal ![a, b], Matrix.diagonal ![a⁻¹, b⁻¹], ?_, ?_⟩, rfl⟩
  · rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 2 ↦ (![a, b] i) * (![a⁻¹, b⁻¹] i)) = 1 := by
      funext i; fin_cases i <;> simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
    rw [h]; rfl
  · rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 2 ↦ (![a⁻¹, b⁻¹] i) * (![a, b] i)) = 1 := by
      funext i; fin_cases i <;> simp [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]
    rw [h]; rfl

private lemma flDot_fin_two (v y δ η : Fin 2 → ℝ) :
    FloatingPoint.flDot v y δ η =
      (v 0 * y 0 * (1 + δ 0) + v 1 * y 1 * (1 + δ 1)) * (1 + η 1) := by
  rw [FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ (n := 0), FloatingPoint.flSum_one]
  rfl

private lemma isNormwiseBackwardStableSolve_of_exact {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {rhs x_hat : EuclideanSpace ℝ (Fin n)} {c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps : 0 ≤ epsM) (hx : A.toEuclideanLin x_hat = rhs) :
    IsNormwiseBackwardStableSolve A rhs x_hat c_s epsM := by
  rw [isNormwiseBackwardStableSolve_iff]
  refine ⟨0, 0, by simpa using hx, ?_, ?_⟩ <;> simp [mul_nonneg, hc_s, heps]

private lemma quad_combo_le {a a_max b b_max D Dq : ℝ} (ha : a ≤ a_max) (hb : b ≤ b_max)
    (hD : 1 / 2 ≤ D) (hDq : 1 / 2 ≤ Dq) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    0 ≤ a / Dq + b / (D * Dq) ∧ a / Dq + b / (D * Dq) ≤ 2 * a_max + 4 * b_max := by
  have hD_pos : 0 < D := by linarith
  have hDq_pos : 0 < Dq := by linarith
  have h1 : a / Dq ≤ 2 * a_max :=
    (div_le_div₀ (by linarith) ha (by norm_num) hDq).trans_eq (by ring)
  have hDDq : 1 / 4 ≤ D * Dq := by nlinarith
  have h2 : b / (D * Dq) ≤ 4 * b_max :=
    (div_le_div₀ (by linarith) hb (by norm_num) hDDq).trans_eq (by ring)
  exact ⟨by positivity, by linarith⟩

end Helpers

/-! ### 1. Joint non-vacuity of SM and MSM hypotheses -/

/-- Concrete `Fin 2` witness proving joint non-vacuity of `IsSMFloatOutput`, `IsMSMFloatOutput`,
all smallness conditions on `smTildeC1`, `smCheckC1`, `msmTildeC3`, `msmConstC3`, and their
quadratic remainder constants, and both residual lower-bound positivity conditions. -/
theorem msm_sm_joint_nonvacuity_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
    let c_s : ℝ := 1
    let epsM : ℝ := 1 / 1000
    let y_hat : EuclideanSpace ℝ (Fin 2) := b
    let z_hat : EuclideanSpace ℝ (Fin 2) := u
    let d_hat : EuclideanSpace ℝ (Fin 2) := x
    let w_hat : EuclideanSpace ℝ (Fin 2) := x
    let p_hat : EuclideanSpace ℝ (Fin 2) := 0
    let x_hat : EuclideanSpace ℝ (Fin 2) := x
    let α_hat : ℝ := 2
    let β_hat : ℝ := 2
    let θ_hat : ℝ := 1
    let θ1_hat : ℝ := 0
    IsUnit A ∧ IsUnit B ∧ B.toEuclideanLin x = b ∧ b ≠ 0 ∧ x ≠ 0 ∧
    0 ≤ c_s ∧ 0 ≤ epsM ∧ epsM ≤ 1 / 2 ∧ ((2 + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2 ∧
    β_hat ≠ 0 ∧
    IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM ∧
    IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM ∧
    2 * c_s * epsM * A.l2CondNumber < 1 ∧
    epsM * smTildeC1 2 c_s A u v * B.l2CondNumber + smQuadM_B 2 c_s A u v * epsM ^ 2 < 1 ∧
    smCheckC1 2 c_s epsM A u v * epsM * B.l2CondNumber +
      smQuadC_b 2 c_s epsM A u v * epsM ^ 2 < 1 ∧
    epsM * msmTildeC3 c_s A u v * B.l2CondNumber + msmQuadM_B 2 c_s A u v * epsM ^ 2 < 1 ∧
    msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber +
      msmQuadC_2 2 c_s epsM A u v * epsM ^ 2 < 1 ∧
    0 < ‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin B).singularValues (2 - 1))⁻¹ ∧
    0 < ‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; -1 / 2, 1]
  let c_s : ℝ := 1
  let epsM : ℝ := 1 / 1000
  have hB_eq : B = !![2, 0; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, rankOnePerturbed_apply, A, u, v]; norm_num
  have hBBinv : B * Binv = 1 := by
    rw [hB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Binv]; norm_num
  have hBinvB : Binv * B = 1 := by
    rw [hB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Binv]
  have hunitB : IsUnit B := ⟨⟨B, Binv, hBBinv, hBinvB⟩, rfl⟩
  have hBinv_eq : B⁻¹ = Binv := Matrix.inv_eq_right_inv hBBinv
  have hBx : B.toEuclideanLin x = b := by
    rw [hB_eq, toEuclideanLin_fin_two_apply]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b]
  have hA_bs := fun rhs : EuclideanSpace ℝ (Fin 2) ↦
    isNormwiseBackwardStableSolve_of_exact (c_s := c_s) (epsM := epsM) zero_le_one (by norm_num)
      (WithLp.ofLp_injective 2 (by simp [A] : (A.toEuclideanLin rhs).ofLp = rhs.ofLp))
  have hb0 : ∀ _ : Fin 2, |(0 : ℝ)| ≤ epsM := fun _ ↦ by norm_num [epsM]
  have hb1 : |(0 : ℝ)| ≤ epsM := by norm_num [epsM]
  have hα : (2 : ℝ) = FloatingPoint.flDot v.ofLp b.ofLp 0 0 := by rw [flDot_fin_two]; simp [v, b]
  have hβ : (2 : ℝ) = FloatingPoint.flAdd 1 (FloatingPoint.flDot v.ofLp u.ofLp 0 0) 0 := by
    rw [FloatingPoint.flAdd_def, flDot_fin_two]; simp [v, u]; norm_num
  have hθ : (1 : ℝ) = 2 / 2 * (1 + 0) := by norm_num
  have hx_f : ∀ i : Fin 2, x.ofLp i =
      FloatingPoint.flSub (b.ofLp i) (FloatingPoint.flMul (u.ofLp i) 1 0) 0 := by
    intro i; fin_cases i <;>
      simp [x, b, u, FloatingPoint.flSub_def, FloatingPoint.flMul_def]; norm_num
  have hsm : IsSMFloatOutput A u v b b u x 2 2 1 c_s epsM := by
    rw [isSMFloatOutput_iff]
    exact ⟨hA_bs b, hA_bs u, 0, 0, 0, 0, 0, 0, 0, 0,
      hb0, hb0, hb0, hb0, hb1, hb1, hb0, hb0, hα, hβ, hθ, hx_f⟩
  have hmsm : IsMSMFloatOutput A u v b b u x x 0 x 2 2 1 0 c_s epsM := by
    rw [isMSMFloatOutput_iff]
    refine ⟨hA_bs b, hA_bs u, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      hb0, hb0, hb0, hb0, hb1, hb1, hb0, hb0, hb0, hb0, hb1, hb1, hb0, hb0,
      hα, hβ, hθ, hx_f, hA_bs x, ?_, ?_, ?_⟩
    · rw [FloatingPoint.flSub_def, flDot_fin_two]; simp [v, x]
    · intro i; fin_cases i <;> simp [FloatingPoint.flMul_def]
    · intro i; fin_cases i <;> simp [FloatingPoint.flSub_def]
  have hA_norm : ‖A‖ = 1 := l2_opNorm_one_fin_two
  have hu_le : ‖u‖ ≤ 2 := by rw [norm_toLp_fin_two]; norm_num
  have hv_norm : ‖v‖ = 1 := by rw [norm_toLp_fin_two]; norm_num
  have hx_norm : ‖x‖ = 1 := by rw [norm_toLp_fin_two]; norm_num
  have hB_ge : 1 ≤ ‖B‖ := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁ : ‖e₁‖ = 1 := by rw [norm_toLp_fin_two]; norm_num
    have hBe₁ : B.toEuclideanLin e₁ = e₁ := by
      rw [hB_eq, toEuclideanLin_fin_two_apply]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₁]
    have hle := l2_opNorm_toEuclideanLin_le B e₁
    rwa [hBe₁, he₁, mul_one] at hle
  have hB_le : ‖B‖ ≤ 3 := by
    have h := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul B).1
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2 = 6 := by
      rw [hB_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num
    rw [hsum] at h
    exact h.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hBinv_le : ‖B⁻¹‖ ≤ 2 := by
    have h := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul B⁻¹).1
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖B⁻¹ i j‖ ^ 2 = 3 / 2 := by
      rw [hBinv_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [Binv]; norm_num
    rw [hsum] at h
    exact h.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hB_cond_le : B.l2CondNumber ≤ 6 := by
    rw [Matrix.l2CondNumber_def]
    exact (mul_le_mul hB_le hBinv_le (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hAu_le : ‖A‖ + ‖u‖ * ‖v‖ ≤ 3 := by rw [hA_norm, hv_norm, mul_one]; linarith
  have hrat_le : (‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsmT1_le : smTildeC1 2 c_s A u v ≤ 15 := by
    rw [smTildeC1_def]
    have h := mul_le_mul_of_nonneg_left hrat_le (by norm_num : (0 : ℝ) ≤ (2 : ℕ) + 1 + 2)
    linarith
  have hsmMB_le : smQuadM_B 2 c_s A u v ≤ 492 := by
    rw [smQuadM_B_def]
    have h := mul_le_mul hAu_le hBinv_le (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h
      (by norm_num : (0 : ℝ) ≤ 8 * (2 : ℝ) ^ 2 + 8 * 2 + 12 + 1 * (5 * 2 + 12))
    linarith
  have hsm_small1 : epsM * smTildeC1 2 c_s A u v * B.l2CondNumber +
      smQuadM_B 2 c_s A u v * epsM ^ 2 ≤ 1 / 10 := by
    have h1 : epsM * smTildeC1 2 c_s A u v * B.l2CondNumber ≤ 9 / 100 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hsmT1_le (by norm_num : (0 : ℝ) ≤ epsM))
        hB_cond_le (Matrix.l2CondNumber_nonneg B) (by norm_num)).trans_eq (by norm_num [epsM])
    have h2 : smQuadM_B 2 c_s A u v * epsM ^ 2 ≤ 492 / 1000000 :=
      (mul_le_mul_of_nonneg_right hsmMB_le (sq_nonneg epsM)).trans_eq (by norm_num [epsM])
    exact (add_le_add h1 h2).trans (by norm_num)
  have hsmD_ge : 1 / 2 ≤ 1 - epsM * smTildeC1 2 c_s A u v * B.l2CondNumber := by
    have hnn : 0 ≤ smQuadM_B 2 c_s A u v * epsM ^ 2 :=
      mul_nonneg (smQuadM_B_nonneg (n := 2) (by norm_num) A u v) (sq_nonneg epsM)
    have hle : epsM * smTildeC1 2 c_s A u v * B.l2CondNumber ≤ 1 / 10 :=
      (le_add_of_nonneg_right hnn).trans hsm_small1
    linarith only [hle]
  have hsmDq_ge : 1 / 2 ≤ 1 - (epsM * smTildeC1 2 c_s A u v * B.l2CondNumber +
      smQuadM_B 2 c_s A u v * epsM ^ 2) := by linarith only [hsm_small1]
  have hsmC1_le : smCheckC1 2 c_s epsM A u v ≤ 32 := by
    rw [smCheckC1_def]
    have hnum : c_s + smTildeC1 2 c_s A u v ≤ 16 := by linarith [show c_s = 1 from rfl, hsmT1_le]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hsmD_ge).trans_eq (by norm_num)
  have hsmCb_le : smQuadC_b 2 c_s epsM A u v ≤ 48336 := by
    rw [smQuadC_b_def]; dsimp only
    have hMB_nn := smQuadM_B_nonneg (n := 2) (by norm_num : (0 : ℝ) ≤ c_s) A u v
    obtain ⟨hpos_sum, hsum⟩ := quad_combo_le (by norm_num [c_s] : 8 * (2 : ℝ) ^ 2 + 9 * 2 + 12 +
        c_s * (9 * 2 + 12) ≤ 92) (by linarith [show c_s = 1 from rfl] : (c_s + 3) *
        smQuadM_B 2 c_s A u v ≤ 1968) hsmD_ge hsmDq_ge (by norm_num [c_s]) (by positivity)
    have h3 : ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) ≤ 6 :=
      (mul_le_mul hBinv_le hAu_le (by positivity) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul h3 hsum hpos_sum (by norm_num)).trans_eq (by norm_num)
  have hsm_small2 : smCheckC1 2 c_s epsM A u v * epsM * B.l2CondNumber +
      smQuadC_b 2 c_s epsM A u v * epsM ^ 2 < 1 := by
    have h1 : smCheckC1 2 c_s epsM A u v * epsM * B.l2CondNumber ≤ 192 / 1000 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hsmC1_le (by norm_num : (0 : ℝ) ≤ epsM))
        hB_cond_le (Matrix.l2CondNumber_nonneg B) (by norm_num)).trans_eq (by norm_num [epsM])
    have h2 : smQuadC_b 2 c_s epsM A u v * epsM ^ 2 ≤ 48336 / 1000000 :=
      (mul_le_mul_of_nonneg_right hsmCb_le (sq_nonneg epsM)).trans_eq (by norm_num [epsM])
    exact (add_le_add h1 h2).trans_lt (by norm_num)
  have hmsmT3_le : msmTildeC3 c_s A u v ≤ 18 := by
    rw [msmTildeC3_def]
    have h := mul_le_mul_of_nonneg_left hrat_le (by norm_num : (0 : ℝ) ≤ (2 : ℕ) + 1 + 3)
    linarith
  have hmsmMB_le : msmQuadM_B 2 c_s A u v ≤ 324 := by
    rw [msmQuadM_B_def]
    have h := mul_le_mul hAu_le hBinv_le (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h
      (by norm_num : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ 2 + 12 * 2 + 2 * 1 + 20)
    linarith
  have hmsm_small1 : epsM * msmTildeC3 c_s A u v * B.l2CondNumber +
      msmQuadM_B 2 c_s A u v * epsM ^ 2 ≤ 1 / 5 := by
    have h1 : epsM * msmTildeC3 c_s A u v * B.l2CondNumber ≤ 108 / 1000 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hmsmT3_le (by norm_num : (0 : ℝ) ≤ epsM))
        hB_cond_le (Matrix.l2CondNumber_nonneg B) (by norm_num)).trans_eq (by norm_num [epsM])
    have h2 : msmQuadM_B 2 c_s A u v * epsM ^ 2 ≤ 324 / 1000000 :=
      (mul_le_mul_of_nonneg_right hmsmMB_le (sq_nonneg epsM)).trans_eq (by norm_num [epsM])
    exact (add_le_add h1 h2).trans (by norm_num)
  have hmsmD_ge : 1 / 2 ≤ 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber := by
    have hnn : 0 ≤ msmQuadM_B 2 c_s A u v * epsM ^ 2 :=
      mul_nonneg (msmQuadM_B_nonneg (n := 2) (by norm_num) A u v) (sq_nonneg epsM)
    have hle : epsM * msmTildeC3 c_s A u v * B.l2CondNumber ≤ 1 / 5 :=
      (le_add_of_nonneg_right hnn).trans hmsm_small1
    linarith only [hle]
  have hmsmDq_ge : 1 / 2 ≤ 1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber +
      msmQuadM_B 2 c_s A u v * epsM ^ 2) := by linarith only [hmsm_small1]
  have hmsmC3_le : msmConstC3 c_s epsM A u v ≤ 40 := by
    rw [msmConstC3_def]
    have hnum : 1 + c_s + msmTildeC3 c_s A u v ≤ 20 := by
      linarith [show c_s = 1 from rfl, hmsmT3_le]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hmsmD_ge).trans_eq (by norm_num)
  have hmsmCb_le : msmQuadC_b 2 c_s epsM A u v ≤ 14444 := by
    rw [msmQuadC_b_def]; dsimp only
    have hMB_nn := msmQuadM_B_nonneg (n := 2) (by norm_num : (0 : ℝ) ≤ c_s) A u v
    obtain ⟨hpos_sum, hsum⟩ := quad_combo_le (by norm_num [c_s] : 4 * (2 : ℝ) ^ 2 + 48 * 2 +
        47 * c_s + 212 ≤ 371) (by linarith [show c_s = 1 from rfl] : ((2 : ℝ) + c_s + 2) *
        msmQuadM_B 2 c_s A u v ≤ 1620) hmsmD_ge hmsmDq_ge (by norm_num [c_s]) (by positivity)
    exact (mul_le_mul hBinv_le hsum hpos_sum (by norm_num)).trans_eq (by norm_num)
  have hmsmC2_le : msmQuadC_2 2 c_s epsM A u v ≤ 115552 := by
    rw [msmQuadC_2_def]
    have hcoef : ‖B‖ + ‖A‖ + ‖u‖ * ‖v‖ + ‖u‖ ≤ 8 := by linarith [hB_le, hAu_le, hu_le]
    have hsmallB : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
        msmQuadM_B 2 c_s A u v * epsM ^ 2 < 1 :=
      hmsm_small1.trans_lt (by norm_num)
    exact (mul_le_mul hcoef hmsmCb_le
      (msmQuadC_b_nonneg (by norm_num : (0 : ℝ) ≤ c_s) A u v hsmallB)
      (by norm_num)).trans_eq (by norm_num)
  have hmsm_small2 : msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber +
      msmQuadC_2 2 c_s epsM A u v * epsM ^ 2 < 1 := by
    have h1 : msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber ≤ 240 / 1000 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hmsmC3_le (by norm_num : (0 : ℝ) ≤ epsM))
        hB_cond_le (Matrix.l2CondNumber_nonneg B) (by norm_num)).trans_eq (by norm_num [epsM])
    have h2 : msmQuadC_2 2 c_s epsM A u v * epsM ^ 2 ≤ 115552 / 1000000 :=
      (mul_le_mul_of_nonneg_right hmsmC2_le (sq_nonneg epsM)).trans_eq (by norm_num [epsM])
    exact (add_le_add h1 h2).trans_lt (by norm_num)
  have hres0 : B.linearResidual b x = 0 := by rw [← hBx]; exact Matrix.linearResidual_self B x
  refine ⟨isUnit_one, hunitB, hBx, toLp_fin_two_ne_zero_of_fst (by norm_num),
    toLp_fin_two_ne_zero_of_fst (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hsm, hmsm, ?_, ?_, hsm_small2, ?_, hmsm_small2, ?_, ?_⟩
  · rw [Matrix.l2CondNumber_one]; norm_num
  · exact hsm_small1.trans_lt (by norm_num)
  · exact hmsm_small1.trans_lt (by norm_num)
  · rw [hres0, norm_zero, zero_mul, sub_zero, hx_norm]; norm_num
  · rw [hres0, norm_zero, zero_mul, sub_zero, hx_norm, mul_one]; linarith

/-! ### 2. Counterexamples to source discrepancies -/

/-- Counterexample refuting `Theorem 4.3` (`thm:MSM_FerrBnd`, `eq:MSM_FerrBnd`,
`MSM.tex` L1747–1757) when the smallness condition `msmConstC3 * epsM * B.l2CondNumber < 1` is
omitted even though `epsM * msmTildeC3 * B.l2CondNumber < 1` holds
(`6 / 11 < 1` vs. `8 / 5 > 1`). -/
theorem erratum_thm43_missing_c3_smallness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : EuclideanSpace ℝ (Fin 2) := b
    let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
    let c_s : ℝ := 1
    let epsM : ℝ := 1 / 11
    let y_hat : EuclideanSpace ℝ (Fin 2) := b
    let z_hat : EuclideanSpace ℝ (Fin 2) := 0
    let d_hat : EuclideanSpace ℝ (Fin 2) := b
    let w_hat : EuclideanSpace ℝ (Fin 2) := b
    let p_hat : EuclideanSpace ℝ (Fin 2) := 0
    let x_hat : EuclideanSpace ℝ (Fin 2) := (1 + epsM) • b
    let α_hat : ℝ := 0
    let β_hat : ℝ := 1
    let θ_hat : ℝ := 0
    let θ1_hat : ℝ := 0
    IsUnit A ∧ IsUnit B ∧ B.toEuclideanLin x = b ∧
    0 ≤ c_s ∧ 0 ≤ epsM ∧ ((2 + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2 ∧
    epsM * msmTildeC3 c_s A u v * B.l2CondNumber < 1 ∧
    β_hat ≠ 0 ∧
    IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM ∧
    1 < msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber ∧
    (epsM * B.l2CondNumber / (1 - msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber)) *
      (msmConstC3 c_s epsM A u v * ‖x_hat‖ + msmConstC4 c_s epsM A u v * ‖p_hat‖ +
        msmConstC5 c_s epsM A u v * (|θ_hat| + |θ1_hat|)) < ‖x_hat - x‖ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c_s : ℝ := 1
  let epsM : ℝ := 1 / 11
  let x_hat : EuclideanSpace ℝ (Fin 2) := (1 + epsM) • b
  have hB_eq : rankOnePerturbed A (0 : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
    rw [rankOnePerturbed_def]; simp [A]
  have hA_norm : ‖A‖ = 1 := l2_opNorm_one_fin_two
  have hb_norm : ‖b‖ = 1 := by rw [norm_toLp_fin_two]; norm_num
  have hAx : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin b = b :=
    WithLp.ofLp_injective 2 (by simp)
  have hmT3 : msmTildeC3 c_s A 0 0 = 6 := by
    rw [msmTildeC3_def, hB_eq, hA_norm]; norm_num [c_s]
  have hcond : (rankOnePerturbed A (0 : EuclideanSpace ℝ (Fin 2)) 0).l2CondNumber = 1 := by
    rw [hB_eq, Matrix.l2CondNumber_one]
  have hC3 : msmConstC3 c_s epsM A 0 0 = 88 / 5 := by
    rw [msmConstC3_def, hmT3, hcond]; norm_num [c_s, epsM]
  have hmsm : IsMSMFloatOutput A 0 0 b b 0 b b 0 x_hat 0 1 0 0 c_s epsM := by
    rw [isMSMFloatOutput_iff]
    refine ⟨isNormwiseBackwardStableSolve_of_exact zero_le_one (by norm_num) hAx,
      isNormwiseBackwardStableSolve_of_exact zero_le_one (by norm_num) (by simp),
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ epsM, ?_⟩
    have hb0 : ∀ _ : Fin 2, |(0 : ℝ)| ≤ epsM := fun _ ↦ by norm_num [epsM]
    have hb1 : |(0 : ℝ)| ≤ epsM := by norm_num [epsM]
    refine ⟨hb0, hb0, hb0, hb0, hb1, hb1, hb0, hb0, hb0, hb0, hb1, hb1, hb0,
      fun _ ↦ by simp [abs_of_nonneg, epsM], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [flDot_fin_two]; simp
    · rw [FloatingPoint.flAdd_def, flDot_fin_two]; simp
    · norm_num
    · intro i; fin_cases i <;> simp [FloatingPoint.flSub_def, FloatingPoint.flMul_def]
    · exact isNormwiseBackwardStableSolve_of_exact zero_le_one (by norm_num) hAx
    · rw [FloatingPoint.flSub_def, flDot_fin_two]; simp
    · intro i; fin_cases i <;> simp [FloatingPoint.flMul_def]
    · intro i; fin_cases i <;> (simp [x_hat, FloatingPoint.flSub_def]; ring)
  refine ⟨isUnit_one, by rw [hB_eq]; exact isUnit_one, by rw [hB_eq]; exact hAx,
    by norm_num, by norm_num, by norm_num [epsM], ?_, by norm_num, hmsm, ?_, ?_⟩
  · rw [hmT3, hcond]; norm_num [epsM]
  · rw [hC3, hcond]; norm_num [epsM]
  · have hxhat_norm : ‖x_hat‖ = 12 / 11 := by
      rw [norm_smul, hb_norm, Real.norm_eq_abs, mul_one]; norm_num [epsM]
    have hdiff_norm : ‖x_hat - b‖ = 1 / 11 := by
      have hsub : x_hat - b = epsM • b := by dsimp only [x_hat]; rw [add_smul, one_smul]; abel
      rw [hsub, norm_smul, hb_norm, Real.norm_eq_abs, mul_one]; norm_num [epsM]
    rw [hC3, hcond, hxhat_norm, hdiff_norm]
    norm_num [epsM]

/-- Counterexample refuting the `Corollary 4.4` claim `c_5 ≤ c_6` (`MSM.tex` L1898–1907). -/
theorem erratum_cor44_c5_gt_c6 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20, 0]
    let v : EuclideanSpace ℝ (Fin 2) := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
    let c_s : ℝ := 1
    let epsM : ℝ := 1 / 100
    IsUnit A ∧ IsUnit B ∧ 0 ≤ c_s ∧ 0 ≤ epsM ∧
    epsM * msmTildeC3 c_s A u v * B.l2CondNumber < 1 ∧
    msmConstC6 c_s epsM A u v < msmConstC5 c_s epsM A u v := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20, 0]
  let c_s : ℝ := 1
  let epsM : ℝ := 1 / 100
  have hB_eq : rankOnePerturbed A u 0 = 1 := by rw [rankOnePerturbed_def]; simp [A]
  have hA_norm : ‖A‖ = 1 := l2_opNorm_one_fin_two
  have hu_norm : ‖u‖ = 20 := by
    rw [norm_toLp_fin_two, show (20 : ℝ) ^ 2 + 0 ^ 2 = 20 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hcond : (rankOnePerturbed A u 0).l2CondNumber = 1 := by
    rw [hB_eq, Matrix.l2CondNumber_one]
  have hmT3 : msmTildeC3 c_s A u 0 = 6 := by
    rw [msmTildeC3_def, hB_eq, hA_norm]; norm_num [c_s]
  have hmT4 : msmTildeC4 c_s A u 0 = 10 := by
    rw [msmTildeC4_def, hB_eq, hA_norm]; norm_num [c_s]
  have hmT5 : msmTildeC5 c_s A u 0 = 20 := by
    rw [msmTildeC5_def, hB_eq, hA_norm, hu_norm]; norm_num [c_s]
  refine ⟨isUnit_one, by rw [hB_eq]; exact isUnit_one, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hmT3, hcond]; norm_num [epsM]
  · rw [msmConstC6_def, msmConstC5_def, hmT3, hmT4, hmT5, hcond]; norm_num [c_s, epsM]

/-- Counterexample witnessing failure of the literal inequality
`‖ΔB‖ ≤ epsM * smTildeC1 * ‖B‖` (and `epsM * msmTildeC3 * ‖B‖`) from `Appendix Lemma A.1`
(`lem:C_B_prime`, `MSM.tex` L2458–2479) when $O(\varepsilon_M^2)$ terms are dropped. -/
theorem erratum_lemmaA1_second_order :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
    let c_s : ℝ := 1
    let epsM : ℝ := 1 / 10
    let y_hat : EuclideanSpace ℝ (Fin 2) := (100 : ℝ) • u
    let z_hat : EuclideanSpace ℝ (Fin 2) := (110 : ℝ) • u
    let Δ₂A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Δ₁u : EuclideanSpace ℝ (Fin 2) := epsM • u
    let δ_β : Fin 2 → ℝ := fun _ ↦ epsM
    let η_β : Fin 2 → ℝ := fun _ ↦ epsM
    let d_3 : Fin 2 → ℝ := fun _ ↦ -epsM
    let d_4 : Fin 2 → ℝ := fun _ ↦ -epsM
    let α_hat : ℝ := 100
    let β_hat : ℝ := 1341 / 10
    let θ_hat : ℝ := α_hat / β_hat
    let x_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
      FloatingPoint.flSub (y_hat.ofLp i)
        (FloatingPoint.flMul (z_hat.ofLp i) θ_hat (d_3 i)) (d_4 i)
    IsUnit A ∧ IsUnit B ∧ ((2 : ℝ) * epsM < 1) ∧ β_hat ≠ 0 ∧
    IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM ∧
    ∀ d_z : Fin 2 → ℝ,
      FloatingPoint.flDot v.ofLp z_hat.ofLp δ_β η_β =
        dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp) →
      (∀ i, 1 + d_z i ≠ 0) →
      let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := diagPertMatrix d_z
      let Θ₃ : Matrix (Fin 2) (Fin 2) ℝ := diagPertMatrix d_3
      let Θ₄ : Matrix (Fin 2) (Fin 2) ℝ := diagPertMatrix d_4
      let ΔA : Matrix (Fin 2) (Fin 2) ℝ := (A + Δ₂A) * Θ₃⁻¹ * Θ₄⁻¹ - A
      let Δu : EuclideanSpace ℝ (Fin 2) := Δ₁u
      let Δv : EuclideanSpace ℝ (Fin 2) :=
        (Matrix.transpose (Θ₂ * Θ₃⁻¹ * Θ₄⁻¹ - 1)).toEuclideanLin v
      let ΔB : Matrix (Fin 2) (Fin 2) ℝ :=
        ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
          Matrix.vecMulVec Δu.ofLp Δv.ofLp
      epsM * smTildeC1 2 c_s A u v * ‖B‖ < ‖ΔB‖ ∧
        epsM * msmTildeC3 c_s A u v * ‖B‖ < ‖ΔB‖ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
  let c_s : ℝ := 1
  let epsM : ℝ := 1 / 10
  let y_hat : EuclideanSpace ℝ (Fin 2) := (100 : ℝ) • u
  let z_hat : EuclideanSpace ℝ (Fin 2) := (110 : ℝ) • u
  let Δ₁u : EuclideanSpace ℝ (Fin 2) := epsM • u
  let δ_β : Fin 2 → ℝ := fun _ ↦ epsM
  let η_β : Fin 2 → ℝ := fun _ ↦ epsM
  let d_3 : Fin 2 → ℝ := fun _ ↦ -epsM
  let d_4 : Fin 2 → ℝ := fun _ ↦ -epsM
  let α_hat : ℝ := 100
  let β_hat : ℝ := 1341 / 10
  let θ_hat : ℝ := α_hat / β_hat
  let x_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
    FloatingPoint.flSub (y_hat.ofLp i)
      (FloatingPoint.flMul (z_hat.ofLp i) θ_hat (d_3 i)) (d_4 i)
  have hA_diag : A = Matrix.diagonal ![1 / 100, 1 / 100] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hunitA : IsUnit A := by
    rw [hA_diag]; exact isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hB_diag : B = Matrix.diagonal ![101 / 100, 1 / 100] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, rankOnePerturbed_apply, A, u, v]; norm_num
  have hunitB : IsUnit B := by
    rw [hB_diag]; exact isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hA_norm : ‖A‖ = 1 / 100 := by
    rw [hA_diag, l2_opNorm_diagonal_fin_two (by norm_num) (by norm_num), max_self]
  have hu_norm : ‖u‖ = 1 := by rw [norm_toLp_fin_two]; norm_num
  have hy_exact : A.toEuclideanLin y_hat = b := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [A, y_hat, u, b, Matrix.toEuclideanLin]
  have hz_bs : IsNormwiseBackwardStableSolve A u z_hat c_s epsM := by
    rw [isNormwiseBackwardStableSolve_iff]
    refine ⟨0, Δ₁u, ?_, by rw [norm_zero]; positivity, ?_⟩
    · apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [A, z_hat, u, Δ₁u, epsM, Matrix.toEuclideanLin]; norm_num
    · rw [norm_smul, hu_norm, Real.norm_eq_abs]; norm_num [c_s, epsM]
  have hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM := by
    rw [isSMFloatOutput_iff]
    refine ⟨isNormwiseBackwardStableSolve_of_exact zero_le_one (by norm_num) hy_exact, hz_bs,
      0, 0, δ_β, η_β, 0, 0, d_3, d_4, ?_⟩
    refine ⟨fun _ ↦ by norm_num [epsM], fun _ ↦ by norm_num [epsM],
      fun _ ↦ by norm_num [δ_β, epsM], fun _ ↦ by norm_num [η_β, epsM],
      by norm_num [epsM], by norm_num [epsM],
      fun _ ↦ by norm_num [d_3, epsM], fun _ ↦ by norm_num [d_4, epsM], ?_, ?_, ?_, ?_⟩
    · rw [flDot_fin_two]; simp [v, y_hat, u, α_hat]
    · rw [FloatingPoint.flAdd_def, flDot_fin_two]
      simp [v, z_hat, u, δ_β, η_β, β_hat, epsM]; norm_num
    · simp [θ_hat]
    · intro i; simp [x_hat]
  refine ⟨hunitA, hunitB, by norm_num [epsM], by norm_num [β_hat], hsm, ?_⟩
  intro d_z hdot _
  have hd_z0 : 1 + d_z 0 = 121 / 100 := by
    rw [flDot_fin_two] at hdot
    simp only [dotProduct, Fin.sum_univ_two, diagPertMatrix_def, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply] at hdot
    simp at hdot
    linarith
  have hΘ3_inv : (diagPertMatrix d_3)⁻¹ = diagPertMatrix (fun _ ↦ 1 / 9) := by
    rw [diagPertMatrix_inv_eq (fun _ ↦ by norm_num [d_3, epsM])]
    congr 1; funext i; norm_num [d_3, epsM]
  set Δv := (Matrix.transpose (diagPertMatrix d_z * (diagPertMatrix d_3)⁻¹ *
    (diagPertMatrix d_4)⁻¹ - 1)).toEuclideanLin v
  set ΔB := (A + 0) * (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - A +
    Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δ₁u.ofLp v.ofLp +
    Matrix.vecMulVec Δ₁u.ofLp Δv.ofLp
  have hΔv0 : Δv.ofLp 0 = 40 / 81 := by
    dsimp only [Δv]
    rw [hΘ3_inv, diagPertMatrix_mul, diagPertMatrix_mul, diagPertMatrix_sub_one,
      Matrix.diagonal_transpose]
    change (Matrix.mulVec (Matrix.diagonal _) v.ofLp) 0 = 40 / 81
    rw [Matrix.mulVec_diagonal]; simp [v, hd_z0]; norm_num
  have hΔB00 : ΔB 0 0 = 581 / 900 := by
    have hΔA00 : ((A + 0) * (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - A) 0 0 =
        19 / 8100 := by
      rw [hΘ3_inv, add_zero, mul_assoc, diagPertMatrix_mul]
      simp [A, diagPertMatrix_def]; norm_num
    change ((A + 0) * (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - A) 0 0 +
      u.ofLp 0 * Δv.ofLp 0 + Δ₁u.ofLp 0 * v.ofLp 0 + Δ₁u.ofLp 0 * Δv.ofLp 0 = 581 / 900
    rw [hΔA00, hΔv0]; simp [u, v, Δ₁u, epsM]; norm_num
  have hΔB_ge : 581 / 900 ≤ ‖ΔB‖ := by
    have h := Matrix.norm_apply_le_l2_opNorm ΔB 0 0
    rw [hΔB00, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
    exact h
  have hsm_lhs : epsM * smTildeC1 2 c_s A u v * ‖B‖ = 505 / 1000 := by
    rw [mul_assoc, smTildeC1_mul_norm c_s hunitB, hA_norm, hu_norm]
    norm_num [c_s, epsM]
  have hmsm_lhs : epsM * msmTildeC3 c_s A u v * ‖B‖ = 606 / 1000 := by
    rw [mul_assoc, msmTildeC3_mul_norm c_s hunitB, hA_norm, hu_norm]
    norm_num [c_s, epsM]
  exact ⟨by linarith, by linarith⟩

/-- Refutation of the intermediate division bound claim in the proof of `Theorem 2.1`
(`thm:SM-back-bnd`, `MSM.tex` L476–490): for every `0 < epsM < 1`,
`k₂ := (1 + epsM) / (1 - epsM) - 1` is an `IsThetaProd epsM 2` factor that strictly exceeds both
`(1 + epsM) ^ 2` (in `|1 + k₂|`) and `2 * epsM + epsM ^ 2` (in `|k₂|`). -/
theorem erratum_thm21_division_bound {epsM : ℝ} (h0 : 0 < epsM) (h1 : epsM < 1) :
    let k₂ : ℝ := (1 + epsM) / (1 - epsM) - 1
    FloatingPoint.IsThetaProd epsM 2 k₂ ∧
      (1 + epsM) ^ 2 < |1 + k₂| ∧ 2 * epsM + epsM ^ 2 < |k₂| := by
  dsimp only
  have h1m : 0 < 1 - epsM := sub_pos.mpr h1
  have h1p : 0 < 1 + epsM := by linarith
  have hk₂_theta : FloatingPoint.IsThetaProd epsM 2 ((1 + epsM) / (1 - epsM) - 1) := by
    have hpos : FloatingPoint.IsThetaProd epsM 1 epsM :=
      FloatingPoint.isThetaProd_of_abs_le (le_of_eq (abs_of_pos h0))
    have hneg : FloatingPoint.IsThetaProd epsM 1 (-epsM) :=
      FloatingPoint.isThetaProd_of_abs_le (by rw [abs_neg, abs_of_pos h0])
    simpa [sub_eq_add_neg] using hpos.div hneg
  have h1k₂_eq : 1 + ((1 + epsM) / (1 - epsM) - 1) = (1 + epsM) / (1 - epsM) := by ring
  have hk₂_eq : (1 + epsM) / (1 - epsM) - 1 = (2 * epsM) / (1 - epsM) := by
    field_simp [h1m.ne']; ring
  have h1k₂_gt : (1 + epsM) ^ 2 < |(1 + epsM) / (1 - epsM)| := by
    rw [abs_of_pos (div_pos h1p h1m), lt_div_iff₀ h1m]
    have he2 : 0 < (1 + epsM) * epsM ^ 2 := mul_pos h1p (sq_pos_of_pos h0)
    nlinarith
  have hk₂_gt : 2 * epsM + epsM ^ 2 < |(2 * epsM) / (1 - epsM)| := by
    rw [abs_of_pos (div_pos (by linarith) h1m), lt_div_iff₀ h1m]
    have he3 : 0 < epsM ^ 2 * (1 + epsM) := mul_pos (sq_pos_of_pos h0) h1p
    nlinarith
  refine ⟨hk₂_theta, ?_, ?_⟩
  · rwa [h1k₂_eq]
  · rwa [hk₂_eq]

/-- Family of counterexamples to Section 4.3 `(SMbackStabCriterion:eq)` (`MSM.tex` L1925–1929):
for every `M ≥ 2` and `0 < epsM ≤ 1 / (2 * M)`, the SM growth factor satisfies
`smBackwardGrowthFactor < 1` while the Rigal–Gaches normwise backward error grows as
`(M / 4) * epsM`. -/
theorem erratum_sec43_sm_backward_growthFactor {M epsM : ℝ} (hM : 2 ≤ M)
    (heps0 : 0 < epsM) (heps_le : epsM ≤ 1 / (2 * M)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![M, 0], ![0, 1]]
    let u : EuclideanSpace ℝ (Fin 2) := (-M + 1 / 2) • e₀
    let v : EuclideanSpace ℝ (Fin 2) := e₀
    let b : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
    let c_s : ℝ := 1
    let y_hat : EuclideanSpace ℝ (Fin 2) := (1 / (2 * M)) • e₀
    let z_hat : EuclideanSpace ℝ (Fin 2) := ((-M + 1 / 2) / (M * (1 + epsM))) • e₀
    let α_hat : ℝ := 1 / (2 * M)
    let β_hat : ℝ := (1 / 2 + M * epsM) / (M * (1 + epsM))
    let θ_hat : ℝ := (1 + epsM) / (1 + 2 * M * epsM)
    let x_hat : EuclideanSpace ℝ (Fin 2) := θ_hat • e₀
    IsUnit A ∧ IsUnit B ∧ β_hat ≠ 0 ∧
    IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM ∧
    smBackwardGrowthFactor A u v b x_hat y_hat < 1 ∧
    (M / 4) * epsM ≤ B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![M, 0], ![0, 1]]
  let u : EuclideanSpace ℝ (Fin 2) := (-M + 1 / 2) • e₀
  let v : EuclideanSpace ℝ (Fin 2) := e₀
  let b : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  let B : Matrix (Fin 2) (Fin 2) ℝ := rankOnePerturbed A u v
  let c_s : ℝ := 1
  let y_hat : EuclideanSpace ℝ (Fin 2) := (1 / (2 * M)) • e₀
  let z_hat : EuclideanSpace ℝ (Fin 2) := ((-M + 1 / 2) / (M * (1 + epsM))) • e₀
  let α_hat : ℝ := 1 / (2 * M)
  let β_hat : ℝ := (1 / 2 + M * epsM) / (M * (1 + epsM))
  let θ_hat : ℝ := (1 + epsM) / (1 + 2 * M * epsM)
  let x_hat : EuclideanSpace ℝ (Fin 2) := θ_hat • e₀
  have hM_pos : 0 < M := by linarith
  have h1pe_pos : 0 < 1 + epsM := by linarith
  have h2Me_le : 2 * M * epsM ≤ 1 := by
    have := mul_le_mul_of_nonneg_left heps_le (by positivity : 0 ≤ 2 * M)
    rwa [mul_one_div_cancel (by positivity)] at this
  have hden_pos : 0 < 1 + 2 * M * epsM := by positivity
  have hden_le : 1 + 2 * M * epsM ≤ 2 := by linarith
  have hA_diag : A = Matrix.diagonal ![M, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hunitA : IsUnit A := by
    rw [hA_diag]; exact isUnit_diagonal_fin_two hM_pos.ne' one_ne_zero
  have hB_diag : B = Matrix.diagonal ![1 / 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, rankOnePerturbed_apply, A, u, v, e₀]
  have hunitB : IsUnit B := by
    rw [hB_diag]; exact isUnit_diagonal_fin_two (by norm_num) one_ne_zero
  have hA_norm : ‖A‖ = M := by
    rw [hA_diag, l2_opNorm_diagonal_fin_two hM_pos.le zero_le_one, max_eq_left (by linarith)]
  have hB_norm : ‖B‖ = 1 := by
    rw [hB_diag, l2_opNorm_diagonal_fin_two (by norm_num) zero_le_one, max_eq_right (by norm_num)]
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_toLp_fin_two]; norm_num
  have hβ_ne : β_hat ≠ 0 := by
    dsimp only [β_hat]; exact div_ne_zero (by positivity) (mul_pos hM_pos h1pe_pos).ne'
  have hy_exact : A.toEuclideanLin y_hat = b := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · simp [A, y_hat, b, e₀, Matrix.toEuclideanLin]
      field_simp [hM_pos.ne']
    · simp [A, y_hat, b, e₀, Matrix.toEuclideanLin]
  have hz_bs : IsNormwiseBackwardStableSolve A u z_hat c_s epsM := by
    rw [isNormwiseBackwardStableSolve_iff]
    refine ⟨epsM • A, 0, ?_, ?_, by rw [norm_zero]; positivity⟩
    · apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · simp [A, u, z_hat, e₀, Matrix.toEuclideanLin]
        field_simp [hM_pos.ne', h1pe_pos.ne']
      · simp [A, u, z_hat, e₀, Matrix.toEuclideanLin]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos heps0]; simp [c_s]
  have hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM := by
    rw [isSMFloatOutput_iff]
    refine ⟨isNormwiseBackwardStableSolve_of_exact zero_le_one heps0.le hy_exact, hz_bs,
      0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
    have hb0 : ∀ _ : Fin 2, |(0 : ℝ)| ≤ epsM := fun _ ↦ by simp [heps0.le]
    have hb1 : |(0 : ℝ)| ≤ epsM := by simp [heps0.le]
    refine ⟨hb0, hb0, hb0, hb0, hb1, hb1, hb0, hb0, ?_, ?_, ?_, ?_⟩
    · rw [flDot_fin_two]; simp [v, y_hat, e₀, α_hat]
    · rw [FloatingPoint.flAdd_def, flDot_fin_two]
      simp [v, z_hat, e₀, β_hat]; field_simp [hM_pos.ne', h1pe_pos.ne']; ring
    · simp [α_hat, β_hat, θ_hat]
      field_simp [hM_pos.ne', h1pe_pos.ne', hden_pos.ne',
        (by positivity : 0 < 1 / 2 + M * epsM).ne']
    · intro i; fin_cases i
      · simp [x_hat, y_hat, z_hat, e₀, θ_hat, FloatingPoint.flSub_def, FloatingPoint.flMul_def]
        field_simp [hM_pos.ne', h1pe_pos.ne', hden_pos.ne']; ring
      · simp [x_hat, y_hat, z_hat, e₀, FloatingPoint.flSub_def, FloatingPoint.flMul_def]
  have hu_norm : ‖u‖ = M - 1 / 2 := by
    dsimp only [u]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hb_norm : ‖b‖ = 1 / 2 := by
    dsimp only [b]; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hy_norm : ‖y_hat‖ = 1 / (2 * M) := by
    dsimp only [y_hat]; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hθ_pos : 0 < θ_hat := div_pos h1pe_pos hden_pos
  have hxhat_norm : ‖x_hat‖ = θ_hat := by
    dsimp only [x_hat]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hθ_pos]
  have hθ_gt_half : 1 / 2 < θ_hat := by
    rw [show θ_hat = (1 + epsM) / (1 + 2 * M * epsM) from rfl, lt_div_iff₀ hden_pos]; linarith
  have hθ_le_one : θ_hat ≤ 1 := by
    rw [show θ_hat = (1 + epsM) / (1 + 2 * M * epsM) from rfl, div_le_one hden_pos]; nlinarith
  have hgrow : smBackwardGrowthFactor A u v b x_hat y_hat < 1 := by
    rw [smBackwardGrowthFactor_def]
    change ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) / (‖B‖ * ‖x_hat‖ + ‖b‖) < 1
    have hnum_lt : (‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖ < 1 := by
      rw [hA_norm, hu_norm, he₀_norm, hy_norm, mul_one]
      have heq : (M + (M - 1 / 2)) * (1 / (2 * M)) = 1 - 1 / (4 * M) := by
        field_simp [hM_pos.ne']; ring
      rw [heq]; linarith [show 0 < 1 / (4 * M) by positivity]
    have hden_gt : 1 < ‖B‖ * ‖x_hat‖ + ‖b‖ := by
      rw [hB_norm, hxhat_norm, hb_norm, one_mul]; linarith
    rw [div_lt_one (by linarith)]; linarith
  have hbe_ge : (M / 4) * epsM ≤ B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ := by
    have hpos_den : 0 < ‖B‖ * ‖x_hat‖ + ‖b‖ := by rw [hB_norm, hxhat_norm, hb_norm]; linarith
    rw [B.normwiseBackwardError_of_pos b x_hat hpos_den]
    have hres_eq : b - B.toEuclideanLin x_hat = ((1 / 2) * (1 - θ_hat)) • e₀ := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · simp [b, B, hB_diag, x_hat, e₀, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; ring
      · simp [b, B, hB_diag, x_hat, e₀, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
    have h1mθ_eq : 1 - θ_hat = (2 * M - 1) * epsM / (1 + 2 * M * epsM) := by
      dsimp only [θ_hat]; field_simp [hden_pos.ne']; ring
    have hres_norm : ‖b - B.toEuclideanLin x_hat‖ = (1 / 2) * (1 - θ_hat) := by
      rw [hres_eq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hθ_le_one))]
    have hres_ge : (3 / 8) * M * epsM ≤ ‖b - B.toEuclideanLin x_hat‖ := by
      rw [hres_norm, h1mθ_eq]
      have hdiv_ge : (3 / 2) * M * epsM / 2 ≤ (2 * M - 1) * epsM / (1 + 2 * M * epsM) :=
        div_le_div₀ (mul_nonneg (by linarith) heps0.le)
          (mul_le_mul_of_nonneg_right (by linarith) heps0.le) hden_pos hden_le
      linarith
    have hden_le32 : ‖B‖ * ‖x_hat‖ + ‖b‖ ≤ 3 / 2 := by
      rw [hB_norm, hxhat_norm, hb_norm, one_mul]; linarith
    have hdiv := div_le_div₀ (by positivity) hres_ge hpos_den hden_le32
    linarith [show ((3 / 8) * M * epsM) / (3 / 2) = (M / 4) * epsM by ring]
  exact ⟨hunitA, hunitB, hβ_ne, hsm, hgrow, hbe_ge⟩

end Papers.arxiv_2609_12266
