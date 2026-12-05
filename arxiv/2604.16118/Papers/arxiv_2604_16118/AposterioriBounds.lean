module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16118.AdaptiveTruncation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A Posteriori Error Control and Inner Iteration Step Bounds

Formalization of Sections 4.4–4.5 of Markus Bachmayr, Sebastian Krämer, and Max Pfeffer,
*Low-rank eigenvalue solvers for block-sparse matrix product states* (`arXiv:2604.16118v1`),
under standard Lean axioms.

## Main declarations

- `gapDelta0`, `bFun`, `aposterBound`, `one_sub_qLowerBound_eq_bFun_mul_sq`, `aposterBound_mono`:
  spectral gap parameter `δ₀`, auxiliary factor `b_δ(ρ)`, and monotone a posteriori bound.
- `raylangleb_sin_sq`, `raylangleb_norm_bounds`, `sin_aAcuteAngle_le_aNorm_sub`: Rayleigh-quotient
  sine bounds and chord-length angle identities (`raylangleb`).
- `lambdaqbound`, `sin_sq_le_of_rayleighLambda_ratio`, `rel_eig_err_le`,
  `sin_sq_le_delta_bFun_mul_sq`, `rel_eig_err_and_sin_linear_approx`, `aposterbound`,
  `aposterbound_sharp_twoDim`: residual-based eigenvalue/eigenvector bounds and 2D sharpness.
- `innerpinvit_termination_sound`, `innerpinvit_alg_step_satisfies_descent`,
  `innerpinvit_rayleigh_ratio_le`: soundness and descent invariants of Algorithm `alg:innerpinvit`.
- `rankoptaprior`, `rayleighLambda_lt_iff_div_gt_one_sub_inv_gapDelta0`,
  `erratum_rankoptaprior_proof_equiv_false`, `innerConvFactor`, `requiredInnerSteps`,
  `innerpinvit_error_reduction`, `requiredInnerSteps_le_const_mul_log`: Lemma `rankoptaprior`,
  Theorem `thm:reduction`, and the `O(log K)` inner step count bound.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
- Section 4.4 (`sec:aposerrcon`, `raylangleb`, `lambdaqbound`, `aposterbound`, `alg:innerpinvit`,
  L1258–1419): `bFun`, `aposterBound`, `raylangleb_sin_sq`, `raylangleb_norm_bounds`,
  `lambdaqbound`, `rel_eig_err_le`, `aposterbound`, `aposterbound_sharp_twoDim`,
  `innerpinvit_termination_sound`, `innerpinvit_alg_step_satisfies_descent`.
- Section 4.5 (`rankoptaprior`, `thm:reduction`, L1422–1509): `gapDelta0`, `rankoptaprior`,
  `innerConvFactor`, `requiredInnerSteps`, `innerpinvit_error_reduction`,
  `requiredInnerSteps_le_const_mul_log`.

## Formalization Notes

In the proof of Lemma `rankoptaprior` (`BKPsqpinvit.tex`, L1458, `arXiv:2604.16118v1`), the text
states `λ₁ / λ(x) < 1 - 1 / δ₀² ↔ λ(x) < λ₂`; the true equivalence is
`λ₁ / λ(x) > 1 - 1 / δ₀ ↔ λ(x) < λ₂` (`rayleighLambda_lt_iff_div_gt_one_sub_inv_gapDelta0`,
counterexample in `erratum_rankoptaprior_proof_equiv_false`). Lemma `rankoptaprior` itself holds.
-/
namespace Papers.arxiv_2604_16118
open scoped InnerProductSpace
public section
noncomputable section
section RealAlgebra
/-! ### 1. Gap parameter `δ₀`, `bFun`, `aposterBound`, and step-count functions -/
/-- Spectral gap parameter `δ₀ = λ₂ / (λ₂ - λ₁) ∈ (1, ∞)`. -/
def gapDelta0 (lam_1 lam_2 : ℝ) : ℝ := lam_2 / (lam_2 - lam_1)
theorem gapDelta0_def (lam_1 lam_2 : ℝ) : gapDelta0 lam_1 lam_2 = lam_2 / (lam_2 - lam_1) := by rfl
theorem gapDelta0_gt_one {lam_1 lam_2 : ℝ} (h1 : 0 < lam_1) (h12 : lam_1 < lam_2) :
    1 < gapDelta0 lam_1 lam_2 := by rw [gapDelta0_def, one_lt_div (sub_pos.mpr h12)]; linarith
theorem one_sub_inv_gapDelta0 {lam_1 lam_2 : ℝ} (h12 : lam_1 < lam_2) (h2 : lam_2 ≠ 0) :
    1 - (gapDelta0 lam_1 lam_2)⁻¹ = lam_1 / lam_2 := by
  have : lam_2 - lam_1 ≠ 0 := ne_of_gt (sub_pos.mpr h12); rw [gapDelta0_def, inv_div]; field_simp
  ring
theorem inv_le_one_sub_inv_of_ge_gapDelta0 {lam_1 lam_2 δ : ℝ} (h1 : 0 < lam_1)
    (h12 : lam_1 < lam_2) (hδ : gapDelta0 lam_1 lam_2 ≤ δ) : 1 < δ ∧ lam_1 / lam_2 ≤ 1 - δ⁻¹ := by
  have hδ0 := gapDelta0_gt_one h1 h12; refine ⟨lt_of_lt_of_le hδ0 hδ, ?_⟩
  rw [← one_sub_inv_gapDelta0 h12 (ne_of_gt (lt_trans h1 h12))]
  linarith [(inv_le_inv₀ (by linarith) (by linarith)).mpr hδ]
/-- Auxiliary a posteriori factor `b_δ(ρ)`. -/
def bFun (δ ρ : ℝ) : ℝ :=
  (2 * δ) / (1 + 2 * δ * ρ ^ 2 + Real.sqrt (1 - 4 * (δ - 1) * δ * ρ ^ 2))
theorem bFun_def (δ ρ : ℝ) :
    bFun δ ρ = (2 * δ) / (1 + 2 * δ * ρ ^ 2 + Real.sqrt (1 - 4 * (δ - 1) * δ * ρ ^ 2)) := by rfl
@[simp] theorem bFun_zero (δ : ℝ) : bFun δ 0 = δ := by rw [bFun_def]; norm_num
private theorem bFun_denom_ge_one {δ ρ : ℝ} (hδ : 1 < δ) :
    1 ≤ 1 + 2 * δ * ρ ^ 2 + Real.sqrt (1 - 4 * (δ - 1) * δ * ρ ^ 2) := by
  linarith [show 0 ≤ 2 * δ * ρ ^ 2 by positivity, Real.sqrt_nonneg (1 - 4 * (δ - 1) * δ * ρ ^ 2)]
theorem bFun_pos {δ ρ : ℝ} (hδ : 1 < δ) : 0 < bFun δ ρ := by
  rw [bFun_def]; exact div_pos (by linarith) (lt_of_lt_of_le zero_lt_one (bFun_denom_ge_one hδ))
theorem bFun_le_two_mul {δ ρ : ℝ} (hδ : 1 < δ) : bFun δ ρ ≤ 2 * δ := by
  have := bFun_denom_ge_one (ρ := ρ) hδ; rw [bFun_def, div_le_iff₀ (by linarith)]; nlinarith
private theorem disc_iff_rho_sq {δ ρ : ℝ} (hδ : 1 < δ) :
    4 * (1 - δ⁻¹) * ρ ^ 2 ≤ (1 - (1 - δ⁻¹)) ^ 2 ↔ ρ ^ 2 ≤ 1 / (4 * δ * (δ - 1)) := by
  have hδ0 := lt_trans zero_lt_one hδ
  rw [show 4 * (1 - δ⁻¹) * ρ ^ 2 = (4 * (δ - 1) * δ * ρ ^ 2) / δ ^ 2 by field_simp [ne_of_gt hδ0],
    show (1 - (1 - δ⁻¹)) ^ 2 = 1 / δ ^ 2 by field_simp [ne_of_gt hδ0]; ring,
    div_le_div_iff_of_pos_right (sq_pos_of_pos hδ0),
    le_div_iff₀ (by positivity : (0 : ℝ) < 4 * δ * (δ - 1))]; constructor <;> intro h <;> linarith
private theorem one_div_one_add_sub_inv {δ : ℝ} (hδ : 1 < δ) :
    1 / (1 + (1 - δ⁻¹)) = δ / (2 * δ - 1) := by
  rw [show 1 + (1 - δ⁻¹) = (2 * δ - 1) / δ by
    rw [eq_div_iff (by linarith)]; field_simp [(by linarith : δ ≠ 0)]; ring, one_div_div]
private theorem two_sin_half_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    2 * Real.sin ((1 / 2) * a) ≤ 2 * Real.sin ((1 / 2) * b) :=
  mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)) (by norm_num)
/-- Exact identity relating `qLowerBound` at `γ = 1 - δ⁻¹` and `bFun`. -/
theorem one_sub_qLowerBound_eq_bFun_mul_sq {δ ρ : ℝ} (hδ : 1 < δ)
    (hρ : ρ ^ 2 ≤ 1 / (4 * δ * (δ - 1))) : 1 - qLowerBound (1 - δ⁻¹) ρ = bFun δ ρ * ρ ^ 2 := by
  have hδ0 := lt_trans zero_lt_one hδ
  have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * δ * (δ - 1))).mp hρ
  set r := Real.sqrt (1 - 4 * (δ - 1) * δ * ρ ^ 2)
  have hsqrt : Real.sqrt (((1 - δ⁻¹) - 1) ^ 2 - 4 * (1 - δ⁻¹) * ρ ^ 2) = δ⁻¹ * r := by
    rw [show ((1 - δ⁻¹) - 1) ^ 2 - 4 * (1 - δ⁻¹) * ρ ^ 2 =
        (δ⁻¹) ^ 2 * (1 - 4 * (δ - 1) * δ * ρ ^ 2) by field_simp [ne_of_gt hδ0]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hδ0))]
  rw [qLowerBound_def, hsqrt, bFun_def]
  change 1 - (1 - δ⁻¹ + 1 + δ⁻¹ * r) / (2 * (ρ ^ 2 + 1)) = 2 * δ / (1 + 2 * δ * ρ ^ 2 + r) * ρ ^ 2
  rw [one_sub_div (by positivity), div_mul_eq_mul_div, div_eq_div_iff (by positivity)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (bFun_denom_ge_one hδ)))]
  apply mul_left_cancel₀ (ne_of_gt hδ0)
  rw [← mul_assoc, show δ * (2 * (ρ ^ 2 + 1) - (1 - δ⁻¹ + 1 + δ⁻¹ * r)) =
    2 * δ * ρ ^ 2 + 1 - r by field_simp [ne_of_gt hδ0]; ring]
  linear_combination -(Real.sq_sqrt (by linarith : 0 ≤ 1 - 4 * (δ - 1) * δ * ρ ^ 2))
/-- Monotonicity of `ρ ↦ bFun δ ρ * ρ²` on `[0, 1 / (2 √(δ (δ - 1)))]`. -/
theorem bFun_mul_sq_mono {δ ρ₁ ρ₂ : ℝ} (hδ : 1 < δ) (hρ₁ : 0 ≤ ρ₁) (hρ12 : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ ^ 2 ≤ 1 / (4 * δ * (δ - 1))) : bFun δ ρ₁ * ρ₁ ^ 2 ≤ bFun δ ρ₂ * ρ₂ ^ 2 := by
  rw [← one_sub_qLowerBound_eq_bFun_mul_sq hδ (le_trans (by nlinarith) hρ₂),
    ← one_sub_qLowerBound_eq_bFun_mul_sq hδ hρ₂]
  linarith [qLowerBound_antitone_right ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt hδ)),
    by linarith [inv_pos.mpr (lt_trans zero_lt_one hδ)]⟩ hρ₁ hρ12 ((disc_iff_rho_sq hδ).mpr hρ₂)]
/-- Sharp domain upper bound `bFun δ ρ * ρ² ≤ 1 / (2 δ - 1) < 1` on `ρ² ≤ 1 / (4 δ (δ - 1))`. -/
theorem bFun_mul_sq_le_inv_two_mul_sub_one {δ ρ : ℝ} (hδ : 1 < δ)
    (hρ : ρ ^ 2 ≤ 1 / (4 * δ * (δ - 1))) :
    bFun δ ρ * ρ ^ 2 ≤ 1 / (2 * δ - 1) ∧ bFun δ ρ * ρ ^ 2 < 1 := by
  have hδ0 := lt_trans zero_lt_one hδ; have hδ1 := sub_pos.mpr hδ
  set ρmax := Real.sqrt (1 / (4 * δ * (δ - 1)))
  have hρm : ρmax ^ 2 = 1 / (4 * δ * (δ - 1)) := Real.sq_sqrt (by positivity)
  have hmono : bFun δ ρ * ρ ^ 2 ≤ bFun δ ρmax * ρmax ^ 2 := by
    rw [show bFun δ ρ * ρ ^ 2 = bFun δ |ρ| * |ρ| ^ 2 by rw [bFun_def, bFun_def, sq_abs]]
    have hsq : |ρ| ^ 2 ≤ ρmax ^ 2 := by rwa [sq_abs, hρm]
    exact bFun_mul_sq_mono hδ (abs_nonneg ρ)
      (by nlinarith [hsq, abs_nonneg ρ, Real.sqrt_nonneg (1 / (4 * δ * (δ - 1)))]) (le_of_eq hρm)
  have hval : bFun δ ρmax * ρmax ^ 2 = 1 / (2 * δ - 1) := by
    rw [bFun_def, hρm, show 1 - 4 * (δ - 1) * δ * (1 / (4 * δ * (δ - 1))) = 0 by
      field_simp [ne_of_gt hδ0, ne_of_gt hδ1]; ring, Real.sqrt_zero, add_zero, div_mul_eq_mul_div,
      div_eq_div_iff (by positivity) (by linarith)]; field_simp [ne_of_gt hδ0, ne_of_gt hδ1]; ring
  exact ⟨by linarith, lt_of_le_of_lt (by linarith) ((div_lt_one (by linarith)).mpr (by linarith))⟩
private theorem bFun_mul_sq_quad {δ ρ : ℝ} (hδ : 1 < δ) (hρ : ρ ^ 2 ≤ 1 / (4 * δ * (δ - 1))) :
    let d := bFun δ ρ * ρ ^ 2; d = δ * d ^ 2 + δ * ρ ^ 2 * (1 - d) ^ 2 := by
  intro d; have hq := qLowerBound_quad_eq ((disc_iff_rho_sq hδ).mpr hρ)
  rw [show qLowerBound (1 - δ⁻¹) ρ = 1 - d by linarith [one_sub_qLowerBound_eq_bFun_mul_sq hδ hρ]]
    at hq
  have hmul := congrArg (· * δ) hq; have hδ0 := ne_of_gt (lt_trans zero_lt_one hδ)
  field_simp at hmul; linarith
/-- A posteriori eigenvector-error bound `2 sin((1 / 2) arcsin(√(δ b_δ(ρ)) ρ))`. -/
def aposterBound (δ ρ : ℝ) : ℝ :=
  2 * Real.sin ((1 / 2) * Real.arcsin (Real.sqrt (δ * bFun δ ρ) * ρ))
theorem aposterBound_def (δ ρ : ℝ) : aposterBound δ ρ =
    2 * Real.sin ((1 / 2) * Real.arcsin (Real.sqrt (δ * bFun δ ρ) * ρ)) := by rfl
theorem aposterBound_nonneg (δ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ aposterBound δ ρ := by
  rw [aposterBound_def]
  have := Real.arcsin_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg (δ * bFun δ ρ)) hρ)
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.arcsin_le_pi_div_two (Real.sqrt (δ * bFun δ ρ) * ρ), Real.pi_pos]))
/-- Monotonicity of `aposterBound δ ρ` in `ρ ≥ 0` on `ρ² ≤ 1 / (4 δ (δ - 1))`. -/
theorem aposterBound_mono {δ ρ₁ ρ₂ : ℝ} (hδ : 1 < δ) (hρ₁ : 0 ≤ ρ₁) (hρ12 : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ ^ 2 ≤ 1 / (4 * δ * (δ - 1))) : aposterBound δ ρ₁ ≤ aposterBound δ ρ₂ := by
  rw [aposterBound_def, aposterBound_def]
  refine two_sin_half_le (Real.arcsin_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) hρ₁))
    (Real.arcsin_le_arcsin ?_) (Real.arcsin_le_pi_div_two _)
  have harg : ∀ ρ, 0 ≤ ρ → Real.sqrt (δ * bFun δ ρ) * ρ = Real.sqrt (δ * (bFun δ ρ * ρ ^ 2)) :=
    fun ρ hρ0 ↦ by rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (by linarith)
      (le_of_lt (bFun_pos hδ))), Real.sqrt_sq hρ0]
  rw [harg ρ₁ hρ₁, harg ρ₂ (le_trans hρ₁ hρ12)]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (bFun_mul_sq_mono hδ hρ₁ hρ12 hρ₂) (by linarith))
/-- True Rayleigh-quotient equivalence `1 - δ₀⁻¹ < λ₁ / λ(x) ↔ λ(x) < λ₂`. -/
theorem rayleighLambda_lt_iff_div_gt_one_sub_inv_gapDelta0 {lam_1 lam_2 lam_x : ℝ}
    (h1 : 0 < lam_1) (h12 : lam_1 < lam_2) (hx : 0 < lam_x) :
    1 - (gapDelta0 lam_1 lam_2)⁻¹ < lam_1 / lam_x ↔ lam_x < lam_2 := by
  have h2 := lt_trans h1 h12; rw [one_sub_inv_gapDelta0 h12 (ne_of_gt h2), div_lt_div_iff₀ h2 hx]
  constructor <;> intro h <;> nlinarith
/-- Initial Rayleigh-quotient bound `1 - 1 / (2 δ²) ≤ λ₁ / λ(x)` implies `λ(x) < λ₂`. -/
theorem rankoptaprior_lt {lam_1 lam_2 δ lam_x : ℝ} (h1 : 0 < lam_1) (h12 : lam_1 < lam_2)
    (hδ : gapDelta0 lam_1 lam_2 ≤ δ) (hlamx : 0 < lam_x)
    (hinit : 1 - 1 / (2 * δ ^ 2) ≤ lam_1 / lam_x) : lam_x < lam_2 := by
  have hδ0 := gapDelta0_gt_one h1 h12; have hδ1 := lt_of_lt_of_le hδ0 hδ
  rw [← rayleighLambda_lt_iff_div_gt_one_sub_inv_gapDelta0 h1 h12 hlamx]
  linarith [show 1 / (2 * δ ^ 2) < (gapDelta0 lam_1 lam_2)⁻¹ by
    rw [one_div, inv_lt_inv₀ (by positivity) (by linarith)]; nlinarith]
private theorem rankoptaprior_alg {lam_1 lam_2 δ u lam_x lam_y s : ℝ} (hlam1 : 0 < lam_1)
    (hgap_lt : lam_1 < lam_2) (hδ : gapDelta0 lam_1 lam_2 ≤ δ) (hu : 1 ≤ u) (hlamx_pos : 0 < lam_x)
    (hlamx_lt : lam_x < lam_2) (hlamy_pos : 0 < lam_y) (hlamy_lt : lam_y < lam_2)
    (hx_init : 1 - 1 / (2 * δ ^ 2) ≤ lam_1 / lam_x) (hsin_lo : 1 - lam_1 / lam_x ≤ s ^ 2)
    (hsin_hi : s ^ 2 ≤ gapDelta0 lam_1 lam_2 * (1 - lam_1 / lam_x))
    (hred : (lam_y - lam_1) / (lam_2 - lam_y) ≤
      (1 / (4 * u ^ 2 * δ - 1)) * ((lam_x - lam_1) / (lam_2 - lam_x))) :
    gapDelta0 lam_1 lam_2 * (1 - lam_1 / lam_y) ≤ s ^ 2 / (2 * u ^ 2) := by
  set δ₀ := gapDelta0 lam_1 lam_2; have hlam2 := lt_trans hlam1 hgap_lt
  have hdiff := sub_pos.mpr hgap_lt; have hδ0 := gapDelta0_gt_one hlam1 hgap_lt
  have hδ1 := lt_of_lt_of_le hδ0 hδ; have hu2 : 1 ≤ u ^ 2 := by nlinarith only [hu]
  have hδ₀_eq : (lam_2 - lam_1) * δ₀ = lam_2 := by
    dsimp only [δ₀]; rw [gapDelta0_def, mul_div_cancel₀ _ (ne_of_gt hdiff)]
  have hs_sq_le : s ^ 2 * δ₀ ≤ 1 / 2 := by
    have h2 : s ^ 2 ≤ δ₀ * (1 / (2 * δ ^ 2)) :=
      le_trans hsin_hi (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h3 : δ₀ * (δ₀ * (1 / (2 * δ ^ 2))) ≤ 1 / 2 := by
      rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hδ0, hδ]
    nlinarith only [h2, h3, hδ0]
  have hden_eq : lam_2 * (1 - s ^ 2) - lam_1 = (lam_2 - lam_1) * (1 - s ^ 2 * δ₀) := by
    linear_combination s ^ 2 * hδ₀_eq
  have hden_pos : 0 < lam_2 * (1 - s ^ 2) - lam_1 := by
    rw [hden_eq]; exact mul_pos hdiff (by linarith)
  have hstep1 : (lam_x - lam_1) / (lam_2 - lam_x) ≤
      lam_1 * s ^ 2 / (lam_2 * (1 - s ^ 2) - lam_1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hlamx_lt) hden_pos]
    nlinarith only [(le_div_iff₀ hlamx_pos).mp (by linarith : 1 - s ^ 2 ≤ lam_1 / lam_x), hdiff]
  have hstep2 : 1 / (4 * u ^ 2 * δ - 1) ≤ (1 - s ^ 2 * δ₀) / (2 * u ^ 2 * δ₀ - s ^ 2 * δ₀) := by
    have hν0 : 0 < 4 * u ^ 2 * δ₀ - 1 := by nlinarith only [hu2, hδ0]
    refine le_trans (one_div_le_one_div_of_le hν0 (by nlinarith only [hu2, hδ])) ?_
    rw [div_le_div_iff₀ hν0 (by nlinarith only [hu2, hδ0, hs_sq_le])]
    nlinarith only [mul_nonneg (by linarith only [hs_sq_le] : 0 ≤ 1 - 2 * s ^ 2 * δ₀)
      (by nlinarith only [hu2, hδ0] : 0 ≤ 2 * u ^ 2 * δ₀ - 1)]
  have h2us : 0 < 2 * u ^ 2 - s ^ 2 := by nlinarith only [hu2, hδ0, hs_sq_le, sq_nonneg s]
  have hstep3 : (lam_y - lam_1) / (lam_2 - lam_y) ≤
      (lam_1 / lam_2) * (s ^ 2 / (2 * u ^ 2 - s ^ 2)) := by
    refine le_trans (le_trans (le_trans hred (mul_le_mul_of_nonneg_left hstep1
        (div_nonneg zero_le_one (by nlinarith only [hu2, hδ1]))))
      (mul_le_mul_of_nonneg_right hstep2 (div_nonneg (by positivity) (le_of_lt hden_pos))))
      (le_of_eq ?_)
    rw [hden_eq, show 2 * u ^ 2 * δ₀ - s ^ 2 * δ₀ = δ₀ * (2 * u ^ 2 - s ^ 2) by ring,
      ← mul_div_mul_comm, ← mul_div_mul_comm, div_eq_div_iff
      (ne_of_gt (mul_pos (mul_pos (by linarith) h2us) (mul_pos hdiff (by linarith))))
      (ne_of_gt (mul_pos hlam2 h2us))]
    linear_combination -(1 - s ^ 2 * δ₀) * lam_1 * s ^ 2 * (2 * u ^ 2 - s ^ 2) * hδ₀_eq
  have hlamy_le : lam_y * (2 * δ₀ * u ^ 2 - s ^ 2) ≤ lam_1 * (2 * δ₀ * u ^ 2) := by
    nlinarith only [(div_le_div_iff₀ (sub_pos.mpr hlamy_lt) (mul_pos hlam2 h2us)).mp
      (by rwa [← mul_div_mul_comm] at hstep3),
      (show (lam_2 - lam_1) * (lam_y * (2 * δ₀ * u ^ 2 - s ^ 2) - lam_1 * (2 * δ₀ * u ^ 2)) =
        (lam_y - lam_1) * (lam_2 * (2 * u ^ 2 - s ^ 2)) - (lam_2 - lam_y) * (lam_1 * s ^ 2) by
        linear_combination (2 * u ^ 2 * (lam_y - lam_1)) * hδ₀_eq), hdiff]
  have h2 : (2 * δ₀ * u ^ 2 - s ^ 2) / (2 * δ₀ * u ^ 2) ≤ lam_1 / lam_y := by
    rw [div_le_div_iff₀ (by positivity) hlamy_pos]; linarith only [hlamy_le]
  have hsub : 1 - lam_1 / lam_y ≤ s ^ 2 / (2 * δ₀ * u ^ 2) := by
    linarith only [h2, (show 1 - (2 * δ₀ * u ^ 2 - s ^ 2) / (2 * δ₀ * u ^ 2) =
      s ^ 2 / (2 * δ₀ * u ^ 2) by rw [one_sub_div (by positivity)]; congr 1; ring)]
  exact le_trans (mul_le_mul_of_nonneg_left hsub (by linarith)) (le_of_eq (by
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring))
/-- Per-step contraction factor `(1 - t_eig) (1 - (1 - ε) / δ)² + t_eig`. -/
def innerConvFactor (t_eig ε δ : ℝ) : ℝ := (1 - t_eig) * (1 - (1 - ε) / δ) ^ 2 + t_eig
theorem innerConvFactor_def (t_eig ε δ : ℝ) :
    innerConvFactor t_eig ε δ = (1 - t_eig) * (1 - (1 - ε) / δ) ^ 2 + t_eig := by rfl
theorem innerConvFactor_mem_Ioo {t_eig ε δ : ℝ} (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hδ : 1 < δ) : innerConvFactor t_eig ε δ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [innerConvFactor_def]; have := div_pos (sub_pos.mpr hε.2) (lt_trans zero_lt_one hδ)
  have : (1 - ε) / δ < 1 := (div_lt_one (by linarith)).mpr (by linarith [hε.1])
  have : (1 - (1 - ε) / δ) ^ 2 < 1 := by nlinarith
  exact ⟨by nlinarith [ht.1, ht.2, sq_nonneg (1 - (1 - ε) / δ)], by nlinarith [ht.2]⟩
theorem convRateQ_tilde_le_innerConvFactor {t_eig ε lam_1 lam_2 δ : ℝ}
    (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ico (0 : ℝ) 1) (h1 : 0 < lam_1)
    (h12 : lam_1 < lam_2) (hδ : gapDelta0 lam_1 lam_2 ≤ δ) :
    (1 - t_eig) * convRateQ ε lam_1 lam_2 ^ 2 + t_eig ≤ innerConvFactor t_eig ε δ := by
  rw [convRateQ_def, innerConvFactor_def]; have hδ0 := gapDelta0_gt_one h1 h12
  rw [show 1 - lam_1 / lam_2 = (gapDelta0 lam_1 lam_2)⁻¹ by
    rw [← one_sub_inv_gapDelta0 h12 (ne_of_gt (lt_trans h1 h12))]; ring]
  have := (inv_le_inv₀ (by linarith) (by linarith)).mpr hδ
  have hle : 1 - (1 - ε) * (gapDelta0 lam_1 lam_2)⁻¹ ≤ 1 - (1 - ε) / δ := by
    rw [div_eq_mul_inv]; nlinarith [sub_pos.mpr hε.2]
  nlinarith [pow_le_pow_left₀ (by nlinarith [inv_lt_one_of_one_lt₀ hδ0, hε.1, hε.2]) hle 2, ht.2]
/-- Required inner step count threshold `log(1 / (4 u² δ - 1)) / log q̃²`. -/
def requiredInnerSteps (u δ t_eig ε : ℝ) : ℝ :=
  Real.log (1 / (4 * u ^ 2 * δ - 1)) / Real.log (innerConvFactor t_eig ε δ)
theorem requiredInnerSteps_def (u δ t_eig ε : ℝ) : requiredInnerSteps u δ t_eig ε =
    Real.log (1 / (4 * u ^ 2 * δ - 1)) / Real.log (innerConvFactor t_eig ε δ) := by rfl
theorem requiredInnerSteps_eq_neg_div (u δ t_eig ε : ℝ) : requiredInnerSteps u δ t_eig ε =
    Real.log (4 * u ^ 2 * δ - 1) / (-Real.log (innerConvFactor t_eig ε δ)) := by
  rw [requiredInnerSteps_def, one_div, Real.log_inv, neg_div, div_neg]
theorem innerConvFactor_pow_le_of_ge_requiredInnerSteps {u δ t_eig ε : ℝ}
    (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hδ : 1 < δ) (hu : 1 ≤ u)
    {n : ℕ} (hn : requiredInnerSteps u δ t_eig ε ≤ (n : ℝ)) :
    innerConvFactor t_eig ε δ ^ n ≤ 1 / (4 * u ^ 2 * δ - 1) := by
  have hq := innerConvFactor_mem_Ioo ht hε hδ
  rw [requiredInnerSteps_def, div_le_iff_of_neg (Real.log_neg hq.1 hq.2), ← Real.log_pow] at hn
  have hexp := Real.exp_le_exp.mpr hn
  rwa [Real.exp_log (pow_pos hq.1 n),
    Real.exp_log (div_pos zero_lt_one (by nlinarith [sq_nonneg (u - 1)]))] at hexp
/-- Explicit `O(log K)` upper bound on `requiredInnerSteps` for `1 ≤ u ≤ C_u √K`. -/
theorem requiredInnerSteps_le_const_mul_log {t_eig ε δ u C_u K : ℝ}
    (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hδ : 1 < δ)
    (hu : 1 ≤ u) (hCu : 1 ≤ C_u) (hK : 2 ≤ K) (huK : u ≤ C_u * Real.sqrt K) :
    0 < requiredInnerSteps u δ t_eig ε ∧ requiredInnerSteps u δ t_eig ε ≤
      ((Real.log (4 * C_u ^ 2 * δ) / Real.log 2 + 1) /
        (-Real.log (innerConvFactor t_eig ε δ))) * Real.log K := by
  have hq := innerConvFactor_mem_Ioo ht hε hδ; have hden := neg_pos.mpr (Real.log_neg hq.1 hq.2)
  rw [requiredInnerSteps_eq_neg_div]
  refine ⟨div_pos (Real.log_pos (by nlinarith [sq_nonneg (u - 1)])) hden, ?_⟩
  have hlog_le : Real.log (4 * u ^ 2 * δ - 1) ≤ Real.log (4 * C_u ^ 2 * δ) + Real.log K := by
    have hp := pow_le_pow_left₀ (by linarith) huK 2; rw [mul_pow, Real.sq_sqrt (by linarith)] at hp
    rw [← Real.log_mul (by positivity : 4 * C_u ^ 2 * δ ≠ 0) (by linarith : K ≠ 0)]
    exact Real.log_le_log (by nlinarith [sq_nonneg (u - 1)]) (by nlinarith)
  have h1 : Real.log (4 * C_u ^ 2 * δ) ≤
      (Real.log (4 * C_u ^ 2 * δ) / Real.log 2) * Real.log K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hK)
      (Real.log_nonneg (by nlinarith [sq_nonneg (C_u - 1)]))
  rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
end RealAlgebra
section SpectralAndAposteriori
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-! ### 2. Geometric angle inequalities and Proposition `raylangleb` -/
private theorem aAcuteAngle_bounds {A : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) (u v : V) :
    0 ≤ aAcuteAngle A hAs hAp u v ∧ aAcuteAngle A hAs hAp u v ≤ Real.pi / 2 ∧
      0 ≤ Real.sin (aAcuteAngle A hAs hAp u v) := by
  rw [aAcuteAngle_def]; exact ⟨acuteAngle_nonneg _ _, acuteAngle_le_pi_div_two _ _,
    sin_acuteAngle_nonneg _ _⟩
private theorem ne_zero_of_aNorm_eq_one {A : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {u : V} (hu : aNorm A u = 1) :
    u ≠ 0 := fun h0 ↦ by rw [(aNorm_eq_zero hAs hAp u).mpr h0] at hu; norm_num at hu
private theorem norm_sq_add_smul_orth {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {e₁ e₂ : W} (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) (ho : ⟪e₁, e₂⟫_ℝ = 0) (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he1, he2,
    mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, ho]; ring
/-- `sin ∠_A(u₁, x) ≤ ‖u₁ - α x‖_A` for unit `A`-norm `u₁`, `x ≠ 0`, and `α ∈ ℝ`. -/
theorem sin_aAcuteAngle_le_aNorm_sub_smul {A : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    {u_1 x : V} (hu1 : aNorm A u_1 = 1) (hx : x ≠ 0) (α : ℝ) :
    Real.sin (aAcuteAngle A hAs hAp u_1 x) ≤ aNorm A (u_1 - α • x) := by
  let uA := aInnerEquiv A hAs hAp u_1; let xA := aInnerEquiv A hAs hAp x
  have huA : ‖uA‖ = 1 := by simpa [uA, AInnerVec.norm_eq] using hu1
  have hxA : 0 < ‖xA‖ := by simpa [xA, AInnerVec.norm_eq] using aNorm_pos hAp hx
  have hsq : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ ‖uA - α • xA‖ ^ 2 := by
    rw [aAcuteAngle_def, sin_sq_acuteAngle, huA, one_mul, norm_sub_sq_real, huA, one_pow,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    have : 1 - 2 * (α * ⟪uA, xA⟫_ℝ) + α ^ 2 * ‖xA‖ ^ 2 - (1 - (⟪uA, xA⟫_ℝ / ‖xA‖) ^ 2) =
        (α * ‖xA‖ - ⟪uA, xA⟫_ℝ / ‖xA‖) ^ 2 := by field_simp [ne_of_gt hxA]; ring
    nlinarith [sq_nonneg (α * ‖xA‖ - ⟪uA, xA⟫_ℝ / ‖xA‖)]
  rw [show aNorm A (u_1 - α • x) = ‖uA - α • xA‖ by simp [uA, xA, AInnerVec.norm_eq]]
  nlinarith [(aAcuteAngle_bounds hAs hAp u_1 x).2.2, norm_nonneg (uA - α • xA)]
/-- Corollary `sin ∠_A(u₁, x) ≤ ‖u₁ - x‖_A` (`α = 1`). -/
theorem sin_aAcuteAngle_le_aNorm_sub {A : V →ₗ[ℝ] V} (hAs : A.IsSymmetric)
    (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {u_1 x : V} (hu1 : aNorm A u_1 = 1) (hx : x ≠ 0) :
    Real.sin (aAcuteAngle A hAs hAp u_1 x) ≤ aNorm A (u_1 - x) := by
  simpa using sin_aAcuteAngle_le_aNorm_sub_smul hAs hAp hu1 hx 1
/-- Exact chord-length identity `‖u₁ - x / ‖x‖_A‖_A = 2 sin(∠_A(u₁, x) / 2)`. -/
theorem aNorm_sub_inv_smul_eq_two_sin_half {A : V →ₗ[ℝ] V} (hAs : A.IsSymmetric)
    (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {u_1 x : V} (hu1 : aNorm A u_1 = 1) (hx : x ≠ 0)
    (horient : 0 ≤ aInner A u_1 x) :
    aNorm A (u_1 - (aNorm A x)⁻¹ • x) = 2 * Real.sin (aAcuteAngle A hAs hAp u_1 x / 2) := by
  let uA := aInnerEquiv A hAs hAp u_1; let xA := aInnerEquiv A hAs hAp x
  set θ := aAcuteAngle A hAs hAp u_1 x; obtain ⟨hθ0, hθle, _⟩ := aAcuteAngle_bounds hAs hAp u_1 x
  have huA : ‖uA‖ = 1 := by simpa [uA, AInnerVec.norm_eq] using hu1
  have hxA : 0 < ‖xA‖ := by simpa [xA, AInnerVec.norm_eq] using aNorm_pos hAp hx
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : ‖xA‖⁻¹ * ⟪uA, xA⟫_ℝ = Real.cos θ := by
    rw [show θ = acuteAngle uA xA from aAcuteAngle_def u_1 x, cos_acuteAngle, huA, one_mul,
      abs_of_nonneg (by simpa [uA, xA, AInnerVec.inner_eq] using horient)]; ring
  have hsq : ‖uA - ‖xA‖⁻¹ • xA‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, huA, one_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxA),
      inv_mul_cancel₀ (ne_of_gt hxA), one_pow, real_inner_smul_right, hcos]
    linarith [(show Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)),
      Real.sin_sq_add_cos_sq (θ / 2)]
  rw [show aNorm A (u_1 - (aNorm A x)⁻¹ • x) = ‖uA - ‖xA‖⁻¹ • xA‖ by
    simp [uA, xA, AInnerVec.norm_eq]]; nlinarith [norm_nonneg (uA - ‖xA‖⁻¹ • xA)]
/-- Chord-length bounds `sin θ ≤ ‖u₁ - x/‖x‖_A‖_A = 2 sin(θ/2) ≤ √2 sin θ`. -/
theorem raylangleb_norm_bounds {A : V →ₗ[ℝ] V} (hAs : A.IsSymmetric)
    (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {u_1 x : V} (hu1 : aNorm A u_1 = 1) (hx : x ≠ 0)
    (horient : 0 ≤ aInner A u_1 x) :
    Real.sin (aAcuteAngle A hAs hAp u_1 x) ≤ aNorm A (u_1 - (aNorm A x)⁻¹ • x) ∧
      aNorm A (u_1 - (aNorm A x)⁻¹ • x) = 2 * Real.sin (aAcuteAngle A hAs hAp u_1 x / 2) ∧
      aNorm A (u_1 - (aNorm A x)⁻¹ • x) ≤ Real.sqrt 2 * Real.sin (aAcuteAngle A hAs hAp u_1 x) := by
  set θ := aAcuteAngle A hAs hAp u_1 x; obtain ⟨h0, hpi, _⟩ := aAcuteAngle_bounds hAs hAp u_1 x
  have heq := aNorm_sub_inv_smul_eq_two_sin_half hAs hAp hu1 hx horient
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hs_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hc_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ / 2) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact ⟨by rw [heq, hsin2]; nlinarith [Real.cos_le_one (θ / 2)], heq,
    by rw [heq]; change 2 * Real.sin (θ / 2) ≤ Real.sqrt 2 * Real.sin θ; rw [hsin2]
       nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hs_nn]⟩
private theorem eigen_gap_of_hspec {A E : V →ₗ[ℝ] V} (hAs : A.IsSymmetric) (hEs : E.IsSymmetric)
    (hEp : ∀ z ≠ 0, 0 < ⟪E z, z⟫_ℝ) {lam_1 lam_2 : ℝ} (hlam1 : 0 < lam_1) (hgap_lt : lam_1 < lam_2)
    {u_1 : V} (hev : A u_1 = lam_1 • E u_1)
    (hspec : ∀ w : V, aInner A u_1 w = 0 → ⟪E w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪A w, w⟫_ℝ)
    (lam : ℝ) (v : V) (hv : v ≠ 0) (hAv : A v = lam • E v) : lam ≤ lam_1 ∨ lam_2 ≤ lam := by
  by_cases horth : aInner A u_1 v = 0
  · right; have h1 := hspec v horth; rw [hAv, real_inner_smul_left] at h1
    have hlam2 := lt_trans hlam1 hgap_lt
    have h3 := mul_le_mul_of_nonneg_left (by nlinarith [hEp v hv] : 1 ≤ lam_2⁻¹ * lam)
      (le_of_lt hlam2)
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam2), one_mul] at h3
  · left; rw [aInner_def] at horth
    have hEuv : ⟪E u_1, v⟫_ℝ ≠ 0 := by
      rw [show E u_1 = lam_1⁻¹ • A u_1 by
        rw [hev, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam1), one_smul], real_inner_smul_left]
      exact mul_ne_zero (inv_ne_zero (ne_of_gt hlam1)) horth
    exact le_of_eq (mul_right_cancel₀ hEuv (by
      rw [← real_inner_smul_left, ← hev, hAs u_1 v, hAv, real_inner_smul_right, hEs u_1 v])).symm
section FiniteDim
variable [FiniteDimensional ℝ V]
private theorem forwardOpA_eigenvec {A E : V →ₗ[ℝ] V} (hAs : A.IsSymmetric)
    (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {lam_1 : ℝ} (hlam1 : 0 < lam_1) {u_1 : V}
    (hev : A u_1 = lam_1 • E u_1) :
    forwardOpA A E hAs hAp (aInnerEquiv A hAs hAp u_1) = lam_1⁻¹ • aInnerEquiv A hAs hAp u_1 := by
  apply AInnerVec.ext; rw [forwardOpA_apply_val, forwardOp_apply, aInnerEquiv_apply_val,
    AInnerVec.val_smul, aInnerEquiv_apply_val, show E u_1 = lam_1⁻¹ • A u_1 by
      rw [hev, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam1), one_smul], map_smul, spdInv_apply]
private theorem forwardOpA_spec_hyp {A E : V →ₗ[ℝ] V} (hAs : A.IsSymmetric)
    (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {lam_1 lam_2 δ : ℝ} (hlam1 : 0 < lam_1)
    (hgap_lt : lam_1 < lam_2) {u_1 : V} (hu1 : aNorm A u_1 = 1) (hev : A u_1 = lam_1 • E u_1)
    (hspec : ∀ w : V, aInner A u_1 w = 0 → ⟪E w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪A w, w⟫_ℝ)
    (hδ : gapDelta0 lam_1 lam_2 ≤ δ) :
    let B := forwardOpA A E hAs hAp; let uA := aInnerEquiv A hAs hAp u_1
    uA ≠ 0 ∧ B uA = lam_1⁻¹ • uA ∧
      (∀ w : AInnerVec A hAs hAp, ⟪uA, w⟫_ℝ = 0 → ⟪B w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪w, w⟫_ℝ) ∧
      (1 - δ⁻¹ ∈ Set.Ico (0 : ℝ) 1) ∧ lam_2⁻¹ ≤ (1 - δ⁻¹) * lam_1⁻¹ := by
  obtain ⟨hδ1, hγ_ge⟩ := inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ
  refine ⟨fun h ↦ ne_zero_of_aNorm_eq_one hAs hAp hu1 (by simpa using congrArg AInnerVec.val h),
    forwardOpA_eigenvec hAs hAp hlam1 hev, fun w hw ↦ by
      simp only [AInnerVec.inner_eq, aInner_def, forwardOpA_apply_val, forwardOp_apply,
        apply_spdInv]; exact hspec w.val (by simpa [AInnerVec.inner_eq] using hw),
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt hδ1)),
      by linarith [inv_pos.mpr (lt_trans zero_lt_one hδ1)]⟩,
    (div_le_iff₀ (inv_pos.mpr hlam1)).mp (by rwa [show lam_2⁻¹ / lam_1⁻¹ = lam_1 / lam_2 by
      field_simp [ne_of_gt hlam1, ne_of_gt (lt_trans hlam1 hgap_lt)]])⟩
section StandingEigen
variable {A E : V →ₗ[ℝ] V} (hAs : A.IsSymmetric) (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
  (hEs : E.IsSymmetric) (hEp : ∀ z ≠ 0, 0 < ⟪E z, z⟫_ℝ)
  {lam_1 lam_2 : ℝ} (hlam1 : 0 < lam_1) (hgap_lt : lam_1 < lam_2)
  {u_1 : V} (hu1 : aNorm A u_1 = 1) (hev : A u_1 = lam_1 • E u_1)
  (hspec : ∀ w : V, aInner A u_1 w = 0 → ⟪E w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪A w, w⟫_ℝ)
include hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec
section StandingDelta
variable {δ : ℝ} (hδ : gapDelta0 lam_1 lam_2 ≤ δ)
include hδ
/-- Rayleigh-quotient sine-squared bounds `1 - λ₁/λ(x) ≤ sin² ∠_A(u₁, x) ≤ δ (1 - λ₁/λ(x))`. -/
theorem raylangleb_sin_sq {x : V} (hx : x ≠ 0) :
    1 - lam_1 / rayleighLambda A E x ≤ Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ∧
      Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ * (1 - lam_1 / rayleighLambda A E x) := by
  let B := forwardOpA A E hAs hAp; let uA := aInnerEquiv A hAs hAp u_1
  let xA := aInnerEquiv A hAs hAp x
  obtain ⟨huA, hBu, hspecB, hγ, hμ₂⟩ := forwardOpA_spec_hyp hAs hAp hlam1 hgap_lt hu1 hev hspec hδ
  have hxA : xA ≠ 0 := fun h ↦ hx (by simpa [xA] using congrArg AInnerVec.val h)
  have hBs := isSymmetric_forwardOpA hAs hAp hEs
  have hμ_ratio : rayleighMu B xA / lam_1⁻¹ = lam_1 / rayleighLambda A E x := by
    rw [rayleighMu_forwardOpA_eq_inv_rayleighLambda, div_inv_eq_mul, inv_mul_eq_div]
  refine ⟨?_, ?_⟩
  · have hpert := rayleighMu_perturbation_bound hBs (fun z hz ↦ by
      rw [rayleighMu_def, real_inner_self_eq_norm_sq]
      exact div_nonneg (le_of_lt (inner_forwardOpA_pos hAs hAp hEp hz)) (sq_nonneg _)) huA hxA
      (by rw [rayleighMu_eq_of_apply_eq_smul B huA hBu]; exact inv_pos.mpr hlam1)
      ⟨acuteAngle_nonneg uA xA, acuteAngle_le_pi_div_two uA xA⟩ le_rfl
    rw [sub_zero, sub_zero, resNorm_eq_zero_of_apply_eq_smul B huA hBu, zero_div, zero_mul,
      sub_zero, max_eq_left (cos_acuteAngle_nonneg uA xA),
      rayleighMu_eq_of_apply_eq_smul B huA hBu, hμ_ratio] at hpert
    rw [aAcuteAngle_def]; linarith [Real.sin_sq_add_cos_sq (acuteAngle uA xA)]
  · have h := sin_sq_acuteAngle_le_of_rayleighMu hBs (inv_pos.mpr hlam1) huA hBu hspecB hγ hμ₂ hxA
    rw [hμ_ratio, show 1 - (1 - δ⁻¹) = δ⁻¹ by ring, div_inv_eq_mul, mul_comm] at h
    rwa [aAcuteAngle_def]
/-! ### 3. Lemma `lambdaqbound`, consequences, and Theorem `aposterbound` -/
/-- A posteriori Rayleigh-quotient error bound `1 - λ₁ / λ(x) ≤ b_δ(ρ) ρ²`. -/
theorem lambdaqbound {x : V} (hx : x ≠ 0) (hρ : relRes A E hAp x ^ 2 ≤ 1 / (4 * δ * (δ - 1)))
    (hsin : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ / (2 * δ - 1)) :
    1 - lam_1 / rayleighLambda A E x ≤ bFun δ (relRes A E hAp x) * relRes A E hAp x ^ 2 := by
  let B := forwardOpA A E hAs hAp; let uA := aInnerEquiv A hAs hAp u_1
  let xA := aInnerEquiv A hAs hAp x
  obtain ⟨huA, hBu, hspecB, hγ, hμ₂⟩ := forwardOpA_spec_hyp hAs hAp hlam1 hgap_lt hu1 hev hspec hδ
  have hxA : xA ≠ 0 := fun h ↦ hx (by simpa [xA] using congrArg AInnerVec.val h)
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  have hτ_eq := resNorm_forwardOpA_div_rayleighMu_eq hAs hAp hEp hx
  have hq := rayleighMu_div_ge_qLowerBound (isSymmetric_forwardOpA hAs hAp hEs)
    (fun w ↦ (eq_or_ne w 0).elim (fun h ↦ by simp [h])
      (fun h ↦ le_of_lt (inner_forwardOpA_pos hAs hAp hEp h)))
    (inv_pos.mpr hlam1) huA hBu hspecB hγ hμ₂ hxA (by
      rw [rayleighMu_forwardOpA_eq_inv_rayleighLambda]
      exact inv_pos.mpr (rayleighLambda_pos hAp hEp hx))
    (by rw [hτ_eq]; exact (disc_iff_rho_sq hδ1).mpr hρ)
    (by rw [one_div_one_add_sub_inv hδ1]; rwa [aAcuteAngle_def] at hsin)
  rw [hτ_eq, rayleighMu_forwardOpA_eq_inv_rayleighLambda, div_inv_eq_mul, inv_mul_eq_div] at hq
  rw [← one_sub_qLowerBound_eq_bFun_mul_sq hδ1 hρ]; linarith
/-- Sufficient Rayleigh-quotient condition implying `sin² ∠_A(u₁, x) ≤ δ / (2 δ - 1)`. -/
theorem sin_sq_le_of_rayleighLambda_ratio {x : V} (hx : x ≠ 0)
    (hrat : (2 * δ - 2) / (2 * δ - 1) ≤ lam_1 / rayleighLambda A E x) :
    Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ / (2 * δ - 1) := by
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  nlinarith [(raylangleb_sin_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hx).2,
    (show δ * (1 - (2 * δ - 2) / (2 * δ - 1)) = δ / (2 * δ - 1) by
      rw [one_sub_div (by linarith), mul_div_assoc']; congr 1; ring)]
/-- Relative eigenvalue error bound `(λ(x) - λ₁) / λ₁ ≤ (b_δ(ρ) / (1 - b_δ(ρ) ρ²)) ρ²`. -/
theorem rel_eig_err_le {x : V} (hx : x ≠ 0) (hρ : relRes A E hAp x ^ 2 ≤ 1 / (4 * δ * (δ - 1)))
    (hsin : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ / (2 * δ - 1)) :
    (rayleighLambda A E x - lam_1) / lam_1 ≤ (bFun δ (relRes A E hAp x) /
        (1 - bFun δ (relRes A E hAp x) * relRes A E hAp x ^ 2)) * relRes A E hAp x ^ 2 := by
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  set ρ := relRes A E hAp x; set d := bFun δ ρ * ρ ^ 2
  have h1d : 0 < 1 - d := sub_pos.mpr (bFun_mul_sq_le_inv_two_mul_sub_one hδ1 hρ).2
  have hq := lambdaqbound hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hx hρ hsin
  have h2 : rayleighLambda A E x / lam_1 ≤ 1 / (1 - d) := by
    rw [div_le_div_iff₀ hlam1 h1d]
    linarith [(le_div_iff₀ (rayleighLambda_pos hAp hEp hx)).mp (by linarith : 1 - d ≤ _)]
  rw [show (rayleighLambda A E x - lam_1) / lam_1 = rayleighLambda A E x / lam_1 - 1 by
      rw [sub_div, div_self (ne_of_gt hlam1)],
    show (bFun δ ρ / (1 - d)) * ρ ^ 2 = 1 / (1 - d) - 1 by
      rw [div_mul_eq_mul_div, show bFun δ ρ * ρ ^ 2 = d from rfl, div_sub_one (ne_of_gt h1d)]; ring]
  linarith
/-- Residual-based sine-squared angle bound `sin² ∠_A(u₁, x) ≤ δ b_δ(ρ) ρ²`. -/
theorem sin_sq_le_delta_bFun_mul_sq {x : V} (hx : x ≠ 0)
    (hρ : relRes A E hAp x ^ 2 ≤ 1 / (4 * δ * (δ - 1)))
    (hsin : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ / (2 * δ - 1)) :
    Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤
      δ * bFun δ (relRes A E hAp x) * relRes A E hAp x ^ 2 := by
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  have := (raylangleb_sin_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hx).2
  have := lambdaqbound hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hx hρ hsin; nlinarith
/-- Explicit higher-order residual approximations for eigenvalue and sine angle errors. -/
theorem rel_eig_err_and_sin_linear_approx {x : V} (hx : x ≠ 0)
    (hρ : relRes A E hAp x ^ 2 ≤ 1 / (4 * δ * (δ - 1)))
    (hsin : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ / (2 * δ - 1)) :
    (rayleighLambda A E x - lam_1) / lam_1 ≤
        δ * relRes A E hAp x ^ 2 + (2 * δ ^ 3 * (2 * δ - 1) / (δ - 1)) * relRes A E hAp x ^ 4 ∧
      Real.sin (aAcuteAngle A hAs hAp u_1 x) ≤
        δ * relRes A E hAp x + 2 * δ ^ 3 * relRes A E hAp x ^ 3 := by
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  set ρ := relRes A E hAp x; set d := bFun δ ρ * ρ ^ 2; have hρ_nn := relRes_nonneg A E hAp x
  have hd_nn : 0 ≤ d := mul_nonneg (le_of_lt (bFun_pos hδ1)) (sq_nonneg ρ)
  have hd_sq : d ^ 2 ≤ 4 * δ ^ 2 * ρ ^ 4 := by
    linarith [pow_le_pow_left₀ hd_nn (mul_le_mul_of_nonneg_right (bFun_le_two_mul (ρ := ρ) hδ1)
      (sq_nonneg ρ)) 2, (show (2 * δ * ρ ^ 2) ^ 2 = 4 * δ ^ 2 * ρ ^ 4 by ring)]
  obtain ⟨hd_inv, hd_lt1⟩ := bFun_mul_sq_le_inv_two_mul_sub_one hδ1 hρ
  have h1d : 0 < 1 - d := sub_pos.mpr hd_lt1; have hquad := bFun_mul_sq_quad hδ1 hρ
  refine ⟨?_, ?_⟩
  · have h1 := rel_eig_err_le hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hx hρ hsin
    have h2 : d / (1 - d) - δ * ρ ^ 2 ≤ δ * d ^ 2 / (1 - d) := by
      rw [div_sub' (ne_of_gt h1d)]; refine div_le_div_of_nonneg_right ?_ (le_of_lt h1d)
      nlinarith [(show d - (1 - d) * (δ * ρ ^ 2) = δ * d ^ 2 - δ * ρ ^ 2 * d * (1 - d) by
        linear_combination hquad), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ δ) (sq_nonneg ρ))
        (mul_nonneg hd_nn (le_of_lt h1d))]
    have hdiv := div_le_div₀ (by positivity : (0 : ℝ) ≤ 4 * δ ^ 3 * ρ ^ 4)
      (by nlinarith : δ * d ^ 2 ≤ 4 * δ ^ 3 * ρ ^ 4) (div_pos (by linarith) (by linarith))
      (by linarith [(show 1 - 1 / (2 * δ - 1) = (2 * δ - 2) / (2 * δ - 1) by
        rw [one_sub_div (by linarith)]; congr 1; ring)] : (2 * δ - 2) / (2 * δ - 1) ≤ 1 - d)
    have heq : (4 * δ ^ 3 * ρ ^ 4) / ((2 * δ - 2) / (2 * δ - 1)) =
        (2 * δ ^ 3 * (2 * δ - 1) / (δ - 1)) * ρ ^ 4 := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by linarith) (by linarith)]; ring
    linarith [(show (bFun δ ρ / (1 - d)) * ρ ^ 2 = d / (1 - d) by dsimp only [d]; ring)]
  · have hs2 := sin_sq_le_delta_bFun_mul_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ
      hx hρ hsin
    have hδd : δ * d ≤ δ ^ 2 * d ^ 2 + δ ^ 2 * ρ ^ 2 := by
      nlinarith [(show δ * d = δ ^ 2 * d ^ 2 + δ ^ 2 * ρ ^ 2 * (1 - d) ^ 2 by
        linear_combination δ * hquad), mul_nonneg (sq_nonneg δ) (sq_nonneg ρ),
        (show (1 - d) ^ 2 ≤ 1 by nlinarith)]
    have hsq : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ (δ * ρ + 2 * δ ^ 3 * ρ ^ 3) ^ 2 := by
      nlinarith [(show δ * bFun δ ρ * ρ ^ 2 = δ * d by dsimp only [d]; ring),
        sq_nonneg (2 * δ ^ 3 * ρ ^ 3), sq_nonneg δ]
    nlinarith [(aAcuteAngle_bounds hAs hAp u_1 x).2.2,
      (show 0 ≤ δ * ρ + 2 * δ ^ 3 * ρ ^ 3 by positivity)]
/-- A posteriori eigenvector-error bound `‖u₁ - x/‖x‖_A‖_A ≤ aposterBound δ ρ(x)`. -/
theorem aposterbound {x : V} (hx : x ≠ 0) (horient : 0 ≤ aInner A u_1 x)
    (hρ : relRes A E hAp x ^ 2 ≤ 1 / (4 * δ * (δ - 1)))
    (hsin : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ / (2 * δ - 1)) :
    aNorm A (u_1 - (aNorm A x)⁻¹ • x) ≤ aposterBound δ (relRes A E hAp x) := by
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  set ρ := relRes A E hAp x; obtain ⟨hθ0, hθle, hsin_nn⟩ := aAcuteAngle_bounds hAs hAp u_1 x
  have hsin_le : Real.sin (aAcuteAngle A hAs hAp u_1 x) ≤ Real.sqrt (δ * bFun δ ρ) * ρ := by
    nlinarith [sin_sq_le_delta_bFun_mul_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hx
        hρ hsin, (show (Real.sqrt (δ * bFun δ ρ) * ρ) ^ 2 = δ * bFun δ ρ * ρ ^ 2 by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (le_of_lt (bFun_pos hδ1)))]),
      mul_nonneg (Real.sqrt_nonneg (δ * bFun δ ρ)) (relRes_nonneg A E hAp x)]
  rw [aNorm_sub_inv_smul_eq_two_sin_half hAs hAp hu1 hx horient, aposterBound_def,
    show aAcuteAngle A hAs hAp u_1 x / 2 = (1 / 2) * aAcuteAngle A hAs hAp u_1 x by ring]
  exact two_sin_half_le hθ0 (by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos]) hθle]; exact Real.arcsin_le_arcsin hsin_le)
    (Real.arcsin_le_pi_div_two _)
/-- Soundness of the computable residual-based termination test in inner PINVIT. -/
theorem innerpinvit_termination_sound {ρ_n τ : ℝ} {x : V} (hx_norm : aNorm A x = 1)
    (horient : 0 ≤ aInner A u_1 x) (hρ_le : relRes A E hAp x ≤ ρ_n)
    (hρ_dom : ρ_n ^ 2 ≤ 1 / (4 * δ * (δ - 1)))
    (hsin : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 ≤ δ / (2 * δ - 1))
    (hterm : aposterBound δ ρ_n ≤ τ) : aNorm A (u_1 - x) ≤ τ := by
  have h1 := aposterbound hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ
    (ne_zero_of_aNorm_eq_one hAs hAp hx_norm) horient
    (le_trans (pow_le_pow_left₀ (relRes_nonneg A E hAp x) hρ_le 2) hρ_dom) hsin
  rw [hx_norm, inv_one, one_smul] at h1
  exact le_trans h1 (le_trans (aposterBound_mono
    (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1 (relRes_nonneg A E hAp x) hρ_le hρ_dom)
    hterm)
/-- A priori eigenvector error reduction from Rayleigh-quotient ratio reduction. -/
theorem rankoptaprior {u : ℝ} (hu : 1 ≤ u) {x y : V} (hx : x ≠ 0)
    (hx_init : 1 - 1 / (2 * δ ^ 2) ≤ lam_1 / rayleighLambda A E x) (hy : y ≠ 0)
    (hy_orient : 0 ≤ aInner A u_1 y) (hy_lt : rayleighLambda A E y < lam_2)
    (hred : (rayleighLambda A E y - lam_1) / (lam_2 - rayleighLambda A E y) ≤
      (1 / (4 * u ^ 2 * δ - 1)) *
        ((rayleighLambda A E x - lam_1) / (lam_2 - rayleighLambda A E x))) :
    rayleighLambda A E x < lam_2 ∧
      aNorm A (u_1 - (aNorm A y)⁻¹ • y) ≤ (1 / u) * Real.sin (aAcuteAngle A hAs hAp u_1 x) := by
  have hlamx_pos := rayleighLambda_pos hAp hEp hx; have hlamy_pos := rayleighLambda_pos hAp hEp hy
  have hlamx_lt := rankoptaprior_lt hlam1 hgap_lt hδ hlamx_pos hx_init; refine ⟨hlamx_lt, ?_⟩
  obtain ⟨hsin_lo, hsin_hi⟩ :=
    raylangleb_sin_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec le_rfl hx
  have hsiny_sq := le_trans (raylangleb_sin_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec le_rfl
    hy).2 (rankoptaprior_alg hlam1 hgap_lt hδ hu hlamx_pos hlamx_lt hlamy_pos hy_lt hx_init hsin_lo
    hsin_hi hred)
  have hsiny : Real.sin (aAcuteAngle A hAs hAp u_1 y) ≤
      Real.sin (aAcuteAngle A hAs hAp u_1 x) / (Real.sqrt 2 * u) := by
    nlinarith only [(show Real.sin (aAcuteAngle A hAs hAp u_1 y) ^ 2 ≤
        (Real.sin (aAcuteAngle A hAs hAp u_1 x) / (Real.sqrt 2 * u)) ^ 2 by
      rwa [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]),
      (aAcuteAngle_bounds hAs hAp u_1 y).2.2, div_nonneg (aAcuteAngle_bounds hAs hAp u_1 x).2.2
        (mul_nonneg (Real.sqrt_nonneg 2) (le_trans zero_le_one hu))]
  exact le_trans (le_trans (raylangleb_norm_bounds hAs hAp hu1 hy hy_orient).2.2
    (mul_le_mul_of_nonneg_left hsiny (Real.sqrt_nonneg 2))) (le_of_eq (by
      rw [mul_div_assoc', one_div_mul_eq_div, div_eq_div_iff (by positivity) (by linarith)]; ring))
end StandingDelta

/-! ### 4. Inner PINVIT invariants and error-reduction step bound -/

private theorem rayleighLambda_ge_of_hspec {v : V} (hv : v ≠ 0) : lam_1 ≤ rayleighLambda A E v := by
  have h1 := (raylangleb_sin_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec le_rfl hv).2
  exact (div_le_one (rayleighLambda_pos hAp hEp hv)).mp (by
    linarith [nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) h1)
      (lt_trans zero_lt_one (gapDelta0_gt_one hlam1 hgap_lt))])
/-- Multi-step Rayleigh-quotient ratio decay invariant for inner PINVIT iterates. -/
theorem innerpinvit_rayleigh_ratio_le {ω_c ε_iter ε_num t_eig : ℝ}
    (hεi : 0 ≤ ε_iter) (hεn : 0 ≤ ε_num) (hε_lt : ε_iter + ε_num < 1)
    (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1)
    (hprecond : ‖toAInnerCLM A hAs hAp (LinearMap.id - ω_c • A)‖ ≤ ε_iter)
    (x : ℕ → V) (hx0 : x 0 ≠ 0) (hlam0 : rayleighLambda A E (x 0) < lam_2) (n : ℕ)
    (hstep : ∀ k < n, x (k + 1) ≠ 0 ∧ ∃ x_c x_star : V,
      aNorm A (x_c - pinvitStep A E (x k) ω_c) ≤ ε_num * aInvNorm A hAp (resVec A E (x k)) ∧
      rayleighLambda A E x_star ≤ rayleighLambda A E x_c ∧
      rayleighLambda A E x_star ≤ rayleighLambda A E (x k) ∧
      rayleighLambda A E (x (k + 1)) ≤ rayleighLambda A E x_star +
        t_eig * (rayleighLambda A E (x k) - rayleighLambda A E x_star)) :
    let qtilde_sq := (1 - t_eig) * convRateQ (ε_iter + ε_num) lam_1 lam_2 ^ 2 + t_eig
    x n ≠ 0 ∧ lam_1 ≤ rayleighLambda A E (x n) ∧ rayleighLambda A E (x n) < lam_2 ∧
      (rayleighLambda A E (x n) - lam_1) / (lam_2 - rayleighLambda A E (x n)) ≤ qtilde_sq ^ n *
        ((rayleighLambda A E (x 0) - lam_1) / (lam_2 - rayleighLambda A E (x 0))) := by
  intro qtilde_sq; have hgap := eigen_gap_of_hspec hAs hEs hEp hlam1 hgap_lt hev hspec
  have hmin : ∀ v, v ≠ 0 → lam_1 ≤ rayleighLambda A E v := fun _ hv ↦
    rayleighLambda_ge_of_hspec hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hv
  induction n with
  | zero => exact ⟨hx0, hmin (x 0) hx0, hlam0, by simp⟩
  | succ k ih =>
    obtain ⟨hxk, hlamk_lo, hlamk_hi, hratk⟩ := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    obtain ⟨hxk1, x_c, x_star, hpert, hopt_c, hopt_x, hmodq⟩ := hstep k (Nat.lt_succ_self k)
    obtain ⟨hq_mem, hlamk1_hi, hrat_step⟩ := pinvit_conv_optimal_step hAs hAp hEs hEp hlam1 hgap_lt
      hgap hεi hεn hε_lt ht hprecond hxk hlamk_lo hlamk_hi hpert hopt_c hopt_x hmodq
    refine ⟨hxk1, hmin (x (k + 1)) hxk1, hlamk1_hi, le_trans hrat_step (le_trans
      (mul_le_mul_of_nonneg_left hratk (le_trans (sq_nonneg _) (le_of_lt hq_mem.1)))
      (le_of_eq (by rw [pow_succ']; ring)))⟩
/-- A priori inner iteration count bound guaranteeing eigenvector error reduction by `1 / u`. -/
theorem innerpinvit_error_reduction {δ u ω_c ε_iter ε_num t_eig : ℝ}
    (hδ : gapDelta0 lam_1 lam_2 ≤ δ) (hu : 1 ≤ u) (hεi : 0 ≤ ε_iter) (hεn : 0 ≤ ε_num)
    (hε_lt : ε_iter + ε_num < 1) (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1)
    (hprecond : ‖toAInnerCLM A hAs hAp (LinearMap.id - ω_c • A)‖ ≤ ε_iter)
    (x : ℕ → V) (hx0 : x 0 ≠ 0) (hx0_init : 1 - 1 / (2 * δ ^ 2) ≤ lam_1 / rayleighLambda A E (x 0))
    {n : ℕ} (hn : requiredInnerSteps u δ t_eig (ε_iter + ε_num) ≤ (n : ℝ))
    (hstep : ∀ k < n, x (k + 1) ≠ 0 ∧ ∃ x_c x_star : V,
      aNorm A (x_c - pinvitStep A E (x k) ω_c) ≤ ε_num * aInvNorm A hAp (resVec A E (x k)) ∧
      rayleighLambda A E x_star ≤ rayleighLambda A E x_c ∧
      rayleighLambda A E x_star ≤ rayleighLambda A E (x k) ∧
      rayleighLambda A E (x (k + 1)) ≤ rayleighLambda A E x_star +
        t_eig * (rayleighLambda A E (x k) - rayleighLambda A E x_star))
    (horient_n : 0 ≤ aInner A u_1 (x n)) :
    aNorm A (u_1 - (aNorm A (x n))⁻¹ • x n) ≤ (1 / u) * aNorm A (u_1 - x 0) := by
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  have hlam0_lt := rankoptaprior_lt hlam1 hgap_lt hδ (rayleighLambda_pos hAp hEp hx0) hx0_init
  obtain ⟨hxn_ne, _, hlamn_lt, hrat_n⟩ := innerpinvit_rayleigh_ratio_le hAs hAp hEs hEp hlam1
    hgap_lt hu1 hev hspec hεi hεn hε_lt ht hprecond x hx0 hlam0_lt n hstep
  have hε_mem : ε_iter + ε_num ∈ Set.Ico (0 : ℝ) 1 := ⟨add_nonneg hεi hεn, hε_lt⟩
  have hpow_le := le_trans (pow_le_pow_left₀ (add_nonneg (mul_nonneg (sub_nonneg.mpr
    (le_of_lt ht.2)) (sq_nonneg _)) (le_of_lt ht.1)) (convRateQ_tilde_le_innerConvFactor ht hε_mem
    hlam1 hgap_lt hδ) n) (innerConvFactor_pow_le_of_ge_requiredInnerSteps ht hε_mem hδ1 hu hn)
  exact le_trans (rankoptaprior hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hu hx0 hx0_init
    hxn_ne horient_n hlamn_lt (le_trans hrat_n (mul_le_mul_of_nonneg_right hpow_le (div_nonneg
      (sub_nonneg.mpr (rayleighLambda_ge_of_hspec hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hx0))
      (le_of_lt (sub_pos.mpr hlam0_lt)))))).2
    (mul_le_mul_of_nonneg_left (sin_aAcuteAngle_le_aNorm_sub hAs hAp hu1 hx0) (by positivity))
end StandingEigen
/-! ### 5. Sharpness on 2D eigenspace, concrete inner step, and proof erratum counterexample -/
/-- Exact sharpness of the sine, Rayleigh-quotient, and eigenvector bounds on a 2D invariant
eigenspace when `δ = δ₀`. -/
theorem aposterbound_sharp_twoDim {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) (hEp : ∀ z ≠ 0, 0 < ⟪E z, z⟫_ℝ)
    {lam_1 lam_2 : ℝ} (hlam1 : 0 < lam_1) (hgap_lt : lam_1 < lam_2)
    {u_1 u_2 : V} (hu1 : aNorm A u_1 = 1) (hu2 : aNorm A u_2 = 1) (horth : aInner A u_1 u_2 = 0)
    (hev1 : A u_1 = lam_1 • E u_1) (hev2 : A u_2 = lam_2 • E u_2)
    {c₁ c₂ : ℝ} (hc1 : 0 < c₁) (hunit : c₁ ^ 2 + c₂ ^ 2 = 1)
    (hangle_dom : c₂ ^ 2 ≤ gapDelta0 lam_1 lam_2 / (2 * gapDelta0 lam_1 lam_2 - 1)) :
    let δ := gapDelta0 lam_1 lam_2; let x := c₁ • u_1 + c₂ • u_2
    x ≠ 0 ∧ aNorm A x = 1 ∧ 0 < aInner A u_1 x ∧
      Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 = δ * (1 - lam_1 / rayleighLambda A E x) ∧
      1 - lam_1 / rayleighLambda A E x = bFun δ (relRes A E hAp x) * relRes A E hAp x ^ 2 ∧
      aNorm A (u_1 - (aNorm A x)⁻¹ • x) = aposterBound δ (relRes A E hAp x) := by
  intro δ x; have hlam2 := lt_trans hlam1 hgap_lt; have hδ1 := gapDelta0_gt_one hlam1 hgap_lt
  let B := forwardOpA A E hAs hAp; let e₁ := aInnerEquiv A hAs hAp u_1
  let e₂ := aInnerEquiv A hAs hAp u_2; let xA := aInnerEquiv A hAs hAp x
  have he1 : ‖e₁‖ = 1 := by simpa [e₁, AInnerVec.norm_eq] using hu1
  have he2 : ‖e₂‖ = 1 := by simpa [e₂, AInnerVec.norm_eq] using hu2
  have he_orth : ⟪e₁, e₂⟫_ℝ = 0 := by simpa [e₁, e₂, AInnerVec.inner_eq] using horth
  have hxA_eq : xA = c₁ • e₁ + c₂ • e₂ := AInnerVec.ext (by simp [xA, e₁, e₂, x])
  have hxA_norm : ‖xA‖ = 1 := by
    have hsq : ‖xA‖ ^ 2 = 1 := by rw [hxA_eq, norm_sq_add_smul_orth he1 he2 he_orth, hunit]
    nlinarith only [hsq, norm_nonneg xA]
  have hx_norm : aNorm A x = 1 := by simpa [xA, AInnerVec.norm_eq] using hxA_norm
  have hx_ne := ne_zero_of_aNorm_eq_one hAs hAp hx_norm
  have hu1x : aInner A u_1 x = c₁ := by
    rw [show aInner A u_1 x = ⟪e₁, xA⟫_ℝ by simp [e₁, xA, AInnerVec.inner_eq], hxA_eq]
    simp [inner_add_right, real_inner_smul_right, he1, he_orth]
  have hBxA : B xA = (lam_1⁻¹ * c₁) • e₁ + (lam_2⁻¹ * c₂) • e₂ := by
    rw [hxA_eq, map_add, map_smul, map_smul, forwardOpA_eigenvec hAs hAp hlam1 hev1,
      forwardOpA_eigenvec hAs hAp hlam2 hev2, smul_smul, smul_smul, mul_comm c₁, mul_comm c₂]
  set μ := rayleighMu B xA; set q₀ := lam_1 / rayleighLambda A E x
  set s := 1 - δ⁻¹; set ρ := relRes A E hAp x
  have hμ_eq : μ = lam_1⁻¹ * c₁ ^ 2 + lam_2⁻¹ * c₂ ^ 2 := by
    rw [show μ = ⟪B xA, xA⟫_ℝ from rayleighMu_eq_inner_of_norm_eq_one B hxA_norm, hBxA, hxA_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he1, he2, he_orth, real_inner_comm e₁ e₂]; ring
  have hs_eq : s = lam_1 / lam_2 := one_sub_inv_gapDelta0 hgap_lt (ne_of_gt hlam2)
  have hq₀_eq : q₀ = μ / lam_1⁻¹ := by
    rw [show μ = (rayleighLambda A E x)⁻¹ from rayleighMu_forwardOpA_eq_inv_rayleighLambda ..,
      div_inv_eq_mul, inv_mul_eq_div]
  have hq₀_c : q₀ = 1 - (1 - s) * c₂ ^ 2 := by
    rw [hq₀_eq, hμ_eq, hs_eq, show c₁ ^ 2 = 1 - c₂ ^ 2 by linarith]
    field_simp [ne_of_gt hlam1, ne_of_gt hlam2]; ring
  have hsin_eq : Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 =
      δ * (1 - lam_1 / rayleighLambda A E x) := by
    rw [show Real.sin (aAcuteAngle A hAs hAp u_1 x) ^ 2 = c₂ ^ 2 by
      rw [aAcuteAngle_def, sin_sq_acuteAngle]; change 1 - (⟪e₁, xA⟫_ℝ / (‖e₁‖ * ‖xA‖)) ^ 2 = c₂ ^ 2
      rw [show ⟪e₁, xA⟫_ℝ = c₁ by simpa [e₁, xA, AInnerVec.inner_eq] using hu1x, he1, hxA_norm,
        mul_one, div_one]; linarith, show 1 - lam_1 / rayleighLambda A E x = δ⁻¹ * c₂ ^ 2 by
      change 1 - q₀ = δ⁻¹ * c₂ ^ 2; rw [hq₀_c]; dsimp only [s]; ring,
      ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  have hquad : (1 - q₀) * (q₀ - s) = ρ ^ 2 * q₀ ^ 2 := by
    have hμ_pos : 0 < μ := by
      dsimp only [μ]; rw [rayleighMu_forwardOpA_eq_inv_rayleighLambda]
      exact inv_pos.mpr (rayleighLambda_pos hAp hEp hx_ne)
    rw [hq₀_eq, hs_eq, show ρ = resNorm B xA / μ from
      (resNorm_forwardOpA_div_rayleighMu_eq hAs hAp hEp hx_ne).symm, div_pow,
      show resNorm B xA ^ 2 = (lam_1⁻¹ - μ) * (μ - lam_2⁻¹) by
        rw [resNorm_sq_eq B hxA_norm, hBxA, norm_sq_add_smul_orth he1 he2 he_orth, mul_pow, mul_pow,
          show rayleighMu B xA = μ from rfl, hμ_eq, show c₁ ^ 2 = 1 - c₂ ^ 2 by linarith]; ring]
    field_simp [ne_of_gt hlam1, ne_of_gt hlam2, ne_of_gt hμ_pos]
  have hq₀_pos : 0 < q₀ := div_pos hlam1 (rayleighLambda_pos hAp hEp hx_ne)
  have hdisc : 4 * s * ρ ^ 2 ≤ (1 - s) ^ 2 := by
    linarith [nonneg_of_mul_nonneg_right (show 0 ≤ q₀ ^ 2 * ((1 - s) ^ 2 - 4 * s * ρ ^ 2) by
      rw [show q₀ ^ 2 * ((1 - s) ^ 2 - 4 * s * ρ ^ 2) = ((1 + s) * q₀ - 2 * s) ^ 2 by
        linear_combination 4 * s * hquad]; exact sq_nonneg _) (sq_pos_of_pos hq₀_pos)]
  have hbb : 1 - lam_1 / rayleighLambda A E x = bFun δ ρ * ρ ^ 2 := by
    have hs_mem : s ∈ Set.Ico (0 : ℝ) 1 :=
      hs_eq ▸ ⟨le_of_lt (div_pos hlam1 hlam2), (div_lt_one hlam2).mpr hgap_lt⟩
    have hq₀_ge : 2 * s / (s + 1) ≤ q₀ := by
      rw [hq₀_c]; linarith [mul_le_mul_of_nonneg_left (by rwa [one_div_one_add_sub_inv hδ1] :
          c₂ ^ 2 ≤ 1 / (1 + s)) (sub_nonneg.mpr (le_of_lt hs_mem.2)),
        (show 1 - (1 - s) * (1 / (1 + s)) = 2 * s / (s + 1) by
          rw [mul_one_div, one_sub_div (by linarith [hs_mem.1])]; congr 1 <;> ring)]
    exact (eq_qLowerBound_of_quad_eq hs_mem hdisc hq₀_pos hq₀_ge hquad ▸
      one_sub_qLowerBound_eq_bFun_mul_sq hδ1 ((disc_iff_rho_sq hδ1).mp hdisc) : 1 - q₀ = _)
  refine ⟨hx_ne, hx_norm, by linarith, hsin_eq, hbb, ?_⟩
  rw [aNorm_sub_inv_smul_eq_two_sin_half hAs hAp hu1 hx_ne (by linarith [hu1x]), aposterBound_def]
  obtain ⟨_, hθle, hsin_nn⟩ := aAcuteAngle_bounds hAs hAp u_1 x
  have harg : Real.sqrt (δ * bFun δ ρ) * ρ = Real.sin (aAcuteAngle A hAs hAp u_1 x) := by
    nlinarith only [(show (Real.sqrt (δ * bFun δ ρ) * ρ) ^ 2 = Real.sin
        (aAcuteAngle A hAs hAp u_1 x) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (le_of_lt (bFun_pos hδ1))), hsin_eq, hbb]
      ring), hsin_nn, mul_nonneg (Real.sqrt_nonneg (δ * bFun δ ρ)) (relRes_nonneg A E hAp x)]
  rw [harg, Real.arcsin_sin (by linarith [Real.pi_pos]) hθle,
    show (1 / 2 : ℝ) * aAcuteAngle A hAs hAp u_1 x = aAcuteAngle A hAs hAp u_1 x / 2 by ring]
/-- Concrete inner PINVIT step satisfies the descent hypotheses of `pinvit_conv_optimal_step`. -/
theorem innerpinvit_alg_step_satisfies_descent {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    (hEs : E.IsSymmetric) (hEp : ∀ z ≠ 0, 0 < ⟪E z, z⟫_ℝ)
    {c : ℝ} (hc : -1 < c) (hup : ∀ z : V, ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {x r_η x_star x' : V} (hx : x ≠ 0) (hx_star : x_star ≠ 0)
    {η_res ζ_res ε_num η_in Δ_A t_eig : ℝ} (hres : ‖r_η - resVec A E x‖ ≤ η_res)
    (hη : η_res ≤ ζ_res * ‖resVec A E x‖) (hζ : ζ_res ≤ (1 + c)⁻¹ * ε_num)
    (hmin : ∀ v ∈ Submodule.span ℝ ({x, r_η} : Set V), v ≠ 0 →
      rayleighLambda A E x_star ≤ rayleighLambda A E v)
    (hx_c_ne : x - r_η ≠ 0) (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1) (hΔ : 0 < Δ_A)
    (hDeltaA : Real.sqrt (rayleighLambda A E x_star / (rayleighLambda A E x_star +
        t_eig * (rayleighLambda A E x - rayleighLambda A E x_star))) ≤
      Real.sqrt (1 - Δ_A ^ 2) - relRes A E hAp x_star * Δ_A)
    (htrunc : ‖x' - x_star‖ ≤ η_in) (hη_in : η_in ≤ Δ_A * aNorm A x_star / Real.sqrt (1 + c)) :
    x' ≠ 0 ∧ aNorm A ((x - r_η) - pinvitStep A E x 1) ≤ ε_num * aInvNorm A hAp (resVec A E x) ∧
      rayleighLambda A E x_star ≤ rayleighLambda A E (x - r_η) ∧
      rayleighLambda A E x_star ≤ rayleighLambda A E x ∧ rayleighLambda A E x' ≤
        rayleighLambda A E x_star + t_eig * (rayleighLambda A E x - rayleighLambda A E x_star) := by
  have hmem : x ∈ Submodule.span ℝ ({x, r_η} : Set V) := Submodule.subset_span (by simp)
  have hopt_x := hmin x hmem hx
  obtain ⟨hx', _, hmodq⟩ := trunciter_sufficient_for_modqcond hAs hAp hEs hEp hc hup hx_star ht hΔ
    hopt_x hDeltaA htrunc hη_in
  exact ⟨hx', truncr_sufficient_for_enumcond hAs hAp hc hup hres hη hζ,
    hmin _ (Submodule.sub_mem _ hmem (Submodule.subset_span (by simp))) hx_c_ne, hopt_x, hmodq⟩
end FiniteDim
end SpectralAndAposteriori
/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` refuting the printed equivalence
`λ₁ / λ(x) < 1 - 1 / δ₀² ↔ λ(x) < λ₂` in the proof of Lemma `rankoptaprior`. -/
theorem erratum_rankoptaprior_proof_equiv_false :
    let V2 := EuclideanSpace ℝ (Fin 2)
    let A : V2 →ₗ[ℝ] V2 :=
      { toFun := fun u ↦ WithLp.toLp 2 ![u 0, 2 * u 1]
        map_add' := fun u v ↦ by
          ext i; fin_cases i
          · exact rfl
          · exact mul_add 2 (u 1) (v 1)
        map_smul' := fun c u ↦ by
          ext i; fin_cases i
          · exact rfl
          · exact mul_left_comm 2 c (u 1) }
    let E : V2 →ₗ[ℝ] V2 := LinearMap.id; let x : V2 := WithLp.toLp 2 ![1, 0]
    A.IsSymmetric ∧ (∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) ∧ E.IsSymmetric ∧ (∀ z ≠ 0, 0 < ⟪E z, z⟫_ℝ) ∧
      x ≠ 0 ∧ rayleighLambda A E x = 1 ∧ gapDelta0 1 2 = 2 ∧
      ¬((1 : ℝ) / rayleighLambda A E x < 1 - 1 / gapDelta0 1 2 ^ 2 ↔
        rayleighLambda A E x < 2) := by
  intro V2 A E x
  have hinner : ∀ u v : V2, ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
  have hlam : rayleighLambda A E x = 1 := by
    rw [rayleighLambda_def, hinner, show E x = x from rfl, hinner]; simp [A, x]
  have hδ0 : gapDelta0 1 2 = 2 := by rw [gapDelta0_def]; norm_num
  refine ⟨fun u v ↦ by rw [hinner, hinner]; simp [A]; ring, fun z hz ↦ ?_, fun _ _ ↦ rfl,
    fun z hz ↦ ?_, fun h ↦ by have := congrArg (fun u : V2 ↦ u 0) h; simp [x] at this,
    hlam, hδ0, by rw [hlam, hδ0]; norm_num⟩
  · rw [hinner]; simp only [A, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, hinner]; ring
    nlinarith [norm_pos_iff.mpr hz, sq_nonneg (z 1)]
  · rw [show E z = z from rfl, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (by positivity)
end
end
end Papers.arxiv_2604_16118
