module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, "A Unifying View of Anchoring
   via Operator-Side Tikhonov Regularization", arXiv:2605.30905,
   https://arxiv.org/abs/2605.30905v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30905.RegularizedZero

/-!
# A Regularized Extragradient Method

Formalizes the operator-side Tikhonov-regularized extragradient (Reg-EG) method
$x_{k+1/2} = x_k - G_k(x_k)$, $x_{k+1} = x_k - G_k(x_{k+1/2})$ for
$G_k(x) = \eta F(x) + \delta_k (x - x_0)$ and its accelerated $O(L R / k)$ last-iterate
operator-residual bound for monotone $L$-Lipschitz operators in `arXiv:2605.30905`
(`arXiv:2605.30905v1`), together with linear convergence of extragradient on strongly monotone
Lipschitz operators, moving-zero trajectory boundedness, and fixed-operator residual contraction,
proved under standard Lean axioms.

## Main declarations

- Reg-EG lookahead, correction step, iterate sequence, and schedule:
  `regExtragradientLookahead`, `regExtragradientLookahead_eq_extragradientLookahead`,
  `regExtragradientLookahead_expand`, `regExtragradientStep`,
  `regExtragradientStep_eq_extragradientStep`, `regExtragradientStep_expand`,
  `regExtragradientSeq`, `regExtragradientSeq_succ_expand`, `regExtragradientDelta`.
- Preparatory extragradient contraction and trajectory boundedness:
  `norm_extragradientStep_sub_zero_le`, `norm_regExtragradientStep_sub_scaledRegZero_le`,
  `norm_regExtragradientSeq_succ_sub_scaledRegZero_le`, `norm_regExtragradientSeq_sub_anchor_le`.
- Fixed-operator residual contraction and last-iterate $O(L R / k)$ residual bound:
  `norm_scaledRegOp_regExtragradientStep_le`,
  `operatorResidual_regExtragradientSeq_le_of_params`,
  `operatorResidual_regExtragradientSeq_le`.

## Source correspondence

Anchored to `me_eg_rev.tex` (`arXiv:2605.30905v1`):
- `\label{eq:reg_eg}` and lookahead anchor-placement expansion (`me_eg_rev.tex:17-61`):
  `regExtragradientLookahead`, `regExtragradientLookahead_eq_extragradientLookahead`,
  `regExtragradientLookahead_expand`, `regExtragradientStep`,
  `regExtragradientStep_eq_extragradientStep`, `regExtragradientStep_expand`,
  `regExtragradientSeq`, `regExtragradientSeq_succ_expand`, `regExtragradientDelta`.
- `\label{lem:eg-linear-conv}`, `\label{eq:main_expansion}` (`me_eg_rev.tex:99-159`):
  `norm_extragradientStep_sub_zero_le`.
- `\label{lem:traj-bound}` (`me_eg_rev.tex:161-195`):
  `norm_regExtragradientStep_sub_scaledRegZero_le`,
  `norm_regExtragradientSeq_succ_sub_scaledRegZero_le`,
  `norm_regExtragradientSeq_sub_anchor_le`.
- `\label{thm:reg_eg}`, `\label{eq:monotone-norm-recurrence}`
  (`me_eg_rev.tex:64-69`, proof `me_eg_rev.tex:197-299`):
  `norm_scaledRegOp_regExtragradientStep_le`,
  `operatorResidual_regExtragradientSeq_le_of_params`,
  `operatorResidual_regExtragradientSeq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open scoped InnerProductSpace NNReal

/-! ### Regularized Extragradient Update and Schedule -/

section Defs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Lookahead point $x_{1/2} = x - G_{\eta, \delta}(x)$ of the regularized extragradient (Reg-EG)
method for the scaled regularized displacement $G_{\eta, \delta}(x) = \eta F(x) + \delta(x - x_0)$.
-/
def regExtragradientLookahead (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) : H :=
  x - scaledRegOp F x₀ η δ x

theorem regExtragradientLookahead_def (F : H → H) (x₀ : H) (η δ : ℝ) :
    regExtragradientLookahead F x₀ η δ = fun x : H ↦ x - scaledRegOp F x₀ η δ x := by rfl

@[simp, grind =]
theorem regExtragradientLookahead_apply (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regExtragradientLookahead F x₀ η δ x = x - scaledRegOp F x₀ η δ x := by rfl

/-- Operator-side template identity: `regExtragradientLookahead` is the unit-step
`extragradientLookahead` applied to `scaledRegOp F x₀ η δ`. -/
theorem regExtragradientLookahead_eq_extragradientLookahead (F : H → H) (x₀ : H) (η δ : ℝ)
    (x : H) :
    regExtragradientLookahead F x₀ η δ x =
      extragradientLookahead (scaledRegOp F x₀ η δ) 1 x := by
  rw [regExtragradientLookahead_apply, extragradientLookahead_apply, one_smul]

/-- Expanded anchored form $x_{1/2} = x - \eta F(x) - \delta (x - x_0)$ of the Reg-EG lookahead
step. -/
theorem regExtragradientLookahead_expand (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regExtragradientLookahead F x₀ η δ x = x - η • F x - δ • (x - x₀) := by
  rw [regExtragradientLookahead_apply, scaledRegOp_apply, sub_add_eq_sub_sub]

/-- Correction step $x^+ = x - G_{\eta, \delta}(x - G_{\eta, \delta}(x))$ of the regularized
extragradient (Reg-EG) method. -/
def regExtragradientStep (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) : H :=
  x - scaledRegOp F x₀ η δ (regExtragradientLookahead F x₀ η δ x)

theorem regExtragradientStep_def (F : H → H) (x₀ : H) (η δ : ℝ) :
    regExtragradientStep F x₀ η δ =
      fun x : H ↦ x - scaledRegOp F x₀ η δ (regExtragradientLookahead F x₀ η δ x) := by rfl

@[simp, grind =]
theorem regExtragradientStep_apply (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regExtragradientStep F x₀ η δ x =
      x - scaledRegOp F x₀ η δ (regExtragradientLookahead F x₀ η δ x) := by rfl

/-- Operator-side template identity: `regExtragradientStep` is the unit-step `extragradientStep`
applied to `scaledRegOp F x₀ η δ`. -/
theorem regExtragradientStep_eq_extragradientStep (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regExtragradientStep F x₀ η δ x =
      extragradientStep (scaledRegOp F x₀ η δ) 1 x := by
  rw [regExtragradientStep_apply, regExtragradientLookahead_eq_extragradientLookahead,
    extragradientStep_apply, one_smul]

/-- Anchor-placement expansion $x^+ = x - \eta F(x_{1/2}) - \delta (x_{1/2} - x_0)$ of the Reg-EG
correction step, placing the anchor correction at the lookahead point $x_{1/2}$. -/
theorem regExtragradientStep_expand (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regExtragradientStep F x₀ η δ x =
      x - η • F (regExtragradientLookahead F x₀ η δ x) -
        δ • (regExtragradientLookahead F x₀ η δ x - x₀) := by
  rw [regExtragradientStep_apply, scaledRegOp_apply, sub_add_eq_sub_sub]

/-- Iterate sequence $x_{k+1} = x_k - G_k(x_{k+1/2})$ of the regularized extragradient (Reg-EG)
method initialized at $x_0$ with step size $\eta$ and regularization schedule $\delta$. -/
def regExtragradientSeq (F : H → H) (x₀ : H) (η : ℝ) (δ : ℕ → ℝ) : ℕ → H
  | 0 => x₀
  | k + 1 => regExtragradientStep F x₀ η (δ k) (regExtragradientSeq F x₀ η δ k)

theorem regExtragradientSeq_def (F : H → H) (x₀ : H) (η : ℝ) (δ : ℕ → ℝ) :
    ∀ k : ℕ, regExtragradientSeq F x₀ η δ k =
      match k with
      | 0 => x₀
      | m + 1 => regExtragradientStep F x₀ η (δ m) (regExtragradientSeq F x₀ η δ m) := by
  intro k; cases k <;> rfl

@[simp, grind =]
theorem regExtragradientSeq_zero (F : H → H) (x₀ : H) (η : ℝ) (δ : ℕ → ℝ) :
    regExtragradientSeq F x₀ η δ 0 = x₀ := by rfl

@[simp, grind =]
theorem regExtragradientSeq_succ (F : H → H) (x₀ : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    regExtragradientSeq F x₀ η δ (k + 1) =
      regExtragradientStep F x₀ η (δ k) (regExtragradientSeq F x₀ η δ k) := by rfl

/-- Expanded lookahead-anchored update along `regExtragradientSeq`:
$x_{k+1} = x_k - \eta F(x_{k+1/2}) - \delta_k (x_{k+1/2} - x_0)$. -/
theorem regExtragradientSeq_succ_expand (F : H → H) (x₀ : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    regExtragradientSeq F x₀ η δ (k + 1) =
      regExtragradientSeq F x₀ η δ k -
        η • F (regExtragradientLookahead F x₀ η (δ k) (regExtragradientSeq F x₀ η δ k)) -
        δ k • (regExtragradientLookahead F x₀ η (δ k) (regExtragradientSeq F x₀ η δ k) - x₀) := by
  rw [regExtragradientSeq_succ, regExtragradientStep_expand]

/-- Canonical harmonic regularization schedule $\delta_k = 4 / (k + 32)$ of Reg-EG. -/
noncomputable def regExtragradientDelta (k : ℕ) : ℝ :=
  4 / ((k : ℝ) + 32)

theorem regExtragradientDelta_def :
    regExtragradientDelta = fun k : ℕ ↦ 4 / ((k : ℝ) + 32) := by rfl

@[simp, grind =]
theorem regExtragradientDelta_apply (k : ℕ) :
    regExtragradientDelta k = 4 / ((k : ℝ) + 32) := by rfl

/-- Compatibility of `regExtragradientDelta` with `recurrenceSchedule 4 32`. -/
theorem regExtragradientDelta_eq_recurrenceSchedule :
    regExtragradientDelta = recurrenceSchedule 4 32 := by
  ext k; rw [regExtragradientDelta_apply, recurrenceSchedule_apply]

end Defs

/-! ### Linear Convergence of Extragradient and Trajectory Boundedness -/

section Preparatory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linear convergence of one extragradient step for a $\mu$-strongly monotone $\bar{L}$-Lipschitz
operator $G$ around a zero $x_G^* \in \mathrm{Zer}(G)$: whenever $0 < \alpha \le 1 / (4 \bar{L})$,
$\|x^+ - x_G^*\| \le (1 - \alpha \mu / 2) \|x - x_G^*\|$. -/
theorem norm_extragradientStep_sub_zero_le {G : H → H} {Lbar : ℝ≥0} {μ α : ℝ}
    (hLbar : 0 < Lbar) (hLip : LipschitzWith Lbar G)
    (hμ : 0 < μ) (hStrong : IsStronglyMonotoneOperator μ G)
    {xStarG : H} (hxStarG : G xStarG = 0)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (4 * (Lbar : ℝ))) (x : H) :
    ‖extragradientStep G α x - xStarG‖ ≤ (1 - α * μ / 2) * ‖x - xStarG‖ := by
  by_cases hx : x = xStarG
  · subst hx
    rw [extragradientStep_apply, extragradientLookahead_apply, hxStarG, smul_zero, sub_zero,
      hxStarG, smul_zero, sub_zero, sub_self, norm_zero, mul_zero]
  · have hnorm_pos : 0 < ‖x - xStarG‖ := norm_sub_pos_iff.mpr hx
    have hLbar_real : 0 < (Lbar : ℝ) := NNReal.coe_pos.mpr hLbar
    have hGx_le : ‖G x - G xStarG‖ ≤ (Lbar : ℝ) * ‖x - xStarG‖ := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul x xStarG
    have hμ_le_Lbar : μ ≤ (Lbar : ℝ) := by
      nlinarith [(hStrong.mul_norm_sub_le x xStarG).trans hGx_le]
    have hαL_le : α * (Lbar : ℝ) ≤ 1 / 4 := by
      have h4pos : 0 < 4 * (Lbar : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hα_le h4pos.le
      rw [div_mul_cancel₀ _ h4pos.ne'] at hmul
      linarith
    have hαμ_pos : 0 < α * μ := mul_pos hα_pos hμ
    have hαμ_le : α * μ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hμ_le_Lbar hα_pos.le).trans hαL_le
    set y : H := extragradientLookahead G α x
    set z : H := extragradientStep G α x
    -- Lower bound on ‖y - xStarG‖ ^ 2
    have hy_sub : y - xStarG = (x - xStarG) - α • (G x - G xStarG) := by
      dsimp only [y]; rw [extragradientLookahead_apply, hxStarG, sub_zero, sub_right_comm]
    have hcs_x : ⟪x - xStarG, G x - G xStarG⟫_ℝ ≤ (Lbar : ℝ) * ‖x - xStarG‖ ^ 2 := by
      calc ⟪x - xStarG, G x - G xStarG⟫_ℝ
          ≤ ‖x - xStarG‖ * ‖G x - G xStarG‖ := real_inner_le_norm _ _
        _ ≤ ‖x - xStarG‖ * ((Lbar : ℝ) * ‖x - xStarG‖) :=
            mul_le_mul_of_nonneg_left hGx_le (norm_nonneg _)
        _ = (Lbar : ℝ) * ‖x - xStarG‖ ^ 2 := by ring
    have hy_sq_ge : (1 / 2 : ℝ) * ‖x - xStarG‖ ^ 2 ≤ ‖y - xStarG‖ ^ 2 := by
      have hexp : ‖y - xStarG‖ ^ 2 =
          ‖x - xStarG‖ ^ 2 - 2 * α * ⟪x - xStarG, G x - G xStarG⟫_ℝ +
            α ^ 2 * ‖G x - G xStarG‖ ^ 2 := by
        rw [hy_sub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hα_pos.le,
          mul_pow]; ring
      have h1 : (1 - 2 * α * (Lbar : ℝ)) * ‖x - xStarG‖ ^ 2 ≤ ‖y - xStarG‖ ^ 2 := by
        nlinarith [hexp, sq_nonneg (α * ‖G x - G xStarG‖)]
      exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h1
    -- Expansion and inner-product decomposition for ‖z - xStarG‖ ^ 2
    have hz_exp : ‖z - xStarG‖ ^ 2 =
        ‖x - xStarG‖ ^ 2 - 2 * α * ⟪x - xStarG, G y⟫_ℝ + α ^ 2 * ‖G y‖ ^ 2 := by
      have hz_sub : z - xStarG = (x - xStarG) - α • G y := by
        dsimp only [z]; rw [extragradientStep_apply, sub_right_comm]
      rw [hz_sub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hα_pos.le,
        mul_pow]; ring
    have hinner_decomp : ⟪x - xStarG, G y⟫_ℝ = ⟪y - xStarG, G y⟫_ℝ + α * ⟪G x, G y⟫_ℝ := by
      have hx_decomp : x - xStarG = (y - xStarG) + α • G x := by
        dsimp only [y]; rw [extragradientLookahead_apply]; abel
      conv_lhs => rw [hx_decomp]
      rw [inner_add_left, real_inner_smul_left]
    have hstrong_y : μ * ‖y - xStarG‖ ^ 2 ≤ ⟪y - xStarG, G y⟫_ℝ := by
      have hsm := isStronglyMonotoneOperator_iff.mp hStrong y xStarG
      rwa [hxStarG, sub_zero, real_inner_comm] at hsm
    have hGxy_sq : ‖G x - G y‖ ^ 2 ≤ α ^ 2 * (Lbar : ℝ) ^ 2 * ‖G x‖ ^ 2 := by
      have hxy : x - y = α • G x := by
        dsimp only [y]; rw [extragradientLookahead_apply, sub_sub_cancel]
      have hdist : ‖G x - G y‖ ≤ α * (Lbar : ℝ) * ‖G x‖ := by
        calc ‖G x - G y‖
            ≤ (Lbar : ℝ) * ‖x - y‖ := by simpa only [dist_eq_norm] using hLip.dist_le_mul x y
          _ = α * (Lbar : ℝ) * ‖G x‖ := by
              rw [hxy, norm_smul, Real.norm_of_nonneg hα_pos.le]; ring
      nlinarith [norm_nonneg (G x - G y)]
    have hpol_xy :
        α ^ 2 * (1 - α ^ 2 * (Lbar : ℝ) ^ 2) * ‖G x‖ ^ 2 + α ^ 2 * ‖G y‖ ^ 2 ≤
          2 * α ^ 2 * ⟪G x, G y⟫_ℝ := by
      have hpol := norm_sub_sq_real (G x) (G y)
      nlinarith [sq_nonneg α]
    have hdrop_nn : 0 ≤ α ^ 2 * (1 - α ^ 2 * (Lbar : ℝ) ^ 2) * ‖G x‖ ^ 2 := by
      have hsq_le_one : α ^ 2 * (Lbar : ℝ) ^ 2 ≤ 1 := by nlinarith [mul_pos hα_pos hLbar_real]
      exact mul_nonneg (mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hsq_le_one)) (sq_nonneg _)
    have hz_sq_le : ‖z - xStarG‖ ^ 2 ≤ (1 - α * μ) * ‖x - xStarG‖ ^ 2 := by
      rw [hz_exp, hinner_decomp]
      nlinarith [hstrong_y, hpol_xy, hy_sq_ge]
    have hsq_target : ‖z - xStarG‖ ^ 2 ≤ ((1 - α * μ / 2) * ‖x - xStarG‖) ^ 2 := by
      have hle_sq : 1 - α * μ ≤ (1 - α * μ / 2) ^ 2 := by nlinarith [sq_nonneg (α * μ / 2)]
      exact hz_sq_le.trans ((mul_le_mul_of_nonneg_right hle_sq (sq_nonneg _)).trans_eq (by ring))
    have hrhs_nn : 0 ≤ (1 - α * μ / 2) * ‖x - xStarG‖ :=
      mul_nonneg (by linarith) (norm_nonneg _)
    nlinarith [norm_nonneg (z - xStarG)]

/-- Fixed-phase Reg-EG distance contraction around the scaled regularized zero $x_{\eta, \delta}^*$:
for $\eta = 1 / (8 L)$ and $0 < \delta \le 1 / 8$,
$\|\mathrm{RegEG}(x) - x_{\eta, \delta}^*\| \le (1 - \delta / 2) \|x - x_{\eta, \delta}^*\|$. -/
theorem norm_regExtragradientStep_sub_scaledRegZero_le [CompleteSpace H]
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F)
    (x₀ : H) {η δ : ℝ} (hη : η = 1 / (8 * (L : ℝ))) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (x : H) :
    ‖regExtragradientStep F x₀ η δ x - scaledRegZero F x₀ η δ‖ ≤
      (1 - δ / 2) * ‖x - scaledRegZero F x₀ η δ‖ := by
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hηL : η * (L : ℝ) = 1 / 8 := by rw [hη]; field_simp [hL_real.ne']
  have hLipG : LipschitzWith (1 / 4 : ℝ≥0) (scaledRegOp F x₀ η δ) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (norm_scaledRegOp_sub_le hLip x₀ hη_pos.le hδ_pos.le u v).trans ?_
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (norm_nonneg _)
  rw [regExtragradientStep_eq_extragradientStep]
  simpa only [one_mul] using norm_extragradientStep_sub_zero_le
    (by norm_num : (0 : ℝ≥0) < 1 / 4) hLipG hδ_pos
    (isStronglyMonotoneOperator_scaledRegOp hMono x₀ hη_pos.le δ)
    (scaledRegZero_spec hMono hLip x₀ hη_pos.le hδ_pos)
    one_pos (by push_cast; norm_num) x

/-- Moving-zero tracking invariant along Reg-EG: for $\eta = 1 / (8 L)$ and
$\delta_k = c / (k + 8 c)$ with $c \ge 2$, every iterate satisfies
$\|x_{k+1} - x_k^*\| \le \|x_0 - x^*\|$. -/
theorem norm_regExtragradientSeq_succ_sub_scaledRegZero_le [CompleteSpace H]
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F)
    (x₀ : H) {xStar : H} (hxStar : F xStar = 0)
    {c : ℝ} (hc : 2 ≤ c) {δ : ℕ → ℝ} (hδ : ∀ k : ℕ, δ k = c / ((k : ℝ) + 8 * c)) (k : ℕ) :
    ‖regExtragradientSeq F x₀ (1 / (8 * (L : ℝ))) δ (k + 1) -
        scaledRegZero F x₀ (1 / (8 * (L : ℝ))) (δ k)‖ ≤
      ‖x₀ - xStar‖ := by
  set η : ℝ := 1 / (8 * (L : ℝ))
  set R : ℝ := ‖x₀ - xStar‖
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hη_pos : 0 < η := by positivity
  have hR_nn : 0 ≤ R := norm_nonneg _
  have hc_pos : 0 < c := by linarith
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by rw [hδ m]; exact div_pos hc_pos (by positivity)
  have hδ_le : ∀ m : ℕ, δ m ≤ 1 / 8 := fun m ↦ by
    rw [hδ m, div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  induction k with
  | zero =>
    rw [regExtragradientSeq_succ, regExtragradientSeq_zero]
    have hstep := norm_regExtragradientStep_sub_scaledRegZero_le
      hL hMono hLip x₀ rfl (hδ_pos 0) (hδ_le 0) x₀
    have hanchor : ‖x₀ - scaledRegZero F x₀ η (δ 0)‖ ≤ R := by
      rw [norm_sub_rev]
      exact norm_scaledRegZero_sub_anchor_le hMono hLip x₀ hxStar hη_pos.le (hδ_pos 0)
    exact hstep.trans ((mul_le_mul (by linarith [hδ_pos 0]) hanchor
      (norm_nonneg _) zero_le_one).trans_eq (one_mul R))
  | succ m ih =>
    have hden₀ : 0 < (m : ℝ) + 8 * c := by positivity
    have hden₁ : 0 < ((m + 1 : ℕ) : ℝ) + 8 * c := by positivity
    have hδ_mono : δ (m + 1) ≤ δ m := by
      rw [hδ (m + 1), hδ m]
      exact div_le_div_of_nonneg_left hc_pos.le hden₀ (by push_cast; linarith)
    set q : ℝ := (δ m - δ (m + 1)) / δ m
    set a : ℝ := δ (m + 1) / 2
    have hstab : ‖scaledRegZero F x₀ η (δ m) - scaledRegZero F x₀ η (δ (m + 1))‖ ≤ q * R :=
      norm_scaledRegZero_sub_le_of_ge hMono hLip x₀ hxStar hη_pos.le (hδ_pos (m + 1)) hδ_mono
    have hshift :
        ‖regExtragradientSeq F x₀ η δ (m + 1) - scaledRegZero F x₀ η (δ (m + 1))‖ ≤
          (1 + q) * R :=
      (norm_sub_le_norm_sub_add_norm_sub _ (scaledRegZero F x₀ η (δ m)) _).trans
        ((add_le_add ih hstab).trans_eq (by ring))
    have hq_eq : q = 1 / (((m + 1 : ℕ) : ℝ) + 8 * c) := by
      dsimp only [q]; rw [hδ m, hδ (m + 1)]; push_cast
      have hden₁' : 0 < (m : ℝ) + 1 + 8 * c := by linarith
      field_simp [hc_pos.ne', hden₀.ne', hden₁'.ne']; ring
    have ha_eq : a = c / (2 * (((m + 1 : ℕ) : ℝ) + 8 * c)) := by
      dsimp only [a]; rw [hδ (m + 1), div_div, mul_comm _ 2]
    have hq_le_a : q ≤ a := by rw [hq_eq, ha_eq, div_le_div_iff₀ hden₁ (by positivity)]; nlinarith
    have h1a_nn : 0 ≤ 1 - a := by dsimp only [a]; linarith [hδ_le (m + 1)]
    have hprod_le_one : (1 - a) * (1 + q) ≤ 1 := by
      have h1 : (1 - a) * (1 + q) ≤ (1 - a) * (1 + a) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hq_le_a 1) h1a_nn
      nlinarith [sq_nonneg a]
    rw [regExtragradientSeq_succ]
    have hstep := norm_regExtragradientStep_sub_scaledRegZero_le
      hL hMono hLip x₀ rfl (hδ_pos (m + 1)) (hδ_le (m + 1)) (regExtragradientSeq F x₀ η δ (m + 1))
    calc ‖regExtragradientStep F x₀ η (δ (m + 1)) (regExtragradientSeq F x₀ η δ (m + 1)) -
            scaledRegZero F x₀ η (δ (m + 1))‖
        ≤ (1 - a) * ‖regExtragradientSeq F x₀ η δ (m + 1) - scaledRegZero F x₀ η (δ (m + 1))‖ :=
          hstep
      _ ≤ (1 - a) * ((1 + q) * R) := mul_le_mul_of_nonneg_left hshift h1a_nn
      _ = ((1 - a) * (1 + q)) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hprod_le_one hR_nn
      _ = R := one_mul R

/-- Trajectory boundedness of Reg-EG: for any monotone $L$-Lipschitz operator $F$ ($L > 0$) with
zero $x^* \in \mathrm{Zer}(F)$, step size $\eta = 1 / (8 L)$, and harmonic schedule
$\delta_k = c / (k + 8 c)$ with $c \ge 2$, every iterate satisfies
$\|x_k - x_0\| \le 2 \|x_0 - x^*\|$. -/
theorem norm_regExtragradientSeq_sub_anchor_le [CompleteSpace H]
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F)
    (x₀ : H) {xStar : H} (hxStar : F xStar = 0)
    {c : ℝ} (hc : 2 ≤ c) {δ : ℕ → ℝ} (hδ : ∀ k : ℕ, δ k = c / ((k : ℝ) + 8 * c)) (k : ℕ) :
    ‖regExtragradientSeq F x₀ (1 / (8 * (L : ℝ))) δ k - x₀‖ ≤ 2 * ‖x₀ - xStar‖ := by
  cases k with
  | zero =>
    rw [regExtragradientSeq_zero, sub_self, norm_zero]; positivity
  | succ m =>
    have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
    have hc_pos : 0 < c := by linarith
    have hδ_pos : 0 < δ m := by rw [hδ m]; exact div_pos hc_pos (by positivity)
    have htrack := norm_regExtragradientSeq_succ_sub_scaledRegZero_le
      hL hMono hLip x₀ hxStar hc hδ m
    have hanchor := norm_scaledRegZero_sub_anchor_le (η := 1 / (8 * (L : ℝ)))
      hMono hLip x₀ hxStar (by positivity) hδ_pos
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (scaledRegZero F x₀ (1 / (8 * (L : ℝ))) (δ m)) _).trans
      ((add_le_add htrack hanchor).trans_eq (by ring))

end Preparatory

/-! ### Fixed-Operator Residual Contraction and Last-Iterate Rate -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fixed-operator residual contraction of Reg-EG: for a monotone $L$-Lipschitz operator $F$ with
$L > 0$, step size $\eta = 1 / (8 L)$, and regularization level $0 < \delta \le 1 / 8$,
$\|G_{\eta, \delta}(\mathrm{RegEG}(x))\| \le (1 - \delta / 2) \|G_{\eta, \delta}(x)\|$. -/
theorem norm_scaledRegOp_regExtragradientStep_le
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F)
    (x₀ : H) {η δ : ℝ} (hη : η = 1 / (8 * (L : ℝ))) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (x : H) :
    ‖scaledRegOp F x₀ η δ (regExtragradientStep F x₀ η δ x)‖ ≤
      (1 - δ / 2) * ‖scaledRegOp F x₀ η δ x‖ := by
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hηL : η * (L : ℝ) = 1 / 8 := by rw [hη]; field_simp [hL_real.ne']
  set κ : ℝ := η * (L : ℝ) + δ
  have hκ_nn : 0 ≤ κ := by positivity
  have hκ_le : κ ≤ 1 / 4 := by dsimp only [κ]; linarith
  set xHalf : H := regExtragradientLookahead F x₀ η δ x
  set xNext : H := regExtragradientStep F x₀ η δ x
  set v₁ : H := scaledRegOp F x₀ η δ x
  set v₂ : H := scaledRegOp F x₀ η δ xHalf
  set v₃ : H := scaledRegOp F x₀ η δ xNext
  have hdiff_sq : ‖v₃‖ ^ 2 - ‖v₁‖ ^ 2 =
      ‖v₃ - v₂‖ ^ 2 - ‖v₁ - v₂‖ ^ 2 + 2 * ⟪v₃ - v₁, v₂⟫_ℝ := by
    have hsq₃ : ‖v₃‖ ^ 2 = ‖v₃ - v₂‖ ^ 2 + 2 * ⟪v₃ - v₂, v₂⟫_ℝ + ‖v₂‖ ^ 2 := by
      conv_lhs => rw [(sub_add_cancel v₃ v₂).symm]
      exact norm_add_sq_real (v₃ - v₂) v₂
    have hsq₁ : ‖v₁‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 + 2 * ⟪v₁ - v₂, v₂⟫_ℝ + ‖v₂‖ ^ 2 := by
      conv_lhs => rw [(sub_add_cancel v₁ v₂).symm]
      exact norm_add_sq_real (v₁ - v₂) v₂
    have hinner : ⟪v₃ - v₂, v₂⟫_ℝ - ⟪v₁ - v₂, v₂⟫_ℝ = ⟪v₃ - v₁, v₂⟫_ℝ := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    linarith
  have hv₃₂_sq : ‖v₃ - v₂‖ ^ 2 ≤ κ ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
    have hNext_sub_Half : xNext - xHalf = v₁ - v₂ := by
      dsimp only [xNext, xHalf, v₁, v₂]
      rw [regExtragradientStep_apply, regExtragradientLookahead_apply]; abel
    have hv₃₂ : ‖v₃ - v₂‖ ≤ κ * ‖v₁ - v₂‖ := by
      rw [← hNext_sub_Half]
      exact norm_scaledRegOp_sub_le hLip x₀ hη_pos.le hδ_pos.le xNext xHalf
    nlinarith [norm_nonneg (v₃ - v₂)]
  have hinner_le : ⟪v₃ - v₁, v₂⟫_ℝ ≤ -δ * ‖v₂‖ ^ 2 := by
    have hNext_sub_x : xNext - x = -v₂ := by
      dsimp only [xNext, v₂]; rw [regExtragradientStep_apply, sub_sub_cancel_left]
    have hsm := isStronglyMonotoneOperator_iff.mp
      (isStronglyMonotoneOperator_scaledRegOp hMono x₀ hη_pos.le δ) xNext x
    change δ * ‖xNext - x‖ ^ 2 ≤ ⟪v₃ - v₁, xNext - x⟫_ℝ at hsm
    rw [hNext_sub_x, norm_neg, inner_neg_right] at hsm; linarith
  have hv₂_sq_ge : (1 / 2 : ℝ) * ‖v₁‖ ^ 2 ≤ ‖v₂‖ ^ 2 := by
    have hx_sub_Half : x - xHalf = v₁ := by
      dsimp only [xHalf, v₁]; rw [regExtragradientLookahead_apply, sub_sub_cancel]
    have hv₁₂_le : ‖v₁ - v₂‖ ≤ κ * ‖v₁‖ := by
      have hraw : ‖v₁ - v₂‖ ≤ κ * ‖x - xHalf‖ :=
        norm_scaledRegOp_sub_le hLip x₀ hη_pos.le hδ_pos.le x xHalf
      rwa [hx_sub_Half] at hraw
    have htri : ‖v₁‖ ≤ ‖v₁ - v₂‖ + ‖v₂‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v₁ - v₂) v₂
    have hv₂_ge : (3 / 4 : ℝ) * ‖v₁‖ ≤ ‖v₂‖ :=
      (mul_le_mul_of_nonneg_right (by linarith : (3 / 4 : ℝ) ≤ 1 - κ) (norm_nonneg _)).trans
        (by linarith)
    nlinarith [norm_nonneg v₁]
  have hκ_sq_nonpos : (κ ^ 2 - 1) * ‖v₁ - v₂‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have hv₃_sq_le : ‖v₃‖ ^ 2 ≤ (1 - δ) * ‖v₁‖ ^ 2 := by
    nlinarith [hdiff_sq, hv₃₂_sq, hinner_le, hκ_sq_nonpos, hv₂_sq_ge]
  have hsq_target : ‖v₃‖ ^ 2 ≤ ((1 - δ / 2) * ‖v₁‖) ^ 2 := by
    have hle_sq : 1 - δ ≤ (1 - δ / 2) ^ 2 := by nlinarith [sq_nonneg (δ / 2)]
    exact hv₃_sq_le.trans ((mul_le_mul_of_nonneg_right hle_sq (sq_nonneg _)).trans_eq (by ring))
  have hrhs_nn : 0 ≤ (1 - δ / 2) * ‖v₁‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg v₃]

/-- Schedule-parameterized last-iterate operator-residual bound for Reg-EG: for any monotone
$L$-Lipschitz operator $F$ ($L > 0$) with solution $x^* \in \mathrm{Zer}(F)$, step size
$\eta = 1 / (8 L)$, and schedule $\delta_k = 4 / (k + 32)$, every iterate $k \ge 1$ satisfies
$r_F(x_k) = \|F(x_k)\| \le \frac{128 L \|x_0 - x^*\|}{k + 31}$. -/
theorem operatorResidual_regExtragradientSeq_le_of_params [CompleteSpace H]
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F)
    (x₀ : H) {xStar : H} (hxStar : F xStar = 0)
    {η : ℝ} (hη : η = 1 / (8 * (L : ℝ)))
    {δ : ℕ → ℝ} (hδ : ∀ k : ℕ, δ k = 4 / ((k : ℝ) + 32))
    {k : ℕ} (hk : 1 ≤ k) :
    operatorResidual F (regExtragradientSeq F x₀ η δ k) ≤
      128 * (L : ℝ) * ‖x₀ - xStar‖ / ((k : ℝ) + 31) := by
  subst hη
  set η : ℝ := 1 / (8 * (L : ℝ))
  set R : ℝ := ‖x₀ - xStar‖
  set xSeq : ℕ → H := regExtragradientSeq F x₀ η δ
  set E : ℕ → ℝ := fun n ↦ ‖scaledRegOp F x₀ η (δ (n - 1)) (xSeq n)‖
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hη_pos : 0 < η := by positivity
  have hηL : η * (L : ℝ) = 1 / 8 := by dsimp only [η]; field_simp [hL_real.ne']
  have hR_nn : 0 ≤ R := norm_nonneg _
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    rw [hδ n]; exact div_pos (by norm_num) (by positivity)
  have hδ_le : ∀ n : ℕ, δ n ≤ 1 / 8 := fun n ↦ by
    rw [hδ n, div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have htraj : ∀ n : ℕ, ‖xSeq n - x₀‖ ≤ 2 * R :=
    norm_regExtragradientSeq_sub_anchor_le hL hMono hLip x₀ hxStar (c := 4) (by norm_num)
      (fun n ↦ by simpa only [show (8 : ℝ) * 4 = 32 by norm_num] using hδ n)
  have hcontract : ∀ n : ℕ,
      E (n + 1) ≤ (1 - δ n / 2) * ‖scaledRegOp F x₀ η (δ n) (xSeq n)‖ := fun n ↦ by
    dsimp only [E, xSeq]; rw [Nat.add_sub_cancel, regExtragradientSeq_succ]
    exact norm_scaledRegOp_regExtragradientStep_le hL hMono hLip x₀ rfl (hδ_pos n) (hδ_le n) _
  have hE₁ : E 1 ≤ (1 / 8 : ℝ) * R := by
    have hG₀ : ‖scaledRegOp F x₀ η (δ 0) x₀‖ ≤ (1 / 8 : ℝ) * R := by
      rw [scaledRegOp_apply, sub_self, smul_zero, add_zero, norm_smul,
        Real.norm_of_nonneg hη_pos.le]
      have hFx₀ : ‖F x₀‖ ≤ (L : ℝ) * R := by
        simpa only [dist_eq_norm, hxStar, sub_zero] using hLip.dist_le_mul x₀ xStar
      calc η * ‖F x₀‖
          ≤ η * ((L : ℝ) * R) := mul_le_mul_of_nonneg_left hFx₀ hη_pos.le
        _ = (1 / 8 : ℝ) * R := by rw [← mul_assoc, hηL]
    have hstep₀ : E 1 ≤ (1 - δ 0 / 2) * ‖scaledRegOp F x₀ η (δ 0) x₀‖ := by
      simpa only [xSeq, regExtragradientSeq_zero] using hcontract 0
    exact hstep₀.trans ((mul_le_mul (by linarith [hδ_pos 0]) hG₀
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hE_rec : ∀ n : ℕ, 1 ≤ n →
      E (n + 1) ≤ (1 - (1 / 2 : ℝ) * δ n) * (E n + 2 * (δ (n - 1) - δ n) * R) := by
    intro n _
    have hδ_mono : δ n ≤ δ (n - 1) := by
      rw [hδ n, hδ (n - 1)]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      linarith [show ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr (Nat.sub_le n 1)]
    have hG_shift : scaledRegOp F x₀ η (δ n) (xSeq n) =
        scaledRegOp F x₀ η (δ (n - 1)) (xSeq n) + (δ n - δ (n - 1)) • (xSeq n - x₀) := by
      rw [scaledRegOp_apply, scaledRegOp_apply, sub_smul]; abel
    have hdrift : ‖scaledRegOp F x₀ η (δ n) (xSeq n)‖ ≤ E n + 2 * (δ (n - 1) - δ n) * R := by
      calc ‖scaledRegOp F x₀ η (δ n) (xSeq n)‖
          ≤ E n + ‖(δ n - δ (n - 1)) • (xSeq n - x₀)‖ := by rw [hG_shift]; exact norm_add_le _ _
        _ = E n + (δ (n - 1) - δ n) * ‖xSeq n - x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hδ_mono)]
        _ ≤ E n + (δ (n - 1) - δ n) * (2 * R) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_left (htraj n) (sub_nonneg.mpr hδ_mono)) (E n)
        _ = E n + 2 * (δ (n - 1) - δ n) * R := by ring
    calc E (n + 1)
        ≤ (1 - δ n / 2) * ‖scaledRegOp F x₀ η (δ n) (xSeq n)‖ := hcontract n
      _ ≤ (1 - δ n / 2) * (E n + 2 * (δ (n - 1) - δ n) * R) :=
          mul_le_mul_of_nonneg_left hdrift (by linarith [hδ_le n])
      _ = (1 - (1 / 2 : ℝ) * δ n) * (E n + 2 * (δ (n - 1) - δ n) * R) := by ring
  have hE_bound : E k ≤ 8 * R / ((k : ℝ) + 31) := by
    have hrec := scalar_recurrence_bound_of_schedule
      (c := 2) (c₁ := 1 / 8) (α := 4) (β := 32) (γ := 1 / 2) (R := R)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR_nn
      (by norm_num) (by norm_num) hδ hE₁ hE_rec hk
    have hmax : max ((2 : ℝ) * 4 / (1 / 2 * 4 - 1)) (1 / 8 * 32) = 8 := by norm_num
    rw [hmax, show (k : ℝ) + 32 - 1 = (k : ℝ) + 31 by ring] at hrec
    simpa only [mul_comm R 8] using hrec
  have hδ_prev : δ (k - 1) = 4 / ((k : ℝ) + 31) := by
    rw [hδ (k - 1), Nat.cast_sub hk, Nat.cast_one, show (k : ℝ) - 1 + 32 = (k : ℝ) + 31 by ring]
  have hF_decomp : η • F (xSeq k) =
      scaledRegOp F x₀ η (δ (k - 1)) (xSeq k) - δ (k - 1) • (xSeq k - x₀) := by
    rw [scaledRegOp_apply]; abel
  have hηF_le : η * ‖F (xSeq k)‖ ≤ 16 * R / ((k : ℝ) + 31) := by
    calc η * ‖F (xSeq k)‖
        = ‖η • F (xSeq k)‖ := by rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      _ ≤ E k + ‖δ (k - 1) • (xSeq k - x₀)‖ := by rw [hF_decomp]; exact norm_sub_le _ _
      _ = E k + δ (k - 1) * ‖xSeq k - x₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hδ_pos (k - 1)).le]
      _ ≤ 8 * R / ((k : ℝ) + 31) + (4 / ((k : ℝ) + 31)) * (2 * R) :=
          add_le_add hE_bound
            (by rw [← hδ_prev]; exact mul_le_mul_of_nonneg_left (htraj k) (hδ_pos (k - 1)).le)
      _ = 16 * R / ((k : ℝ) + 31) := by ring
  rw [operatorResidual_apply]
  have hscale : ‖F (xSeq k)‖ = (8 * (L : ℝ)) * (η * ‖F (xSeq k)‖) := by
    dsimp only [η]; field_simp [hL_real.ne']
  rw [hscale]
  calc (8 * (L : ℝ)) * (η * ‖F (xSeq k)‖)
      ≤ (8 * (L : ℝ)) * (16 * R / ((k : ℝ) + 31)) :=
        mul_le_mul_of_nonneg_left hηF_le (by positivity)
    _ = 128 * (L : ℝ) * R / ((k : ℝ) + 31) := by ring

/-- Last-iterate operator-residual bound for Reg-EG on the canonical schedule
$\eta = 1 / (8 L)$ and $\delta_k = 4 / (k + 32)$: for any monotone $L$-Lipschitz operator $F$
($L > 0$) with solution $x^* \in \mathrm{Zer}(F)$ and all $k \ge 1$,
$r_F(x_k) = \|F(x_k)\| \le \frac{128 L \|x_0 - x^*\|}{k + 31}$. -/
theorem operatorResidual_regExtragradientSeq_le [CompleteSpace H]
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F)
    (x₀ : H) {xStar : H} (hxStar : F xStar = 0) {k : ℕ} (hk : 1 ≤ k) :
    operatorResidual F
        (regExtragradientSeq F x₀ (1 / (8 * (L : ℝ))) regExtragradientDelta k) ≤
      128 * (L : ℝ) * ‖x₀ - xStar‖ / ((k : ℝ) + 31) :=
  operatorResidual_regExtragradientSeq_le_of_params
    hL hMono hLip x₀ hxStar rfl regExtragradientDelta_apply hk

end Convergence

end Papers.arxiv_2605_30905
