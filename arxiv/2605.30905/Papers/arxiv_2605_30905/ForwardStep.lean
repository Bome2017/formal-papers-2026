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

public import Papers.arxiv_2605_30905.Basic

/-!
# The Tikhonov-Regularized Forward Step

Formalizes the operator-side Tikhonov-regularized forward step
$x_{k+1} = x_k - G_k(x_k) = x_k - \eta_k F(x_k) - \delta_k (x_k - x_0)$ and its $O(L R / \sqrt{k})$
last-iterate operator-residual bound for monotone $L$-Lipschitz operators in `arXiv:2605.30905`
(`arXiv:2605.30905v1`), together with the unregularized skew-symmetric forward-step norm-growth
identity, proved under standard Lean axioms.

## Main declarations

- Step and iterate definitions: `regForwardStep`, `regForwardStep_expand`, `regForwardSeq`,
  `regForwardSeq_succ_expand`, `regForwardDelta`, `regForwardEta`, `two_mul_regForwardEta_mul`.
- Unregularized skew-symmetric growth: `norm_forwardStep_sq_of_inner_zero`.
- Contraction, boundedness, and residual bound: `norm_regForwardStep_sub_le`,
  `contractingWith_regForwardStep`, `norm_regForwardSeq_sub_zero_le`,
  `norm_regForwardSeq_sub_anchor_le`, `operatorResidual_regForwardSeq_le_of_params`,
  `operatorResidual_regForwardSeq_le`.

## Source correspondence

Anchored to `me_gd_rev.tex` (`arXiv:2605.30905v1`):
- Skew-symmetric plain forward-step divergence (`me_gd_rev.tex:19-27`):
  `norm_forwardStep_sq_of_inner_zero`.
- `\label{eq:reg_forward_step}` (`me_gd_rev.tex:40-47`): `regForwardStep`,
  `regForwardStep_eq_forwardStep`, `regForwardStep_expand`, `regForwardSeq`,
  `regForwardSeq_succ_expand`, `regForwardDelta`, `regForwardEta`.
- `\label{thm:reg_forward}` (`me_gd_rev.tex:69-83`, proof `me_gd_rev.tex:113-275`):
  `norm_regForwardStep_sub_le`, `contractingWith_regForwardStep`,
  `norm_regForwardSeq_sub_zero_le`, `norm_regForwardSeq_sub_anchor_le`,
  `operatorResidual_regForwardSeq_le_of_params`, `operatorResidual_regForwardSeq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open scoped InnerProductSpace NNReal

/-! ### Tikhonov-Regularized Forward Update and Schedules -/

section Defs

/-- Tikhonov-regularized forward update $S_{\eta, \delta}(x) = x - G_{\eta, \delta}(x)$. -/
def regForwardStep {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) : H :=
  x - scaledRegOp F x₀ η δ x

theorem regForwardStep_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) :
    regForwardStep F x₀ η δ = fun x : H ↦ x - scaledRegOp F x₀ η δ x := by rfl

@[simp, grind =]
theorem regForwardStep_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regForwardStep F x₀ η δ x = x - scaledRegOp F x₀ η δ x := by rfl

/-- Operator-side template identity: `regForwardStep` is the unit-step `forwardStep` applied to
`scaledRegOp F x₀ η δ`. -/
theorem regForwardStep_eq_forwardStep {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regForwardStep F x₀ η δ x = forwardStep (scaledRegOp F x₀ η δ) 1 x := by
  rw [regForwardStep_apply, forwardStep_apply, one_smul]

/-- Expanded anchored form $S_{\eta, \delta}(x) = x - \eta F(x) - \delta (x - x_0)$ of the
Tikhonov-regularized forward step. -/
theorem regForwardStep_expand {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    regForwardStep F x₀ η δ x = x - η • F x - δ • (x - x₀) := by
  rw [regForwardStep_apply, scaledRegOp_apply, sub_add_eq_sub_sub]

/-- Iterate sequence $x_{k+1} = x_k - G_k(x_k)$ of the Tikhonov-regularized forward step
initialized at $x_0$. -/
def regForwardSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℕ → ℝ) : ℕ → H
  | 0 => x₀
  | k + 1 => regForwardStep F x₀ (η k) (δ k) (regForwardSeq F x₀ η δ k)

theorem regForwardSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℕ → ℝ) :
    ∀ k : ℕ, regForwardSeq F x₀ η δ k =
      match k with
      | 0 => x₀
      | m + 1 => regForwardStep F x₀ (η m) (δ m) (regForwardSeq F x₀ η δ m) := by
  intro k
  cases k <;> rfl

@[simp, grind =]
theorem regForwardSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℕ → ℝ) :
    regForwardSeq F x₀ η δ 0 = x₀ := by rfl

@[simp, grind =]
theorem regForwardSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℕ → ℝ) (k : ℕ) :
    regForwardSeq F x₀ η δ (k + 1) =
      regForwardStep F x₀ (η k) (δ k) (regForwardSeq F x₀ η δ k) := by rfl

/-- Expanded anchored update $x_{k+1} = x_k - \eta_k F(x_k) - \delta_k (x_k - x_0)$ along
`regForwardSeq`. -/
theorem regForwardSeq_succ_expand {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℕ → ℝ) (k : ℕ) :
    regForwardSeq F x₀ η δ (k + 1) =
      regForwardSeq F x₀ η δ k - η k • F (regForwardSeq F x₀ η δ k) -
        δ k • (regForwardSeq F x₀ η δ k - x₀) := by
  rw [regForwardSeq_succ, regForwardStep_expand]

/-- Regularization schedule $\delta_k = 4 / (k + 4)$ for the Tikhonov-regularized forward step. -/
noncomputable def regForwardDelta (k : ℕ) : ℝ :=
  4 / ((k : ℝ) + 4)

theorem regForwardDelta_def : regForwardDelta = fun k : ℕ ↦ 4 / ((k : ℝ) + 4) := by rfl

@[simp, grind =]
theorem regForwardDelta_apply (k : ℕ) : regForwardDelta k = 4 / ((k : ℝ) + 4) := by rfl

/-- Step-size schedule $\eta_k = \sqrt{\delta_k} / (2 L)$ satisfying $2 \eta_k L = \sqrt{\delta_k}$
for the Tikhonov-regularized forward step. -/
noncomputable def regForwardEta (L : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (regForwardDelta k) / (2 * L)

theorem regForwardEta_def (L : ℝ) :
    regForwardEta L = fun k : ℕ ↦ Real.sqrt (regForwardDelta k) / (2 * L) := by rfl

@[simp, grind =]
theorem regForwardEta_apply (L : ℝ) (k : ℕ) :
    regForwardEta L k = Real.sqrt (regForwardDelta k) / (2 * L) := by rfl

/-- Defining relation $2 \eta_k L = \sqrt{\delta_k}$ for `regForwardEta` when $L \ne 0$. -/
theorem two_mul_regForwardEta_mul {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    2 * regForwardEta L k * L = Real.sqrt (regForwardDelta k) := by
  rw [regForwardEta_apply]
  field_simp [hL]

end Defs

/-! ### Unregularized Skew-Symmetric Growth and Regularized Residual Bound -/

section Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Plain forward-step norm growth for skew-orthogonal operators: if $\langle F(x), x \rangle = 0$,
then $\|x - \eta F(x)\|^2 = \|x\|^2 + \eta^2 \|F(x)\|^2$, so every nonzero step with $F(x) \ne 0$
and $\eta \ne 0$ strictly increases distance to the origin. -/
theorem norm_forwardStep_sq_of_inner_zero {F : H → H} {x : H}
    (hSkew : ⟪F x, x⟫_ℝ = 0) (η : ℝ) :
    ‖forwardStep F η x‖ ^ 2 = ‖x‖ ^ 2 + η ^ 2 * ‖F x‖ ^ 2 := by
  rw [forwardStep_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F x) x, hSkew,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Contraction bound for the Tikhonov-regularized forward map: if $F$ is monotone and
$L$-Lipschitz with $L > 0$, $\delta \in (0, 1]$, and $2 \eta L = \sqrt{\delta}$, then
$\|S_{\eta, \delta}(x) - S_{\eta, \delta}(y)\| \le (1 - \delta / 2) \|x - y\|$ for all $x, y \in H$.
-/
theorem norm_regForwardStep_sub_le {F : H → H} {L : ℝ≥0}
    (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {η δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hη : 2 * η * (L : ℝ) = Real.sqrt δ)
    (x y : H) :
    ‖regForwardStep F x₀ η δ x - regForwardStep F x₀ η δ y‖ ≤ (1 - δ / 2) * ‖x - y‖ := by
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hη_pos : 0 < η := by nlinarith
  have hηL_sq : η ^ 2 * (L : ℝ) ^ 2 = δ / 4 := by
    have hsq : (2 * η * (L : ℝ)) ^ 2 = (Real.sqrt δ) ^ 2 := congrArg (· ^ 2) hη
    rw [Real.sq_sqrt hδ_pos.le] at hsq
    linarith
  have hdiff : regForwardStep F x₀ η δ x - regForwardStep F x₀ η δ y =
      (1 - δ) • (x - y) - η • (F x - F y) := by
    rw [regForwardStep_expand, regForwardStep_expand, sub_smul, one_smul, smul_sub, smul_sub,
      smul_sub, smul_sub]
    abel
  have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
  have hexp : ‖(1 - δ) • (x - y) - η • (F x - F y)‖ ^ 2 =
      (1 - δ) ^ 2 * ‖x - y‖ ^ 2 - 2 * (1 - δ) * η * ⟪F x - F y, x - y⟫_ℝ +
        η ^ 2 * ‖F x - F y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1δ_nn,
      Real.norm_of_nonneg hη_pos.le, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (F x - F y) (x - y)]
    ring
  have hF_le : ‖F x - F y‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    have hdist : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul x y
    nlinarith [norm_nonneg (F x - F y)]
  have hcross_nn : 0 ≤ 2 * (1 - δ) * η * ⟪F x - F y, x - y⟫_ℝ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1δ_nn) hη_pos.le) (hMono x y)
  have hcoef : (1 - δ) ^ 2 + η ^ 2 * (L : ℝ) ^ 2 ≤ (1 - δ / 2) ^ 2 := by
    rw [hηL_sq]
    nlinarith
  have hsq : ‖regForwardStep F x₀ η δ x - regForwardStep F x₀ η δ y‖ ^ 2 ≤
      ((1 - δ / 2) * ‖x - y‖) ^ 2 := by
    calc ‖regForwardStep F x₀ η δ x - regForwardStep F x₀ η δ y‖ ^ 2
        = ‖(1 - δ) • (x - y) - η • (F x - F y)‖ ^ 2 := by rw [hdiff]
      _ ≤ (1 - δ) ^ 2 * ‖x - y‖ ^ 2 + η ^ 2 * ((L : ℝ) ^ 2 * ‖x - y‖ ^ 2) := by
          rw [hexp]
          nlinarith [sq_nonneg η]
      _ = ((1 - δ) ^ 2 + η ^ 2 * (L : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by ring
      _ ≤ (1 - δ / 2) ^ 2 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = ((1 - δ / 2) * ‖x - y‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (1 - δ / 2) * ‖x - y‖ :=
    mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (regForwardStep F x₀ η δ x - regForwardStep F x₀ η δ y)]

/-- Bundled `ContractingWith` form of `norm_regForwardStep_sub_le` with factor $1 - \delta / 2$. -/
theorem contractingWith_regForwardStep {F : H → H} {L : ℝ≥0}
    (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {η δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hη : 2 * η * (L : ℝ) = Real.sqrt δ) :
    ContractingWith (Real.toNNReal (1 - δ / 2)) (regForwardStep F x₀ η δ) := by
  have hnn : 0 ≤ 1 - δ / 2 := by linarith
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · change ((Real.toNNReal (1 - δ / 2) : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal _ hnn]
    linarith
  · rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
    exact norm_regForwardStep_sub_le hL hMono hLip x₀ hδ_pos hδ_le hη x y

/-- Trajectory bound around $x^*$: for any $\delta_k \in (0, 1]$ and $2 \eta_k L = \sqrt{\delta_k}$,
every iterate of `regForwardSeq` satisfies $\|x_k - x^*\| \le 2 \|x_0 - x^*\|$. -/
theorem norm_regForwardSeq_sub_zero_le {F : H → H} {L : ℝ≥0}
    (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {η δ : ℕ → ℝ}
    (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_le : ∀ k : ℕ, δ k ≤ 1)
    (hη : ∀ k : ℕ, 2 * η k * (L : ℝ) = Real.sqrt (δ k)) (k : ℕ) :
    ‖regForwardSeq F x₀ η δ k - xStar‖ ≤ 2 * ‖x₀ - xStar‖ := by
  set R : ℝ := ‖x₀ - xStar‖
  induction k with
  | zero =>
    rw [regForwardSeq_zero]
    linarith [norm_nonneg (x₀ - xStar)]
  | succ k ih =>
    have hGxStar : scaledRegOp F x₀ (η k) (δ k) xStar = δ k • (xStar - x₀) := by
      rw [scaledRegOp_apply, hxStar, smul_zero, zero_add]
    have hdecomp : regForwardSeq F x₀ η δ (k + 1) - xStar =
        (regForwardStep F x₀ (η k) (δ k) (regForwardSeq F x₀ η δ k) -
          regForwardStep F x₀ (η k) (δ k) xStar) - δ k • (xStar - x₀) := by
      rw [regForwardSeq_succ, regForwardStep_apply F x₀ (η k) (δ k) xStar, hGxStar]
      abel
    have hcontract := norm_regForwardStep_sub_le hL hMono hLip x₀ (hδ_pos k) (hδ_le k) (hη k)
      (regForwardSeq F x₀ η δ k) xStar
    have hbias : ‖δ k • (xStar - x₀)‖ = δ k * R := by
      rw [norm_smul, Real.norm_of_nonneg (hδ_pos k).le, norm_sub_rev]
    have h1 : 0 ≤ 1 - δ k / 2 := by linarith [hδ_le k]
    calc ‖regForwardSeq F x₀ η δ (k + 1) - xStar‖
        ≤ ‖regForwardStep F x₀ (η k) (δ k) (regForwardSeq F x₀ η δ k) -
            regForwardStep F x₀ (η k) (δ k) xStar‖ + ‖δ k • (xStar - x₀)‖ := by
          rw [hdecomp]
          exact norm_sub_le _ _
      _ ≤ (1 - δ k / 2) * ‖regForwardSeq F x₀ η δ k - xStar‖ + δ k * R := by
          rw [hbias]
          exact add_le_add_left hcontract _
      _ ≤ (1 - δ k / 2) * (2 * R) + δ k * R :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih h1) _
      _ = 2 * R := by ring

/-- Trajectory bound around the anchor: $\|x_k - x_0\| \le 3 \|x_0 - x^*\|$ for all $k \ge 0$. -/
theorem norm_regForwardSeq_sub_anchor_le {F : H → H} {L : ℝ≥0}
    (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {η δ : ℕ → ℝ}
    (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_le : ∀ k : ℕ, δ k ≤ 1)
    (hη : ∀ k : ℕ, 2 * η k * (L : ℝ) = Real.sqrt (δ k)) (k : ℕ) :
    ‖regForwardSeq F x₀ η δ k - x₀‖ ≤ 3 * ‖x₀ - xStar‖ := by
  have hzero := norm_regForwardSeq_sub_zero_le hL hMono hLip x₀ hxStar hδ_pos hδ_le hη k
  calc ‖regForwardSeq F x₀ η δ k - x₀‖
      = ‖(regForwardSeq F x₀ η δ k - xStar) + (xStar - x₀)‖ := by
        congr 1
        abel
    _ ≤ ‖regForwardSeq F x₀ η δ k - xStar‖ + ‖xStar - x₀‖ := norm_add_le _ _
    _ = ‖regForwardSeq F x₀ η δ k - xStar‖ + ‖x₀ - xStar‖ := by rw [norm_sub_rev xStar x₀]
    _ ≤ 2 * ‖x₀ - xStar‖ + ‖x₀ - xStar‖ := add_le_add_left hzero _
    _ = 3 * ‖x₀ - xStar‖ := by ring

/-- Tikhonov-regularized forward residual bound (parameterized form): for any monotone
$L$-Lipschitz operator $F : H \to H$ with $L > 0$ and zero $x^* \in H$, if
$2 \eta_k L = \sqrt{\delta_k}$ and $\delta_k = 4 / (k + 4)$ for all $k \ge 0$, then every iterate
$k \ge 1$ satisfies $r_F(x_k) = \|F(x_k)\| \le \frac{24 L \|x_0 - x^*\|}{\sqrt{k + 3}}$. -/
theorem operatorResidual_regForwardSeq_le_of_params {F : H → H} {L : ℝ≥0}
    (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {η δ : ℕ → ℝ}
    (hη : ∀ k : ℕ, 2 * η k * (L : ℝ) = Real.sqrt (δ k))
    (hδ : ∀ k : ℕ, δ k = 4 / ((k : ℝ) + 4))
    {k : ℕ} (hk : 1 ≤ k) :
    operatorResidual F (regForwardSeq F x₀ η δ k) ≤
      24 * (L : ℝ) * ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 3) := by
  set x : ℕ → H := regForwardSeq F x₀ η δ
  set R : ℝ := ‖x₀ - xStar‖
  have hR : 0 ≤ R := norm_nonneg _
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by
    rw [hδ m]
    positivity
  have hδ_le : ∀ m : ℕ, δ m ≤ 1 := fun m ↦ by
    rw [hδ m, div_le_one₀ (by positivity)]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hη_eq : ∀ m : ℕ, η m = Real.sqrt (δ m) / (2 * (L : ℝ)) := fun m ↦ by
    have hm := hη m
    have h2L : 2 * (L : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h2L]
    linarith
  have hη_pos : ∀ m : ℕ, 0 < η m := fun m ↦ by
    rw [hη_eq m]
    exact div_pos (Real.sqrt_pos.mpr (hδ_pos m)) (by positivity)
  have htraj : ∀ m : ℕ, ‖x m - x₀‖ ≤ 3 * R :=
    norm_regForwardSeq_sub_anchor_le hL hMono hLip x₀ hxStar hδ_pos hδ_le hη
  let E : ℕ → ℝ := fun m ↦ ‖scaledRegOp F x₀ (η (m - 1)) (δ (m - 1)) (x m)‖
  have hcontract_G : ∀ m : ℕ,
      ‖scaledRegOp F x₀ (η m) (δ m) (x (m + 1))‖ ≤
        (1 - δ m / 2) * ‖scaledRegOp F x₀ (η m) (δ m) (x m)‖ := fun m ↦ by
    have hstep_diff : scaledRegOp F x₀ (η m) (δ m) (x (m + 1)) =
        regForwardStep F x₀ (η m) (δ m) (x m) - regForwardStep F x₀ (η m) (δ m) (x (m + 1)) := by
      have hx_succ : x (m + 1) = regForwardStep F x₀ (η m) (δ m) (x m) :=
        regForwardSeq_succ F x₀ η δ m
      rw [← hx_succ, regForwardStep_apply]
      abel
    have hxm_diff : x m - x (m + 1) = scaledRegOp F x₀ (η m) (δ m) (x m) := by
      have hx_succ : x (m + 1) = x m - scaledRegOp F x₀ (η m) (δ m) (x m) := by
        rw [← regForwardStep_apply]
        exact regForwardSeq_succ F x₀ η δ m
      rw [hx_succ]
      abel
    calc ‖scaledRegOp F x₀ (η m) (δ m) (x (m + 1))‖
        = ‖regForwardStep F x₀ (η m) (δ m) (x m) -
            regForwardStep F x₀ (η m) (δ m) (x (m + 1))‖ := by rw [hstep_diff]
      _ ≤ (1 - δ m / 2) * ‖x m - x (m + 1)‖ :=
          norm_regForwardStep_sub_le hL hMono hLip x₀ (hδ_pos m) (hδ_le m) (hη m) (x m) (x (m + 1))
      _ = (1 - δ m / 2) * ‖scaledRegOp F x₀ (η m) (δ m) (x m)‖ := by rw [hxm_diff]
  have hE₁ : E 1 ≤ (1 / 4 : ℝ) * R := by
    have hδ0 : δ 0 = 1 := by
      rw [hδ 0]
      norm_num
    have hη0 : η 0 = 1 / (2 * (L : ℝ)) := by
      rw [hη_eq 0, hδ0, Real.sqrt_one]
    have hG0 : scaledRegOp F x₀ (η 0) (δ 0) (x 0) = η 0 • F x₀ := by
      have hx0 : x 0 = x₀ := regForwardSeq_zero F x₀ η δ
      rw [hx0, scaledRegOp_apply, sub_self, smul_zero, add_zero]
    have hFx0 : ‖F x₀‖ ≤ (L : ℝ) * R := by
      have hlip0 : ‖F x₀ - F xStar‖ ≤ (L : ℝ) * ‖x₀ - xStar‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul x₀ xStar
      rwa [hxStar, sub_zero] at hlip0
    calc E 1
        = ‖scaledRegOp F x₀ (η 0) (δ 0) (x 1)‖ := rfl
      _ ≤ (1 - δ 0 / 2) * ‖scaledRegOp F x₀ (η 0) (δ 0) (x 0)‖ := hcontract_G 0
      _ = (1 / 2 : ℝ) * (η 0 * ‖F x₀‖) := by
          rw [hG0, norm_smul, Real.norm_of_nonneg (hη_pos 0).le, hδ0]
          ring
      _ ≤ (1 / 2 : ℝ) * (η 0 * ((L : ℝ) * R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hFx0 (hη_pos 0).le) (by positivity)
      _ = (1 / 4 : ℝ) * R := by
          rw [hη0]
          field_simp [hL_real.ne']
          ring
  have hE_rec : ∀ m : ℕ, 1 ≤ m →
      E (m + 1) ≤ (1 - (1 / 2 : ℝ) * δ m) * (E m + 3 * (δ (m - 1) - δ m) * R) := fun m hm ↦ by
    have hδ_mono : δ m ≤ δ (m - 1) := by
      rw [hδ m, hδ (m - 1)]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
      linarith
    set q : ℝ := η m / η (m - 1)
    have hq_eq : q = Real.sqrt (δ m) / Real.sqrt (δ (m - 1)) := by
      dsimp only [q]
      rw [hη_eq m, hη_eq (m - 1)]
      have h2L : 2 * (L : ℝ) ≠ 0 := by positivity
      field_simp [h2L]
    have hq_nn : 0 ≤ q := div_nonneg (hη_pos m).le (hη_pos (m - 1)).le
    have hq_le_one : q ≤ 1 := by
      rw [hq_eq, div_le_one₀ (Real.sqrt_pos.mpr (hδ_pos (m - 1)))]
      exact Real.sqrt_le_sqrt hδ_mono
    have hq_mul_δ : q * δ (m - 1) = Real.sqrt (δ m) * Real.sqrt (δ (m - 1)) := by
      rw [hq_eq]
      have hpos_prev : 0 < δ (m - 1) := hδ_pos (m - 1)
      have hsqrt_ne : Real.sqrt (δ (m - 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos_prev).ne'
      calc Real.sqrt (δ m) / Real.sqrt (δ (m - 1)) * δ (m - 1)
          = Real.sqrt (δ m) / Real.sqrt (δ (m - 1)) * (Real.sqrt (δ (m - 1)) ^ 2) := by
            rw [Real.sq_sqrt hpos_prev.le]
        _ = Real.sqrt (δ m) * Real.sqrt (δ (m - 1)) := by
            field_simp [hsqrt_ne]
    have hprod_ge : δ m ≤ q * δ (m - 1) := by
      rw [hq_mul_δ]
      calc δ m = Real.sqrt (δ m) * Real.sqrt (δ m) := (Real.mul_self_sqrt (hδ_pos m).le).symm
        _ ≤ Real.sqrt (δ m) * Real.sqrt (δ (m - 1)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ_mono) (Real.sqrt_nonneg _)
    have hprod_le : q * δ (m - 1) ≤ δ (m - 1) := by
      rw [hq_mul_δ]
      calc Real.sqrt (δ m) * Real.sqrt (δ (m - 1))
          ≤ Real.sqrt (δ (m - 1)) * Real.sqrt (δ (m - 1)) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδ_mono) (Real.sqrt_nonneg _)
        _ = δ (m - 1) := Real.mul_self_sqrt (hδ_pos (m - 1)).le
    have habs_coeff : |δ m - q * δ (m - 1)| ≤ δ (m - 1) - δ m := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hprod_ge)]
      linarith
    have hG_rel : scaledRegOp F x₀ (η m) (δ m) (x m) =
        q • scaledRegOp F x₀ (η (m - 1)) (δ (m - 1)) (x m) +
          (δ m - q * δ (m - 1)) • (x m - x₀) := by
      have hη_prev_ne : η (m - 1) ≠ 0 := (hη_pos (m - 1)).ne'
      have hqη : q * η (m - 1) = η m := div_mul_cancel₀ (η m) hη_prev_ne
      rw [scaledRegOp_apply, scaledRegOp_apply, smul_add, smul_smul, smul_smul, hqη, sub_smul]
      abel
    have hdrift : ‖scaledRegOp F x₀ (η m) (δ m) (x m)‖ ≤ E m + 3 * (δ (m - 1) - δ m) * R := by
      calc ‖scaledRegOp F x₀ (η m) (δ m) (x m)‖
          ≤ ‖q • scaledRegOp F x₀ (η (m - 1)) (δ (m - 1)) (x m)‖ +
              ‖(δ m - q * δ (m - 1)) • (x m - x₀)‖ := by
            rw [hG_rel]
            exact norm_add_le _ _
        _ = q * E m + |δ m - q * δ (m - 1)| * ‖x m - x₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hq_nn, Real.norm_eq_abs]
        _ ≤ 1 * E m + (δ (m - 1) - δ m) * (3 * R) :=
            add_le_add (mul_le_mul_of_nonneg_right hq_le_one (norm_nonneg _))
              (mul_le_mul habs_coeff (htraj m) (norm_nonneg _) (sub_nonneg.mpr hδ_mono))
        _ = E m + 3 * (δ (m - 1) - δ m) * R := by ring
    have h1_nn : 0 ≤ 1 - δ m / 2 := by linarith [hδ_le m]
    calc E (m + 1)
        = ‖scaledRegOp F x₀ (η m) (δ m) (x (m + 1))‖ := rfl
      _ ≤ (1 - δ m / 2) * ‖scaledRegOp F x₀ (η m) (δ m) (x m)‖ := hcontract_G m
      _ ≤ (1 - δ m / 2) * (E m + 3 * (δ (m - 1) - δ m) * R) :=
          mul_le_mul_of_nonneg_left hdrift h1_nn
      _ = (1 - (1 / 2 : ℝ) * δ m) * (E m + 3 * (δ (m - 1) - δ m) * R) := by ring
  have hE_bound : E k ≤ 12 * R / ((k : ℝ) + 3) := by
    have hrec := scalar_recurrence_bound_of_schedule
      (c := 3) (c₁ := 1 / 4) (α := 4) (β := 4) (γ := 1 / 2) (R := R)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR
      (by norm_num) (by norm_num) hδ hE₁ hE_rec hk
    have hmax : max ((3 : ℝ) * 4 / (1 / 2 * 4 - 1)) (1 / 4 * 4) = 12 := by norm_num
    rw [hmax, show (k : ℝ) + 4 - 1 = (k : ℝ) + 3 by ring] at hrec
    simpa only [mul_comm R 12] using hrec
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 4 = (k : ℝ) + 3 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  have hk3_pos : 0 < (k : ℝ) + 3 := by positivity
  have hδ_prev : δ (k - 1) = 4 / ((k : ℝ) + 3) := by
    rw [hδ (k - 1), hk_cast]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη_prev : η (k - 1) = 1 / ((L : ℝ) * Real.sqrt ((k : ℝ) + 3)) := by
    rw [hη_eq (k - 1), hδ_prev, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    have hsqrt_ne : Real.sqrt ((k : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr hk3_pos).ne'
    field_simp [hL_real.ne', hsqrt_ne]
  have hF_decomp : η (k - 1) • F (x k) =
      scaledRegOp F x₀ (η (k - 1)) (δ (k - 1)) (x k) - δ (k - 1) • (x k - x₀) := by
    rw [scaledRegOp_apply]
    abel
  have hηF_le : η (k - 1) * ‖F (x k)‖ ≤ 24 * R / ((k : ℝ) + 3) := by
    calc η (k - 1) * ‖F (x k)‖
        = ‖η (k - 1) • F (x k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη_pos (k - 1)).le]
      _ ≤ E k + ‖δ (k - 1) • (x k - x₀)‖ := by
          rw [hF_decomp]
          exact norm_sub_le _ _
      _ = E k + δ (k - 1) * ‖x k - x₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hδ_pos (k - 1)).le]
      _ ≤ 12 * R / ((k : ℝ) + 3) + (4 / ((k : ℝ) + 3)) * (3 * R) :=
          add_le_add hE_bound
            (by rw [← hδ_prev]; exact mul_le_mul_of_nonneg_left (htraj k) (hδ_pos (k - 1)).le)
      _ = 24 * R / ((k : ℝ) + 3) := by ring
  rw [operatorResidual_apply]
  set s : ℝ := Real.sqrt ((k : ℝ) + 3)
  have hsqrt_pos : 0 < s := Real.sqrt_pos.mpr hk3_pos
  have hmul : ‖F (x k)‖ * (1 / ((L : ℝ) * s)) ≤ 24 * R / ((k : ℝ) + 3) := by
    rw [mul_comm, ← hη_prev]
    exact hηF_le
  rw [le_div_iff₀ hsqrt_pos]
  have hsq_k3 : (k : ℝ) + 3 = s * s := (Real.mul_self_sqrt hk3_pos.le).symm
  have hscale : ‖F (x k)‖ * s =
      (‖F (x k)‖ * (1 / ((L : ℝ) * s))) * ((L : ℝ) * ((k : ℝ) + 3)) := by
    rw [hsq_k3]
    field_simp [hL_real.ne', hsqrt_pos.ne']
  rw [hscale]
  calc (‖F (x k)‖ * (1 / ((L : ℝ) * Real.sqrt ((k : ℝ) + 3)))) * ((L : ℝ) * ((k : ℝ) + 3))
      ≤ (24 * R / ((k : ℝ) + 3)) * ((L : ℝ) * ((k : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = 24 * (L : ℝ) * R := by
        field_simp [hk3_pos.ne']

/-- Tikhonov-regularized forward residual bound on the canonical schedule
$\delta_k = 4 / (k + 4)$ and $\eta_k = \sqrt{\delta_k} / (2 L)$: for all $k \ge 1$,
$r_F(x_k) = \|F(x_k)\| \le \frac{24 L \|x_0 - x^*\|}{\sqrt{k + 3}}$. -/
theorem operatorResidual_regForwardSeq_le {F : H → H} {L : ℝ≥0}
    (hL : 0 < L) (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {k : ℕ} (hk : 1 ≤ k) :
    operatorResidual F (regForwardSeq F x₀ (regForwardEta (L : ℝ)) regForwardDelta k) ≤
      24 * (L : ℝ) * ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 3) :=
  operatorResidual_regForwardSeq_le_of_params hL hMono hLip x₀ hxStar
    (two_mul_regForwardEta_mul (NNReal.coe_pos.mpr hL).ne') regForwardDelta_apply hk

end Analysis

end Papers.arxiv_2605_30905
