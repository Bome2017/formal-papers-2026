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
# Halpern Iteration as Operator-Side Tikhonov Tracking

Formalizes the fixed-point prototype of operator-side Tikhonov regularization in `arXiv:2605.30905`
(`arXiv:2605.30905v1`): Picard iteration on the moving contractive map
$T_k(x) = (1 - \delta_k) T(x) + \delta_k x_0$ reproduces Halpern iteration and achieves the
$O(R / k)$ fixed-point residual bound in general normed spaces, together with the general harmonic
schedule extension $\delta_k = \alpha / (k + \beta)$ ($1 < \alpha \le \beta$) and the
inner-anchored Tikhonov–Mann contraction $\widetilde{T}_\delta(x) = T((1 - \delta)x + \delta x_0)$,
proved under standard Lean axioms.

## Main declarations

- Halpern iteration and schedule: `halpernSeq`, `halpernSeq_succ_expand`, `halpernDelta`,
  `halpernDelta_eq_recurrenceSchedule`.
- Invariant ball, drift, and bias identities: `norm_regFixedPointMap_sub_fixedPt_le`,
  `regFixedPointMap_sub_regFixedPointMap`, `regFixedPointMap_sub_apply`,
  `norm_halpernSeq_sub_fixedPt_le`, `norm_apply_halpernSeq_sub_anchor_le`.
- Residual convergence bounds: `fixedPointResidual_halpernSeq_le_of_harmonic`,
  `fixedPointResidual_halpernSeq_le_of_schedule`, `fixedPointResidual_halpernSeq_le`,
  `norm_apply_sub_halpernSeq_le`.
- Inner-anchored contraction extension: `innerAnchoredMap`, `lipschitzWith_innerAnchoredMap`,
  `contractingWith_innerAnchoredMap`.

## Source correspondence

Anchored to `framework.tex` (`arXiv:2605.30905v1`):
- `\label{eq:regularized_op}`, `\label{eq:halpern_iteration}` (`framework.tex:56-67`):
  `halpernSeq`, `halpernSeq_succ_expand`, `halpernDelta`.
- `\label{prop:halpern_residual_bound}`, `\label{eq:error_recurrence}` (`framework.tex:85-192`):
  `norm_regFixedPointMap_sub_fixedPt_le`, `regFixedPointMap_sub_regFixedPointMap`,
  `regFixedPointMap_sub_apply`, `norm_halpernSeq_sub_fixedPt_le`,
  `norm_apply_halpernSeq_sub_anchor_le`, `fixedPointResidual_halpernSeq_le_of_schedule`,
  `fixedPointResidual_halpernSeq_le`, `norm_apply_sub_halpernSeq_le`.
- General harmonic schedule and inner-anchored extensions (`framework.tex:194-206`):
  `fixedPointResidual_halpernSeq_le_of_harmonic`, `innerAnchoredMap`,
  `lipschitzWith_innerAnchoredMap`, `contractingWith_innerAnchoredMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open Set
open scoped NNReal

/-! ### Halpern Iteration Prototype -/

section HalpernPrototype

/-- Halpern iteration $x_{k+1} = T_k(x_k) = (1 - \delta_k) T(x_k) + \delta_k x_0$ initialized at
the anchor $x_0$. -/
def halpernSeq {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) : ℕ → X
  | 0 => x₀
  | k + 1 => regFixedPointMap T x₀ (δ k) (halpernSeq T x₀ δ k)

theorem halpernSeq_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) :
    ∀ k : ℕ, halpernSeq T x₀ δ k =
      match k with
      | 0 => x₀
      | m + 1 => regFixedPointMap T x₀ (δ m) (halpernSeq T x₀ δ m) := by
  intro k; cases k <;> rfl

@[simp, grind =]
theorem halpernSeq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) : halpernSeq T x₀ δ 0 = x₀ := by rfl

@[simp, grind =]
theorem halpernSeq_succ {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) (k : ℕ) :
    halpernSeq T x₀ δ (k + 1) = regFixedPointMap T x₀ (δ k) (halpernSeq T x₀ δ k) := by rfl

/-- Expanded Halpern update $x_{k+1} = (1 - \delta_k) T(x_k) + \delta_k x_0$. -/
theorem halpernSeq_succ_expand {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) (k : ℕ) :
    halpernSeq T x₀ δ (k + 1) = (1 - δ k) • T (halpernSeq T x₀ δ k) + δ k • x₀ := by
  rw [halpernSeq_succ, regFixedPointMap_apply]

/-- Canonical harmonic Halpern regularization schedule $\delta_k = 2 / (k + 2)$. -/
noncomputable def halpernDelta (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

theorem halpernDelta_def : halpernDelta = fun k : ℕ ↦ 2 / ((k : ℝ) + 2) := by rfl

@[simp, grind =]
theorem halpernDelta_apply (k : ℕ) : halpernDelta k = 2 / ((k : ℝ) + 2) := by rfl

/-- Compatibility of `halpernDelta` with `recurrenceSchedule 2 2`. -/
theorem halpernDelta_eq_recurrenceSchedule :
    halpernDelta = recurrenceSchedule 2 2 := by
  ext k; rw [halpernDelta_apply, recurrenceSchedule_apply]

/-- One-step ball invariance of `regFixedPointMap`: if $T$ is nonexpansive with fixed point $x^*$,
$\delta \in [0, 1]$, $\|x - x^*\| \le R$, and $\|x_0 - x^*\| \le R$, then
$\|T_\delta(x) - x^*\| \le R$. -/
theorem norm_regFixedPointMap_sub_fixedPt_le {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    {x : X} {R : ℝ} (hx : ‖x - xStar‖ ≤ R) (hx₀ : ‖x₀ - xStar‖ ≤ R) :
    ‖regFixedPointMap T x₀ δ x - xStar‖ ≤ R := by
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hsplit : regFixedPointMap T x₀ δ x - xStar =
      (1 - δ) • (T x - T xStar) + δ • (x₀ - xStar) := by
    simp only [regFixedPointMap_apply, hxStar.eq, sub_smul, one_smul, smul_sub]
    abel
  have hTx : ‖T x - T xStar‖ ≤ ‖x - xStar‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x xStar
  calc ‖regFixedPointMap T x₀ δ x - xStar‖
      ≤ ‖(1 - δ) • (T x - T xStar)‖ + ‖δ • (x₀ - xStar)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = (1 - δ) * ‖T x - T xStar‖ + δ * ‖x₀ - xStar‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hδ.1]
    _ ≤ (1 - δ) * R + δ * R := add_le_add (mul_le_mul_of_nonneg_left (hTx.trans hx) h1)
        (mul_le_mul_of_nonneg_left hx₀ hδ.1)
    _ = R := by ring

/-- Drift identity $T_{\delta_1}(x) - T_{\delta_2}(x) = (\delta_1 - \delta_2)(x_0 - T(x))$ between
successive regularized fixed-point maps. -/
theorem regFixedPointMap_sub_regFixedPointMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ₁ δ₂ : ℝ) (x : X) :
    regFixedPointMap T x₀ δ₁ x - regFixedPointMap T x₀ δ₂ x = (δ₁ - δ₂) • (x₀ - T x) := by
  simp only [regFixedPointMap_apply, sub_smul, one_smul, smul_sub]; abel

/-- Regularization-bias identity $T_\delta(x) - T(x) = \delta (x_0 - T(x))$ relating the
regularized map back to $T$. -/
theorem regFixedPointMap_sub_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℝ) (x : X) :
    regFixedPointMap T x₀ δ x - T x = δ • (x₀ - T x) := by
  simp only [regFixedPointMap_apply, sub_smul, one_smul, smul_sub]; abel

private theorem norm_apply_sub_anchor_le_of_ball {X : Type*} [SeminormedAddCommGroup X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {x : X} (hx : ‖x - xStar‖ ≤ ‖x₀ - xStar‖) :
    ‖T x - x₀‖ ≤ 2 * ‖x₀ - xStar‖ := by
  have hTx : ‖T x - T xStar‖ ≤ ‖x - xStar‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x xStar
  calc ‖T x - x₀‖ ≤ ‖T x - T xStar‖ + ‖T xStar - x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖T x - T xStar‖ + ‖x₀ - xStar‖ := by rw [hxStar.eq, norm_sub_rev xStar x₀]
    _ ≤ ‖x₀ - xStar‖ + ‖x₀ - xStar‖ := add_le_add_left (hTx.trans hx) _
    _ = 2 * ‖x₀ - xStar‖ := by ring

/-- Ball invariance of Halpern iterates around any fixed point $x^* \in \mathrm{Fix}(T)$ whenever
$\delta_k \in [0, 1]$ for all $k$. -/
theorem norm_halpernSeq_sub_fixedPt_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℕ → ℝ}
    (hδ : ∀ k : ℕ, δ k ∈ Set.Icc 0 1) (k : ℕ) :
    ‖halpernSeq T x₀ δ k - xStar‖ ≤ ‖x₀ - xStar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact norm_regFixedPointMap_sub_fixedPt_le hT x₀ hxStar (hδ k) ih le_rfl

/-- Uniform drift bound $\|T(x_k) - x_0\| \le 2 \|x_0 - x^*\|$ along Halpern iterates whenever
$\delta_k \in [0, 1]$ for all $k$. -/
theorem norm_apply_halpernSeq_sub_anchor_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℕ → ℝ}
    (hδ : ∀ k : ℕ, δ k ∈ Set.Icc 0 1) (k : ℕ) :
    ‖T (halpernSeq T x₀ δ k) - x₀‖ ≤ 2 * ‖x₀ - xStar‖ :=
  norm_apply_sub_anchor_le_of_ball hT x₀ hxStar (norm_halpernSeq_sub_fixedPt_le hT x₀ hxStar hδ k)

/-- General harmonic Halpern residual bound: for any schedule $\delta_k = \alpha / (k + \beta)$
with $1 < \alpha \le \beta$ and any fixed point $x^* \in \mathrm{Fix}(T)$ of a nonexpansive map $T$
on a normed space, every iterate $k \ge 1$ satisfies
$r_T(x_k) \le (\max\{2 \alpha / (\alpha - 1), 2 \beta\} + 2 \alpha)
\|x_0 - x^*\| / (k + \beta - 1)$. -/
theorem fixedPointResidual_halpernSeq_le_of_harmonic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β)
    {δ : ℕ → ℝ} (hδ : ∀ k : ℕ, δ k = α / ((k : ℝ) + β)) {k : ℕ} (hk : 1 ≤ k) :
    fixedPointResidual T (halpernSeq T x₀ δ k) ≤
      (max (2 * α / (α - 1)) (2 * β) + 2 * α) * ‖x₀ - xStar‖ / ((k : ℝ) + β - 1) := by
  set R : ℝ := ‖x₀ - xStar‖
  have hR : 0 ≤ R := norm_nonneg _
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  have hδ_Icc : ∀ m : ℕ, δ m ∈ Set.Icc 0 1 := fun m ↦ by
    rw [hδ m]
    exact ⟨by positivity,
      (div_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  set xSeq : ℕ → X := halpernSeq T x₀ δ
  let E : ℕ → ℝ := fun m ↦ ‖xSeq m - regFixedPointMap T x₀ (δ (m - 1)) (xSeq m)‖
  have hE₁ : E 1 ≤ 2 * R := by
    have hx₁ := norm_halpernSeq_sub_fixedPt_le hT x₀ hxStar hδ_Icc 1
    have hT₀x₁ := norm_regFixedPointMap_sub_fixedPt_le hT x₀ hxStar (hδ_Icc 0) hx₁ le_rfl
    dsimp only [E, xSeq]
    rw [Nat.sub_self, ← sub_sub_sub_cancel_right (halpernSeq T x₀ δ 1) _ xStar]
    exact (norm_sub_le _ _).trans (by linarith)
  have hrec : ∀ m : ℕ, 1 ≤ m →
      E (m + 1) ≤ (1 - 1 * δ m) * (E m + 2 * (δ (m - 1) - δ m) * R) := fun m hm ↦ by
    have h1m : 0 ≤ 1 - δ m := sub_nonneg.mpr (hδ_Icc m).2
    have hstep1 : E (m + 1) ≤ (1 - δ m) * ‖xSeq m - regFixedPointMap T x₀ (δ m) (xSeq m)‖ := by
      dsimp only [E, xSeq]; rw [Nat.add_sub_cancel, halpernSeq_succ]
      simpa only [Real.coe_toNNReal _ h1m, dist_eq_norm] using
        (lipschitzWith_regFixedPointMap hT x₀ (hδ_Icc m).2).dist_le_mul (xSeq m) _
    have hδ_diff_nn : 0 ≤ δ (m - 1) - δ m := by
      have hsub := recurrenceSchedule_sub (α := α) hβ_pos hm
      simp only [recurrenceSchedule_apply, ← hδ] at hsub; rw [hsub]
      have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      exact div_nonneg hα_pos.le (mul_nonneg (by linarith) (by positivity))
    have hmid : ‖xSeq m - regFixedPointMap T x₀ (δ m) (xSeq m)‖ ≤
        E m + 2 * (δ (m - 1) - δ m) * R := by
      refine (norm_sub_le_norm_sub_add_norm_sub (xSeq m)
        (regFixedPointMap T x₀ (δ (m - 1)) (xSeq m)) _).trans ?_
      rw [regFixedPointMap_sub_regFixedPointMap, norm_smul, Real.norm_of_nonneg hδ_diff_nn,
        norm_sub_rev x₀ (T (xSeq m))]
      linarith [mul_le_mul_of_nonneg_left
        (norm_apply_halpernSeq_sub_anchor_le hT x₀ hxStar hδ_Icc m) hδ_diff_nn]
    rw [one_mul]; exact hstep1.trans (mul_le_mul_of_nonneg_left hmid h1m)
  have hEk : ‖xSeq k - regFixedPointMap T x₀ (δ (k - 1)) (xSeq k)‖ ≤
      R * max (2 * α / (α - 1)) (2 * β) / ((k : ℝ) + β - 1) := by
    have hbound := scalar_recurrence_bound_of_schedule
      two_pos hα_pos hβ_pos one_pos hR (by linarith) (by linarith) hδ hE₁ hrec hk
    simpa only [one_mul] using hbound
  have hδ_prev_nn : 0 ≤ δ (k - 1) := (hδ_Icc (k - 1)).1
  have hδ_prev_eq : δ (k - 1) = α / ((k : ℝ) + β - 1) := by
    rw [hδ (k - 1), Nat.cast_sub hk, Nat.cast_one]; congr 1; ring
  have hbias : ‖regFixedPointMap T x₀ (δ (k - 1)) (xSeq k) - T (xSeq k)‖ ≤
      2 * α * R / ((k : ℝ) + β - 1) := by
    rw [regFixedPointMap_sub_apply, norm_smul, Real.norm_of_nonneg hδ_prev_nn,
      norm_sub_rev x₀ (T (xSeq k))]
    calc δ (k - 1) * ‖T (xSeq k) - x₀‖
        ≤ δ (k - 1) * (2 * R) := mul_le_mul_of_nonneg_left
          (norm_apply_halpernSeq_sub_anchor_le hT x₀ hxStar hδ_Icc k) hδ_prev_nn
      _ = 2 * α * R / ((k : ℝ) + β - 1) := by rw [hδ_prev_eq]; ring
  rw [fixedPointResidual_eq_norm_sub]
  calc ‖xSeq k - T (xSeq k)‖
      ≤ ‖xSeq k - regFixedPointMap T x₀ (δ (k - 1)) (xSeq k)‖ +
          ‖regFixedPointMap T x₀ (δ (k - 1)) (xSeq k) - T (xSeq k)‖ :=
        norm_sub_le_norm_sub_add_norm_sub (xSeq k)
          (regFixedPointMap T x₀ (δ (k - 1)) (xSeq k)) (T (xSeq k))
    _ ≤ R * max (2 * α / (α - 1)) (2 * β) / ((k : ℝ) + β - 1) +
          2 * α * R / ((k : ℝ) + β - 1) := add_le_add hEk hbias
    _ = (max (2 * α / (α - 1)) (2 * β) + 2 * α) * R / ((k : ℝ) + β - 1) := by ring

/-- Schedule-parameterized Halpern residual bound: for any schedule $\delta_k = 2 / (k + 2)$ and
any fixed point $x^* \in \mathrm{Fix}(T)$ of a nonexpansive map $T$,
$r_T(x_k) \le 8 \|x_0 - x^*\| / (k + 1)$ for all $k \ge 1$. -/
theorem fixedPointResidual_halpernSeq_le_of_schedule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℕ → ℝ}
    (hδ : ∀ k : ℕ, δ k = 2 / ((k : ℝ) + 2)) {k : ℕ} (hk : 1 ≤ k) :
    fixedPointResidual T (halpernSeq T x₀ δ k) ≤ 8 * ‖x₀ - xStar‖ / ((k : ℝ) + 1) := by
  have h := fixedPointResidual_halpernSeq_le_of_harmonic hT x₀ hxStar one_lt_two le_rfl hδ hk
  have hconst : max ((2 : ℝ) * 2 / (2 - 1)) (2 * 2) + 2 * 2 = 8 := by norm_num
  rwa [hconst, show (k : ℝ) + 2 - 1 = (k : ℝ) + 1 by ring] at h

/-- Halpern residual bound: for the canonical schedule $\delta_k = 2 / (k + 2)$ and any
$x^* \in \mathrm{Fix}(T)$ of a nonexpansive map $T$,
$r_T(x_k) \le 8 \|x_0 - x^*\| / (k + 1)$ for all $k \ge 1$. -/
theorem fixedPointResidual_halpernSeq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {k : ℕ} (hk : 1 ≤ k) :
    fixedPointResidual T (halpernSeq T x₀ halpernDelta k) ≤
      8 * ‖x₀ - xStar‖ / ((k : ℝ) + 1) :=
  fixedPointResidual_halpernSeq_le_of_schedule hT x₀ hxStar halpernDelta_apply hk

/-- Norm form of the Halpern residual bound:
$\|T(x_k) - x_k\| \le 8 \|x_0 - x^*\| / (k + 1)$ for all $k \ge 1$. -/
theorem norm_apply_sub_halpernSeq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {k : ℕ} (hk : 1 ≤ k) :
    ‖T (halpernSeq T x₀ halpernDelta k) - halpernSeq T x₀ halpernDelta k‖ ≤
      8 * ‖x₀ - xStar‖ / ((k : ℝ) + 1) := by
  rw [← fixedPointResidual_apply]
  exact fixedPointResidual_halpernSeq_le hT x₀ hxStar hk

/-! ### Inner-Anchored Contraction Extension -/

/-- Inner-anchored fixed-point map $\widetilde{T}_\delta(x) = T((1 - \delta) x + \delta x_0)$. -/
def innerAnchoredMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℝ) (x : X) : X :=
  T ((1 - δ) • x + δ • x₀)

theorem innerAnchoredMap_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℝ) :
    innerAnchoredMap T x₀ δ = fun x : X ↦ T ((1 - δ) • x + δ • x₀) := by rfl

@[simp, grind =]
theorem innerAnchoredMap_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℝ) (x : X) :
    innerAnchoredMap T x₀ δ x = T ((1 - δ) • x + δ • x₀) := by rfl

/-- Lipschitz bound $\|\widetilde{T}_\delta(x) - \widetilde{T}_\delta(y)\| \le
(1 - \delta) \|x - y\|$ when $T$ is nonexpansive and $\delta \le 1$. -/
theorem lipschitzWith_innerAnchoredMap {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {δ : ℝ} (hδ_le : δ ≤ 1) :
    LipschitzWith (Real.toNNReal (1 - δ)) (innerAnchoredMap T x₀ δ) := by
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ h1, dist_eq_norm, dist_eq_norm, innerAnchoredMap_apply,
    innerAnchoredMap_apply]
  have hdist : ‖T ((1 - δ) • x + δ • x₀) - T ((1 - δ) • y + δ • x₀)‖ ≤
      ‖((1 - δ) • x + δ • x₀) - ((1 - δ) • y + δ • x₀)‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      hT.dist_le_mul ((1 - δ) • x + δ • x₀) ((1 - δ) • y + δ • x₀)
  refine hdist.trans_eq ?_
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg h1]

/-- Contraction property of the inner-anchored map $\widetilde{T}_\delta(x) =
T((1 - \delta) x + \delta x_0)$ when $T$ is nonexpansive and $\delta \in (0, 1]$. -/
theorem contractingWith_innerAnchoredMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    ContractingWith (Real.toNNReal (1 - δ)) (innerAnchoredMap T x₀ δ) := by
  refine ⟨?_, lipschitzWith_innerAnchoredMap hT x₀ hδ_le⟩
  change ((Real.toNNReal (1 - δ) : ℝ≥0) : ℝ) < 1
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hδ_le)]; linarith

end HalpernPrototype

end Papers.arxiv_2605_30905
