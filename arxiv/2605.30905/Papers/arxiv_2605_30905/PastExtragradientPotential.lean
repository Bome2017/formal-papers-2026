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
# Regularized Past-Extragradient Template and Residual Potentials

Formalizes the operator-side Tikhonov-regularized past-extragradient (Reg-PEG / Popov) update
$\tilde{x}_k = x_k - G_k(\tilde{x}_{k-1})$, $x_{k+1} = x_k - G_k(\tilde{x}_k)$ with
$G_k(x) = \eta F(x) + \delta_k (x - x_0)$, its query-point anchor expansions and extragradient
initial-step identities, and the three preparatory one-step displacement, residual-potential
contraction, and two-component norm perturbation lemmas in `arXiv:2605.30905`
(`arXiv:2605.30905v1`), proved under standard Lean axioms.

## Main declarations

- Reg-PEG template, query-point anchor expansions, and schedule: `regPastExtragradientState`,
  `regPastExtragradientSeq`, `regPastExtragradientPastAux`, `regPastExtragradientAuxSeq`,
  `regPastExtragradientAuxSeq_expand`, `regPastExtragradientSeq_succ_expand`,
  `regPastExtragradientAuxSeq_zero_eq_extragradientLookahead`,
  `regPastExtragradientSeq_one_eq_extragradientStep`, `regPastExtragradientDelta`,
  `regPastExtragradientDelta_eq_recurrenceSchedule`.
- Preparatory lemmas: `norm_peg_step_sub_zero_sq_le`, `norm_regPastExtragradientSeq_sub_zero_sq_le`,
  `pegPotential`, `pegPotential_le`, `sqrt_norm_sq_add_norm_sq_le`.

## Source correspondence

Anchored to `me_og_rev.tex` (`arXiv:2605.30905v1`):
- `\label{subsec:reg-peg}`, `\label{eq:reg_og_2}` (`me_og_rev.tex:24-53`):
  `regPastExtragradientState`, `regPastExtragradientSeq`, `regPastExtragradientPastAux`,
  `regPastExtragradientAuxSeq`, `regPastExtragradientAuxSeq_expand`,
  `regPastExtragradientSeq_succ_expand`,
  `regPastExtragradientAuxSeq_zero_eq_extragradientLookahead`,
  `regPastExtragradientSeq_one_eq_extragradientStep`, `regPastExtragradientDelta`.
- `\label{lem:omd-dis-contract}` (`me_og_rev.tex:102-124`): `norm_peg_step_sub_zero_sq_le`,
  `norm_regPastExtragradientSeq_sub_zero_sq_le`.
- `\label{lem:peg-contraction}`, `\label{eq:goal}`
  (`me_og_rev.tex:210-277`): `pegPotential`, `pegPotential_le`.
- `\label{lem:omd-sqrt-perturb}` (`me_og_rev.tex:279-314`): `sqrt_norm_sq_add_norm_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open scoped InnerProductSpace NNReal

/-! ### Regularized Past-Extragradient Template and Query-Point Anchor Expansion -/

section Defs

/-- Staggered state $(x_k, \tilde{x}_{k-1})$ of the Tikhonov-regularized past-extragradient
(Reg-PEG) method initialized at $(x_0, \tilde{x}_{-1})$. -/
def regPastExtragradientState {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) : ℕ → H × H
  | 0 => (x₀, yInit)
  | k + 1 =>
    let p := regPastExtragradientState F x₀ yInit η δ k
    let y := p.1 - scaledRegOp F x₀ η (δ k) p.2
    (p.1 - scaledRegOp F x₀ η (δ k) y, y)

theorem regPastExtragradientState_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) :
    ∀ k : ℕ, regPastExtragradientState F x₀ yInit η δ k =
      match k with
      | 0 => (x₀, yInit)
      | m + 1 =>
        let p := regPastExtragradientState F x₀ yInit η δ m
        let y := p.1 - scaledRegOp F x₀ η (δ m) p.2
        (p.1 - scaledRegOp F x₀ η (δ m) y, y) := by
  intro k
  cases k <;> rfl

/-- Main iterate sequence $x_k$ of the regularized past-extragradient (Reg-PEG) method. -/
def regPastExtragradientSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) : H :=
  (regPastExtragradientState F x₀ yInit η δ k).1

theorem regPastExtragradientSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) :
    regPastExtragradientSeq F x₀ yInit η δ =
      fun k : ℕ ↦ (regPastExtragradientState F x₀ yInit η δ k).1 := by rfl

/-- Past auxiliary sequence $z_k = \tilde{x}_{k-1}$ of the regularized past-extragradient
method. -/
def regPastExtragradientPastAux {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) : H :=
  (regPastExtragradientState F x₀ yInit η δ k).2

theorem regPastExtragradientPastAux_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) :
    regPastExtragradientPastAux F x₀ yInit η δ =
      fun k : ℕ ↦ (regPastExtragradientState F x₀ yInit η δ k).2 := by rfl

/-- Current auxiliary sequence $\tilde{x}_k$ of the regularized past-extragradient method. -/
def regPastExtragradientAuxSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) : H :=
  regPastExtragradientPastAux F x₀ yInit η δ (k + 1)

theorem regPastExtragradientAuxSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) :
    regPastExtragradientAuxSeq F x₀ yInit η δ =
      fun k : ℕ ↦ regPastExtragradientPastAux F x₀ yInit η δ (k + 1) := by rfl

@[simp, grind =]
theorem regPastExtragradientSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) :
    regPastExtragradientSeq F x₀ yInit η δ 0 = x₀ := by rfl

@[simp, grind =]
theorem regPastExtragradientPastAux_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) :
    regPastExtragradientPastAux F x₀ yInit η δ 0 = yInit := by rfl

@[simp, grind =]
theorem regPastExtragradientPastAux_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    regPastExtragradientPastAux F x₀ yInit η δ (k + 1) =
      regPastExtragradientAuxSeq F x₀ yInit η δ k := by rfl

@[simp, grind =]
theorem regPastExtragradientAuxSeq_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    regPastExtragradientAuxSeq F x₀ yInit η δ k =
      regPastExtragradientSeq F x₀ yInit η δ k -
        scaledRegOp F x₀ η (δ k) (regPastExtragradientPastAux F x₀ yInit η δ k) := by rfl

@[simp, grind =]
theorem regPastExtragradientSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    regPastExtragradientSeq F x₀ yInit η δ (k + 1) =
      regPastExtragradientSeq F x₀ yInit η δ k -
        scaledRegOp F x₀ η (δ k) (regPastExtragradientAuxSeq F x₀ yInit η δ k) := by rfl

/-- Expanded query-point anchor form $\tilde{x}_k = x_k - \eta F(\tilde{x}_{k-1}) +
\delta_k (x_0 - \tilde{x}_{k-1})$ of the past-query line in Reg-PEG. -/
theorem regPastExtragradientAuxSeq_expand {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    regPastExtragradientAuxSeq F x₀ yInit η δ k =
      regPastExtragradientSeq F x₀ yInit η δ k -
        η • F (regPastExtragradientPastAux F x₀ yInit η δ k) +
        δ k • (x₀ - regPastExtragradientPastAux F x₀ yInit η δ k) := by
  rw [regPastExtragradientAuxSeq_apply, scaledRegOp_apply, smul_sub, smul_sub]
  abel

/-- Expanded query-point anchor form $x_{k+1} = x_k - \eta F(\tilde{x}_k) +
\delta_k (x_0 - \tilde{x}_k)$ of the current-query line in Reg-PEG. -/
theorem regPastExtragradientSeq_succ_expand {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ yInit : H) (η : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    regPastExtragradientSeq F x₀ yInit η δ (k + 1) =
      regPastExtragradientSeq F x₀ yInit η δ k -
        η • F (regPastExtragradientAuxSeq F x₀ yInit η δ k) +
        δ k • (x₀ - regPastExtragradientAuxSeq F x₀ yInit η δ k) := by
  rw [regPastExtragradientSeq_succ, scaledRegOp_apply, smul_sub, smul_sub]
  abel

/-- With extragradient initialization $\tilde{x}_{-1} = x_0$, the initial auxiliary point
$\tilde{x}_0$ coincides with the unit-step extragradient lookahead of $G_0$ at $x_0$. -/
theorem regPastExtragradientAuxSeq_zero_eq_extragradientLookahead
    {H : Type*} [AddCommGroup H] [Module ℝ H] (F : H → H) (x₀ : H) (η : ℝ) (δ : ℕ → ℝ) :
    regPastExtragradientAuxSeq F x₀ x₀ η δ 0 =
      extragradientLookahead (scaledRegOp F x₀ η (δ 0)) 1 x₀ := by
  rw [regPastExtragradientAuxSeq_apply, regPastExtragradientSeq_zero,
    regPastExtragradientPastAux_zero, extragradientLookahead_apply, one_smul]

/-- With extragradient initialization $\tilde{x}_{-1} = x_0$, the first main iterate $x_1$ of
Reg-PEG coincides with one unit-step extragradient update of $G_0$ from $x_0$. -/
theorem regPastExtragradientSeq_one_eq_extragradientStep
    {H : Type*} [AddCommGroup H] [Module ℝ H] (F : H → H) (x₀ : H) (η : ℝ) (δ : ℕ → ℝ) :
    regPastExtragradientSeq F x₀ x₀ η δ 1 =
      extragradientStep (scaledRegOp F x₀ η (δ 0)) 1 x₀ := by
  rw [regPastExtragradientSeq_succ, regPastExtragradientSeq_zero,
    regPastExtragradientAuxSeq_zero_eq_extragradientLookahead, extragradientStep_apply, one_smul]

/-- Canonical harmonic regularization schedule $\delta_k = 8 / (k + 64)$ for Reg-PEG. -/
noncomputable def regPastExtragradientDelta (k : ℕ) : ℝ :=
  8 / ((k : ℝ) + 64)

theorem regPastExtragradientDelta_def :
    regPastExtragradientDelta = fun k : ℕ ↦ 8 / ((k : ℝ) + 64) := by rfl

@[simp, grind =]
theorem regPastExtragradientDelta_apply (k : ℕ) :
    regPastExtragradientDelta k = 8 / ((k : ℝ) + 64) := by rfl

/-- Identification of `regPastExtragradientDelta` with `recurrenceSchedule 8 64`. -/
theorem regPastExtragradientDelta_eq_recurrenceSchedule :
    regPastExtragradientDelta = recurrenceSchedule 8 64 := by
  ext k
  rw [regPastExtragradientDelta_apply, recurrenceSchedule_apply]

end Defs

/-! ### Preparatory Lemmas: One-Step Displacement, Potential Contraction, and Perturbation -/

section PreparatoryLemmas

private lemma norm_add_sq_le_two_mul {X : Type*} [SeminormedAddCommGroup X] (u v : X) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  nlinarith [norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]

/-- One-step past-extragradient displacement bound toward a zero $x_G^*$ of a $\delta$-strongly
monotone, $(1/4)$-Lipschitz operator $G$ with $\delta \ge 0$: for $y = x - G(y_{\mathrm{prev}})$
and $x^+ = x - G(y)$,
$\|x^+ - x_G^*\|^2 \le (1 - \delta)\|x - x_G^*\|^2 - (1 - 2\delta)\|x - y\|^2 +
\frac{1}{16}\|y - y_{\mathrm{prev}}\|^2$. -/
theorem norm_peg_step_sub_zero_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : H → H} {δ : ℝ} (hδ : 0 ≤ δ) (hStrong : IsStronglyMonotoneOperator δ G)
    (hLip : LipschitzWith (1 / 4) G) {xStarG : H} (hxStarG : G xStarG = 0) (x yPrev : H) :
    let y := x - G yPrev
    let xNext := x - G y
    ‖xNext - xStarG‖ ^ 2 ≤
      (1 - δ) * ‖x - xStarG‖ ^ 2 - (1 - 2 * δ) * ‖x - y‖ ^ 2 +
        (1 / 16 : ℝ) * ‖y - yPrev‖ ^ 2 := by
  intro y xNext
  have hmono : δ * ‖y - xStarG‖ ^ 2 ≤ ⟪G y, y - xStarG⟫_ℝ := by
    simpa only [hxStarG, sub_zero] using hStrong y xStarG
  have hsplit : ‖x - xStarG‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - xStarG‖ ^ 2 := by
    have hsum : (x - y) + (y - xStarG) = x - xStarG := by abel
    simpa only [hsum] using norm_add_sq_le_two_mul (x - y) (y - xStarG)
  have hlower :
      δ * (‖x - xStarG‖ ^ 2 - 2 * ‖x - y‖ ^ 2) ≤ 2 * ⟪G y, y - xStarG⟫_ℝ := by
    have h1 : ‖x - xStarG‖ ^ 2 - 2 * ‖x - y‖ ^ 2 ≤ 2 * ‖y - xStarG‖ ^ 2 := by linarith
    have h2 : δ * (‖x - xStarG‖ ^ 2 - 2 * ‖x - y‖ ^ 2) ≤ δ * (2 * ‖y - xStarG‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hδ
    linarith
  have hGy : x - xNext = G y := by
    dsimp only [xNext]
    abel
  have hpol₁ : ‖xNext - xStarG‖ ^ 2 =
      ‖x - xStarG‖ ^ 2 - 2 * ⟪x - xStarG, G y⟫_ℝ + ‖G y‖ ^ 2 := by
    have hsub : (x - xStarG) - G y = xNext - xStarG := by
      rw [← hGy]
      abel
    rw [← hsub, norm_sub_sq_real]
  have hpol₂ : ‖y - xNext‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪x - y, G y⟫_ℝ + ‖G y‖ ^ 2 := by
    have hsub : (x - y) - G y = -(y - xNext) := by
      rw [← hGy]
      abel
    rw [← norm_neg (y - xNext), ← hsub, norm_sub_sq_real]
  have hinner_eq : ⟪x - xStarG, G y⟫_ℝ - ⟪x - y, G y⟫_ℝ = ⟪G y, y - xStarG⟫_ℝ := by
    rw [← inner_sub_left, show (x - xStarG) - (x - y) = y - xStarG by abel, real_inner_comm]
  have hpol : 2 * ⟪G y, y - xStarG⟫_ℝ =
      ‖x - xStarG‖ ^ 2 - ‖xNext - xStarG‖ ^ 2 - ‖x - y‖ ^ 2 + ‖y - xNext‖ ^ 2 := by
    linarith
  have hdiff_G : y - xNext = G y - G yPrev := by
    dsimp only [y, xNext]
    abel
  have hlip_step : ‖y - xNext‖ ≤ (1 / 4 : ℝ) * ‖y - yPrev‖ := by
    rw [hdiff_G]
    have hd := hLip.dist_le_mul y yPrev
    rw [dist_eq_norm, dist_eq_norm] at hd
    push_cast at hd
    exact hd
  have hlip_sq : ‖y - xNext‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖y - yPrev‖ ^ 2 := by
    nlinarith [norm_nonneg (y - xNext)]
  linarith

/-- Sequence-level one-step Reg-PEG displacement bound at phase $k$ for
$G_k = \mathrm{scaledRegOp}\,F\,x_0\,\eta\,\delta_k$. -/
theorem norm_regPastExtragradientSeq_sub_zero_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {x₀ yInit : H} {η : ℝ} {δ : ℕ → ℝ} {k : ℕ}
    (hδ : 0 ≤ δ k) (hStrong : IsStronglyMonotoneOperator (δ k) (scaledRegOp F x₀ η (δ k)))
    (hLip : LipschitzWith (1 / 4) (scaledRegOp F x₀ η (δ k))) {xStarG : H}
    (hxStarG : scaledRegOp F x₀ η (δ k) xStarG = 0) :
    ‖regPastExtragradientSeq F x₀ yInit η δ (k + 1) - xStarG‖ ^ 2 ≤
      (1 - δ k) * ‖regPastExtragradientSeq F x₀ yInit η δ k - xStarG‖ ^ 2 -
        (1 - 2 * δ k) *
          ‖regPastExtragradientSeq F x₀ yInit η δ k -
            regPastExtragradientAuxSeq F x₀ yInit η δ k‖ ^ 2 +
        (1 / 16 : ℝ) *
          ‖regPastExtragradientAuxSeq F x₀ yInit η δ k -
            regPastExtragradientPastAux F x₀ yInit η δ k‖ ^ 2 := by
  rw [regPastExtragradientSeq_succ, regPastExtragradientAuxSeq_apply]
  exact norm_peg_step_sub_zero_sq_le hδ hStrong hLip hxStarG
    (regPastExtragradientSeq F x₀ yInit η δ k) (regPastExtragradientPastAux F x₀ yInit η δ k)

/-- Two-component residual potential $\Phi(x, y) = \|x\|^2 + 2\|x - y\|^2$ for past-extragradient
residual tracking. -/
def pegPotential {H : Type*} [SeminormedAddCommGroup H] (x y : H) : ℝ :=
  ‖x‖ ^ 2 + 2 * ‖x - y‖ ^ 2

theorem pegPotential_def {H : Type*} [SeminormedAddCommGroup H] :
    pegPotential (H := H) = fun x y : H ↦ ‖x‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by rfl

@[simp, grind =]
theorem pegPotential_apply {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    pegPotential x y = ‖x‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by rfl

/-- Past-extragradient residual-potential contraction: if $0 < \delta \le 1/3$,
$\langle b - a, c \rangle \ge \delta \|c\|^2$, and $\|a - c\| \le \frac{1}{3}\|c - d\|$, then
$\Phi(a, c) \le (1 - \delta / 2) \Phi(b, d)$. -/
theorem pegPotential_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c d : H} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 3)
    (hMono : δ * ‖c‖ ^ 2 ≤ ⟪b - a, c⟫_ℝ) (hLip : ‖a - c‖ ≤ (1 / 3 : ℝ) * ‖c - d‖) :
    pegPotential a c ≤ (1 - δ / 2) * pegPotential b d := by
  rw [pegPotential_apply, pegPotential_apply]
  have hb_eq : ‖b‖ ^ 2 = ‖b - a‖ ^ 2 + 2 * ⟪b - a, a⟫_ℝ + ‖a‖ ^ 2 := by
    have hsum : (b - a) + a = b := by abel
    conv_lhs => rw [← hsum]
    exact norm_add_sq_real (b - a) a
  have hbc_eq : ‖b - c‖ ^ 2 = ‖b - a‖ ^ 2 + 2 * ⟪b - a, a - c⟫_ℝ + ‖a - c‖ ^ 2 := by
    have hsum : (b - a) + (a - c) = b - c := by abel
    conv_lhs => rw [← hsum]
    exact norm_add_sq_real (b - a) (a - c)
  have hinner_decomp : ⟪b - a, a⟫_ℝ = ⟪b - a, a - c⟫_ℝ + ⟪b - a, c⟫_ℝ := by
    rw [← inner_add_right, show (a - c) + c = a by abel]
  have hba_lower : ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 + 2 * δ * ‖c‖ ^ 2 ≤ ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    linarith
  have hlip_sq : 3 * ‖a - c‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖c - d‖ ^ 2 := by
    nlinarith [norm_nonneg (a - c)]
  have hb_split : ‖b‖ ^ 2 ≤ 2 * ‖b - c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    have hsum : (b - c) + c = b := by abel
    simpa only [hsum] using norm_add_sq_le_two_mul (b - c) c
  have hhalf_upper :
      (δ / 2) * (‖b‖ ^ 2 + 2 * ‖b - d‖ ^ 2) ≤
        δ * ‖b - c‖ ^ 2 + δ * ‖c‖ ^ 2 + δ * ‖b - d‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hb_split (by positivity : (0 : ℝ) ≤ δ / 2)
    linarith
  have hcd_split : ‖c - d‖ ^ 2 ≤ 2 * ‖b - c‖ ^ 2 + 2 * ‖b - d‖ ^ 2 := by
    have hsum : (c - b) + (b - d) = c - d := by abel
    have h := norm_add_sq_le_two_mul (c - b) (b - d)
    rwa [hsum, norm_sub_rev c b] at h
  have h1 : 0 ≤ (1 / 3 - δ) * ‖b - c‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (4 / 3 - δ) * ‖b - d‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ δ * ‖c‖ ^ 2 :=
    mul_nonneg hδ_pos.le (sq_nonneg _)
  linarith

/-- Two-component norm perturbation bound: if $\|b\| \le \|d\|$, then
$\sqrt{\|a\|^2 + \|b\|^2} \le \sqrt{\|c\|^2 + \|d\|^2} + \|a - c\|$. -/
theorem sqrt_norm_sq_add_norm_sq_le {X : Type*} [SeminormedAddCommGroup X]
    {a b c d : X} (hbd : ‖b‖ ≤ ‖d‖) :
    Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) + ‖a - c‖ := by
  have hbd_sq : ‖b‖ ^ 2 ≤ ‖d‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h1 : Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ Real.sqrt (‖a‖ ^ 2 + ‖d‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  set s : ℝ := Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hc_le_s : ‖c‖ ≤ s := by
    calc ‖c‖ = Real.sqrt (‖c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg c)).symm
      _ ≤ s := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖d‖))
  have h2 : Real.sqrt (‖a‖ ^ 2 + ‖d‖ ^ 2) ≤ s + |‖a‖ - ‖c‖| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have habs_sq : |‖a‖ - ‖c‖| ^ 2 = (‖a‖ - ‖c‖) ^ 2 := sq_abs _
    have hprod : ‖c‖ * (‖a‖ - ‖c‖) ≤ s * |‖a‖ - ‖c‖| := by
      calc ‖c‖ * (‖a‖ - ‖c‖)
          ≤ ‖c‖ * |‖a‖ - ‖c‖| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg c)
        _ ≤ s * |‖a‖ - ‖c‖| :=
            mul_le_mul_of_nonneg_right hc_le_s (abs_nonneg _)
    nlinarith
  have h3 : |‖a‖ - ‖c‖| ≤ ‖a - c‖ := abs_norm_sub_norm_le a c
  linarith

end PreparatoryLemmas

end Papers.arxiv_2605_30905
