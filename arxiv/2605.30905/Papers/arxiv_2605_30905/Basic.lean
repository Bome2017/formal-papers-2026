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

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Operator-Side Tikhonov Regularization: Setup, Base Templates, and Scalar Recurrence

Foundational definitions, base iterative templates, operator-side Tikhonov regularizations, and the
deterministic scalar tracking recurrence for `arXiv:2605.30905` (`arXiv:2605.30905v1`), proved
under standard Lean axioms.

## Main declarations

- Problem setup and base templates: `fixedPointResidual`, `operatorResidual`, `operatorZeros`,
  `lipschitzWith_one_id_sub_smul_of_isCocoercive`, `picardSeq`, `forwardStep`, `forwardSeq`,
  `extragradientLookahead`, `extragradientStep`, `extragradientSeq`, `pastExtragradientState`,
  `pastExtragradientSeq`, `pastExtragradientPastAux`, `pastExtragradientAuxSeq`.
- Scalar tracking recurrence: `recurrenceSchedule`, `scalar_recurrence_bound`,
  `scalar_recurrence_bound_of_schedule`.
- Operator-side Tikhonov regularizations: `regFixedPointMap`, `lipschitzWith_regFixedPointMap`,
  `contractingWith_regFixedPointMap`, `regMonotoneOp`, `scaledRegOp`,
  `isStronglyMonotoneOperator_regMonotoneOp`, `isStronglyMonotoneOperator_scaledRegOp`,
  `norm_scaledRegOp_sub_le`, `lipschitzWith_scaledRegOp`.

## Source correspondence

Anchored to `arXiv:2605.30905v1`:
- `\label{sec:problems}`, `\label{eq:og_std}` (`background_and_related_works.tex:5-153`):
  `fixedPointResidual`, `operatorResidual`, `operatorZeros`,
  `lipschitzWith_one_id_sub_smul_of_isCocoercive`, `picardSeq`, `forwardStep`, `forwardSeq`,
  `extragradientLookahead`, `extragradientStep`, `extragradientSeq`, `pastExtragradientState`,
  `pastExtragradientSeq`, `pastExtragradientPastAux`, `pastExtragradientAuxSeq`.
- `\label{eq:reg-objects}` (`framework.tex:19-25`) and `\label{eq:reg-eqn}`
  (`main_results.tex:50-55`): `regFixedPointMap`, `lipschitzWith_regFixedPointMap`,
  `contractingWith_regFixedPointMap`, `regMonotoneOp`, `scaledRegOp`,
  `isStronglyMonotoneOperator_regMonotoneOp`, `isStronglyMonotoneOperator_scaledRegOp`,
  `norm_scaledRegOp_sub_le`, `lipschitzWith_scaledRegOp`.
- `\label{lem:recurrence}`, `\label{eq:rec}` (`technical_lemmas.tex:4-24`):
  `recurrenceSchedule`, `scalar_recurrence_bound`, `scalar_recurrence_bound_of_schedule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open Set
open scoped InnerProductSpace NNReal

/-! ### Deterministic Scalar Tracking Recurrence -/

section Recurrence

/-- Harmonic regularization schedule $\delta_n = \alpha / (n + \beta)$ for $n \in \mathbb{N}$. -/
noncomputable def recurrenceSchedule (α β : ℝ) (n : ℕ) : ℝ :=
  α / ((n : ℝ) + β)

theorem recurrenceSchedule_def (α β : ℝ) :
    recurrenceSchedule α β = fun n : ℕ ↦ α / ((n : ℝ) + β) := by rfl

@[simp, grind =]
theorem recurrenceSchedule_apply (α β : ℝ) (n : ℕ) :
    recurrenceSchedule α β n = α / ((n : ℝ) + β) := by rfl

/-- Positivity of $\alpha / (n + \beta)$ when $\alpha > 0$ and $\beta > 0$. -/
theorem recurrenceSchedule_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    0 < recurrenceSchedule α β n := by
  rw [recurrenceSchedule_apply]
  exact div_pos hα (by positivity)

/-- Stepwise difference identity $\delta_{n-1} - \delta_n = \alpha / ((n - 1 + \beta)(n + \beta))$
for $n \ge 1$ and $\beta > 0$. -/
theorem recurrenceSchedule_sub {α β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    recurrenceSchedule α β (n - 1) - recurrenceSchedule α β n =
      α / (((n : ℝ) - 1 + β) * ((n : ℝ) + β)) := by
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hden₁ : 0 < (n : ℝ) - 1 + β := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hden₂ : 0 < (n : ℝ) + β := by positivity
  rw [recurrenceSchedule_apply, recurrenceSchedule_apply, hn_cast]
  field_simp [hden₁.ne', hden₂.ne']
  ring

/-- Deterministic scalar recurrence bound: if $\delta_n = \alpha / (n + \beta)$ with
$c, \alpha, \beta, \gamma > 0$, $c_1 \in \mathbb{R}$, $R \ge 0$, and $1 < \gamma \alpha \le \beta$,
and if $e_1 \le c_1 R$ and $e_{n+1} \le (1 - \gamma \delta_n)(e_n + c (\delta_{n-1} - \delta_n) R)$
for all $n \ge 1$, then $e_n \le M / (n + \beta - 1)$ for all $n \ge 1$, where
$M = R \max\{c \alpha / (\gamma \alpha - 1), c_1 \beta\}$. -/
theorem scalar_recurrence_bound {c c₁ α β γ R : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hR : 0 ≤ R) (hγα : 1 < γ * α) (hβ_ge : γ * α ≤ β)
    {e : ℕ → ℝ} (he₁ : e 1 ≤ c₁ * R)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      e (n + 1) ≤ (1 - γ * recurrenceSchedule α β n) *
        (e n + c * (recurrenceSchedule α β (n - 1) - recurrenceSchedule α β n) * R))
    {n : ℕ} (hn : 1 ≤ n) :
    e n ≤ (R * max (c * α / (γ * α - 1)) (c₁ * β)) / ((n : ℝ) + β - 1) := by
  set M : ℝ := R * max (c * α / (γ * α - 1)) (c₁ * β)
  have hM_c₁ : c₁ * R * β ≤ M := by
    have hle : c₁ * β ≤ max (c * α / (γ * α - 1)) (c₁ * β) := le_max_right _ _
    calc c₁ * R * β = R * (c₁ * β) := by ring
      _ ≤ R * max (c * α / (γ * α - 1)) (c₁ * β) := mul_le_mul_of_nonneg_left hle hR
  have hM_drift : M * (1 - γ * α) + c * α * R ≤ 0 := by
    have hpos : 0 < γ * α - 1 := sub_pos.mpr hγα
    have hle : c * α / (γ * α - 1) ≤ max (c * α / (γ * α - 1)) (c₁ * β) := le_max_left _ _
    have hdiv : R * (c * α / (γ * α - 1)) ≤ M := mul_le_mul_of_nonneg_left hle hR
    have hmul : R * (c * α / (γ * α - 1)) * (γ * α - 1) ≤ M * (γ * α - 1) :=
      mul_le_mul_of_nonneg_right hdiv hpos.le
    have hsimp : R * (c * α / (γ * α - 1)) * (γ * α - 1) = c * α * R := by
      rw [mul_assoc, div_mul_cancel₀ _ hpos.ne']
      ring
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one]
    rw [show (1 : ℝ) + β - 1 = β by ring, le_div_iff₀ hβ]
    exact (mul_le_mul_of_nonneg_right he₁ hβ.le).trans hM_c₁
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hstep := hrec (k + 1) hk1
    have hk_bound := ih hk1
    set m : ℕ := k + 1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hk1
    have hden₁ : 0 < (m : ℝ) + β - 1 := by linarith
    have hden₂ : 0 < (m : ℝ) + β := by linarith
    have hfactor_nonneg : 0 ≤ 1 - γ * recurrenceSchedule α β m := by
      rw [recurrenceSchedule_apply, sub_nonneg, ← mul_div_assoc, div_le_one₀ hden₂]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hdiff := recurrenceSchedule_sub (α := α) hβ hk1
    rw [show (m : ℝ) - 1 + β = (m : ℝ) + β - 1 by ring] at hdiff
    have hrhs_le :
        (1 - γ * recurrenceSchedule α β m) *
            (e m + c * (recurrenceSchedule α β (m - 1) - recurrenceSchedule α β m) * R) ≤
          (1 - γ * (α / ((m : ℝ) + β))) *
            (M / ((m : ℝ) + β - 1) +
              c * (α / (((m : ℝ) + β - 1) * ((m : ℝ) + β))) * R) := by
      have hfactor_eq : 0 ≤ 1 - γ * (α / ((m : ℝ) + β)) := by
        simpa only [recurrenceSchedule_apply] using hfactor_nonneg
      rw [hdiff, recurrenceSchedule_apply]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hk_bound _) hfactor_eq
    have halg :
        (1 - γ * (α / ((m : ℝ) + β))) *
            (M / ((m : ℝ) + β - 1) +
              c * (α / (((m : ℝ) + β - 1) * ((m : ℝ) + β))) * R) =
          (M * (1 - γ * α) + c * α * R - γ * α * c * α * R / ((m : ℝ) + β)) /
            (((m : ℝ) + β - 1) * ((m : ℝ) + β)) +
          M / ((m : ℝ) + β) := by
      field_simp [hden₁.ne', hden₂.ne']
      ring
    have hfirst_nonpos :
        (M * (1 - γ * α) + c * α * R - γ * α * c * α * R / ((m : ℝ) + β)) /
            (((m : ℝ) + β - 1) * ((m : ℝ) + β)) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg hden₁.le hden₂.le)
      have hterm_nn : 0 ≤ γ * α * c * α * R / ((m : ℝ) + β) := by positivity
      linarith
    have hcast_succ : ((k + 1 + 1 : ℕ) : ℝ) + β - 1 = (m : ℝ) + β := by
      dsimp only [m]
      push_cast
      ring
    rw [hcast_succ]
    calc e (m + 1)
        ≤ (1 - γ * (α / ((m : ℝ) + β))) *
            (M / ((m : ℝ) + β - 1) +
              c * (α / (((m : ℝ) + β - 1) * ((m : ℝ) + β))) * R) := hstep.trans hrhs_le
      _ = (M * (1 - γ * α) + c * α * R - γ * α * c * α * R / ((m : ℝ) + β)) /
            (((m : ℝ) + β - 1) * ((m : ℝ) + β)) + M / ((m : ℝ) + β) := halg
      _ ≤ M / ((m : ℝ) + β) := by linarith

/-- Schedule-parameterized form of `scalar_recurrence_bound` for any sequence $\delta : \mathbb{N}
\to \mathbb{R}$ satisfying $\delta_n = \alpha / (n + \beta)$ for all $n \in \mathbb{N}$. -/
theorem scalar_recurrence_bound_of_schedule {c c₁ α β γ R : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hR : 0 ≤ R) (hγα : 1 < γ * α) (hβ_ge : γ * α ≤ β)
    {δ e : ℕ → ℝ} (hδ : ∀ n : ℕ, δ n = α / ((n : ℝ) + β))
    (he₁ : e 1 ≤ c₁ * R)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      e (n + 1) ≤ (1 - γ * δ n) * (e n + c * (δ (n - 1) - δ n) * R))
    {n : ℕ} (hn : 1 ≤ n) :
    e n ≤ (R * max (c * α / (γ * α - 1)) (c₁ * β)) / ((n : ℝ) + β - 1) := by
  refine scalar_recurrence_bound hc hα hβ hγ hR hγα hβ_ge he₁ (fun m hm ↦ ?_) hn
  simpa only [recurrenceSchedule_apply, ← hδ] using hrec m hm

end Recurrence

/-! ### Problem Setup, Residuals, and Base Templates -/

section Setup

/-- Fixed-point residual $r_T(x) = \|T(x) - x\|$ of a self-map $T : X \to X$. -/
def fixedPointResidual {X : Type*} [SeminormedAddCommGroup X] (T : X → X) (x : X) : ℝ :=
  ‖T x - x‖

theorem fixedPointResidual_def {X : Type*} [SeminormedAddCommGroup X] (T : X → X) :
    fixedPointResidual T = fun x : X ↦ ‖T x - x‖ := by rfl

@[simp, grind =]
theorem fixedPointResidual_apply {X : Type*} [SeminormedAddCommGroup X] (T : X → X) (x : X) :
    fixedPointResidual T x = ‖T x - x‖ := by rfl

/-- Symmetry of the fixed-point residual: $r_T(x) = \|x - T(x)\|$. -/
theorem fixedPointResidual_eq_norm_sub {X : Type*} [SeminormedAddCommGroup X]
    (T : X → X) (x : X) : fixedPointResidual T x = ‖x - T x‖ := by
  rw [fixedPointResidual_apply, norm_sub_rev]

/-- Operator residual $r_F(x) = \|F(x)\|$ of a single-valued operator $F : H \to H$. -/
def operatorResidual {H : Type*} [SeminormedAddCommGroup H] (F : H → H) (x : H) : ℝ :=
  ‖F x‖

theorem operatorResidual_def {H : Type*} [SeminormedAddCommGroup H] (F : H → H) :
    operatorResidual F = fun x : H ↦ ‖F x‖ := by rfl

@[simp, grind =]
theorem operatorResidual_apply {H : Type*} [SeminormedAddCommGroup H] (F : H → H) (x : H) :
    operatorResidual F x = ‖F x‖ := by rfl

/-- Zero set $\mathrm{Zer}(F) = \{x \mid F(x) = 0\}$ of a single-valued operator $F$. -/
def operatorZeros {α β : Type*} [Zero β] (F : α → β) : Set α :=
  {x : α | F x = 0}

theorem operatorZeros_def {α β : Type*} [Zero β] (F : α → β) :
    operatorZeros F = {x : α | F x = 0} := by rfl

@[simp, grind =]
theorem mem_operatorZeros_iff {α β : Type*} [Zero β] {F : α → β} {x : α} :
    x ∈ operatorZeros F ↔ F x = 0 := by rfl

/-- Compatibility of `operatorZeros` with `MonotoneOperator.zeroSet` of `MonotoneOperator.ofFun`.
-/
theorem operatorZeros_eq_zeroSet_ofFun {α β : Type*} [Zero β] (F : α → β) :
    operatorZeros F = MonotoneOperator.zeroSet (MonotoneOperator.ofFun F) := by
  rw [MonotoneOperator.zeroSet_ofFun, operatorZeros_def]

/-- Cocoercivity bridge: if $F : H \to H$ is $\beta$-cocoercive on a real inner product space, then
the forward operator $I - \eta F$ is nonexpansive whenever $0 \le \eta \le 2\beta$. -/
theorem lipschitzWith_one_id_sub_smul_of_isCocoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {β η : ℝ} {F : H → H} (hF : IsCocoercive β F)
    (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 2 * β) :
    LipschitzWith 1 (fun x : H ↦ x - η • F x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hdiff : (x - η • F x) - (y - η • F y) = (x - y) - η • (F x - F y) := by
    rw [smul_sub]
    abel
  have hexp : ‖(x - y) - η • (F x - F y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * η * ⟪F x - F y, x - y⟫_ℝ + η ^ 2 * ‖F x - F y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_nonneg, mul_pow,
      inner_smul_right, real_inner_comm (x - y) (F x - F y)]
    ring
  have hco := hF x y
  have hsq : ‖(x - η • F x) - (y - η • F y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdiff, hexp]
    have hprod : η * (η - 2 * β) * ‖F x - F y‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hη_nonneg (sub_nonpos.mpr hη_le)) (sq_nonneg _)
    nlinarith
  nlinarith [norm_nonneg ((x - η • F x) - (y - η • F y)), norm_nonneg (x - y)]

/-- Picard iteration $x_{k+1} = T(x_k)$ initialized at $x_0$. -/
def picardSeq {α : Type*} (T : α → α) (x₀ : α) : ℕ → α
  | 0 => x₀
  | k + 1 => T (picardSeq T x₀ k)

theorem picardSeq_def {α : Type*} (T : α → α) (x₀ : α) :
    ∀ k : ℕ, picardSeq T x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => T (picardSeq T x₀ m) := by
  intro k
  cases k <;> rfl

@[simp, grind =]
theorem picardSeq_zero {α : Type*} (T : α → α) (x₀ : α) :
    picardSeq T x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem picardSeq_succ {α : Type*} (T : α → α) (x₀ : α) (k : ℕ) :
    picardSeq T x₀ (k + 1) = T (picardSeq T x₀ k) := by rfl

/-- Picard iteration coincides with repeated function composition $T^{[k]}(x_0)$. -/
theorem picardSeq_eq_iterate {α : Type*} (T : α → α) (x₀ : α) (k : ℕ) :
    picardSeq T x₀ k = T^[k] x₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [picardSeq_succ, ih, Function.iterate_succ_apply']

/-- Explicit one-call forward step $x \mapsto x - \eta F(x)$. -/
def forwardStep {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x : H) : H :=
  x - η • F x

theorem forwardStep_def {H : Type*} [AddCommGroup H] [Module ℝ H] (F : H → H) (η : ℝ) :
    forwardStep F η = fun x : H ↦ x - η • F x := by rfl

@[simp, grind =]
theorem forwardStep_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x : H) : forwardStep F η x = x - η • F x := by rfl

/-- Base forward-step iteration $x_{k+1} = x_k - \eta_k F(x_k)$. -/
def forwardSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => forwardStep F (η k) (forwardSeq F η x₀ k)

theorem forwardSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℕ → ℝ) (x₀ : H) :
    ∀ k : ℕ, forwardSeq F η x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => forwardStep F (η m) (forwardSeq F η x₀ m) := by
  intro k
  cases k <;> rfl

@[simp, grind =]
theorem forwardSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℕ → ℝ) (x₀ : H) : forwardSeq F η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem forwardSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    forwardSeq F η x₀ (k + 1) = forwardStep F (η k) (forwardSeq F η x₀ k) := by rfl

/-- Lookahead point $x_{1/2} = x - \alpha G(x)$ of the extragradient template. -/
def extragradientLookahead {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α : ℝ) (x : H) : H :=
  x - α • G x

theorem extragradientLookahead_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α : ℝ) : extragradientLookahead G α = fun x : H ↦ x - α • G x := by rfl

@[simp, grind =]
theorem extragradientLookahead_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α : ℝ) (x : H) : extragradientLookahead G α x = x - α • G x := by rfl

/-- Correction step $x^+ = x - \alpha G(x - \alpha G(x))$ of the extragradient template. -/
def extragradientStep {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α : ℝ) (x : H) : H :=
  x - α • G (extragradientLookahead G α x)

theorem extragradientStep_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α : ℝ) :
    extragradientStep G α = fun x : H ↦ x - α • G (extragradientLookahead G α x) := by rfl

@[simp, grind =]
theorem extragradientStep_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α : ℝ) (x : H) :
    extragradientStep G α x = x - α • G (extragradientLookahead G α x) := by rfl

/-- Base extragradient iteration $x_{k+1} = x_k - \eta F(x_k - \eta F(x_k))$. -/
def extragradientSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => extragradientStep F η (extragradientSeq F η x₀ k)

theorem extragradientSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ : H) :
    ∀ k : ℕ, extragradientSeq F η x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => extragradientStep F η (extragradientSeq F η x₀ m) := by
  intro k
  cases k <;> rfl

@[simp, grind =]
theorem extragradientSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ : H) : extragradientSeq F η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem extragradientSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    extragradientSeq F η x₀ (k + 1) = extragradientStep F η (extragradientSeq F η x₀ k) := by rfl

/-- Staggered state $(x_k, \tilde{x}_{k-1})$ of the base past-extragradient (Popov) template
initialized at $(x_0, \tilde{x}_{-1})$. -/
def pastExtragradientState {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) : ℕ → H × H
  | 0 => (x₀, yInit)
  | k + 1 =>
    let p := pastExtragradientState F η x₀ yInit k
    let y := p.1 - η • F p.2
    (p.1 - η • F y, y)

theorem pastExtragradientState_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) :
    ∀ k : ℕ, pastExtragradientState F η x₀ yInit k =
      match k with
      | 0 => (x₀, yInit)
      | m + 1 =>
        let p := pastExtragradientState F η x₀ yInit m
        let y := p.1 - η • F p.2
        (p.1 - η • F y, y) := by
  intro k
  cases k <;> rfl

/-- Main iterate sequence $x_k$ of the base past-extragradient template. -/
def pastExtragradientSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) (k : ℕ) : H :=
  (pastExtragradientState F η x₀ yInit k).1

theorem pastExtragradientSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) :
    pastExtragradientSeq F η x₀ yInit =
      fun k : ℕ ↦ (pastExtragradientState F η x₀ yInit k).1 := by rfl

/-- Past auxiliary sequence $z_k = \tilde{x}_{k-1}$ of the base past-extragradient template. -/
def pastExtragradientPastAux {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) (k : ℕ) : H :=
  (pastExtragradientState F η x₀ yInit k).2

theorem pastExtragradientPastAux_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) :
    pastExtragradientPastAux F η x₀ yInit =
      fun k : ℕ ↦ (pastExtragradientState F η x₀ yInit k).2 := by rfl

/-- Auxiliary sequence $\tilde{x}_k$ of the base past-extragradient template. -/
def pastExtragradientAuxSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) (k : ℕ) : H :=
  pastExtragradientPastAux F η x₀ yInit (k + 1)

theorem pastExtragradientAuxSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) :
    pastExtragradientAuxSeq F η x₀ yInit =
      fun k : ℕ ↦ pastExtragradientPastAux F η x₀ yInit (k + 1) := by rfl

@[simp, grind =]
theorem pastExtragradientSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) :
    pastExtragradientSeq F η x₀ yInit 0 = x₀ := by rfl

@[simp, grind =]
theorem pastExtragradientPastAux_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) :
    pastExtragradientPastAux F η x₀ yInit 0 = yInit := by rfl

@[simp, grind =]
theorem pastExtragradientAuxSeq_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) (k : ℕ) :
    pastExtragradientAuxSeq F η x₀ yInit k =
      pastExtragradientSeq F η x₀ yInit k - η • F (pastExtragradientPastAux F η x₀ yInit k) := by
  rfl

@[simp, grind =]
theorem pastExtragradientSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (η : ℝ) (x₀ yInit : H) (k : ℕ) :
    pastExtragradientSeq F η x₀ yInit (k + 1) =
      pastExtragradientSeq F η x₀ yInit k - η • F (pastExtragradientAuxSeq F η x₀ yInit k) := by
  rfl

end Setup

/-! ### Operator-Side Tikhonov Regularizations -/

section RegularizedOperators

/-- Operator-side regularized fixed-point map $T_\delta(x) = (1 - \delta) T(x) + \delta x_0$. -/
def regFixedPointMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℝ) (x : X) : X :=
  (1 - δ) • T x + δ • x₀

theorem regFixedPointMap_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℝ) :
    regFixedPointMap T x₀ δ = fun x : X ↦ (1 - δ) • T x + δ • x₀ := by rfl

@[simp, grind =]
theorem regFixedPointMap_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℝ) (x : X) :
    regFixedPointMap T x₀ δ x = (1 - δ) • T x + δ • x₀ := by rfl

/-- Lipschitz bound $\|T_\delta(x) - T_\delta(y)\| \le (1 - \delta) \|x - y\|$ when $T$ is
nonexpansive and $\delta \le 1$. -/
theorem lipschitzWith_regFixedPointMap {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {δ : ℝ} (hδ₁ : δ ≤ 1) :
    LipschitzWith (Real.toNNReal (1 - δ)) (regFixedPointMap T x₀ δ) := by
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ h1, dist_eq_norm, dist_eq_norm, regFixedPointMap_apply,
    regFixedPointMap_apply, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg h1]
  refine mul_le_mul_of_nonneg_left ?_ h1
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x y

/-- Contraction property of $T_\delta$: whenever $T$ is nonexpansive on a normed space and
$\delta \in (0, 1]$, $T_\delta$ is a $(1 - \delta)$-contraction. -/
theorem contractingWith_regFixedPointMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    ContractingWith (Real.toNNReal (1 - δ)) (regFixedPointMap T x₀ δ) := by
  refine ⟨?_, lipschitzWith_regFixedPointMap hT x₀ hδ_le⟩
  change ((Real.toNNReal (1 - δ) : ℝ≥0) : ℝ) < 1
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hδ_le)]
  linarith

/-- Tikhonov-regularized monotone operator $\mathcal{F}_\delta(x) = F(x) + \delta (x - x_0)$. -/
def regMonotoneOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (δ : ℝ) (x : H) : H :=
  F x + δ • (x - x₀)

theorem regMonotoneOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (δ : ℝ) :
    regMonotoneOp F x₀ δ = fun x : H ↦ F x + δ • (x - x₀) := by rfl

@[simp, grind =]
theorem regMonotoneOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (δ : ℝ) (x : H) :
    regMonotoneOp F x₀ δ x = F x + δ • (x - x₀) := by rfl

/-- Scaled Tikhonov-regularized displacement $G(x) = \eta F(x) + \delta (x - x_0)$. -/
def scaledRegOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) : H :=
  η • F x + δ • (x - x₀)

theorem scaledRegOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) :
    scaledRegOp F x₀ η δ = fun x : H ↦ η • F x + δ • (x - x₀) := by rfl

@[simp, grind =]
theorem scaledRegOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) (x : H) :
    scaledRegOp F x₀ η δ x = η • F x + δ • (x - x₀) := by rfl

/-- Scaling reduction: $G_{\eta, \delta}$ coincides with $\mathcal{F}_\delta$ applied to the scaled
operator $\eta F$. -/
theorem scaledRegOp_eq_regMonotoneOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (x₀ : H) (η δ : ℝ) :
    scaledRegOp F x₀ η δ = regMonotoneOp (η • F) x₀ δ := by rfl

/-- If $F$ is monotone, then $\mathcal{F}_\delta(x) = F(x) + \delta(x - x_0)$ is $\delta$-strongly
monotone. -/
theorem isStronglyMonotoneOperator_regMonotoneOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} (hMono : IsMonotoneOperator F) (x₀ : H) (δ : ℝ) :
    IsStronglyMonotoneOperator δ (regMonotoneOp F x₀ δ) := by
  intro x y
  have hdiff : regMonotoneOp F x₀ δ x - regMonotoneOp F x₀ δ y =
      (F x - F y) + δ • (x - y) := by
    rw [regMonotoneOp_apply, regMonotoneOp_apply, smul_sub, smul_sub, smul_sub]
    abel
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [hMono x y]

/-- If $F$ is monotone and $\eta \ge 0$, then $G(x) = \eta F(x) + \delta(x - x_0)$ is
$\delta$-strongly monotone. -/
theorem isStronglyMonotoneOperator_scaledRegOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} (hMono : IsMonotoneOperator F) (x₀ : H)
    {η : ℝ} (hη : 0 ≤ η) (δ : ℝ) :
    IsStronglyMonotoneOperator δ (scaledRegOp F x₀ η δ) :=
  isStronglyMonotoneOperator_regMonotoneOp (hMono.smul hη) x₀ δ

/-- Pointwise Lipschitz bound $\|G(x) - G(y)\| \le (\eta L + \delta) \|x - y\|$ when $F$ is
$L$-Lipschitz and $\eta, \delta \ge 0$. -/
theorem norm_scaledRegOp_sub_le {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → H} {L : ℝ≥0} (hLip : LipschitzWith L F) (x₀ : H)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (x y : H) :
    ‖scaledRegOp F x₀ η δ x - scaledRegOp F x₀ η δ y‖ ≤ (η * (L : ℝ) + δ) * ‖x - y‖ := by
  have hdiff : scaledRegOp F x₀ η δ x - scaledRegOp F x₀ η δ y =
      η • (F x - F y) + δ • (x - y) := by
    rw [scaledRegOp_apply, scaledRegOp_apply, smul_sub, smul_sub, smul_sub, smul_sub]
    abel
  have hF : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x y
  calc ‖scaledRegOp F x₀ η δ x - scaledRegOp F x₀ η δ y‖
      = ‖η • (F x - F y) + δ • (x - y)‖ := by rw [hdiff]
    _ ≤ ‖η • (F x - F y)‖ + ‖δ • (x - y)‖ := norm_add_le _ _
    _ = η * ‖F x - F y‖ + δ * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hη, Real.norm_of_nonneg hδ]
    _ ≤ η * ((L : ℝ) * ‖x - y‖) + δ * ‖x - y‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hF hη) _
    _ = (η * (L : ℝ) + δ) * ‖x - y‖ := by ring

/-- Bundled `LipschitzWith` bound for `scaledRegOp` with constant $\eta L + \delta$. -/
theorem lipschitzWith_scaledRegOp {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → H} {L : ℝ≥0} (hLip : LipschitzWith L F) (x₀ : H)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) :
    LipschitzWith (Real.toNNReal (η * (L : ℝ) + δ)) (scaledRegOp F x₀ η δ) := by
  have hnn : 0 ≤ η * (L : ℝ) + δ := by positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
  exact norm_scaledRegOp_sub_le hLip x₀ hη hδ x y

end RegularizedOperators

end Papers.arxiv_2605_30905
