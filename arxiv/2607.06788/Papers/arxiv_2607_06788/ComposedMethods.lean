module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Calvo, Juan I. Montijano, Luis Rández, "On the order of Runge Kutta methods reusing last
stage", arXiv:2607.06788, https://arxiv.org/abs/2607.06788. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

/-!
# Composed and Adjoint Formulations for RKRLS Methods

Two-approximation one-step formulation of Runge–Kutta methods reusing the last stage (RKRLS),
composed standard and RKRLS tableaus `(A^{(n)}, b^{(n)}, c^{(n)})` and
`(\widehat{A}^{(n)}, \widehat{b}^{(n)}, \widehat{c}^{(n)})`, rollout equivalence, and the adjoint
RKRLS tableau `(\bar{A}^{(r)}, \bar{b}^{(r)}, \bar{c}^{(r)})` with exact duality.

## Main declarations

- `ButcherTableau.rkrlsStages`, `ButcherTableau.rkrlsStep`, `ButcherTableau.rkrlsStagesNonauto`,
  `ButcherTableau.rkrlsStepNonauto`, `ButcherTableau.rkrlsRollout`,
  `ButcherTableau.rkrlsStages_self`, `ButcherTableau.rkrlsStep_self_fst`,
  `ButcherTableau.norm_rkrlsStages_sub_le`, `ButcherTableau.norm_rkrlsStep_fst_sub_le`,
  `ButcherTableau.norm_rkrlsStep_snd_sub_le`.
- `ButcherTableau.lastRowVec`, `ButcherTableau.rkrlsBlockM`, `ButcherTableau.rkrlsBlockE`,
  `ButcherTableau.composedTableau`, `ButcherTableau.rkrlsPerturbMatrix`,
  `ButcherTableau.rkrlsComposedTableau`, `ButcherTableau.rkrlsComposedTableau_matrix_eq_add`,
  `ButcherTableau.isExplicit_composedTableau`, `ButcherTableau.isExplicit_rkrlsComposedTableau`,
  `ButcherTableau.isNodeConsistent_composedTableau`,
  `ButcherTableau.isNodeConsistent_rkrlsComposedTableau`,
  `ButcherTableau.explicitStep_composedTableau_eq_iterate`,
  `ButcherTableau.explicitStep_rkrlsComposedTableau_eq_rkrlsRollout`,
  `ButcherTableau.explicitStages_rkrlsComposedTableau_last_eq_rkrlsRollout`.
- `ButcherTableau.rkrlsAdjointTableau`, `ButcherTableau.rkrlsAdjointTableau_matrix_block`,
  `ButcherTableau.rkrlsAdjointTableau_weights_eq`, `ButcherTableau.rkrlsAdjointTableau_nodes_eq`,
  `ButcherTableau.isStageSolution_rkrlsAdjointTableau_explicitStages`,
  `ButcherTableau.explicitStages_last_eq_stageOut_rkrlsAdjointTableau`,
  `ButcherTableau.rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau`.

## Source correspondence

- `RK_ReusedStageV4.tex`:
  - `\label{A6}`, `\label{asonestep}`: `rkrlsStages`, `rkrlsStep`,
    `rkrlsStagesNonauto`, `rkrlsStepNonauto`, `rkrlsRollout`, `rkrlsStages_self`,
    `rkrlsStep_self_fst`, `norm_rkrlsStages_sub_le`, `norm_rkrlsStep_fst_sub_le`,
    `norm_rkrlsStep_snd_sub_le`.
  - `\label{nreused}`, `\label{matrizm}`: `lastRowVec`, `rkrlsBlockM`, `rkrlsBlockE`,
    `composedTableau`, `rkrlsPerturbMatrix`, `rkrlsComposedTableau`,
    `rkrlsComposedTableau_matrix_eq_add`, `isExplicit_composedTableau`,
    `isExplicit_rkrlsComposedTableau`, `isNodeConsistent_composedTableau`,
    `isNodeConsistent_rkrlsComposedTableau`, `explicitStep_composedTableau_eq_iterate`,
    `explicitStep_rkrlsComposedTableau_eq_rkrlsRollout`,
    `explicitStages_rkrlsComposedTableau_last_eq_rkrlsRollout`.
  - `\label{adjointmethod}`, `\label{badjointmethod}`: `rkrlsAdjointTableau`,
    `rkrlsAdjointTableau_matrix_block`, `rkrlsAdjointTableau_weights_eq`,
    `rkrlsAdjointTableau_nodes_eq`, `isStageSolution_rkrlsAdjointTableau_explicitStages`,
    `explicitStages_last_eq_stageOut_rkrlsAdjointTableau`,
    `rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau`.

## Formalization Notes

- `\label{A2}`/`\label{A6}` write `b_n f_{n,s}` for `b_s f_{n,s}`; before
  `\label{nreused}`, `f_{n,1} = f_{n-1,s} = h f(...)` has a stray `h`; and
  `y_{2,1}` before `\label{adjointmethod}` stands for `y_{r,1}`.
- `\label{adjointmethod}` writes `e^{(r)} (b^{(r)})^T - A^{(r)}` without hats on
  `\widehat{A}^{(r)}`, `\widehat{b}^{(r)}`; `\label{badjointmethod}` writes `(e_s^{(r)})^T` for
  `(e_{rs}^{(r)})^T`, and `(0, ..., b - a)^T / r` (with final-stage `y_{n,1}`) needs `2 ≤ s`.
-/

@[expose] public section

namespace Papers.arxiv_2607_06788

open _root_.ButcherTableau

namespace ButcherTableau

/-! ### RKRLS Two-Approximation One-Step Formulation -/

section RKRLSOneStep
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Stage vector of an RKRLS step with base state `y` and carried stage state `w`: stage `0`
equals `w`, and stages `i ≥ 1` equal `y + h • ∑ j < i, a_{ij} • f(Y_j)`. -/
def rkrlsStages (T : ButcherTableau s) (f : E → E) (h : ℝ) (y w : E) : Fin s → E
  | i => if i.1 = 0 then w else y + h • ∑ j : Fin s,
      if _ : j.1 < i.1 then T.matrix i j • f (rkrlsStages T f h y w j) else 0
termination_by i => i.1
lemma rkrlsStages_def (T : ButcherTableau s) (f : E → E) (h : ℝ) (y w : E) :
    rkrlsStages T f h y w = fun i ↦ if i.1 = 0 then w else y + h • ∑ j : Fin s,
      if j.1 < i.1 then T.matrix i j • f (rkrlsStages T f h y w j) else 0 := by
  ext i; conv_lhs => rw [rkrlsStages]; simp only [dite_eq_ite]
@[grind =] lemma rkrlsStages_apply (T : ButcherTableau s) (f : E → E) (h : ℝ) (y w : E)
    (i : Fin s) : rkrlsStages T f h y w i = if i.1 = 0 then w else y + h • ∑ j : Fin s,
      if j.1 < i.1 then T.matrix i j • f (rkrlsStages T f h y w j) else 0 :=
  congrFun (rkrlsStages_def T f h y w) i
@[simp, grind =] lemma rkrlsStages_zero [NeZero s] (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y w : E) : rkrlsStages T f h y w 0 = w := by rw [rkrlsStages_apply]; simp
lemma rkrlsStages_of_val_eq_zero (T : ButcherTableau s) (f : E → E) (h : ℝ) (y w : E)
    {i : Fin s} (hi : i.1 = 0) : rkrlsStages T f h y w i = w := by
  rw [rkrlsStages_apply, ite_eq_left hi]
lemma rkrlsStages_of_val_pos (T : ButcherTableau s) (f : E → E) (h : ℝ) (y w : E)
    {i : Fin s} (hi : 0 < i.1) : rkrlsStages T f h y w i = y + h • ∑ j : Fin s,
      if j.1 < i.1 then T.matrix i j • f (rkrlsStages T f h y w j) else 0 := by
  rw [rkrlsStages_apply, ite_eq_right hi.ne']
@[simp, grind =] lemma rkrlsStages_zero_step (T : ButcherTableau s) (f : E → E) (y w : E)
    (i : Fin s) : rkrlsStages T f 0 y w i = if i.1 = 0 then w else y := by
  rw [rkrlsStages_apply]; by_cases hi : i.1 = 0 <;> simp [hi]
/-- When `w = y`, `ButcherTableau.rkrlsStages` coincides with `ButcherTableau.explicitStages`. -/
theorem rkrlsStages_self (T : ButcherTableau s) (f : E → E) (h : ℝ) (y : E) :
    rkrlsStages T f h y y = T.explicitStages f h y := by
  ext i; induction i using Fin.strong_induction_on with | h m ih =>
  rw [rkrlsStages_apply, explicitStages_apply]; by_cases hm0 : m.1 = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1 <;> simp [hj, fun h' ↦ ih j (Fin.lt_def.mpr h')]

/-- Two-approximation one-step RKRLS map advancing `(y_n, y_{n,1})` to `(y_{n+1}, y_{n+1,1})`. -/
def rkrlsStep (T : ButcherTableau s) (f : E → E) (h : ℝ) (p : E × E) : E × E :=
  (p.1 + h • ∑ i : Fin s, T.weights i • f (rkrlsStages T f h p.1 p.2 i),
    match s with
    | 0 => p.1
    | s' + 1 => p.1 + h • ∑ j : Fin (s' + 1),
        (if j.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ j else 0) •
          f (rkrlsStages T f h p.1 p.2 j))
lemma rkrlsStep_def (T : ButcherTableau s) (f : E → E) (h : ℝ) (p : E × E) :
    rkrlsStep T f h p = (p.1 + h • ∑ i : Fin s, T.weights i • f (rkrlsStages T f h p.1 p.2 i),
      match s with
      | 0 => p.1
      | s' + 1 => p.1 + h • ∑ j : Fin (s' + 1),
          (if j.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ j else 0) •
            f (rkrlsStages T f h p.1 p.2 j)) := rfl
@[simp, grind =] lemma rkrlsStep_fst (T : ButcherTableau s) (f : E → E) (h : ℝ) (p : E × E) :
    (rkrlsStep T f h p).1 = p.1 + h • ∑ i : Fin s, T.weights i • f (rkrlsStages T f h p.1 p.2 i) :=
  rfl
@[simp, grind =] lemma rkrlsStep_snd_zero (T : ButcherTableau 0) (f : E → E) (h : ℝ)
    (p : E × E) : (rkrlsStep T f h p).2 = p.1 := rfl
@[simp, grind =] lemma rkrlsStep_snd_succ {s' : ℕ} (T : ButcherTableau (s' + 1)) (f : E → E)
    (h : ℝ) (p : E × E) : (rkrlsStep T f h p).2 = p.1 + h • ∑ j : Fin (s' + 1),
      (if j.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ j else 0) •
        f (rkrlsStages T f h p.1 p.2 j) := rfl
lemma rkrlsStep_snd_eq (T : ButcherTableau s) (hs : 0 < s) (f : E → E) (h : ℝ) (p : E × E) :
    (rkrlsStep T f h p).2 = p.1 + h • ∑ j : Fin s,
      (if j.1 < s - 1 then T.matrix ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ j else 0) •
        f (rkrlsStages T f h p.1 p.2 j) := by
  cases s with | zero => cases Nat.lt_irrefl 0 hs | succ s' => rfl
@[simp, grind =] lemma rkrlsStep_zero_step (T : ButcherTableau s) (f : E → E) (p : E × E) :
    rkrlsStep T f 0 p = (p.1, p.1) := by ext <;> cases s <;> simp
/-- From identical carried states `(y, y)`, the first component of `ButcherTableau.rkrlsStep`
equals `ButcherTableau.explicitStep`. -/
theorem rkrlsStep_self_fst (T : ButcherTableau s) (f : E → E) (h : ℝ) (y : E) :
    (rkrlsStep T f h (y, y)).1 = T.explicitStep f h y := by
  rw [rkrlsStep_fst, explicitStep_eq_add_smul, rkrlsStages_self]

/-- Non-autonomous RKRLS stage vector at `(t₀, h, y, w)` with node `t₀` at stage `0` (modeling
`t_{n-1} + c_s h = t_n` for `c_s = 1`) and `t₀ + h * c_i` for `i ≥ 1`. -/
def rkrlsStagesNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y w : E) : Fin s → E
  | i => if i.1 = 0 then w else y + h • ∑ j : Fin s, if _ : j.1 < i.1 then T.matrix i j •
      f (if j.1 = 0 then t₀ else t₀ + h * T.nodes j) (rkrlsStagesNonauto T f t₀ h y w j) else 0
termination_by i => i.1
lemma rkrlsStagesNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y w : E) :
    rkrlsStagesNonauto T f t₀ h y w = fun i ↦ if i.1 = 0 then w else y + h • ∑ j : Fin s,
      if j.1 < i.1 then T.matrix i j • f (if j.1 = 0 then t₀ else t₀ + h * T.nodes j)
        (rkrlsStagesNonauto T f t₀ h y w j) else 0 := by
  ext i; conv_lhs => rw [rkrlsStagesNonauto]; simp only [dite_eq_ite]
@[grind =] lemma rkrlsStagesNonauto_apply (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ)
    (y w : E) (i : Fin s) : rkrlsStagesNonauto T f t₀ h y w i = if i.1 = 0 then w else y + h •
      ∑ j : Fin s, if j.1 < i.1 then T.matrix i j • f (if j.1 = 0 then t₀ else t₀ + h * T.nodes j)
        (rkrlsStagesNonauto T f t₀ h y w j) else 0 :=
  congrFun (rkrlsStagesNonauto_def T f t₀ h y w) i
@[simp, grind =] lemma rkrlsStagesNonauto_zero [NeZero s] (T : ButcherTableau s) (f : ℝ → E → E)
    (t₀ h : ℝ) (y w : E) : rkrlsStagesNonauto T f t₀ h y w 0 = w := by
  rw [rkrlsStagesNonauto_apply]; simp
@[simp, grind =] lemma rkrlsStagesNonauto_zero_step (T : ButcherTableau s) (f : ℝ → E → E)
    (t₀ : ℝ) (y w : E) (i : Fin s) :
    rkrlsStagesNonauto T f t₀ 0 y w i = if i.1 = 0 then w else y := by
  rw [rkrlsStagesNonauto_apply]; by_cases hi : i.1 = 0 <;> simp [hi]
/-- For a time-independent vector field `fun _ ↦ f`, `rkrlsStagesNonauto` reduces to
`rkrlsStages`. -/
theorem rkrlsStagesNonauto_const (T : ButcherTableau s) (f : E → E) (t₀ h : ℝ) (y w : E) :
    rkrlsStagesNonauto T (fun _ ↦ f) t₀ h y w = rkrlsStages T f h y w := by
  ext i; induction i using Fin.strong_induction_on with | h m ih =>
  rw [rkrlsStagesNonauto_apply, rkrlsStages_apply]; by_cases hm0 : m.1 = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1 <;> simp [hj, fun h' ↦ ih j (Fin.lt_def.mpr h')]

/-- Non-autonomous two-approximation one-step RKRLS map advancing `(y_n, y_{n,1})` at time
`t₀ = t_n` (with stage `0` evaluated at `t₀` and stages `i ≥ 1` at `t₀ + h * c_i`). -/
def rkrlsStepNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (p : E × E) : E × E :=
  (p.1 + h • ∑ i : Fin s, T.weights i • f (if i.1 = 0 then t₀ else t₀ + h * T.nodes i)
      (rkrlsStagesNonauto T f t₀ h p.1 p.2 i),
    match s with
    | 0 => p.1
    | s' + 1 => p.1 + h • ∑ j : Fin (s' + 1),
        (if j.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ j else 0) •
          f (if j.1 = 0 then t₀ else t₀ + h * T.nodes j)
            (rkrlsStagesNonauto T f t₀ h p.1 p.2 j))
lemma rkrlsStepNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (p : E × E) :
    rkrlsStepNonauto T f t₀ h p = (p.1 + h • ∑ i : Fin s, T.weights i •
        f (if i.1 = 0 then t₀ else t₀ + h * T.nodes i) (rkrlsStagesNonauto T f t₀ h p.1 p.2 i),
      match s with
      | 0 => p.1
      | s' + 1 => p.1 + h • ∑ j : Fin (s' + 1), (if j.1 < s' then
          T.matrix ⟨s', Nat.lt_succ_self s'⟩ j else 0) •
          f (if j.1 = 0 then t₀ else t₀ + h * T.nodes j)
            (rkrlsStagesNonauto T f t₀ h p.1 p.2 j)) := rfl
@[simp, grind =] lemma rkrlsStepNonauto_fst (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ)
    (p : E × E) : (rkrlsStepNonauto T f t₀ h p).1 = p.1 + h • ∑ i : Fin s, T.weights i •
      f (if i.1 = 0 then t₀ else t₀ + h * T.nodes i) (rkrlsStagesNonauto T f t₀ h p.1 p.2 i) := rfl
@[simp, grind =] lemma rkrlsStepNonauto_snd_zero (T : ButcherTableau 0) (f : ℝ → E → E)
    (t₀ h : ℝ) (p : E × E) : (rkrlsStepNonauto T f t₀ h p).2 = p.1 := rfl
@[simp, grind =] lemma rkrlsStepNonauto_snd_succ {s' : ℕ} (T : ButcherTableau (s' + 1))
    (f : ℝ → E → E) (t₀ h : ℝ) (p : E × E) : (rkrlsStepNonauto T f t₀ h p).2 = p.1 + h •
      ∑ j : Fin (s' + 1), (if j.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ j else 0) •
        f (if j.1 = 0 then t₀ else t₀ + h * T.nodes j)
          (rkrlsStagesNonauto T f t₀ h p.1 p.2 j) := rfl
@[simp, grind =] lemma rkrlsStepNonauto_zero_step (T : ButcherTableau s) (f : ℝ → E → E) (t₀ : ℝ)
    (p : E × E) : rkrlsStepNonauto T f t₀ 0 p = (p.1, p.1) := by ext <;> cases s <;> simp
/-- For a time-independent vector field `fun _ ↦ f`, `rkrlsStepNonauto` reduces to `rkrlsStep`. -/
theorem rkrlsStepNonauto_const (T : ButcherTableau s) (f : E → E) (t₀ h : ℝ) (p : E × E) :
    rkrlsStepNonauto T (fun _ ↦ f) t₀ h p = rkrlsStep T f h p := by
  ext <;> cases s <;> simp [rkrlsStagesNonauto_const]

/-- Constant-step trajectory `(T.rkrlsStep f h)^[n] (y₀, w₀)` generated by iterating the
two-approximation RKRLS one-step map. -/
def rkrlsRollout (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ w₀ : E) : ℕ → E × E :=
  fun n ↦ (rkrlsStep T f h)^[n] (y₀, w₀)
lemma rkrlsRollout_def (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ w₀ : E) :
    rkrlsRollout T f h y₀ w₀ = fun n ↦ (rkrlsStep T f h)^[n] (y₀, w₀) := rfl
@[simp, grind =] lemma rkrlsRollout_zero (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ w₀ : E) :
    rkrlsRollout T f h y₀ w₀ 0 = (y₀, w₀) := rfl
@[simp, grind =] lemma rkrlsRollout_succ (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ w₀ : E)
    (n : ℕ) : rkrlsRollout T f h y₀ w₀ (n + 1) = rkrlsStep T f h (rkrlsRollout T f h y₀ w₀ n) :=
  Function.iterate_succ_apply' (rkrlsStep T f h) n (y₀, w₀)

end RKRLSOneStep

section RKRLSNormed
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional stage Lipschitz stability of `ButcherTableau.rkrlsStages` for any `L`-Lipschitz
vector field (`0 ≤ L`) and arbitrary step size `h : ℝ`. -/
theorem norm_rkrlsStages_sub_le (T : ButcherTableau s) {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h : ℝ) (y₁ w₁ y₂ w₂ : E) (i : Fin s) :
    ‖rkrlsStages T f h y₁ w₁ i - rkrlsStages T f h y₂ w₂ i‖ ≤
      (1 + |h| * T.rowSumNorm * L) ^ i.1 * max ‖y₁ - y₂‖ ‖w₁ - w₂‖ := by
  let α := |h| * T.rowSumNorm * L; let M := max ‖y₁ - y₂‖ ‖w₁ - w₂‖
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  induction i using Fin.strong_induction_on with | h m ih =>
  rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
  · rw [rkrlsStages_of_val_eq_zero T f h y₁ w₁ hm0, rkrlsStages_of_val_eq_zero T f h y₂ w₂ hm0,
      hm0, pow_zero, one_mul]; exact le_max_right _ _
  · have hsub : rkrlsStages T f h y₁ w₁ m - rkrlsStages T f h y₂ w₂ m = (y₁ - y₂) + h • ∑ j,
        if j.1 < m.1 then T.matrix m j •
          (f (rkrlsStages T f h y₁ w₁ j) - f (rkrlsStages T f h y₂ w₂ j)) else 0 := by
      rw [rkrlsStages_of_val_pos T f h y₁ w₁ hm_pos, rkrlsStages_of_val_pos T f h y₂ w₂ hm_pos,
        add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j.1 < m.1 <;> simp [hj, smul_sub]
    have hsum : ‖∑ j : Fin s, if j.1 < m.1 then T.matrix m j • (f (rkrlsStages T f h y₁ w₁ j) -
          f (rkrlsStages T f h y₂ w₂ j)) else 0‖ ≤
        T.rowSumNorm * (L * ((1 + α) ^ (m.1 - 1) * M)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦
        |T.matrix m j| * (L * ((1 + α) ^ (m.1 - 1) * M))) fun j _ ↦ ?_).trans ?_)
      · by_cases hj : j.1 < m.1
        · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hf _ _).trans (mul_le_mul_of_nonneg_left
            ((ih j (Fin.lt_def.mpr hj)).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hj)) hM)) hL)) (abs_nonneg _)
        · rw [ite_eq_right hj, norm_zero]; positivity
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m) (by positivity)
    have htri := hsub ▸ norm_add_le (y₁ - y₂) (h • ∑ j : Fin s, if j.1 < m.1 then T.matrix m j •
      (f (rkrlsStages T f h y₁ w₁ j) - f (rkrlsStages T f h y₂ w₂ j)) else 0)
    rw [norm_smul, Real.norm_eq_abs] at htri
    have hy : ‖y₁ - y₂‖ ≤ (1 + α) ^ (m.1 - 1) * M :=
      (le_max_left _ _).trans (le_mul_of_one_le_left hM (one_le_pow₀ (by linarith)))
    have hpow : (1 + α) ^ m.1 = (1 + α) ^ (m.1 - 1) * (1 + α) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    calc _ ≤ ‖y₁ - y₂‖ + |h| * (T.rowSumNorm * (L * ((1 + α) ^ (m.1 - 1) * M))) :=
            htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)))
      _ ≤ (1 + α) ^ (m.1 - 1) * M + α * ((1 + α) ^ (m.1 - 1) * M) := by
            dsimp only [α] at *; linarith
      _ = (1 + α) ^ m.1 * M := by rw [hpow]; ring

private lemma norm_weighted_rkrlsStages_sub_le (T : ButcherTableau s) {f : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h : ℝ) (p₁ p₂ : E × E)
    (c : Fin s → ℝ) :
    ‖p₁.1 + h • ∑ i : Fin s, c i • f (rkrlsStages T f h p₁.1 p₁.2 i) -
        (p₂.1 + h • ∑ i : Fin s, c i • f (rkrlsStages T f h p₂.1 p₂.2 i))‖ ≤
      (1 + |h| * (∑ i : Fin s, |c i|) * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1)) *
        ‖p₁ - p₂‖ := by
  let α := |h| * T.rowSumNorm * L
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  have hdiff : (p₁.1 + h • ∑ i, c i • f (rkrlsStages T f h p₁.1 p₁.2 i)) -
      (p₂.1 + h • ∑ i, c i • f (rkrlsStages T f h p₂.1 p₂.2 i)) = (p₁.1 - p₂.1) + h • ∑ i,
        c i • (f (rkrlsStages T f h p₁.1 p₁.2 i) - f (rkrlsStages T f h p₂.1 p₂.2 i)) := by
    rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [← smul_sub]
  have hsum : ‖∑ i, c i • (f (rkrlsStages T f h p₁.1 p₁.2 i) - f (rkrlsStages T f h p₂.1 p₂.2 i))‖ ≤
      (∑ i : Fin s, |c i|) * (L * ((1 + α) ^ (s - 1) * ‖p₁ - p₂‖)) := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ((hf _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hL)) (abs_nonneg _)
    have hst := norm_rkrlsStages_sub_le T hL hf h p₁.1 p₁.2 p₂.1 p₂.2 i
    rw [show max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ = ‖p₁ - p₂‖ from (Prod.norm_def (p₁ - p₂)).symm] at hst
    exact hst.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt i.2)) (norm_nonneg _))
  have htri := hdiff ▸ norm_add_le (p₁.1 - p₂.1) (h • ∑ i,
    c i • (f (rkrlsStages T f h p₁.1 p₁.2 i) - f (rkrlsStages T f h p₂.1 p₂.2 i)))
  rw [norm_smul, Real.norm_eq_abs] at htri
  calc _ ≤ ‖p₁.1 - p₂.1‖ + |h| * ((∑ i, |c i|) * (L * ((1 + α) ^ (s - 1) * ‖p₁ - p₂‖))) :=
        htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)))
    _ ≤ ‖p₁ - p₂‖ + |h| * ((∑ i, |c i|) * (L * ((1 + α) ^ (s - 1) * ‖p₁ - p₂‖))) :=
        add_le_add (norm_fst_le (p₁ - p₂)) le_rfl
    _ = (1 + |h| * (∑ i : Fin s, |c i|) * L * (1 + α) ^ (s - 1)) * ‖p₁ - p₂‖ := by ring

/-- Lipschitz stability of the first component `y_{n+1}` of `ButcherTableau.rkrlsStep`. -/
theorem norm_rkrlsStep_fst_sub_le (T : ButcherTableau s) {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h : ℝ) (p₁ p₂ : E × E) :
    ‖(rkrlsStep T f h p₁).1 - (rkrlsStep T f h p₂).1‖ ≤
      (1 + |h| * T.weightNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1)) * ‖p₁ - p₂‖ := by
  rw [rkrlsStep_fst, rkrlsStep_fst]
  exact (norm_weighted_rkrlsStages_sub_le T hL hf h p₁ p₂ T.weights).trans_eq
    (by rw [T.weightNorm_def])

/-- Lipschitz stability of the second carried component `y_{n+1,1}` of
`ButcherTableau.rkrlsStep`. -/
theorem norm_rkrlsStep_snd_sub_le (T : ButcherTableau s) {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h : ℝ) (p₁ p₂ : E × E) :
    ‖(rkrlsStep T f h p₁).2 - (rkrlsStep T f h p₂).2‖ ≤
      (1 + |h| * T.rowSumNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1)) * ‖p₁ - p₂‖ := by
  have hnn := T.rowSumNorm_nonneg
  cases s with
  | zero =>
    rw [rkrlsStep_snd_zero, rkrlsStep_snd_zero]
    have hpow : 0 ≤ |h| * T.rowSumNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (0 - 1) := by positivity
    exact (norm_fst_le (p₁ - p₂)).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  | succ s' =>
    rw [rkrlsStep_snd_succ, rkrlsStep_snd_succ]
    let c : Fin (s' + 1) → ℝ := fun j ↦ if j.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ j else 0
    have hc_le : (∑ j : Fin (s' + 1), |c j|) ≤ T.rowSumNorm :=
      (Finset.sum_le_sum fun j _ ↦ by by_cases hj : j.1 < s' <;> simp [c, hj]).trans
        (T.sum_abs_matrix_le_rowSumNorm ⟨s', Nat.lt_succ_self s'⟩)
    have hfac : 0 ≤ |h| * L * (1 + |h| * T.rowSumNorm * L) ^ (s' + 1 - 1) := by positivity
    exact (norm_weighted_rkrlsStages_sub_le T hL hf h p₁ p₂ c).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))

end RKRLSNormed

/-! ### Composed Standard and RKRLS Tableaus -/

section FinMulHelpers

private lemma divNat_finProdFinEquiv {n s : ℕ} (I : Fin n) (si : Fin s) :
    (finProdFinEquiv (I, si)).divNat = I := (Prod.ext_iff.mp (finProdFinEquiv.left_inv (I, si))).1
private lemma modNat_finProdFinEquiv {n s : ℕ} (I : Fin n) (si : Fin s) :
    (finProdFinEquiv (I, si)).modNat = si := (Prod.ext_iff.mp (finProdFinEquiv.left_inv (I, si))).2
private lemma sum_fin_mul {n s : ℕ} {α : Type*} [AddCommMonoid α] (g : Fin (n * s) → α) :
    (∑ i : Fin (n * s), g i) = ∑ I : Fin n, ∑ si : Fin s, g (finProdFinEquiv (I, si)) := by
  rw [← Fintype.sum_prod_type']; exact (Equiv.sum_comp finProdFinEquiv g).symm

private lemma val_lt_iff_divNat_modNat {n s : ℕ} (i j : Fin (n * s)) :
    j.1 < i.1 ↔ j.divNat < i.divNat ∨ (j.divNat = i.divNat ∧ j.modNat < i.modNat) := by
  have hi : i.divNat.1 * s + i.modNat.1 = i.1 := by
    change i.1 / s * s + i.1 % s = i.1; rw [Nat.div_add_mod' i.1 s]
  have hj : j.divNat.1 * s + j.modNat.1 = j.1 := by
    change j.1 / s * s + j.1 % s = j.1; rw [Nat.div_add_mod' j.1 s]
  simp only [Fin.lt_def, Fin.ext_iff]; constructor
  · intro hji; by_cases hdiv : j.divNat.1 < i.divNat.1
    · exact Or.inl hdiv
    · have heq : j.divNat.1 = i.divNat.1 := by
        by_contra hne
        have hlt := Nat.mul_le_mul_right s
          (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hdiv) (Ne.symm hne))
        have hi_lt : i.1 < (i.divNat.1 + 1) * s := by
          rw [Nat.add_mul, one_mul, ← hi]; exact Nat.add_lt_add_left i.modNat.2 _
        linarith
      exact Or.inr ⟨heq, by rw [← hi, ← hj, heq] at hji; omega⟩
  · rintro (hdiv | ⟨heq, hmod⟩)
    · have h1 := Nat.mul_le_mul_right s hdiv
      have hj_lt : j.1 < (j.divNat.1 + 1) * s := by
        rw [Nat.add_mul, one_mul, ← hj]; exact Nat.add_lt_add_left j.modNat.2 _
      linarith
    · rw [← hi, ← hj, heq]; omega

private lemma finset_range_filter_lt {n k : ℕ} (hk : k < n) :
    (Finset.range n).filter (· < k) = Finset.range k := by
  ext m; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h hk, h⟩⟩
private lemma nat_mul_sub_one_eq {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) :
    n * s - 1 = (s - 1) + (n - 1) * s := by zify [hn, hs, Nat.mul_pos hn hs]; linarith
private lemma last_divNat_val {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) :
    (⟨n * s - 1, Nat.sub_lt (Nat.mul_pos hn hs) zero_lt_one⟩ : Fin (n * s)).divNat.1 = n - 1 := by
  change (n * s - 1) / s = n - 1; rw [nat_mul_sub_one_eq hn hs, Nat.add_mul_div_right _ _ hs,
    Nat.div_eq_of_lt (Nat.sub_lt hs zero_lt_one), Nat.zero_add]
private lemma last_modNat_val {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) :
    (⟨n * s - 1, Nat.sub_lt (Nat.mul_pos hn hs) zero_lt_one⟩ : Fin (n * s)).modNat.1 = s - 1 := by
  change (n * s - 1) % s = s - 1; rw [nat_mul_sub_one_eq hn hs, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.sub_lt hs zero_lt_one)]

end FinMulHelpers

section ComposedTableaus
variable {s : ℕ}

/-- Last row `a = (a_{s,1}, ..., a_{s,s})` of `T.matrix` (when `0 < s`, and `0` otherwise). When `T`
is explicit, the final component `s - 1` vanishes. -/
def lastRowVec (T : ButcherTableau s) : Fin s → ℝ :=
  fun j ↦ if hs : 0 < s then T.matrix ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ j else 0
lemma lastRowVec_def (T : ButcherTableau s) : lastRowVec T =
    fun j ↦ if hs : 0 < s then T.matrix ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ j else 0 := rfl
@[simp, grind =] lemma lastRowVec_apply (T : ButcherTableau s) (hs : 0 < s) (j : Fin s) :
    lastRowVec T j = T.matrix ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ j := dite_eq_left hs
/-- For a node-consistent tableau with `0 < s`, `∑ j, T.lastRowVec j = T.nodes ⟨s - 1, _⟩`. -/
theorem sum_lastRowVec_of_isNodeConsistent {T : ButcherTableau s} (hT : T.IsNodeConsistent)
    (hs : 0 < s) :
    (∑ j : Fin s, lastRowVec T j) = T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ := by
  simp_rw [lastRowVec_apply T hs]
  exact (isNodeConsistent_iff.mp hT ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩).symm

/-- Rank-one RKRLS coupling block `M = e₁ (a - b)^T : Matrix (Fin s) (Fin s) ℝ`. -/
def rkrlsBlockM (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.vecMulVec (fun i : Fin s ↦ if i.1 = 0 then (1 : ℝ) else 0)
    (fun j : Fin s ↦ lastRowVec T j - T.weights j)
lemma rkrlsBlockM_def (T : ButcherTableau s) : rkrlsBlockM T = Matrix.vecMulVec
    (fun i : Fin s ↦ if i.1 = 0 then (1 : ℝ) else 0)
    (fun j : Fin s ↦ lastRowVec T j - T.weights j) := rfl
@[simp, grind =] lemma rkrlsBlockM_apply (T : ButcherTableau s) (i j : Fin s) :
    rkrlsBlockM T i j = if i.1 = 0 then lastRowVec T j - T.weights j else 0 := by
  rw [rkrlsBlockM_def, Matrix.vecMulVec_apply]; by_cases hi : i.1 = 0 <;> simp [hi]

/-- Subdiagonal RKRLS coupling block `E = e b^T + e₁ (a - b)^T : Matrix (Fin s) (Fin s) ℝ`. -/
def rkrlsBlockE (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights + rkrlsBlockM T
lemma rkrlsBlockE_def (T : ButcherTableau s) :
    rkrlsBlockE T = Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights + rkrlsBlockM T := rfl
@[simp, grind =] lemma rkrlsBlockE_apply (T : ButcherTableau s) (i j : Fin s) :
    rkrlsBlockE T i j = if i.1 = 0 then lastRowVec T j else T.weights j := by
  rw [rkrlsBlockE_def, Matrix.add_apply, Matrix.vecMulVec_apply, rkrlsBlockM_apply]
  by_cases hi : i.1 = 0 <;> simp [hi]

/-- The `n`-step composed standard Runge–Kutta Butcher tableau `(A^{(n)}, b^{(n)}, c^{(n)})` of
size `n * s`. -/
noncomputable def composedTableau (T : ButcherTableau s) (n : ℕ) : ButcherTableau (n * s) where
  matrix := Matrix.of fun i j ↦ if j.divNat < i.divNat then T.weights j.modNat / n
    else if j.divNat = i.divNat then T.matrix i.modNat j.modNat / n else 0
  weights := fun i ↦ T.weights i.modNat / n
  nodes := fun i ↦ ((i.divNat.1 : ℝ) + T.nodes i.modNat) / n
lemma composedTableau_def (T : ButcherTableau s) (n : ℕ) : composedTableau T n =
    ⟨Matrix.of fun i j ↦ if j.divNat < i.divNat then T.weights j.modNat / n
        else if j.divNat = i.divNat then T.matrix i.modNat j.modNat / n else 0,
      fun i ↦ T.weights i.modNat / n, fun i ↦ ((i.divNat.1 : ℝ) + T.nodes i.modNat) / n⟩ := rfl
@[simp, grind =] lemma composedTableau_matrix_apply (T : ButcherTableau s) (n : ℕ)
    (i j : Fin (n * s)) : (composedTableau T n).matrix i j =
      if j.divNat < i.divNat then T.weights j.modNat / n
      else if j.divNat = i.divNat then T.matrix i.modNat j.modNat / n else 0 := rfl
@[simp, grind =] lemma composedTableau_weights_apply (T : ButcherTableau s) (n : ℕ)
    (i : Fin (n * s)) : (composedTableau T n).weights i = T.weights i.modNat / n := rfl
@[simp, grind =] lemma composedTableau_nodes_apply (T : ButcherTableau s) (n : ℕ)
    (i : Fin (n * s)) :
    (composedTableau T n).nodes i = ((i.divNat.1 : ℝ) + T.nodes i.modNat) / n := rfl
/-- The composed standard tableau `T.composedTableau n` is explicit whenever `T` is explicit. -/
theorem isExplicit_composedTableau {T : ButcherTableau s} (hT : T.IsExplicit) (n : ℕ) :
    (composedTableau T n).IsExplicit := by
  rw [isExplicit_iff]; intro i j hij; rw [composedTableau_matrix_apply]
  have hle : i.1 ≤ j.1 := Fin.le_def.mp hij
  have hdiv : ¬ j.divNat < i.divNat := fun hlt ↦
    absurd ((val_lt_iff_divNat_modNat i j).mpr (Or.inl hlt)) (Nat.not_lt.mpr hle)
  rw [ite_eq_right hdiv]; by_cases heq : j.divNat = i.divNat
  · rw [ite_eq_left heq]
    have hmod : i.modNat ≤ j.modNat := by
      by_contra hnot; exact absurd ((val_lt_iff_divNat_modNat i j).mpr
        (Or.inr ⟨heq, lt_of_not_ge hnot⟩)) (Nat.not_lt.mpr hle)
    rw [isExplicit_iff.mp hT i.modNat j.modNat hmod, zero_div]
  · rw [ite_eq_right heq]
/-- The composed standard tableau `T.composedTableau n` satisfies order 1 whenever `T` satisfies
order 1 and `1 ≤ n`. -/
theorem isOrderOne_composedTableau {T : ButcherTableau s} (ho1 : T.IsOrderOne) {n : ℕ}
    (hn : 1 ≤ n) : (composedTableau T n).IsOrderOne := by
  rw [isOrderOne_iff, sum_fin_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [composedTableau_weights_apply, modNat_finProdFinEquiv]
  simp_rw [← Finset.sum_div, isOrderOne_iff.mp ho1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp
/-- The composed standard tableau `T.composedTableau n` is node-consistent whenever `T` is
node-consistent, satisfies order 1, and `1 ≤ n`. -/
theorem isNodeConsistent_composedTableau {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (ho1 : T.IsOrderOne) {n : ℕ} (hn : 1 ≤ n) : (composedTableau T n).IsNodeConsistent := by
  rw [isNodeConsistent_iff]; intro i; rw [sum_fin_mul, composedTableau_nodes_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∀ J : Fin n, (∑ sj : Fin s, (composedTableau T n).matrix i
        (finProdFinEquiv (J, sj))) = (if J.1 < i.divNat.1 then (1 : ℝ) / n else 0) +
      if J = i.divNat then T.nodes i.modNat / n else 0 := fun J ↦ by
    simp_rw [composedTableau_matrix_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv]
    by_cases hlt : J < i.divNat
    · simp_rw [ite_eq_left hlt, ite_eq_left (Fin.lt_def.mp hlt), ite_eq_right hlt.ne, add_zero,
        ← Finset.sum_div, isOrderOne_iff.mp ho1]
    · by_cases heq : J = i.divNat
      · simp_rw [ite_eq_right hlt, ite_eq_right (Fin.lt_def.not.mp hlt), ite_eq_left heq,
          zero_add, ← Finset.sum_div, ← isNodeConsistent_iff.mp hnc]
      · simp_rw [ite_eq_right hlt, ite_eq_right (Fin.lt_def.not.mp hlt), ite_eq_right heq,
          Finset.sum_const_zero, add_zero]
  simp_rw [hinner]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Fin.sum_univ_eq_sum_range (fun J ↦ if J < i.divNat.1 then (1 : ℝ) / n else 0) n,
    ← Finset.sum_filter, finset_range_filter_lt i.divNat.2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]; field_simp

/-- The subdiagonal perturbation matrix `M^{(n)}` relating `\widehat{A}^{(n)}` and `A^{(n)}`:
block `(J + 1, J)` equals `M / n`, and all other blocks vanish. -/
noncomputable def rkrlsPerturbMatrix (T : ButcherTableau s) (n : ℕ) :
    Matrix (Fin (n * s)) (Fin (n * s)) ℝ :=
  Matrix.of fun i j ↦ if j.divNat.1 + 1 = i.divNat.1 then rkrlsBlockM T i.modNat j.modNat / n else 0
lemma rkrlsPerturbMatrix_def (T : ButcherTableau s) (n : ℕ) : rkrlsPerturbMatrix T n =
    Matrix.of fun i j ↦
      if j.divNat.1 + 1 = i.divNat.1 then rkrlsBlockM T i.modNat j.modNat / n else 0 := rfl
@[simp, grind =] lemma rkrlsPerturbMatrix_apply (T : ButcherTableau s) (n : ℕ)
    (i j : Fin (n * s)) : rkrlsPerturbMatrix T n i j =
      if j.divNat.1 + 1 = i.divNat.1 then rkrlsBlockM T i.modNat j.modNat / n else 0 := rfl

/-- The `n`-step composed RKRLS Butcher tableau `(\widehat{A}^{(n)}, \widehat{b}^{(n)},
\widehat{c}^{(n)})` of size `n * s`. -/
noncomputable def rkrlsComposedTableau (T : ButcherTableau s) (n : ℕ) : ButcherTableau (n * s) where
  matrix := Matrix.of fun i j ↦ if j.divNat.1 + 1 < i.divNat.1 then T.weights j.modNat / n
    else if j.divNat.1 + 1 = i.divNat.1 then rkrlsBlockE T i.modNat j.modNat / n
    else if j.divNat = i.divNat then T.matrix i.modNat j.modNat / n else 0
  weights := fun i ↦ T.weights i.modNat / n
  nodes := fun i ↦ ((i.divNat.1 : ℝ) + T.nodes i.modNat) / n
lemma rkrlsComposedTableau_def (T : ButcherTableau s) (n : ℕ) : rkrlsComposedTableau T n =
    ⟨Matrix.of fun i j ↦ if j.divNat.1 + 1 < i.divNat.1 then T.weights j.modNat / n
        else if j.divNat.1 + 1 = i.divNat.1 then rkrlsBlockE T i.modNat j.modNat / n
        else if j.divNat = i.divNat then T.matrix i.modNat j.modNat / n else 0,
      fun i ↦ T.weights i.modNat / n, fun i ↦ ((i.divNat.1 : ℝ) + T.nodes i.modNat) / n⟩ := rfl
@[simp, grind =] lemma rkrlsComposedTableau_matrix_apply (T : ButcherTableau s) (n : ℕ)
    (i j : Fin (n * s)) : (rkrlsComposedTableau T n).matrix i j =
      if j.divNat.1 + 1 < i.divNat.1 then T.weights j.modNat / n
      else if j.divNat.1 + 1 = i.divNat.1 then rkrlsBlockE T i.modNat j.modNat / n
      else if j.divNat = i.divNat then T.matrix i.modNat j.modNat / n else 0 := rfl
@[simp, grind =] lemma rkrlsComposedTableau_weights_apply (T : ButcherTableau s) (n : ℕ)
    (i : Fin (n * s)) : (rkrlsComposedTableau T n).weights i = T.weights i.modNat / n := rfl
@[simp, grind =] lemma rkrlsComposedTableau_nodes_apply (T : ButcherTableau s) (n : ℕ)
    (i : Fin (n * s)) :
    (rkrlsComposedTableau T n).nodes i = ((i.divNat.1 : ℝ) + T.nodes i.modNat) / n := rfl
/-- Exact matrix decomposition `\widehat{A}^{(n)} = A^{(n)} + M^{(n)}`. -/
theorem rkrlsComposedTableau_matrix_eq_add (T : ButcherTableau s) (n : ℕ) :
    (rkrlsComposedTableau T n).matrix = (composedTableau T n).matrix + rkrlsPerturbMatrix T n := by
  ext i j; rw [Matrix.add_apply, rkrlsComposedTableau_matrix_apply, composedTableau_matrix_apply,
    rkrlsPerturbMatrix_apply, rkrlsBlockE_apply, rkrlsBlockM_apply]
  by_cases h1 : j.divNat.1 + 1 < i.divNat.1
  · rw [ite_eq_left h1, ite_eq_left (Fin.lt_def.mpr (by omega)), ite_eq_right (by omega), add_zero]
  · by_cases h2 : j.divNat.1 + 1 = i.divNat.1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Fin.lt_def.mpr (by omega)), ite_eq_left h2]
      by_cases hi0 : i.modNat.1 = 0
      · rw [ite_eq_left hi0, ite_eq_left hi0]; ring
      · rw [ite_eq_right hi0, ite_eq_right hi0, zero_div, add_zero]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Fin.lt_def.not.mpr (by omega)),
        ite_eq_right h2, add_zero]
/-- The composed RKRLS tableau `T.rkrlsComposedTableau n` is explicit whenever `T` is explicit. -/
theorem isExplicit_rkrlsComposedTableau {T : ButcherTableau s} (hT : T.IsExplicit) (n : ℕ) :
    (rkrlsComposedTableau T n).IsExplicit := by
  rw [isExplicit_iff]; intro i j hij
  rw [congrFun (congrFun (rkrlsComposedTableau_matrix_eq_add T n) i) j, Matrix.add_apply,
    isExplicit_iff.mp (isExplicit_composedTableau hT n) i j hij, zero_add, rkrlsPerturbMatrix_apply]
  rw [ite_eq_right (fun heq ↦ absurd ((val_lt_iff_divNat_modNat i j).mpr
    (Or.inl (Fin.lt_def.mpr (by omega)))) (Nat.not_lt.mpr (Fin.le_def.mp hij)))]
/-- The composed RKRLS tableau `T.rkrlsComposedTableau n` satisfies order 1 whenever `T` satisfies
order 1 and `1 ≤ n`. -/
theorem isOrderOne_rkrlsComposedTableau {T : ButcherTableau s} (ho1 : T.IsOrderOne) {n : ℕ}
    (hn : 1 ≤ n) : (rkrlsComposedTableau T n).IsOrderOne := by
  simpa [isOrderOne_iff] using isOrderOne_iff.mp (isOrderOne_composedTableau ho1 hn)
/-- The composed RKRLS tableau `T.rkrlsComposedTableau n` is node-consistent whenever `T` is
node-consistent, satisfies order 1, `0 < s`, `T.nodes ⟨s - 1, _⟩ = 1`, and `1 ≤ n`. -/
theorem isNodeConsistent_rkrlsComposedTableau {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (ho1 : T.IsOrderOne) {n : ℕ} (hs : 0 < s)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1) (hn : 1 ≤ n) :
    (rkrlsComposedTableau T n).IsNodeConsistent := by
  rw [isNodeConsistent_iff]; intro i
  have hnc_std := isNodeConsistent_iff.mp (isNodeConsistent_composedTableau hnc ho1 hn) i
  have hpert : (∑ j : Fin (n * s), rkrlsPerturbMatrix T n i j) = 0 := by
    rw [sum_fin_mul]; refine Finset.sum_eq_zero fun J _ ↦ ?_
    simp_rw [rkrlsPerturbMatrix_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv]
    by_cases hJ : J.1 + 1 = i.divNat.1
    · simp_rw [ite_eq_left hJ, ← Finset.sum_div]; by_cases hi0 : i.modNat.1 = 0
      · simp_rw [rkrlsBlockM_apply, ite_eq_left hi0, Finset.sum_sub_distrib,
          sum_lastRowVec_of_isNodeConsistent hnc hs, hcs, isOrderOne_iff.mp ho1, sub_self, zero_div]
      · simp_rw [rkrlsBlockM_apply, ite_eq_right hi0, Finset.sum_const_zero, zero_div]
    · simp_rw [ite_eq_right hJ, Finset.sum_const_zero]
  simp only [rkrlsComposedTableau_nodes_apply, ← composedTableau_nodes_apply]
  rw [hnc_std, rkrlsComposedTableau_matrix_eq_add]
  simp only [Matrix.add_apply, Finset.sum_add_distrib, hpert, add_zero]
end ComposedTableaus

section ComposedSumHelpers
variable {E : Type*} [AddCommMonoid E]
private lemma sum_fin_lt_eq_range_add_cur {n s : ℕ} (i : Fin (n * s)) (g : Fin (n * s) → E)
    (G : ℕ → E) (hG : ∀ J : Fin n, J < i.divNat →
      (∑ sj : Fin s, g (finProdFinEquiv (J, sj))) = G J.1) :
    ∑ j : Fin (n * s), (if j.1 < i.1 then g j else 0) = (∑ J ∈ Finset.range i.divNat.1, G J) +
      ∑ sj : Fin s, if sj.1 < i.modNat.1 then g (finProdFinEquiv (i.divNat, sj)) else 0 := by
  rw [sum_fin_mul]
  have hsplit : ∀ J : Fin n, (∑ sj : Fin s, if (finProdFinEquiv (J, sj)).1 < i.1 then
        g (finProdFinEquiv (J, sj)) else 0) = (if J.1 < i.divNat.1 then G J.1 else 0) +
      if J = i.divNat then ∑ sj : Fin s, if sj.1 < i.modNat.1 then
        g (finProdFinEquiv (J, sj)) else 0 else 0 := fun J ↦ by
    by_cases hlt : J < i.divNat
    · rw [ite_eq_left (Fin.lt_def.mp hlt), ite_eq_right hlt.ne, add_zero, ← hG J hlt]
      exact Finset.sum_congr rfl fun sj _ ↦ ite_eq_left ((val_lt_iff_divNat_modNat i _).mpr
        (Or.inl (by simpa [divNat_finProdFinEquiv] using hlt)))
    · by_cases heq : J = i.divNat
      · rw [ite_eq_right (Fin.lt_def.not.mp hlt), ite_eq_left heq, zero_add]
        exact Finset.sum_congr rfl fun sj _ ↦ by simp only [val_lt_iff_divNat_modNat,
          divNat_finProdFinEquiv, modNat_finProdFinEquiv, heq, lt_irrefl, true_and,
          false_or, Fin.lt_def]
      · rw [ite_eq_right (Fin.lt_def.not.mp hlt), ite_eq_right heq, add_zero]
        exact Finset.sum_eq_zero fun sj _ ↦ ite_eq_right fun h ↦ by
          rw [val_lt_iff_divNat_modNat, divNat_finProdFinEquiv] at h
          rcases h with h' | ⟨h', _⟩ <;> contradiction
  simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Fin.sum_univ_eq_sum_range (fun J ↦ if J < i.divNat.1 then G J else 0) n, ← Finset.sum_filter,
    finset_range_filter_lt i.divNat.2]
end ComposedSumHelpers

section ComposedRollout
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma iterate_explicitStep_eq_add_sum (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y₀ : E) (k : ℕ) : (T.explicitStep f h)^[k] y₀ = y₀ + ∑ J ∈ Finset.range k,
      h • ∑ sj : Fin s, T.weights sj •
        f (T.explicitStages f h ((T.explicitStep f h)^[J] y₀) sj) := by
  induction k with | zero => simp | succ m ih =>
    rw [Function.iterate_succ_apply', explicitStep_eq_add_smul]; nth_rw 1 [ih]
    rw [Finset.sum_range_succ, add_assoc]
private lemma iterate_rkrlsStep_fst_eq_add_sum (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y₀ w₀ : E) (k : ℕ) : ((rkrlsStep T f h)^[k] (y₀, w₀)).1 = y₀ + ∑ J ∈ Finset.range k,
      h • ∑ sj : Fin s, T.weights sj • f (rkrlsStages T f h
        ((rkrlsStep T f h)^[J] (y₀, w₀)).1 ((rkrlsStep T f h)^[J] (y₀, w₀)).2 sj) := by
  induction k with | zero => simp | succ m ih =>
    rw [Function.iterate_succ_apply', rkrlsStep_fst]; nth_rw 1 [ih]
    rw [Finset.sum_range_succ, add_assoc]
private lemma mul_smul_div_nat {n : ℕ} (hn : (n : ℝ) ≠ 0) (h c : ℝ) (x : E) :
    ((n : ℝ) * h) • ((c / n) • x) = h • (c • x) := by rw [smul_smul, smul_smul]; congr 1; field_simp
private lemma sum_cur_block_mul_eq (T : ButcherTableau s) {n : ℕ} (hn0 : (n : ℝ) ≠ 0)
    (C : ButcherTableau (n * s)) (f : E → E) (h : ℝ) (m : Fin (n * s)) (Y : Fin (n * s) → E)
    (Z : Fin s → E) (hmat : ∀ sj : Fin s, sj.1 < m.modNat.1 →
      C.matrix m (finProdFinEquiv (m.divNat, sj)) = T.matrix m.modNat sj / n)
    (hY : ∀ sj : Fin s, sj.1 < m.modNat.1 → Y (finProdFinEquiv (m.divNat, sj)) = Z sj) :
    ((n : ℝ) * h) • ∑ sj : Fin s, (if sj.1 < m.modNat.1 then C.matrix m
        (finProdFinEquiv (m.divNat, sj)) • f (Y (finProdFinEquiv (m.divNat, sj))) else 0) =
      h • ∑ sj : Fin s, (if sj.1 < m.modNat.1 then T.matrix m.modNat sj • f (Z sj) else 0) := by
  rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun sj _ ↦ ?_
  by_cases hsj : sj.1 < m.modNat.1
  · rw [ite_eq_left hsj, ite_eq_left hsj, hmat sj hsj, hY sj hsj, mul_smul_div_nat hn0]
  · rw [ite_eq_right hsj, ite_eq_right hsj, smul_zero, smul_zero]
private lemma explicitStep_mul_eq_add_sum (T : ButcherTableau s) {n : ℕ} (hn0 : (n : ℝ) ≠ 0)
    (C : ButcherTableau (n * s)) (f : E → E) (h : ℝ) (y₀ : E) (Y : ℕ → Fin s → E)
    (hw : ∀ i : Fin (n * s), C.weights i = T.weights i.modNat / n)
    (hY : ∀ i : Fin (n * s), C.explicitStages f ((n : ℝ) * h) y₀ i = Y i.divNat.1 i.modNat) :
    C.explicitStep f ((n : ℝ) * h) y₀ =
      y₀ + ∑ J ∈ Finset.range n, h • ∑ sj : Fin s, T.weights sj • f (Y J sj) := by
  rw [explicitStep_eq_add_smul, sum_fin_mul, Finset.smul_sum]; congr 1
  have hblocks : (∑ J : Fin n, ((n : ℝ) * h) • ∑ sj : Fin s, C.weights (finProdFinEquiv (J, sj)) •
        f (C.explicitStages f ((n : ℝ) * h) y₀ (finProdFinEquiv (J, sj)))) =
      ∑ J : Fin n, h • ∑ sj : Fin s, T.weights sj • f (Y J.1 sj) := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun sj _ ↦ by
      rw [hw, hY, divNat_finProdFinEquiv, modNat_finProdFinEquiv, mul_smul_div_nat hn0]
  rw [hblocks]; exact Fin.sum_univ_eq_sum_range (fun J ↦ h • ∑ sj, T.weights sj • f (Y J sj)) n

/-- Every stage `i` of `(T.composedTableau n).explicitStages f (n * h) y₀` equals stage
`i.modNat` of `T.explicitStages f h` started at `(T.explicitStep f h)^[i.divNat.1] y₀`. -/
theorem explicitStages_composedTableau_apply (T : ButcherTableau s) {n : ℕ} (hn : 1 ≤ n)
    (f : E → E) (h : ℝ) (y₀ : E) (i : Fin (n * s)) :
    (composedTableau T n).explicitStages f ((n : ℝ) * h) y₀ i =
      T.explicitStages f h ((T.explicitStep f h)^[i.divNat.1] y₀) i.modNat := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction i using Fin.strong_induction_on with | h m ih =>
  rw [explicitStages_apply, sum_fin_lt_eq_range_add_cur m _ (fun J ↦ ∑ sj : Fin s,
      (T.weights sj / n) • f (T.explicitStages f h ((T.explicitStep f h)^[J] y₀) sj))
    (fun J hJ ↦ Finset.sum_congr rfl fun sj _ ↦ by
      have ihj := ih (finProdFinEquiv (J, sj)) (Fin.lt_def.mpr ((val_lt_iff_divNat_modNat m _).mpr
        (Or.inl (by rw [divNat_finProdFinEquiv]; exact hJ))))
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv] at ihj
      rw [ihj, composedTableau_matrix_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
        ite_eq_left hJ]), smul_add]
  have hblocks : ((n : ℝ) * h) • ∑ J ∈ Finset.range m.divNat.1, ∑ sj : Fin s,
        (T.weights sj / n) • f (T.explicitStages f h ((T.explicitStep f h)^[J] y₀) sj) =
      ∑ J ∈ Finset.range m.divNat.1, h • ∑ sj : Fin s,
        T.weights sj • f (T.explicitStages f h ((T.explicitStep f h)^[J] y₀) sj) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [Finset.smul_sum,
      Finset.smul_sum]; exact Finset.sum_congr rfl fun sj _ ↦ mul_smul_div_nat hn0 h _ _
  have hcur := sum_cur_block_mul_eq T hn0 (composedTableau T n) f h m _
    (fun sj ↦ T.explicitStages f h ((T.explicitStep f h)^[m.divNat.1] y₀) sj)
    (fun sj _ ↦ by rw [composedTableau_matrix_apply, divNat_finProdFinEquiv,
      modNat_finProdFinEquiv, ite_eq_right (lt_irrefl _), ite_eq_left rfl])
    (fun sj hsj ↦ by simpa [divNat_finProdFinEquiv, modNat_finProdFinEquiv] using
      (ih (finProdFinEquiv (m.divNat, sj)) (Fin.lt_def.mpr ((val_lt_iff_divNat_modNat m _).mpr
        (Or.inr ⟨divNat_finProdFinEquiv _ _,
          by rw [modNat_finProdFinEquiv]; exact Fin.lt_def.mpr hsj⟩)))))
  rw [← add_assoc, hblocks, ← iterate_explicitStep_eq_add_sum, hcur, explicitStages_apply]

/-- Equivalence between one macro-step of size `n * h` using `T.composedTableau n` and `n`
consecutive steps of size `h` using `T` (`T.IsExplicit`, `0 < s`, `1 ≤ n`). -/
theorem explicitStep_composedTableau_eq_iterate {T : ButcherTableau s} (_hT : T.IsExplicit)
    (_hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) (f : E → E) (h : ℝ) (y₀ : E) :
    (composedTableau T n).explicitStep f ((n : ℝ) * h) y₀ = (T.explicitStep f h)^[n] y₀ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [explicitStep_mul_eq_add_sum T hn0 (composedTableau T n) f h y₀
    (fun J sj ↦ T.explicitStages f h ((T.explicitStep f h)^[J] y₀) sj)
    (fun i ↦ composedTableau_weights_apply T n i)
    (fun i ↦ explicitStages_composedTableau_apply T hn f h y₀ i),
    iterate_explicitStep_eq_add_sum]

/-- Every stage `i` of `(T.rkrlsComposedTableau n).explicitStages f (n * h) y₀` equals stage
`i.modNat` of `T.rkrlsStages f h` evaluated at `(T.rkrlsStep f h)^[i.divNat.1] (y₀, y₀)`. -/
theorem explicitStages_rkrlsComposedTableau_apply {T : ButcherTableau s} (hT : T.IsExplicit)
    (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) (f : E → E) (h : ℝ) (y₀ : E) (i : Fin (n * s)) :
    (rkrlsComposedTableau T n).explicitStages f ((n : ℝ) * h) y₀ i =
      rkrlsStages T f h ((rkrlsStep T f h)^[i.divNat.1] (y₀, y₀)).1
        ((rkrlsStep T f h)^[i.divNat.1] (y₀, y₀)).2 i.modNat := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let st := fun J sj ↦ rkrlsStages T f h ((rkrlsStep T f h)^[J] (y₀, y₀)).1
    ((rkrlsStep T f h)^[J] (y₀, y₀)).2 sj
  induction i using Fin.strong_induction_on with | h m ih =>
  rw [explicitStages_apply, sum_fin_lt_eq_range_add_cur m _ (fun J ↦ ∑ sj : Fin s,
      ((if J + 1 = m.divNat.1 then rkrlsBlockE T m.modNat sj else T.weights sj) / n) • f (st J sj))
    (fun J hJ ↦ Finset.sum_congr rfl fun sj _ ↦ by
      have ihj := ih (finProdFinEquiv (J, sj)) (Fin.lt_def.mpr ((val_lt_iff_divNat_modNat m _).mpr
        (Or.inl (by rw [divNat_finProdFinEquiv]; exact hJ))))
      rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv] at ihj
      rw [ihj, rkrlsComposedTableau_matrix_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv]
      by_cases h1 : J.1 + 1 < m.divNat.1
      · rw [ite_eq_left h1, ite_eq_right (by omega)]
      · have h2 : J.1 + 1 = m.divNat.1 := by rw [Fin.lt_def] at hJ; omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]), smul_add]
  have hcur := sum_cur_block_mul_eq T hn0 (rkrlsComposedTableau T n) f h m _ (st m.divNat.1)
    (fun sj _ ↦ by rw [rkrlsComposedTableau_matrix_apply, divNat_finProdFinEquiv,
      modNat_finProdFinEquiv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
    (fun sj hsj ↦ by simpa [divNat_finProdFinEquiv, modNat_finProdFinEquiv] using
      (ih (finProdFinEquiv (m.divNat, sj)) (Fin.lt_def.mpr ((val_lt_iff_divNat_modNat m _).mpr
        (Or.inr ⟨divNat_finProdFinEquiv _ _,
          by rw [modNat_finProdFinEquiv]; exact Fin.lt_def.mpr hsj⟩)))))
  by_cases hm0 : m.divNat.1 = 0
  · rw [hm0, Finset.range_zero, Finset.sum_empty, smul_zero, zero_add, hcur, hm0,
      Function.iterate_zero_apply]
    by_cases hmod0 : m.modNat.1 = 0
    · rw [rkrlsStages_of_val_eq_zero _ _ _ _ _ hmod0,
        Finset.sum_eq_zero (fun sj _ ↦ ite_eq_right (by omega)), smul_zero, add_zero]
    · rw [rkrlsStages_of_val_pos _ _ _ _ _ (Nat.pos_of_ne_zero hmod0)]; rfl
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hm0; rw [Nat.succ_eq_add_one] at hk'
    have hblocks : ((n : ℝ) * h) • ∑ J ∈ Finset.range m.divNat.1, ∑ sj : Fin s,
          ((if J + 1 = m.divNat.1 then rkrlsBlockE T m.modNat sj else T.weights sj) / n) •
            f (st J sj) =
        (∑ J ∈ Finset.range k', h • ∑ sj : Fin s, T.weights sj • f (st J sj)) +
        h • ∑ sj : Fin s, rkrlsBlockE T m.modNat sj • f (st k' sj) := by
      rw [hk', Finset.sum_range_succ, smul_add, Finset.smul_sum]; congr 1
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_; rw [Finset.smul_sum, Finset.smul_sum]
        have := Finset.mem_range.mp hJ
        exact Finset.sum_congr rfl fun sj _ ↦ by rw [ite_eq_right (by omega), mul_smul_div_nat hn0]
      · rw [Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun sj _ ↦ by rw [ite_eq_left rfl, mul_smul_div_nat hn0]
    rw [← add_assoc, hblocks]; by_cases hmod0 : m.modNat.1 = 0
    · have hcur0 : ((n : ℝ) * h) • ∑ sj : Fin s, (if sj.1 < m.modNat.1 then
            (rkrlsComposedTableau T n).matrix m (finProdFinEquiv (m.divNat, sj)) •
              f ((rkrlsComposedTableau T n).explicitStages f ((n : ℝ) * h) y₀
                (finProdFinEquiv (m.divNat, sj))) else 0) = 0 :=
        smul_eq_zero_of_right _ (Finset.sum_eq_zero fun sj _ ↦ ite_eq_right (by omega))
      rw [hcur0, add_zero, ← add_assoc, ← iterate_rkrlsStep_fst_eq_add_sum, hk',
        Function.iterate_succ_apply', rkrlsStep_snd_eq T hs,
        rkrlsStages_of_val_eq_zero _ _ _ _ _ hmod0]
      congr 2; refine Finset.sum_congr rfl fun sj _ ↦ ?_
      rw [rkrlsBlockE_apply, ite_eq_left hmod0, lastRowVec_apply T hs]
      by_cases hsj : sj.1 < s - 1
      · simp [hsj, st]
      · simp [hsj, isExplicit_iff.mp hT _ _ (Fin.le_def.mpr (Nat.le_of_not_lt hsj) :
          (⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ : Fin s) ≤ sj)]
    · have hE_eq : h • ∑ sj : Fin s, rkrlsBlockE T m.modNat sj • f (st k' sj) =
          h • ∑ sj : Fin s, T.weights sj • f (st k' sj) :=
        congrArg (h • ·) (Finset.sum_congr rfl fun sj _ ↦ by
          rw [rkrlsBlockE_apply, ite_eq_right hmod0])
      rw [hE_eq, add_assoc y₀, ← Finset.sum_range_succ, ← hk', ← add_assoc,
        ← iterate_rkrlsStep_fst_eq_add_sum, hcur]
      exact (rkrlsStages_of_val_pos _ _ _ _ _ (Nat.pos_of_ne_zero hmod0)).symm

/-- Equivalence between one macro-step of size `n * h` using `T.rkrlsComposedTableau n` and the
first component `y_n` of `n` consecutive steps of `T.rkrlsStep f h` from `(y₀, y₀)`. -/
theorem explicitStep_rkrlsComposedTableau_eq_rkrlsRollout {T : ButcherTableau s} (hT : T.IsExplicit)
    (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) (f : E → E) (h : ℝ) (y₀ : E) :
    (rkrlsComposedTableau T n).explicitStep f ((n : ℝ) * h) y₀ =
      ((rkrlsStep T f h)^[n] (y₀, y₀)).1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [explicitStep_mul_eq_add_sum T hn0 (rkrlsComposedTableau T n) f h y₀ (fun J sj ↦
      rkrlsStages T f h ((rkrlsStep T f h)^[J] (y₀, y₀)).1 ((rkrlsStep T f h)^[J] (y₀, y₀)).2 sj)
    (fun i ↦ rkrlsComposedTableau_weights_apply T n i)
    (fun i ↦ explicitStages_rkrlsComposedTableau_apply hT hs hn f h y₀ i),
    iterate_rkrlsStep_fst_eq_add_sum]

/-- For `2 ≤ s`, `1 ≤ n`, and explicit `T`, the final stage of `(T.rkrlsComposedTableau n)`
with step `n * h` equals the second carried component `y_{n,1}` of `(T.rkrlsStep f h)^[n]
(y₀, y₀)`. -/
theorem explicitStages_rkrlsComposedTableau_last_eq_rkrlsRollout {T : ButcherTableau s}
    (hT : T.IsExplicit) (hs : 2 ≤ s) {n : ℕ} (hn : 1 ≤ n) (f : E → E) (h : ℝ) (y₀ : E) :
    (rkrlsComposedTableau T n).explicitStages f ((n : ℝ) * h) y₀
        ⟨n * s - 1, Nat.sub_lt (Nat.mul_pos hn (by omega)) zero_lt_one⟩ =
      ((rkrlsStep T f h)^[n] (y₀, y₀)).2 := by
  have hs0 : 0 < s := by omega
  let last : Fin (n * s) := ⟨n * s - 1, Nat.sub_lt (Nat.mul_pos hn hs0) zero_lt_one⟩
  rw [explicitStages_rkrlsComposedTableau_apply hT hs0 hn f h y₀ last, last_divNat_val hn hs0,
    rkrlsStages_of_val_pos _ _ _ _ _ (by rw [last_modNat_val hn hs0]; omega)]
  have hstep : ((rkrlsStep T f h)^[n] (y₀, y₀)).2 =
      (rkrlsStep T f h ((rkrlsStep T f h)^[n - 1] (y₀, y₀))).2 := by
    nth_rw 1 [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm]
    rw [Function.iterate_succ_apply']
  rw [hstep, rkrlsStep_snd_eq T hs0]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show last.modNat = ⟨s - 1, Nat.sub_lt hs0 zero_lt_one⟩ from Fin.ext (last_modNat_val hn hs0)]
  by_cases hj : j.1 < s - 1 <;> simp [hj]

end ComposedRollout

/-! ### Adjoint / Reverse RKRLS Method and Exact Duality -/

section AdjointMethod
variable {s : ℕ}

/-- The adjoint (reverse) `r`-step RKRLS tableau `(\bar{A}^{(r)}, \bar{b}^{(r)}, \bar{c}^{(r)})`
associated with `T.rkrlsComposedTableau r`. -/
noncomputable def rkrlsAdjointTableau (T : ButcherTableau s) (r : ℕ) : ButcherTableau (r * s) where
  matrix := Matrix.vecMulVec (fun _ : Fin (r * s) ↦ (1 : ℝ)) (rkrlsComposedTableau T r).weights -
    (rkrlsComposedTableau T r).matrix
  weights := fun j ↦ (rkrlsComposedTableau T r).weights j - (rkrlsComposedTableau T r).matrix
    ⟨r * s - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩ j
  nodes := fun i ↦ ∑ j : Fin (r * s),
    ((rkrlsComposedTableau T r).weights j - (rkrlsComposedTableau T r).matrix i j)
lemma rkrlsAdjointTableau_def (T : ButcherTableau s) (r : ℕ) : rkrlsAdjointTableau T r =
    ⟨Matrix.vecMulVec (fun _ : Fin (r * s) ↦ (1 : ℝ)) (rkrlsComposedTableau T r).weights -
        (rkrlsComposedTableau T r).matrix, fun j ↦ (rkrlsComposedTableau T r).weights j -
        (rkrlsComposedTableau T r).matrix ⟨r * s - 1,
          Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩ j,
      fun i ↦ ∑ j : Fin (r * s),
        ((rkrlsComposedTableau T r).weights j - (rkrlsComposedTableau T r).matrix i j)⟩ := rfl
@[simp, grind =] lemma rkrlsAdjointTableau_matrix_apply (T : ButcherTableau s) (r : ℕ)
    (i j : Fin (r * s)) : (rkrlsAdjointTableau T r).matrix i j =
      (rkrlsComposedTableau T r).weights j - (rkrlsComposedTableau T r).matrix i j := by
  rw [rkrlsAdjointTableau_def]; simp [Matrix.vecMulVec_apply]
@[simp, grind =] lemma rkrlsAdjointTableau_weights_apply (T : ButcherTableau s) (r : ℕ)
    (j : Fin (r * s)) : (rkrlsAdjointTableau T r).weights j = (rkrlsComposedTableau T r).weights j -
      (rkrlsComposedTableau T r).matrix ⟨r * s - 1,
        Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩ j := rfl
@[simp, grind =] lemma rkrlsAdjointTableau_nodes_apply (T : ButcherTableau s) (r : ℕ)
    (i : Fin (r * s)) : (rkrlsAdjointTableau T r).nodes i = ∑ j : Fin (r * s),
      ((rkrlsComposedTableau T r).weights j - (rkrlsComposedTableau T r).matrix i j) := rfl
/-- The adjoint RKRLS tableau `T.rkrlsAdjointTableau r` is unconditionally node-consistent. -/
theorem isNodeConsistent_rkrlsAdjointTableau (T : ButcherTableau s) (r : ℕ) :
    (rkrlsAdjointTableau T r).IsNodeConsistent := by rw [isNodeConsistent_iff]; intro i; simp
/-- Exact block structure of `\bar A^{(r)}`: `e b^T / r` above the block diagonal,
`(e b^T - A) / r` on the block diagonal, `-M / r` on the first subdiagonal block, and `0` below. -/
theorem rkrlsAdjointTableau_matrix_block (T : ButcherTableau s) (r : ℕ) (i j : Fin (r * s)) :
    (rkrlsAdjointTableau T r).matrix i j =
      if i.divNat < j.divNat then T.weights j.modNat / r
      else if i.divNat = j.divNat then (T.weights j.modNat - T.matrix i.modNat j.modNat) / r
      else if j.divNat.1 + 1 = i.divNat.1 then -rkrlsBlockM T i.modNat j.modNat / r else 0 := by
  rw [rkrlsAdjointTableau_matrix_apply, rkrlsComposedTableau_weights_apply,
    rkrlsComposedTableau_matrix_apply]
  by_cases hlt : i.divNat < j.divNat
  · have hlt' := Fin.lt_def.mp hlt
    rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hlt.ne',
      sub_zero]
  · by_cases heq : i.divNat = j.divNat
    · rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right (by rw [heq]; omega),
        ite_eq_right (by rw [heq]; omega), ite_eq_left heq.symm, sub_div]
    · have hgt : j.divNat.1 < i.divNat.1 :=
        lt_of_le_of_ne (Fin.le_def.mp (le_of_not_gt hlt)) (fun h ↦ heq (Fin.ext h.symm))
      by_cases hsub : j.divNat.1 + 1 = i.divNat.1
      · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right (by omega), ite_eq_left hsub,
          ite_eq_left hsub, rkrlsBlockE_apply, rkrlsBlockM_apply]
        by_cases hi0 : i.modNat.1 = 0
        · rw [ite_eq_left hi0, ite_eq_left hi0]; ring
        · rw [ite_eq_right hi0, ite_eq_right hi0, sub_self, neg_zero, zero_div]
      · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_left (by omega), ite_eq_right hsub, sub_self]
/-- For `2 ≤ s` and `1 ≤ r`, the adjoint weights `\bar b^{(r)}` equal `(b - a) / r` on the final
block `r - 1` and `0` on all earlier blocks. -/
theorem rkrlsAdjointTableau_weights_eq (T : ButcherTableau s) {r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    (i : Fin (r * s)) : (rkrlsAdjointTableau T r).weights i =
      if i.divNat.1 = r - 1 then (T.weights i.modNat - lastRowVec T i.modNat) / r else 0 := by
  have hs0 : 0 < s := by omega
  let last : Fin (r * s) := ⟨r * s - 1, Nat.sub_lt (Nat.mul_pos hr hs0) zero_lt_one⟩
  rw [rkrlsAdjointTableau_weights_apply, ← rkrlsAdjointTableau_matrix_apply (i := last),
    rkrlsAdjointTableau_matrix_block, ite_eq_right (by
      rw [Fin.lt_def, last_divNat_val hr hs0]; exact Nat.not_lt.mpr (Nat.le_pred_of_lt i.divNat.2))]
  by_cases hlast : i.divNat.1 = r - 1
  · have hmod : last.modNat = ⟨s - 1, Nat.sub_lt hs0 zero_lt_one⟩ :=
      Fin.ext (last_modNat_val hr hs0)
    rw [ite_eq_left (Fin.ext (by rw [last_divNat_val hr hs0, hlast])), ite_eq_left hlast, hmod,
      ← lastRowVec_apply T hs0 i.modNat]
  · rw [ite_eq_right (fun h ↦ hlast ((Fin.ext_iff.mp h).symm.trans (last_divNat_val hr hs0))),
      ite_eq_right hlast]
    by_cases hsub : i.divNat.1 + 1 = last.divNat.1
    · rw [ite_eq_left hsub, rkrlsBlockM_apply, last_modNat_val hr hs0]
      simp [show s - 1 ≠ 0 by omega]
    · rw [ite_eq_right hsub]
/-- For `0 < s`, `1 ≤ r`, node-consistent order-1 `T` with `c_{s-1} = 1`, the adjoint nodes
`\bar c^{(r)}` in block `I` equal `((r - I.1) - c) / r`. -/
theorem rkrlsAdjointTableau_nodes_eq {T : ButcherTableau s} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r)
    (ho1 : T.IsOrderOne) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1) (i : Fin (r * s)) :
    (rkrlsAdjointTableau T r).nodes i = (((r - i.divNat.1 : ℕ) : ℝ) - T.nodes i.modNat) / r := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rkrlsAdjointTableau_nodes_apply, Finset.sum_sub_distrib,
    isOrderOne_iff.mp (isOrderOne_rkrlsComposedTableau ho1 hr)]
  have hA : (∑ j : Fin (r * s), (rkrlsComposedTableau T r).matrix i j) =
      ((i.divNat.1 : ℝ) + T.nodes i.modNat) / r := by
    rw [← rkrlsComposedTableau_nodes_apply T r i]
    exact (isNodeConsistent_iff.mp (isNodeConsistent_rkrlsComposedTableau hnc ho1 hs hcs hr) i).symm
  rw [hA, Nat.cast_sub i.divNat.2.le]; field_simp; ring

end AdjointMethod

section AdjointDuality
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact stage-solution duality: for `1 ≤ r`, `0 < s`, and explicit `T`, the composed RKRLS stage
vector `Y` with forward step `r * h` from `y₀` solves the stage equation of
`T.rkrlsAdjointTableau r` with backward step `-(r * h)` from `y_r`. -/
theorem isStageSolution_rkrlsAdjointTableau_explicitStages {T : ButcherTableau s}
    (hT : T.IsExplicit) {r : ℕ} (_hr : 1 ≤ r) (_hs : 0 < s) (f : E → E) (h : ℝ) (y₀ : E) :
    let Y := (rkrlsComposedTableau T r).explicitStages f ((r : ℝ) * h) y₀
    let yr := (rkrlsComposedTableau T r).explicitStep f ((r : ℝ) * h) y₀
    (rkrlsAdjointTableau T r).IsStageSolution f (-((r : ℝ) * h)) yr Y := by
  intro Y yr; rw [isStageSolution_iff_forall]; intro i
  have hY := isStageSolution_explicitStages (isExplicit_rkrlsComposedTableau hT r) f
    ((r : ℝ) * h) y₀
  have hyr := explicitStep_eq_add_smul (rkrlsComposedTableau T r) f ((r : ℝ) * h) y₀
  calc yr + (-((r : ℝ) * h)) • ∑ j, (rkrlsAdjointTableau T r).matrix i j • f (Y j)
      = y₀ + ((r : ℝ) * h) • ((∑ j, (rkrlsComposedTableau T r).weights j • f (Y j)) - ∑ j,
          ((rkrlsComposedTableau T r).weights j - (rkrlsComposedTableau T r).matrix i j) •
            f (Y j)) := by
        simp_rw [rkrlsAdjointTableau_matrix_apply]
        rw [show yr = _ from hyr, neg_smul, ← sub_eq_add_neg, add_sub_assoc, ← smul_sub]
    _ = y₀ + ((r : ℝ) * h) • ∑ j, (rkrlsComposedTableau T r).matrix i j • f (Y j) := by
        congr 2; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, sub_sub_cancel]
    _ = Y i := isStageSolution_iff_forall.mp hY i
/-- Exact readout duality: under `1 ≤ r`, `0 < s`, and explicit `T`, the final composed stage
`Y_{rs-1}` equals the output of `T.rkrlsAdjointTableau r` applied at backward step `-(r * h)` from
`y_r` with stage vector `Y`. -/
theorem explicitStages_last_eq_stageOut_rkrlsAdjointTableau {T : ButcherTableau s}
    (hT : T.IsExplicit) {r : ℕ} (hr : 1 ≤ r) (hs : 0 < s) (f : E → E) (h : ℝ) (y₀ : E) :
    let Y := (rkrlsComposedTableau T r).explicitStages f ((r : ℝ) * h) y₀
    let yr := (rkrlsComposedTableau T r).explicitStep f ((r : ℝ) * h) y₀
    Y ⟨r * s - 1, Nat.sub_lt (Nat.mul_pos hr hs) zero_lt_one⟩ =
      (rkrlsAdjointTableau T r).stageOut f (-((r : ℝ) * h)) yr Y := by
  intro Y yr; let last : Fin (r * s) := ⟨r * s - 1, Nat.sub_lt (Nat.mul_pos hr hs) zero_lt_one⟩
  have hsol := isStageSolution_iff_forall.mp
    (isStageSolution_rkrlsAdjointTableau_explicitStages hT hr hs f h y₀) last
  rw [stageOut_apply]; refine hsol.symm.trans ?_; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rkrlsAdjointTableau_weights_apply, rkrlsAdjointTableau_matrix_apply]
/-- For `2 ≤ s` and `1 ≤ r`, the second carried RKRLS iterate `y_{r,1}` equals the adjoint method
readout `(T.rkrlsAdjointTableau r).stageOut f (-(r * h)) y_r Y`. -/
theorem rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau {T : ButcherTableau s}
    (hT : T.IsExplicit) {r : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) (f : E → E) (h : ℝ) (y₀ : E) :
    let Y := (rkrlsComposedTableau T r).explicitStages f ((r : ℝ) * h) y₀
    let yr := ((rkrlsStep T f h)^[r] (y₀, y₀)).1
    ((rkrlsStep T f h)^[r] (y₀, y₀)).2 =
      (rkrlsAdjointTableau T r).stageOut f (-((r : ℝ) * h)) yr Y := by
  have hs0 : 0 < s := by omega
  intro Y yr
  rw [show yr = (rkrlsComposedTableau T r).explicitStep f ((r : ℝ) * h) y₀ from
    (explicitStep_rkrlsComposedTableau_eq_rkrlsRollout hT hs0 hr f h y₀).symm,
    ← explicitStages_rkrlsComposedTableau_last_eq_rkrlsRollout hT hs hr f h y₀]
  exact explicitStages_last_eq_stageOut_rkrlsAdjointTableau hT hr hs0 f h y₀
end AdjointDuality
end ButcherTableau

/-! ### Non-Vacuity Witness on Classical Explicit Heun -/

section ComposedWitnesses
open ButcherTableau
/-- The 2-step composed RKRLS tableau of `heunTableau` (`s = 2`, `c₁ = 1`) is explicit and
node-consistent. -/
theorem heunTableau_rkrlsComposed_explicit_and_nodeConsistent :
    (rkrlsComposedTableau heunTableau 2).IsExplicit ∧
      (rkrlsComposedTableau heunTableau 2).IsNodeConsistent :=
  ⟨ButcherTableau.isExplicit_rkrlsComposedTableau heunTableau_isExplicit 2,
    ButcherTableau.isNodeConsistent_rkrlsComposedTableau heunTableau_isNodeConsistent
      heunTableau_isOrderOne (by omega) heunTableau_nodes_one (by omega)⟩
/-- On any real module `E`, the 2-step `heunTableau.rkrlsComposedTableau 2` macro-step of size
`2 * h` agrees with 2 RKRLS steps of `heunTableau` from `(y₀, y₀)` and obeys adjoint duality. -/
theorem heunTableau_rkrls_twoStep_duality {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) :
    (rkrlsComposedTableau heunTableau 2).explicitStep f ((2 : ℝ) * h) y₀ =
        ((rkrlsStep heunTableau f h)^[2] (y₀, y₀)).1 ∧
      ((rkrlsStep heunTableau f h)^[2] (y₀, y₀)).2 = (rkrlsAdjointTableau heunTableau 2).stageOut f
        (-((2 : ℝ) * h)) ((rkrlsStep heunTableau f h)^[2] (y₀, y₀)).1
        ((rkrlsComposedTableau heunTableau 2).explicitStages f ((2 : ℝ) * h) y₀) :=
  ⟨ButcherTableau.explicitStep_rkrlsComposedTableau_eq_rkrlsRollout heunTableau_isExplicit
      (by omega) (by omega) f h y₀,
    ButcherTableau.rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau heunTableau_isExplicit
      (by omega) le_rfl f h y₀⟩
end ComposedWitnesses

end Papers.arxiv_2607_06788
