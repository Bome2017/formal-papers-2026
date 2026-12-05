module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.PolicyGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Deterministic Weight-Space Policy Gradient Dynamics and Sign-Crossing Bounds

This module formalizes Section 4 (`\label{section_weights_level}`) of Jhojan A. Rodriguez-Gil and
César A. Uribe, *Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar
LQR* (`arXiv:2604.22138v2`, `main.tex`, up to `\end{document}`),
proved entirely under standard Lean axioms:

- Remark 2 (`\label{remark_relu_subgradient}`): weight-space updates `reluCostGradW` /
  `reluCostGradV` with `σ'(0) = 0`, steps `reluGradStepW` / `reluGradStepV`, iterates
  `reluGradIterW` / `reluGradIterV`, frozen-neuron lemmas at `w_j = 0`, and partial derivatives of
  `effectiveGain1 K₀` / `effectiveGain2 K₀` away from `w_j = 0`.
- Eq. `\label{eq_weight_defs}` and Proposition 1 (`\label{proposition_approx_update}`): strict
  sign-crossing sets `crossPosToNeg` ($\mathscr{H}_{1,k}$) and `crossNegToPos`
  ($\mathscr{H}_{2,k}$), crossing mass `crossingMass` ($\Xi_k$), half-line neuron masses
  `posSideMass` ($\mathcal{G}_{1,k}$) and `negSideMass` ($\mathcal{G}_{2,k}$), no-crossing gains
  `noCrossGains` ($\overline{\mathbf{K}}_{\theta_{k+1}}$) and `checkGains`
  ($\check{\mathbf{K}}_{\theta_{k+1}}$), error `crossingError` ($\mathbf{e}_k$), preconditioner
  `precondDiag` ($D_k$), second-order correction `secondOrderVec` ($h_k$), and exact update rules.
- Remark 3 (`\label{remark_balancedness}`) and Eq. `\label{eq_coupled_gain_mass}`: discrete
  balancedness and coupled gain-mass identities (`neuron_sq_diff_step`, `neuron_sq_add_step`,
  `coupled_residualGain_posSideMass_step`, `coupled_residualGain_negSideMass_step`).
- Eq. `\label{eq_bad_sets}` and Lemma 4 (`\label{lemma_sign_stability}`): crossing-error bound
  `norm_crossingError_le`, threshold `badWThreshold` ($\varpi$) paired with `initSmallWSet`
  ($\mathcal{S}_w$), `initLargeVSet` ($\mathcal{S}_v$), and masses `initBadMassW` / `initBadMassV`
  from `Basic.lean`, and uniform trajectory bounds (`neuron_norm_le_exp_mul`, `neuron_w_drift_le`,
  `crossingSet_subset_badSet`, `crossingMass_le_bound`).

## Main declarations

- `Papers.«arxiv-2604.22138».reluCostGradW`, `Papers.«arxiv-2604.22138».reluCostGradV`,
  `Papers.«arxiv-2604.22138».reluGradStepW`, `Papers.«arxiv-2604.22138».reluGradStepV`,
  `Papers.«arxiv-2604.22138».reluGradIterW`, `Papers.«arxiv-2604.22138».reluGradIterV`,
  `Papers.«arxiv-2604.22138».reluCostGradW_of_w_eq_zero`,
  `Papers.«arxiv-2604.22138».reluCostGradV_of_w_eq_zero`,
  `Papers.«arxiv-2604.22138».reluGradStepW_of_w_eq_zero`,
  `Papers.«arxiv-2604.22138».reluGradStepV_of_w_eq_zero`,
  `Papers.«arxiv-2604.22138».reluGradIterW_of_w_eq_zero`,
  `Papers.«arxiv-2604.22138».hasPartialDeriv_effectiveGain1_w`,
  `Papers.«arxiv-2604.22138».hasPartialDeriv_effectiveGain1_v`,
  `Papers.«arxiv-2604.22138».hasPartialDeriv_effectiveGain2_w`,
  `Papers.«arxiv-2604.22138».hasPartialDeriv_effectiveGain2_v`,
  `Papers.«arxiv-2604.22138».reluCostGradW_eq_chainRule`,
  `Papers.«arxiv-2604.22138».reluCostGradV_eq_chainRule`,
  `Papers.«arxiv-2604.22138».hasDerivAt_comp_effectiveGains_w`,
  `Papers.«arxiv-2604.22138».hasDerivAt_comp_effectiveGains_v`.
- `Papers.«arxiv-2604.22138».crossPosToNeg`, `Papers.«arxiv-2604.22138».crossNegToPos`,
  `Papers.«arxiv-2604.22138».crossingMass`, `Papers.«arxiv-2604.22138».posSideMass`,
  `Papers.«arxiv-2604.22138».negSideMass`, `Papers.«arxiv-2604.22138».noCrossGain1`,
  `Papers.«arxiv-2604.22138».noCrossGain2`, `Papers.«arxiv-2604.22138».noCrossGains`,
  `Papers.«arxiv-2604.22138».checkGain1`, `Papers.«arxiv-2604.22138».checkGain2`,
  `Papers.«arxiv-2604.22138».checkGains`, `Papers.«arxiv-2604.22138».crossingError`,
  `Papers.«arxiv-2604.22138».precondDiag`, `Papers.«arxiv-2604.22138».secondOrderVec`,
  `Papers.«arxiv-2604.22138».noCrossGains_step_eq`, `Papers.«arxiv-2604.22138».checkGains_step_eq`,
  `Papers.«arxiv-2604.22138».effectiveGains_step_eq`,
  `Papers.«arxiv-2604.22138».effectiveGains_step_eq_twoGain`.
- `Papers.«arxiv-2604.22138».neuron_sq_diff_step`, `Papers.«arxiv-2604.22138».neuron_sq_add_step`,
  `Papers.«arxiv-2604.22138».coupled_residualGain_posSideMass_step`,
  `Papers.«arxiv-2604.22138».coupled_residualGain_negSideMass_step`.
- `Papers.«arxiv-2604.22138».norm_crossingError_le`, `Papers.«arxiv-2604.22138».badWThreshold`,
  `Papers.«arxiv-2604.22138».crossingMassBound`, `Papers.«arxiv-2604.22138».neuron_norm_le_exp_mul`,
  `Papers.«arxiv-2604.22138».neuron_w_drift_le`,
  `Papers.«arxiv-2604.22138».crossingSet_subset_badSet`,
  `Papers.«arxiv-2604.22138».crossingMass_le_bound`
  (using `initSmallWSet`, `initLargeVSet`, `initBadMassW`, and `initBadMassV` from `Basic.lean`).

## Source correspondence

- `main.tex` (`\label{section_weights_level}`): Remark 2
  `\label{remark_relu_subgradient}`, Eq. `\label{eq_weight_defs}`, Proposition 1
  `\label{proposition_approx_update}`, Remark 3 `\label{remark_balancedness}`, Eq.
  `\label{eq_coupled_gain_mass}`, Eq. `\label{eq_bad_sets}`, Lemma 4
  `\label{lemma_sign_stability}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Real Topology
open scoped Matrix BigOperators InnerProductSpace

namespace Papers.arxiv_2604_22138

/-! ### Weight-space gradients and iterates (`remark_relu_subgradient`) -/

/-- Weight-space policy gradient component `∂ 𝓙(θ) / ∂ w_j` with `σ'(0) = 0`. -/
def reluCostGradW (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m) : ℝ :=
  let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  if 0 < w j then v j * g 0 else if w j < 0 then v j * g 1 else 0

/-- Defining formula for `reluCostGradW`. -/
theorem reluCostGradW_def (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ)
    (j : Fin m) :
    reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ w v j =
      let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
      if 0 < w j then v j * g 0 else if w j < 0 then v j * g 1 else 0 := rfl

/-- Weight-space policy gradient component `∂ 𝓙(θ) / ∂ v_j` with `σ'(0) = 0`. -/
def reluCostGradV (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m) : ℝ :=
  let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  if 0 < w j then w j * g 0 else if w j < 0 then w j * g 1 else 0

/-- Defining formula for `reluCostGradV`. -/
theorem reluCostGradV_def (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ)
    (j : Fin m) :
    reluCostGradV a b q r γ σ₁Sq σ₂Sq K₀ w v j =
      let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
      if 0 < w j then w j * g 0 else if w j < 0 then w j * g 1 else 0 := rfl

/-- Remark 2 (`remark_relu_subgradient`): when `w_j = 0`, `reluCostGradW` vanishes. -/
theorem reluCostGradW_of_w_eq_zero {a b q r γ σ₁Sq σ₂Sq K₀ : ℝ} {m : ℕ} {w v : Fin m → ℝ}
    {j : Fin m} (hw : w j = 0) :
    reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ w v j = 0 := by
  rw [reluCostGradW_def]
  simp [hw]

/-- Remark 2 (`remark_relu_subgradient`): when `w_j = 0`, `reluCostGradV` vanishes. -/
theorem reluCostGradV_of_w_eq_zero {a b q r γ σ₁Sq σ₂Sq K₀ : ℝ} {m : ℕ} {w v : Fin m → ℝ}
    {j : Fin m} (hw : w j = 0) :
    reluCostGradV a b q r γ σ₁Sq σ₂Sq K₀ w v j = 0 := by
  rw [reluCostGradV_def]
  simp [hw]

/-- One policy-gradient step on the first-layer weight `w_j` with step size `η`. -/
def reluGradStepW (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m) : ℝ :=
  w j - η * reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ w v j

/-- Defining formula for `reluGradStepW`. -/
theorem reluGradStepW_def (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w v : Fin m → ℝ)
    (j : Fin m) :
    reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j =
      w j - η * reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ w v j := rfl

/-- One policy-gradient step on the second-layer weight `v_j` with step size `η`. -/
def reluGradStepV (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m) : ℝ :=
  v j - η * reluCostGradV a b q r γ σ₁Sq σ₂Sq K₀ w v j

/-- Defining formula for `reluGradStepV`. -/
theorem reluGradStepV_def (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w v : Fin m → ℝ)
    (j : Fin m) :
    reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j =
      v j - η * reluCostGradV a b q r γ σ₁Sq σ₂Sq K₀ w v j := rfl

/-- Remark 2 (`remark_relu_subgradient`): a neuron with `w_j = 0` stays at `0` under
`reluGradStepW`. -/
theorem reluGradStepW_of_w_eq_zero {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ} {w v : Fin m → ℝ}
    {j : Fin m} (hw : w j = 0) :
    reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j = 0 := by
  rw [reluGradStepW_def, reluCostGradW_of_w_eq_zero hw, hw, mul_zero, sub_zero]

/-- Remark 2 (`remark_relu_subgradient`): a neuron with `w_j = 0` keeps `v_j` unchanged under
`reluGradStepV`. -/
theorem reluGradStepV_of_w_eq_zero {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ} {w v : Fin m → ℝ}
    {j : Fin m} (hw : w j = 0) :
    reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j = v j := by
  rw [reluGradStepV_def, reluCostGradV_of_w_eq_zero hw, mul_zero, sub_zero]

mutual
  /-- Recursive `k`-step first-layer weight iterate `w_k` starting from `(w₀, v₀)`. -/
  def reluGradIterW (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w₀ v₀ : Fin m → ℝ) :
      ℕ → Fin m → ℝ
    | 0 => w₀
    | k + 1 =>
        reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η
          (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k)

  /-- Recursive `k`-step second-layer weight iterate `v_k` starting from `(w₀, v₀)`. -/
  def reluGradIterV (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w₀ v₀ : Fin m → ℝ) :
      ℕ → Fin m → ℝ
    | 0 => v₀
    | k + 1 =>
        reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η
          (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k)
end

/-- Initial first-layer iterate `reluGradIterW ... 0 = w₀`. -/
@[simp, grind =]
theorem reluGradIterW_zero (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w₀ v₀ : Fin m → ℝ) :
    reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ 0 = w₀ := rfl

/-- Initial second-layer iterate `reluGradIterV ... 0 = v₀`. -/
@[simp, grind =]
theorem reluGradIterV_zero (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w₀ v₀ : Fin m → ℝ) :
    reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ 0 = v₀ := rfl

/-- Step recurrence for `reluGradIterW`. -/
@[simp, grind =]
theorem reluGradIterW_succ (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w₀ v₀ : Fin m → ℝ)
    (k : ℕ) :
    reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ (k + 1) =
      reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k) := rfl

/-- Step recurrence for `reluGradIterV`. -/
@[simp, grind =]
theorem reluGradIterV_succ (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w₀ v₀ : Fin m → ℝ)
    (k : ℕ) :
    reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ (k + 1) =
      reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k) := rfl

private lemma reluGradIter_of_w_eq_zero_aux {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ}
    {w₀ v₀ : Fin m → ℝ} {j : Fin m} (hw : w₀ j = 0) (k : ℕ) :
    reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k j = 0 ∧
      reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k j = v₀ j := by
  induction k with
  | zero => exact ⟨hw, rfl⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [reluGradIterW_succ, reluGradStepW_of_w_eq_zero ih.1]
    · rw [reluGradIterV_succ, reluGradStepV_of_w_eq_zero ih.1, ih.2]

/-- Remark 2 (`remark_relu_subgradient`): a neuron with `w_{j,0} = 0` remains frozen at `0` for
all gradient-descent steps `k`. -/
theorem reluGradIterW_of_w_eq_zero {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ} {w₀ v₀ : Fin m → ℝ}
    {j : Fin m} (hw : w₀ j = 0) (k : ℕ) :
    reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k j = 0 :=
  (reluGradIter_of_w_eq_zero_aux hw k).1

/-- Remark 2 (`remark_relu_subgradient`): a neuron with `w_{j,0} = 0` keeps `v₀ j` frozen for
all steps `k`. -/
theorem reluGradIterV_of_w_eq_zero {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ} {w₀ v₀ : Fin m → ℝ}
    {j : Fin m} (hw : w₀ j = 0) (k : ℕ) :
    reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k j = v₀ j :=
  (reluGradIter_of_w_eq_zero_aux hw k).2

private lemma posIndexSet_update_of_pos {m : ℕ} (w : Fin m → ℝ) (j : Fin m) {t : ℝ} (ht : 0 < t)
    (hw : 0 < w j) : posIndexSet (Function.update w j t) = posIndexSet w := by
  ext i; simp only [mem_posIndexSet]; by_cases hij : i = j <;> simp [hij, ht, hw]

private lemma posIndexSet_update_of_neg {m : ℕ} (w : Fin m → ℝ) (j : Fin m) {t : ℝ} (ht : t < 0)
    (hw : w j < 0) : posIndexSet (Function.update w j t) = posIndexSet w := by
  ext i; simp only [mem_posIndexSet]
  by_cases hij : i = j <;> simp [hij, not_lt.mpr ht.le, not_lt.mpr hw.le]

private lemma negIndexSet_update_of_pos {m : ℕ} (w : Fin m → ℝ) (j : Fin m) {t : ℝ} (ht : 0 < t)
    (hw : 0 < w j) : negIndexSet (Function.update w j t) = negIndexSet w := by
  ext i; simp only [mem_negIndexSet]
  by_cases hij : i = j <;> simp [hij, not_lt.mpr ht.le, not_lt.mpr hw.le]

private lemma negIndexSet_update_of_neg {m : ℕ} (w : Fin m → ℝ) (j : Fin m) {t : ℝ} (ht : t < 0)
    (hw : w j < 0) : negIndexSet (Function.update w j t) = negIndexSet w := by
  ext i; simp only [mem_negIndexSet]; by_cases hij : i = j <;> simp [hij, ht, hw]

private lemma hasPartialDeriv_sum_v (K₀ : ℝ) {m : ℕ} (S : Finset (Fin m)) (w v : Fin m → ℝ)
    (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ K₀ + ∑ i ∈ S, Function.update v j t i * w i)
      (if j ∈ S then w j else 0) (v j) := by
  by_cases hj : j ∈ S
  · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hj hn)]
    set c := K₀ + ∑ i ∈ S.erase j, v i * w i
    have hlin : HasDerivAt (fun t : ℝ ↦ c + t * w j) (w j) (v j) := by
      simpa using ((hasDerivAt_id (v j)).mul_const (w j)).const_add c
    have heq : (fun t : ℝ ↦ K₀ + ∑ i ∈ S, Function.update v j t i * w i) =
        fun t : ℝ ↦ c + t * w j := by
      ext t
      rw [← Finset.add_sum_erase _ _ hj, Function.update_self]
      have hrest : ∑ i ∈ S.erase j, Function.update v j t i * w i = ∑ i ∈ S.erase j, v i * w i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [hrest]; dsimp [c]; ring
    rw [heq]; exact hlin
  · rw [ite_eq_right_iff.2 (fun hp ↦ absurd hp hj)]
    have heq : (fun t : ℝ ↦ K₀ + ∑ i ∈ S, Function.update v j t i * w i) =
        fun _ ↦ K₀ + ∑ i ∈ S, v i * w i := by
      ext t; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
      simp [hij]
    rw [heq]; exact hasDerivAt_const (v j) _

/-- Partial derivative `∂ K_{1,θ} / ∂ w_j = v_j * 1_{0 < w_j}` away from `w_j = 0`. -/
theorem hasPartialDeriv_effectiveGain1_w (K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m)
    (hw : w j ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ effectiveGain1 K₀ (Function.update w j t) v)
      (if 0 < w j then v j else 0) (w j) := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hnot : ¬ (0 < w j) := not_lt.mpr hneg.le
    rw [ite_eq_right_iff.2 (fun hp ↦ absurd hp hnot)]
    have hev : (fun t : ℝ ↦ effectiveGain1 K₀ (Function.update w j t) v) =ᶠ[𝓝 (w j)]
        fun _ ↦ effectiveGain1 K₀ w v := by
      filter_upwards [eventually_lt_nhds hneg] with t ht
      rw [effectiveGain1_def, effectiveGain1_def, residualGain1_def, residualGain1_def,
        posIndexSet_update_of_neg w j ht hneg]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mem_posIndexSet] at hi
      simp [show i ≠ j from fun h ↦ by subst h; exact hnot hi]
    exact (hasDerivAt_const (w j) (effectiveGain1 K₀ w v)).congr_of_eventuallyEq hev
  · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hpos hn)]
    set c := K₀ + ∑ i ∈ (posIndexSet w).erase j, v i * w i
    have hlin : HasDerivAt (fun t : ℝ ↦ c + v j * t) (v j) (w j) := by
      simpa using ((hasDerivAt_id (w j)).const_mul (v j)).const_add c
    have hev : (fun t : ℝ ↦ effectiveGain1 K₀ (Function.update w j t) v) =ᶠ[𝓝 (w j)]
        fun t : ℝ ↦ c + v j * t := by
      filter_upwards [eventually_gt_nhds hpos] with t ht
      rw [effectiveGain1_def, residualGain1_def, posIndexSet_update_of_pos w j ht hpos,
        ← Finset.add_sum_erase _ _ ((mem_posIndexSet w j).2 hpos), Function.update_self]
      have hrest : ∑ i ∈ (posIndexSet w).erase j, v i * Function.update w j t i =
          ∑ i ∈ (posIndexSet w).erase j, v i * w i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [hrest]; dsimp [c]; ring
    exact hlin.congr_of_eventuallyEq hev

/-- Partial derivative `∂ K_{1,θ} / ∂ v_j = w_j * 1_{0 < w_j}`. -/
theorem hasPartialDeriv_effectiveGain1_v (K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ effectiveGain1 K₀ w (Function.update v j t))
      (if 0 < w j then w j else 0) (v j) := by
  simpa only [effectiveGain1_def, residualGain1_def, mem_posIndexSet] using
    hasPartialDeriv_sum_v K₀ (posIndexSet w) w v j

/-- Partial derivative `∂ K_{2,θ} / ∂ w_j = v_j * 1_{w_j < 0}` away from `w_j = 0`. -/
theorem hasPartialDeriv_effectiveGain2_w (K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m)
    (hw : w j ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ effectiveGain2 K₀ (Function.update w j t) v)
      (if w j < 0 then v j else 0) (w j) := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hneg hn)]
    set c := K₀ + ∑ i ∈ (negIndexSet w).erase j, v i * w i
    have hlin : HasDerivAt (fun t : ℝ ↦ c + v j * t) (v j) (w j) := by
      simpa using ((hasDerivAt_id (w j)).const_mul (v j)).const_add c
    have hev : (fun t : ℝ ↦ effectiveGain2 K₀ (Function.update w j t) v) =ᶠ[𝓝 (w j)]
        fun t : ℝ ↦ c + v j * t := by
      filter_upwards [eventually_lt_nhds hneg] with t ht
      rw [effectiveGain2_def, residualGain2_def, negIndexSet_update_of_neg w j ht hneg,
        ← Finset.add_sum_erase _ _ ((mem_negIndexSet w j).2 hneg), Function.update_self]
      have hrest : ∑ i ∈ (negIndexSet w).erase j, v i * Function.update w j t i =
          ∑ i ∈ (negIndexSet w).erase j, v i * w i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [hrest]; dsimp [c]; ring
    exact hlin.congr_of_eventuallyEq hev
  · have hnot : ¬ (w j < 0) := not_lt.mpr hpos.le
    rw [ite_eq_right_iff.2 (fun hp ↦ absurd hp hnot)]
    have hev : (fun t : ℝ ↦ effectiveGain2 K₀ (Function.update w j t) v) =ᶠ[𝓝 (w j)]
        fun _ ↦ effectiveGain2 K₀ w v := by
      filter_upwards [eventually_gt_nhds hpos] with t ht
      rw [effectiveGain2_def, effectiveGain2_def, residualGain2_def, residualGain2_def,
        negIndexSet_update_of_pos w j ht hpos]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mem_negIndexSet] at hi
      simp [show i ≠ j from fun h ↦ by subst h; exact hnot hi]
    exact (hasDerivAt_const (w j) (effectiveGain2 K₀ w v)).congr_of_eventuallyEq hev

/-- Partial derivative `∂ K_{2,θ} / ∂ v_j = w_j * 1_{w_j < 0}`. -/
theorem hasPartialDeriv_effectiveGain2_v (K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ effectiveGain2 K₀ w (Function.update v j t))
      (if w j < 0 then w j else 0) (v j) := by
  simpa only [effectiveGain2_def, residualGain2_def, mem_negIndexSet] using
    hasPartialDeriv_sum_v K₀ (negIndexSet w) w v j

/-- Chain-rule decomposition of `reluCostGradW` into the Jacobian transpose times `policyGrad`. -/
theorem reluCostGradW_eq_chainRule (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ)
    (j : Fin m) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ w v j =
      g 0 * (if 0 < w j then v j else 0) + g 1 * (if w j < 0 then v j else 0) := by
  dsimp only; rw [reluCostGradW_def]
  rcases lt_trichotomy 0 (w j) with hp | h0 | hn
  · simp [hp, not_lt.mpr hp.le, mul_comm]
  · simp [← h0]
  · simp [hn, not_lt.mpr hn.le, mul_comm]

/-- Chain-rule decomposition of `reluCostGradV` into the Jacobian transpose times `policyGrad`. -/
theorem reluCostGradV_eq_chainRule (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ)
    (j : Fin m) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    reluCostGradV a b q r γ σ₁Sq σ₂Sq K₀ w v j =
      g 0 * (if 0 < w j then w j else 0) + g 1 * (if w j < 0 then w j else 0) := by
  dsimp only; rw [reluCostGradV_def]
  rcases lt_trichotomy 0 (w j) with hp | h0 | hn
  · simp [hp, not_lt.mpr hp.le, mul_comm]
  · simp [← h0]
  · simp [hn, not_lt.mpr hn.le, mul_comm]

private lemma hasFDerivAt_twoGain (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ twoGain q.1 q.2)
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ![(1 : ℝ), 0] +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ![(0 : ℝ), 1])) p := by
  have hmap : (fun q : ℝ × ℝ ↦ twoGain q.1 q.2) =
      fun q : ℝ × ℝ ↦
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm (q.1 • ![(1 : ℝ), 0] + q.2 • ![(0 : ℝ), 1]) := by
    ext q i; fin_cases i <;> simp [twoGain]
  rw [hmap]
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp p
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const ![(1 : ℝ), 0]).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const ![(0 : ℝ), 1]))

private lemma hasDerivAt_effectiveGains_w (K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m)
    (hw : w j ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ effectiveGains K₀ (Function.update w j t) v)
      (twoGain (if 0 < w j then v j else 0) (if w j < 0 then v j else 0)) (w j) := by
  have hd1 := hasPartialDeriv_effectiveGain1_w K₀ w v j hw
  have hd2 := hasPartialDeriv_effectiveGain2_w K₀ w v j hw
  have hcomp :=
    ((hasFDerivAt_twoGain _).comp (w j) (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt)).hasDerivAt
  convert hcomp using 1
  · ext t; rfl
  · ext i; fin_cases i <;> simp [twoGain] <;> split_ifs <;> simp_all

private lemma hasDerivAt_effectiveGains_v (K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ effectiveGains K₀ w (Function.update v j t))
      (twoGain (if 0 < w j then w j else 0) (if w j < 0 then w j else 0)) (v j) := by
  have hd1 := hasPartialDeriv_effectiveGain1_v K₀ w v j
  have hd2 := hasPartialDeriv_effectiveGain2_v K₀ w v j
  have hcomp :=
    ((hasFDerivAt_twoGain _).comp (v j) (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt)).hasDerivAt
  convert hcomp using 1
  · ext t; rfl
  · ext i; fin_cases i <;> simp [twoGain] <;> split_ifs <;> simp_all

/-- Differentiating `f ∘ effectiveGains K₀` with respect to `w_j` when `f` has gradient
`policyGrad` and `w_j ≠ 0` yields `reluCostGradW`. -/
theorem hasDerivAt_comp_effectiveGains_w {a b q r γ σ₁Sq σ₂Sq K₀ : ℝ} {m : ℕ}
    (w v : Fin m → ℝ) (j : Fin m) (hw : w j ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : HasGradientAt f (policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v))
      (effectiveGains K₀ w v)) :
    HasDerivAt (fun t : ℝ ↦ f (effectiveGains K₀ (Function.update w j t) v))
      (reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ w v j) (w j) := by
  have hg := hasDerivAt_effectiveGains_w K₀ w v j hw
  have hupd : effectiveGains K₀ (Function.update w j (w j)) v = effectiveGains K₀ w v := by simp
  rw [← hupd] at hf
  convert hf.hasFDerivAt.comp_hasDerivAt (w j) hg using 1
  · rfl
  · rw [reluCostGradW_eq_chainRule, ← InnerProductSpace.toDual_symm_apply,
      LinearIsometryEquiv.symm_apply_apply, inner_twoGain_eq, twoGain_apply_zero,
      twoGain_apply_one]
    simp

/-- Differentiating `f ∘ effectiveGains K₀` with respect to `v_j` when `f` has gradient
`policyGrad` yields `reluCostGradV`. -/
theorem hasDerivAt_comp_effectiveGains_v {a b q r γ σ₁Sq σ₂Sq K₀ : ℝ} {m : ℕ}
    (w v : Fin m → ℝ) (j : Fin m) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : HasGradientAt f (policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v))
      (effectiveGains K₀ w v)) :
    HasDerivAt (fun t : ℝ ↦ f (effectiveGains K₀ w (Function.update v j t)))
      (reluCostGradV a b q r γ σ₁Sq σ₂Sq K₀ w v j) (v j) := by
  have hg := hasDerivAt_effectiveGains_v K₀ w v j
  have hupd : effectiveGains K₀ w (Function.update v j (v j)) = effectiveGains K₀ w v := by simp
  rw [← hupd] at hf
  convert hf.hasFDerivAt.comp_hasDerivAt (v j) hg using 1
  · rfl
  · rw [reluCostGradV_eq_chainRule, ← InnerProductSpace.toDual_symm_apply,
      LinearIsometryEquiv.symm_apply_apply, inner_twoGain_eq, twoGain_apply_zero,
      twoGain_apply_one]
    simp

/-! ### Sign-crossing sets, `checkGains`, preconditioner, and Proposition 1 -/

/-- Neurons crossing from `0 < w_j` to `wNext_j < 0`: `ℋ_{1,k} = ℐ_{1,k} ∩ ℐ_{2,k+1}`. -/
def crossPosToNeg {m : ℕ} (w wNext : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ 0 < w j ∧ wNext j < 0

/-- Defining formula for `crossPosToNeg`. -/
theorem crossPosToNeg_def {m : ℕ} (w wNext : Fin m → ℝ) :
    crossPosToNeg w wNext = Finset.univ.filter fun j ↦ 0 < w j ∧ wNext j < 0 := rfl

/-- Membership characterization for `crossPosToNeg`. -/
@[simp, grind =]
theorem mem_crossPosToNeg {m : ℕ} (w wNext : Fin m → ℝ) (j : Fin m) :
    j ∈ crossPosToNeg w wNext ↔ 0 < w j ∧ wNext j < 0 := by simp [crossPosToNeg]

/-- Neurons crossing from `w_j < 0` to `0 < wNext_j`: `ℋ_{2,k} = ℐ_{2,k} ∩ ℐ_{1,k+1}`. -/
def crossNegToPos {m : ℕ} (w wNext : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ w j < 0 ∧ 0 < wNext j

/-- Defining formula for `crossNegToPos`. -/
theorem crossNegToPos_def {m : ℕ} (w wNext : Fin m → ℝ) :
    crossNegToPos w wNext = Finset.univ.filter fun j ↦ w j < 0 ∧ 0 < wNext j := rfl

/-- Membership characterization for `crossNegToPos`. -/
@[simp, grind =]
theorem mem_crossNegToPos {m : ℕ} (w wNext : Fin m → ℝ) (j : Fin m) :
    j ∈ crossNegToPos w wNext ↔ w j < 0 ∧ 0 < wNext j := by simp [crossNegToPos]

/-- Crossing mass `Ξ_k = ∑_{j ∈ ℋ_{1,k} ∪ ℋ_{2,k}} v_j^2`. -/
def crossingMass {m : ℕ} (w wNext v : Fin m → ℝ) : ℝ :=
  ∑ j ∈ crossPosToNeg w wNext ∪ crossNegToPos w wNext, v j ^ 2

/-- Defining formula for `crossingMass`. -/
theorem crossingMass_def {m : ℕ} (w wNext v : Fin m → ℝ) :
    crossingMass w wNext v = ∑ j ∈ crossPosToNeg w wNext ∪ crossNegToPos w wNext, v j ^ 2 := rfl

/-- Nonnegativity of `crossingMass`. -/
theorem crossingMass_nonneg {m : ℕ} (w wNext v : Fin m → ℝ) : 0 ≤ crossingMass w wNext v := by
  rw [crossingMass_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positive-side neuron mass `𝓖_{1,k} = ∑_{j ∈ ℐ_{1,k}} (w_j^2 + v_j^2)`. -/
def posSideMass {m : ℕ} (w v : Fin m → ℝ) : ℝ :=
  ∑ j ∈ posIndexSet w, (w j ^ 2 + v j ^ 2)

/-- Defining formula for `posSideMass`. -/
theorem posSideMass_def {m : ℕ} (w v : Fin m → ℝ) :
    posSideMass w v = ∑ j ∈ posIndexSet w, (w j ^ 2 + v j ^ 2) := rfl

/-- Nonnegativity of `posSideMass`. -/
theorem posSideMass_nonneg {m : ℕ} (w v : Fin m → ℝ) : 0 ≤ posSideMass w v := by
  rw [posSideMass_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Negative-side neuron mass `𝓖_{2,k} = ∑_{j ∈ ℐ_{2,k}} (w_j^2 + v_j^2)`. -/
def negSideMass {m : ℕ} (w v : Fin m → ℝ) : ℝ :=
  ∑ j ∈ negIndexSet w, (w j ^ 2 + v j ^ 2)

/-- Defining formula for `negSideMass`. -/
theorem negSideMass_def {m : ℕ} (w v : Fin m → ℝ) :
    negSideMass w v = ∑ j ∈ negIndexSet w, (w j ^ 2 + v j ^ 2) := rfl

/-- Nonnegativity of `negSideMass`. -/
theorem negSideMass_nonneg {m : ℕ} (w v : Fin m → ℝ) : 0 ≤ negSideMass w v := by
  rw [negSideMass_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- First no-crossing residual gain `K̄_{1,θ_{k+1}} = ∑_{j ∈ ℐ_{1,k}} w^+_j v^+_j`. -/
def noCrossGain1 {m : ℕ} (w wNext vNext : Fin m → ℝ) : ℝ :=
  ∑ j ∈ posIndexSet w, wNext j * vNext j

/-- Defining formula for `noCrossGain1`. -/
theorem noCrossGain1_def {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    noCrossGain1 w wNext vNext = ∑ j ∈ posIndexSet w, wNext j * vNext j := rfl

/-- Second no-crossing residual gain `K̄_{2,θ_{k+1}} = ∑_{j ∈ ℐ_{2,k}} w^+_j v^+_j`. -/
def noCrossGain2 {m : ℕ} (w wNext vNext : Fin m → ℝ) : ℝ :=
  ∑ j ∈ negIndexSet w, wNext j * vNext j

/-- Defining formula for `noCrossGain2`. -/
theorem noCrossGain2_def {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    noCrossGain2 w wNext vNext = ∑ j ∈ negIndexSet w, wNext j * vNext j := rfl

/-- No-crossing residual two-gain vector `K̄_{θ_{k+1}} = (K̄_{1,θ_{k+1}}, K̄_{2,θ_{k+1}})`. -/
def noCrossGains {m : ℕ} (w wNext vNext : Fin m → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  twoGain (noCrossGain1 w wNext vNext) (noCrossGain2 w wNext vNext)

/-- Defining formula for `noCrossGains`. -/
theorem noCrossGains_def {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    noCrossGains w wNext vNext =
      twoGain (noCrossGain1 w wNext vNext) (noCrossGain2 w wNext vNext) := rfl

/-- First coordinate of `noCrossGains`. -/
@[simp, grind =]
theorem noCrossGains_apply_zero {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    noCrossGains w wNext vNext 0 = noCrossGain1 w wNext vNext := rfl

/-- Second coordinate of `noCrossGains`. -/
@[simp, grind =]
theorem noCrossGains_apply_one {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    noCrossGains w wNext vNext 1 = noCrossGain2 w wNext vNext := rfl

/-- First no-crossing effective gain `Ǩ_{1,θ_{k+1}} = K₀ + K̄_{1,θ_{k+1}}`. -/
def checkGain1 (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) : ℝ :=
  K₀ + noCrossGain1 w wNext vNext

/-- Defining formula for `checkGain1`. -/
theorem checkGain1_def (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    checkGain1 K₀ w wNext vNext = K₀ + noCrossGain1 w wNext vNext := rfl

/-- Second no-crossing effective gain `Ǩ_{2,θ_{k+1}} = K₀ + K̄_{2,θ_{k+1}}`. -/
def checkGain2 (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) : ℝ :=
  K₀ + noCrossGain2 w wNext vNext

/-- Defining formula for `checkGain2`. -/
theorem checkGain2_def (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    checkGain2 K₀ w wNext vNext = K₀ + noCrossGain2 w wNext vNext := rfl

/-- No-crossing effective two-gain vector `Ǩ_{θ_{k+1}} = K_b + K̄_{θ_{k+1}}`. -/
def checkGains (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  twoGain K₀ K₀ + noCrossGains w wNext vNext

/-- Defining formula for `checkGains`. -/
theorem checkGains_def (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    checkGains K₀ w wNext vNext = twoGain K₀ K₀ + noCrossGains w wNext vNext := rfl

/-- First coordinate of `checkGains`. -/
@[simp, grind =]
theorem checkGains_apply_zero (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    checkGains K₀ w wNext vNext 0 = checkGain1 K₀ w wNext vNext := rfl

/-- Second coordinate of `checkGains`. -/
@[simp, grind =]
theorem checkGains_apply_one (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    checkGains K₀ w wNext vNext 1 = checkGain2 K₀ w wNext vNext := rfl

/-- Activation-group error vector `e_k = K_{θ_{k+1}} - Ǩ_{θ_{k+1}}`. -/
def crossingError (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  effectiveGains K₀ wNext vNext - checkGains K₀ w wNext vNext

/-- Defining formula for `crossingError`. -/
theorem crossingError_def (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    crossingError K₀ w wNext vNext =
      effectiveGains K₀ wNext vNext - checkGains K₀ w wNext vNext := rfl

/-- First coordinate of `crossingError`. -/
@[simp, grind =]
theorem crossingError_apply_zero (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    crossingError K₀ w wNext vNext 0 =
      effectiveGain1 K₀ wNext vNext - checkGain1 K₀ w wNext vNext := rfl

/-- Second coordinate of `crossingError`. -/
@[simp, grind =]
theorem crossingError_apply_one (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    crossingError K₀ w wNext vNext 1 =
      effectiveGain2 K₀ wNext vNext - checkGain2 K₀ w wNext vNext := rfl

/-- The baseline gain `K₀` cancels in `crossingError`:
`crossingError K₀ w wNext vNext = residualGains wNext vNext - noCrossGains w wNext vNext`. -/
theorem crossingError_eq_residual_sub (K₀ : ℝ) {m : ℕ} (w wNext vNext : Fin m → ℝ) :
    crossingError K₀ w wNext vNext =
      residualGains wNext vNext - noCrossGains w wNext vNext := by
  rw [crossingError_def, effectiveGains_eq_add, checkGains_def]; abel

/-- Diagonal preconditioner matrix `D_k = diag(𝓖_{1,k}, 𝓖_{2,k})`. -/
def precondDiag {m : ℕ} (w v : Fin m → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![posSideMass w v, negSideMass w v]

/-- Defining formula for `precondDiag`. -/
theorem precondDiag_def {m : ℕ} (w v : Fin m → ℝ) :
    precondDiag w v = Matrix.diagonal ![posSideMass w v, negSideMass w v] := rfl

/-- Second-order step vector `h_k = (K̃_{1,θ_k} g_{1,k}^2, K̃_{2,θ_k} g_{2,k}^2)`
(Eq. `eq_weight_defs`). -/
def secondOrderVec (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  twoGain (residualGain1 w v * g 0 ^ 2) (residualGain2 w v * g 1 ^ 2)

/-- Defining formula for `secondOrderVec`. -/
theorem secondOrderVec_def (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) :
    secondOrderVec a b q r γ σ₁Sq σ₂Sq K₀ w v =
      let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
      twoGain (residualGain1 w v * g 0 ^ 2) (residualGain2 w v * g 1 ^ 2) := rfl

/-- First coordinate of `secondOrderVec`. -/
@[grind =]
theorem secondOrderVec_apply_zero (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) :
    secondOrderVec a b q r γ σ₁Sq σ₂Sq K₀ w v 0 =
      residualGain1 w v * policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v) 0 ^ 2 := rfl

/-- Second coordinate of `secondOrderVec`. -/
@[grind =]
theorem secondOrderVec_apply_one (a b q r γ σ₁Sq σ₂Sq K₀ : ℝ) {m : ℕ} (w v : Fin m → ℝ) :
    secondOrderVec a b q r γ σ₁Sq σ₂Sq K₀ w v 1 =
      residualGain2 w v * policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v) 1 ^ 2 := rfl

/-- Exact update formula for the no-crossing residual two-gain vector `K̄_{θ_{k+1}}`
(Proposition 1 proof, `proposition_approx_update`). -/
theorem noCrossGains_step_eq (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w v : Fin m → ℝ) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    noCrossGains w
        (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
        (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) =
      residualGains w v - η • WithLp.toLp 2 (precondDiag w v *ᵥ g) +
        η ^ 2 • secondOrderVec a b q r γ σ₁Sq σ₂Sq K₀ w v := by
  dsimp only
  set g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, noCrossGains_apply_zero, noCrossGain1_def,
      reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, residualGains_apply_zero,
      secondOrderVec_apply_zero, precondDiag_def, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, residualGain1_def, posSideMass_def]
    have hterm : ∀ j ∈ posIndexSet w,
        (w j - η * (if 0 < w j then v j * g 0 else if w j < 0 then v j * g 1 else 0)) *
          (v j - η * (if 0 < w j then w j * g 0 else if w j < 0 then w j * g 1 else 0)) =
        v j * w j - η * (w j ^ 2 + v j ^ 2) * g 0 + η ^ 2 * (v j * w j) * g 0 ^ 2 := by
      intro j hj; rw [mem_posIndexSet] at hj
      simp only [ite_eq_left_iff.2 (fun hn ↦ absurd hj hn)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · simp only [Fin.mk_one, Fin.isValue, noCrossGains_apply_one, noCrossGain2_def,
      reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, residualGains_apply_one,
      secondOrderVec_apply_one, precondDiag_def, Matrix.mulVec_diagonal,
      Matrix.cons_val_one, Matrix.cons_val_zero, residualGain2_def, negSideMass_def]
    have hterm : ∀ j ∈ negIndexSet w,
        (w j - η * (if 0 < w j then v j * g 0 else if w j < 0 then v j * g 1 else 0)) *
          (v j - η * (if 0 < w j then w j * g 0 else if w j < 0 then w j * g 1 else 0)) =
        v j * w j - η * (w j ^ 2 + v j ^ 2) * g 1 + η ^ 2 * (v j * w j) * g 1 ^ 2 := by
      intro j hj; rw [mem_negIndexSet] at hj
      simp only [ite_eq_right_iff.2 (fun hp ↦ absurd hp (not_lt.mpr hj.le)),
        ite_eq_left_iff.2 (fun hn ↦ absurd hj hn)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-- **Proposition 1 (`proposition_approx_update`), first identity**:
`Ǩ_{θ_{k+1}} = K_{θ_k} - η D_k g_k + η^2 h_k`. -/
theorem checkGains_step_eq (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w v : Fin m → ℝ) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    checkGains K₀ w
        (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
        (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) =
      effectiveGains K₀ w v - η • WithLp.toLp 2 (precondDiag w v *ᵥ g) +
        η ^ 2 • secondOrderVec a b q r γ σ₁Sq σ₂Sq K₀ w v := by
  dsimp only; rw [checkGains_def, noCrossGains_step_eq, effectiveGains_eq_add]; abel

/-- **Proposition 1 (`proposition_approx_update`)**, intermediate identity
`K_{θ_{k+1}} = Ǩ_{θ_{k+1}} + e_k`. -/
theorem effectiveGains_step_eq (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ} (w v : Fin m → ℝ) :
    effectiveGains K₀
        (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
        (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) =
      checkGains K₀ w
          (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
          (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) +
        crossingError K₀ w
          (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
          (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) := by
  rw [crossingError_def, add_sub_cancel]

/-- **Proposition 1 (`proposition_approx_update`), second identity**:
`K_{θ_{k+1}} = K_{θ_k} - η D_k g_k + η^2 h_k + e_k`. -/
theorem effectiveGains_step_eq_twoGain (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ}
    (w v : Fin m → ℝ) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    effectiveGains K₀
        (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
        (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) =
      effectiveGains K₀ w v - η • WithLp.toLp 2 (precondDiag w v *ᵥ g) +
        η ^ 2 • secondOrderVec a b q r γ σ₁Sq σ₂Sq K₀ w v +
        crossingError K₀ w
          (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
          (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) := by
  dsimp only; rw [effectiveGains_step_eq, checkGains_step_eq]

/-- Coordinatewise `twoGain` expansion of Proposition 1 (`proposition_approx_update`). -/
theorem effectiveGains_step_eq_coords (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ}
    (w v : Fin m → ℝ) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    effectiveGains K₀
        (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
        (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) =
      twoGain
        (effectiveGain1 K₀ w v - η * posSideMass w v * g 0 +
          η ^ 2 * residualGain1 w v * g 0 ^ 2)
        (effectiveGain2 K₀ w v - η * negSideMass w v * g 1 +
          η ^ 2 * residualGain2 w v * g 1 ^ 2) +
        crossingError K₀ w
          (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
          (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v) := by
  dsimp only; rw [effectiveGains_step_eq_twoGain]; congr 1; ext i; fin_cases i
  · simp [precondDiag_def, Matrix.mulVec_diagonal, secondOrderVec_apply_zero, twoGain]; ring
  · simp [precondDiag_def, Matrix.mulVec_diagonal, secondOrderVec_apply_one, twoGain]; ring

/-! ### Discrete balancedness and coupled gain-mass dynamics (`remark_balancedness`) -/

/-- Remark 3 (`remark_balancedness`): exact discrete balance evolution identity for any nonzero
neuron `w_j ≠ 0`. -/
theorem neuron_sq_diff_step {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ} {w v : Fin m → ℝ}
    {j : Fin m} (hw : w j ≠ 0) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    let ς := η * (if 0 < w j then g 0 else g 1)
    reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2 -
        reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2 =
      (1 - ς ^ 2) * (w j ^ 2 - v j ^ 2) := by
  dsimp only
  rcases lt_or_gt_of_ne hw with hn | hp
  · simp only [reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      ite_eq_right_iff.2 (fun hpos ↦ absurd hpos (not_lt.mpr hn.le)),
      ite_eq_left_iff.2 (fun hneg ↦ absurd hn hneg)]
    ring
  · simp only [reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      ite_eq_left_iff.2 (fun hneg ↦ absurd hp hneg)]
    ring

/-- Remark 3 (`remark_balancedness`): exact discrete neuron-mass evolution identity for any
nonzero neuron `w_j ≠ 0`. -/
theorem neuron_sq_add_step {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ} {w v : Fin m → ℝ}
    {j : Fin m} (hw : w j ≠ 0) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    let ς := η * (if 0 < w j then g 0 else g 1)
    reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2 +
        reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2 =
      (1 + ς ^ 2) * (w j ^ 2 + v j ^ 2) - 4 * ς * (w j * v j) := by
  dsimp only
  rcases lt_or_gt_of_ne hw with hn | hp
  · simp only [reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      ite_eq_right_iff.2 (fun hpos ↦ absurd hpos (not_lt.mpr hn.le)),
      ite_eq_left_iff.2 (fun hneg ↦ absurd hn hneg)]
    ring
  · simp only [reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      ite_eq_left_iff.2 (fun hneg ↦ absurd hp hneg)]
    ring

/-- **Eq. (`eq_coupled_gain_mass`), index 1**: when `posIndexSet wNext = posIndexSet w`,
`(K̃_{1,θ}, 𝓖_1)` evolves as a closed coupled linear system. -/
theorem coupled_residualGain_posSideMass_step {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ}
    {w v : Fin m → ℝ}
    (hpos : posIndexSet (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v) = posIndexSet w) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    let wNext := reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v
    let vNext := reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v
    residualGain1 wNext vNext =
        (1 + η ^ 2 * g 0 ^ 2) * residualGain1 w v - η * g 0 * posSideMass w v ∧
      posSideMass wNext vNext =
        (1 + η ^ 2 * g 0 ^ 2) * posSideMass w v - 4 * η * g 0 * residualGain1 w v := by
  dsimp only
  set g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  set wNext := reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v
  set vNext := reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v
  refine ⟨?_, ?_⟩
  · have hstep0 := congrArg (· 0) (noCrossGains_step_eq a b q r γ σ₁Sq σ₂Sq K₀ η w v)
    simp only [noCrossGains_apply_zero, noCrossGain1_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, residualGains_apply_zero, secondOrderVec_apply_zero,
      precondDiag_def, Matrix.mulVec_diagonal, Matrix.cons_val_zero] at hstep0
    rw [residualGain1_def, hpos,
      Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _ : ∀ j ∈ posIndexSet w, vNext j * wNext j = _),
      hstep0]
    ring
  · rw [posSideMass_def, hpos]
    have hterm : ∀ j ∈ posIndexSet w,
        wNext j ^ 2 + vNext j ^ 2 =
          (1 + (η * g 0) ^ 2) * (w j ^ 2 + v j ^ 2) - 4 * (η * g 0) * (v j * w j) := by
      intro j hj; rw [mem_posIndexSet] at hj
      have h1 := neuron_sq_add_step (a := a) (b := b) (q := q) (r := r) (γ := γ)
        (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (K₀ := K₀) (η := η) (w := w) (v := v) hj.ne'
      dsimp only at h1; rw [ite_eq_left_iff.2 (fun hn ↦ absurd hj hn)] at h1
      rw [h1, mul_comm (w j) (v j)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← posSideMass_def, ← residualGain1_def]
    ring

/-- **Eq. (`eq_coupled_gain_mass`), index 2**: when `negIndexSet wNext = negIndexSet w`,
`(K̃_{2,θ}, 𝓖_2)` evolves as a closed coupled linear system. -/
theorem coupled_residualGain_negSideMass_step {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ}
    {w v : Fin m → ℝ}
    (hneg : negIndexSet (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v) = negIndexSet w) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    let wNext := reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v
    let vNext := reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v
    residualGain2 wNext vNext =
        (1 + η ^ 2 * g 1 ^ 2) * residualGain2 w v - η * g 1 * negSideMass w v ∧
      negSideMass wNext vNext =
        (1 + η ^ 2 * g 1 ^ 2) * negSideMass w v - 4 * η * g 1 * residualGain2 w v := by
  dsimp only
  set g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  set wNext := reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v
  set vNext := reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v
  refine ⟨?_, ?_⟩
  · have hstep1 := congrArg (· 1) (noCrossGains_step_eq a b q r γ σ₁Sq σ₂Sq K₀ η w v)
    simp only [noCrossGains_apply_one, noCrossGain2_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, residualGains_apply_one, secondOrderVec_apply_one,
      precondDiag_def, Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero] at hstep1
    rw [residualGain2_def, hneg,
      Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _ : ∀ j ∈ negIndexSet w, vNext j * wNext j = _),
      hstep1]
    ring
  · rw [negSideMass_def, hneg]
    have hterm : ∀ j ∈ negIndexSet w,
        wNext j ^ 2 + vNext j ^ 2 =
          (1 + (η * g 1) ^ 2) * (w j ^ 2 + v j ^ 2) - 4 * (η * g 1) * (v j * w j) := by
      intro j hj; rw [mem_negIndexSet] at hj
      have h1 := neuron_sq_add_step (a := a) (b := b) (q := q) (r := r) (γ := γ)
        (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (K₀ := K₀) (η := η) (w := w) (v := v) hj.ne
      dsimp only at h1; rw [ite_eq_right_iff.2 (fun hp ↦ absurd hp (not_lt.mpr hj.le))] at h1
      rw [h1, mul_comm (w j) (v j)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← negSideMass_def, ← residualGain2_def]
    ring

/-! ### Crossing error norm bound (`lemma_sign_stability` part (iii)) -/

private lemma abs_coord_zero_le_norm (μ : EuclideanSpace ℝ (Fin 2)) : |μ 0| ≤ ‖μ‖ := by
  have hsq : |μ 0| ^ 2 ≤ ‖μ‖ ^ 2 := by
    rw [norm_sq_twoGain_eq, sq_abs]; linarith [sq_nonneg (μ 1)]
  nlinarith [abs_nonneg (μ 0), norm_nonneg μ]

private lemma abs_coord_one_le_norm (μ : EuclideanSpace ℝ (Fin 2)) : |μ 1| ≤ ‖μ‖ := by
  have hsq : |μ 1| ^ 2 ≤ ‖μ‖ ^ 2 := by
    rw [norm_sq_twoGain_eq, sq_abs]; linarith [sq_nonneg (μ 0)]
  nlinarith [abs_nonneg (μ 1), norm_nonneg μ]

private lemma sum_pos_neg_eq_univ {m : ℕ} (u wNext vNext : Fin m → ℝ)
    (hzero : ∀ j : Fin m, u j = 0 → wNext j = 0) :
    (∑ j ∈ posIndexSet u, wNext j * vNext j) + (∑ j ∈ negIndexSet u, wNext j * vNext j) =
      ∑ j : Fin m, wNext j * vNext j := by
  rw [← Finset.sum_union (disjoint_posIndexSet_negIndexSet u)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_
  simp only [Finset.mem_union, mem_posIndexSet, mem_negIndexSet, not_or, not_lt] at hjnot
  rw [hzero j (le_antisymm hjnot.1 hjnot.2), zero_mul]

private lemma crossingError_coord_one_eq_neg_zero {m : ℕ} (K₀ : ℝ) (w wNext vNext : Fin m → ℝ)
    (hzero : ∀ j : Fin m, w j = 0 → wNext j = 0) :
    crossingError K₀ w wNext vNext 1 = - crossingError K₀ w wNext vNext 0 := by
  have hsumNext : residualGain1 wNext vNext + residualGain2 wNext vNext =
      ∑ j : Fin m, wNext j * vNext j := by
    rw [residualGain1_def, residualGain2_def,
      Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _ : ∀ j ∈ posIndexSet wNext, vNext j * _ = _),
      Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _ : ∀ j ∈ negIndexSet wNext, vNext j * _ = _)]
    exact sum_pos_neg_eq_univ wNext wNext vNext fun _ h ↦ h
  have hsumNoCross : noCrossGain1 w wNext vNext + noCrossGain2 w wNext vNext =
      ∑ j : Fin m, wNext j * vNext j := by
    rw [noCrossGain1_def, noCrossGain2_def]
    exact sum_pos_neg_eq_univ w wNext vNext hzero
  have h0 := congrArg (· 0) (crossingError_eq_residual_sub K₀ w wNext vNext)
  have h1 := congrArg (· 1) (crossingError_eq_residual_sub K₀ w wNext vNext)
  simp only [PiLp.sub_apply, residualGains_apply_zero, residualGains_apply_one,
    noCrossGains_apply_zero, noCrossGains_apply_one] at h0 h1
  linarith

private lemma crossingError_coord_zero_eq_sum {m : ℕ} (K₀ : ℝ) (w wNext vNext : Fin m → ℝ)
    (hzero : ∀ j : Fin m, w j = 0 → wNext j = 0) :
    crossingError K₀ w wNext vNext 0 =
      (∑ j ∈ crossNegToPos w wNext, wNext j * vNext j) -
        (∑ j ∈ crossPosToNeg w wNext, wNext j * vNext j) := by
  set S₁₁ := Finset.univ.filter fun j : Fin m ↦ 0 < w j ∧ 0 < wNext j
  set S_pos_nz := Finset.univ.filter fun j : Fin m ↦ 0 < w j ∧ wNext j ≠ 0
  have hpart1 : posIndexSet wNext = S₁₁ ∪ crossNegToPos w wNext := by
    ext j
    simp only [S₁₁, mem_posIndexSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_crossNegToPos]
    constructor
    · intro h
      rcases lt_trichotomy (w j) 0 with hw | hw | hw
      · exact Or.inr ⟨hw, h⟩
      · exact absurd (hzero j hw ▸ h) (lt_irrefl 0)
      · exact Or.inl ⟨hw, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdisj1 : Disjoint S₁₁ (crossNegToPos w wNext) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [S₁₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
    rw [mem_crossNegToPos] at hj2
    exact absurd (hj1.1.trans hj2.1) (lt_irrefl 0)
  have hpart2 : S_pos_nz = S₁₁ ∪ crossPosToNeg w wNext := by
    ext j
    simp only [S_pos_nz, S₁₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_crossPosToNeg]
    constructor
    · intro ⟨hw, hne⟩
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact Or.inr ⟨hw, hn⟩
      · exact Or.inl ⟨hw, hp⟩
    · rintro (⟨hw, hp⟩ | ⟨hw, hn⟩)
      · exact ⟨hw, hp.ne'⟩
      · exact ⟨hw, hn.ne⟩
  have hdisj2 : Disjoint S₁₁ (crossPosToNeg w wNext) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [S₁₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
    rw [mem_crossPosToNeg] at hj2
    exact absurd (hj1.2.trans hj2.2) (lt_irrefl 0)
  have hnoCross : noCrossGain1 w wNext vNext = ∑ j ∈ S_pos_nz, wNext j * vNext j := by
    rw [noCrossGain1_def]
    refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hjnot ↦ ?_).symm
    · simp only [S_pos_nz, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact (mem_posIndexSet w j).2 hj.1
    · rw [mem_posIndexSet] at hj
      simp only [S_pos_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hjnot
      rw [hjnot hj, zero_mul]
  have h0 := congrArg (· 0) (crossingError_eq_residual_sub K₀ w wNext vNext)
  simp only [PiLp.sub_apply, residualGains_apply_zero, noCrossGains_apply_zero] at h0
  rw [h0, residualGain1_def, hnoCross, hpart1, hpart2, Finset.sum_union hdisj1,
    Finset.sum_union hdisj2,
    Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _ : ∀ j ∈ S₁₁, vNext j * wNext j = _),
    Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _ : ∀ j ∈ crossNegToPos w wNext, vNext j * _ = _)]
  ring

private lemma abs_crossing_neuron_prod_le {w₀ v₀ w₁ v₁ h : ℝ}
    (hw₁ : w₁ = w₀ - h * v₀) (hv₁ : v₁ = v₀ - h * w₀)
    (hh : |h| ≤ 1) (hcross : (0 < w₀ ∧ w₁ < 0) ∨ (w₀ < 0 ∧ 0 < w₁)) :
    |w₁ * v₁| ≤ 2 * |h| * v₀ ^ 2 := by
  have hw_le : |w₀| ≤ |h| * |v₀| ∧ |w₁| ≤ |h| * |v₀| := by
    rcases hcross with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨?_, ?_⟩
      · rw [abs_of_pos h0, ← abs_mul]; exact le_trans (by linarith : w₀ ≤ h * v₀) (le_abs_self _)
      · rw [abs_of_neg h1, hw₁, ← abs_mul]
        exact le_trans (by linarith : -(w₀ - h * v₀) ≤ h * v₀) (le_abs_self _)
    · refine ⟨?_, ?_⟩
      · rw [abs_of_neg h0, ← abs_mul]; exact le_trans (by linarith : -w₀ ≤ -(h * v₀)) (neg_le_abs _)
      · rw [abs_of_pos h1, hw₁, ← abs_mul]
        exact le_trans (by linarith : w₀ - h * v₀ ≤ -(h * v₀)) (neg_le_abs _)
  have hv1_abs : |v₁| ≤ 2 * |v₀| := by
    calc
      |v₁| = |v₀ - h * w₀| := by rw [hv₁]
      _ ≤ |v₀| + |h * w₀| := abs_sub _ _
      _ = |v₀| + |h| * |w₀| := by rw [abs_mul]
      _ ≤ |v₀| + |h| * (|h| * |v₀|) := by gcongr; exact hw_le.1
      _ = (1 + |h| ^ 2) * |v₀| := by ring
      _ ≤ (1 + 1 ^ 2) * |v₀| := by gcongr
      _ = 2 * |v₀| := by ring
  calc
    |w₁ * v₁| = |w₁| * |v₁| := abs_mul _ _
    _ ≤ (|h| * |v₀|) * (2 * |v₀|) := by gcongr; exact hw_le.2
    _ = 2 * |h| * |v₀| ^ 2 := by ring
    _ = 2 * |h| * v₀ ^ 2 := by rw [sq_abs]

private lemma reluGradStep_eq_of_ne_zero (a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ) {m : ℕ}
    (w v : Fin m → ℝ) {j : Fin m} (hw0 : w j ≠ 0) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    let h := η * (if 0 < w j then g 0 else g 1)
    reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j = w j - h * v j ∧
      reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j = v j - h * w j := by
  dsimp only
  rcases lt_or_gt_of_ne hw0 with hn | hp
  · simp only [reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      ite_eq_right_iff.2 (fun hpos ↦ absurd hpos (not_lt.mpr hn.le)),
      ite_eq_left_iff.2 (fun hneg ↦ absurd hn hneg)]
    exact ⟨by ring, by ring⟩
  · simp only [reluGradStepW_def, reluGradStepV_def, reluCostGradW_def, reluCostGradV_def,
      ite_eq_left_iff.2 (fun hneg ↦ absurd hp hneg)]
    exact ⟨by ring, by ring⟩

/-- **Lemma 4 (`lemma_sign_stability`) part (iii)**: upper bound on the Euclidean norm of the
activation-group error vector `‖e_k‖ ≤ 2 √2 η ‖g_k‖ Ξ_k`. -/
theorem norm_crossingError_le {a b q r γ σ₁Sq σ₂Sq K₀ η G_max : ℝ} {m : ℕ}
    {w v : Fin m → ℝ} (hη : 0 ≤ η)
    (hG : ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)‖ ≤ G_max)
    (hηG : η * G_max ≤ 1) :
    ‖crossingError K₀ w
        (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v)
        (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v)‖ ≤
      2 * Real.sqrt 2 * η * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)‖ *
        crossingMass w (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v) v := by
  set g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  set wNext := reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v
  set vNext := reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v
  set e := crossingError K₀ w wNext vNext
  have hzero : ∀ j : Fin m, w j = 0 → wNext j = 0 := fun j hw ↦ reluGradStepW_of_w_eq_zero hw
  have hnorm_e : ‖e‖ = Real.sqrt 2 * |e 0| := by
    have hsq : ‖e‖ ^ 2 = (Real.sqrt 2 * |e 0|) ^ 2 := by
      rw [norm_sq_twoGain_eq, crossingError_coord_one_eq_neg_zero K₀ w wNext vNext hzero,
        neg_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
      ring
    nlinarith [norm_nonneg e, mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg (e 0))]
  have hdisj : Disjoint (crossPosToNeg w wNext) (crossNegToPos w wNext) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [mem_crossPosToNeg] at hj1; rw [mem_crossNegToPos] at hj2
    exact absurd (hj1.1.trans hj2.1) (lt_irrefl 0)
  have hcoord0 :
      |e 0| ≤ ∑ j ∈ crossPosToNeg w wNext ∪ crossNegToPos w wNext, |wNext j * vNext j| := by
    rw [crossingError_coord_zero_eq_sum K₀ w wNext vNext hzero, Finset.sum_union hdisj]
    calc
      |(∑ j ∈ crossNegToPos w wNext, wNext j * vNext j) -
          (∑ j ∈ crossPosToNeg w wNext, wNext j * vNext j)|
        ≤ |∑ j ∈ crossNegToPos w wNext, wNext j * vNext j| +
            |∑ j ∈ crossPosToNeg w wNext, wNext j * vNext j| := abs_sub _ _
      _ ≤ (∑ j ∈ crossNegToPos w wNext, |wNext j * vNext j|) +
            (∑ j ∈ crossPosToNeg w wNext, |wNext j * vNext j|) := by
          gcongr <;> exact Finset.abs_sum_le_sum_abs _ _
      _ = (∑ j ∈ crossPosToNeg w wNext, |wNext j * vNext j|) +
            (∑ j ∈ crossNegToPos w wNext, |wNext j * vNext j|) := add_comm _ _
  have hneuron : ∀ j ∈ crossPosToNeg w wNext ∪ crossNegToPos w wNext,
      |wNext j * vNext j| ≤ 2 * η * ‖g‖ * v j ^ 2 := by
    intro j hj
    rw [Finset.mem_union, mem_crossPosToNeg, mem_crossNegToPos] at hj
    have hw0 : w j ≠ 0 := by rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h.ne'; exact h.ne]
    set gi := if 0 < w j then g 0 else g 1
    have hgi : |gi| ≤ ‖g‖ := by
      dsimp [gi]; split_ifs <;> [exact abs_coord_zero_le_norm g; exact abs_coord_one_le_norm g]
    have hh_abs : |η * gi| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hη]
      exact (mul_le_mul_of_nonneg_left (hgi.trans hG) hη).trans hηG
    obtain ⟨hstepW, hstepV⟩ := reluGradStep_eq_of_ne_zero a b q r γ σ₁Sq σ₂Sq K₀ η w v hw0
    have hb := abs_crossing_neuron_prod_le hstepW hstepV hh_abs hj
    have hηg : |η * gi| = η * |gi| := by rw [abs_mul, abs_of_nonneg hη]
    rw [hηg] at hb
    calc
      |wNext j * vNext j| ≤ 2 * (η * |gi|) * v j ^ 2 := hb
      _ ≤ 2 * (η * ‖g‖) * v j ^ 2 := by gcongr
      _ = 2 * η * ‖g‖ * v j ^ 2 := by ring
  have hsum_le : |e 0| ≤ 2 * η * ‖g‖ * crossingMass w wNext v := by
    calc
      |e 0| ≤ ∑ j ∈ crossPosToNeg w wNext ∪ crossNegToPos w wNext, |wNext j * vNext j| := hcoord0
      _ ≤ ∑ j ∈ crossPosToNeg w wNext ∪ crossNegToPos w wNext, 2 * η * ‖g‖ * v j ^ 2 :=
          Finset.sum_le_sum hneuron
      _ = 2 * η * ‖g‖ * crossingMass w wNext v := by rw [crossingMass_def, ← Finset.mul_sum]
  calc
    ‖e‖ = Real.sqrt 2 * |e 0| := hnorm_e
    _ ≤ Real.sqrt 2 * (2 * η * ‖g‖ * crossingMass w wNext v) := by gcongr
    _ = 2 * Real.sqrt 2 * η * ‖g‖ * crossingMass w wNext v := by ring

/-! ### Problematic neuron sets and uniform crossing-mass bounds (`lemma_sign_stability`) -/

/-- Threshold `ϖ = (e^B B / √(1 - e^{2B} B^2)) V` for small initial first-layer weights. -/
def badWThreshold (B V : ℝ) : ℝ :=
  Real.exp B * B / Real.sqrt (1 - Real.exp (2 * B) * B ^ 2) * V

/-- Defining formula for `badWThreshold`. -/
theorem badWThreshold_def (B V : ℝ) :
    badWThreshold B V = Real.exp B * B / Real.sqrt (1 - Real.exp (2 * B) * B ^ 2) * V := rfl

/-- Deterministic crossing-mass bound `Ξ_* = e^{2B} (M_w + M_v)`. -/
def crossingMassBound (B M_w M_v : ℝ) : ℝ := Real.exp (2 * B) * (M_w + M_v)

/-- Defining formula for `crossingMassBound`. -/
theorem crossingMassBound_def (B M_w M_v : ℝ) :
    crossingMassBound B M_w M_v = Real.exp (2 * B) * (M_w + M_v) := rfl

private lemma one_step_neuron_radius_le {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ}
    (hη : 0 ≤ η) (w v : Fin m → ℝ) (j : Fin m) :
    Real.sqrt (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2 +
        reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2) ≤
      Real.exp (η * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)‖) *
        Real.sqrt (w j ^ 2 + v j ^ 2) := by
  set g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  by_cases hw0 : w j = 0
  · rw [reluGradStepW_of_w_eq_zero hw0, reluGradStepV_of_w_eq_zero hw0, hw0]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (Real.one_le_exp (mul_nonneg hη (norm_nonneg g)))
  · set h := η * (if 0 < w j then g 0 else g 1)
    obtain ⟨hstepW, hstepV⟩ := reluGradStep_eq_of_ne_zero a b q r γ σ₁Sq σ₂Sq K₀ η w v hw0
    have hh_le : |h| ≤ η * ‖g‖ := by
      rw [abs_mul, abs_of_nonneg hη]; refine mul_le_mul_of_nonneg_left ?_ hη
      split_ifs <;> [exact abs_coord_zero_le_norm g; exact abs_coord_one_le_norm g]
    have hprod : -4 * h * w j * v j ≤ 2 * (|h| * (w j ^ 2 + v j ^ 2)) := by
      have h1 : 2 * |w j * v j| ≤ w j ^ 2 + v j ^ 2 := by
        have : 0 ≤ (|w j| - |v j|) ^ 2 := sq_nonneg _
        rw [abs_mul]; nlinarith [sq_abs (w j), sq_abs (v j)]
      have h2 : -(h * (w j * v j)) ≤ |h| * |w j * v j| := by rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg h]
    have hsq : (w j - h * v j) ^ 2 + (v j - h * w j) ^ 2 ≤
        ((1 + |h|) * Real.sqrt (w j ^ 2 + v j ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (w j - h * v j) ^ 2 + (v j - h * w j) ^ 2 =
          (1 + h ^ 2) * (w j ^ 2 + v j ^ 2) + (-4 * h * w j * v j) := by ring
      have h2 : (1 + |h|) ^ 2 * (w j ^ 2 + v j ^ 2) =
          (1 + h ^ 2) * (w j ^ 2 + v j ^ 2) + 2 * (|h| * (w j ^ 2 + v j ^ 2)) := by
        rw [← sq_abs h]; ring
      linarith
    have hsqrt1 : Real.sqrt (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2 +
        reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j ^ 2) ≤
        (1 + |h|) * Real.sqrt (w j ^ 2 + v j ^ 2) := by
      rw [hstepW, hstepV]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    exact hsqrt1.trans
      (mul_le_mul_of_nonneg_right (le_trans (by linarith) (Real.add_one_le_exp _))
        (Real.sqrt_nonneg _))

private lemma neuron_norm_le_exp_partial {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ}
    (hη : 0 ≤ η) (w₀ v₀ : Fin m → ℝ) (j : Fin m) (s : ℕ) :
    let w := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    let v := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    Real.sqrt (w s j ^ 2 + v s j ^ 2) ≤
      Real.exp (η * ∑ t ∈ Finset.range s,
          ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w t) (v t))‖) *
        Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    dsimp only at ih ⊢
    let w := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    let v := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    have h1 := one_step_neuron_radius_le (a := a) (b := b) (q := q) (r := r)
      (γ := γ) (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (K₀ := K₀) hη (w s) (v s) j
    change Real.sqrt (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η (w s) (v s) j ^ 2 +
        reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η (w s) (v s) j ^ 2) ≤ _
    calc
      _ ≤ Real.exp (η * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w s) (v s))‖) *
            Real.sqrt (w s j ^ 2 + v s j ^ 2) := h1
      _ ≤ Real.exp (η * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w s) (v s))‖) *
            (Real.exp (η * ∑ t ∈ Finset.range s,
              ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w t) (v t))‖) *
              Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) := by gcongr
      _ = Real.exp (η * ∑ t ∈ Finset.range (s + 1),
              ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w t) (v t))‖) *
            Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add, add_comm]

/-- **Lemma 4 (`lemma_sign_stability`) part (i), neuron norm**:
`r_{j,s} ≤ e^B r_{j,0}` for all `s ≤ k + 1` and every neuron `j`. -/
theorem neuron_norm_le_exp_mul {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ}
    {w₀ v₀ : Fin m → ℝ} {k s : ℕ} (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k + 1) (j : Fin m) :
    Real.sqrt (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j ^ 2 +
        reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j ^ 2) ≤
      Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) := by
  have hpart := neuron_norm_le_exp_partial (a := a) (b := b) (q := q) (r := r)
    (γ := γ) (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (K₀ := K₀) hη w₀ v₀ j s
  dsimp only at hpart
  have hle : η * ∑ t ∈ Finset.range s, ‖policyGrad a b q r γ σ₁Sq σ₂Sq
      (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
      fun _ _ _ ↦ norm_nonneg _) hη).trans hsum
  exact hpart.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (Real.sqrt_nonneg _))

private lemma neuron_w_drift_le_partial {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ}
    {w₀ v₀ : Fin m → ℝ} {k : ℕ} (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (j : Fin m) (s : ℕ) (hs : s ≤ k + 1) :
    let w := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    let v := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    |w s j - w₀ j| ≤
      (η * ∑ t ∈ Finset.range s,
        ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w t) (v t))‖) *
        (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    dsimp only at ih ⊢
    let w := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    let v := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
    have ih' := ih (Nat.le_of_succ_le hs)
    set g_s := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w s) (v s))
    have hgrad_abs : |reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ (w s) (v s) j| ≤ |v s j| * ‖g_s‖ := by
      rw [reluCostGradW_def]; split_ifs
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_zero_le_norm g_s) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_one_le_norm g_s) (abs_nonneg _)
      · rw [abs_zero]; positivity
    have hv_abs : |v s j| ≤ Real.sqrt (w s j ^ 2 + v s j ^ 2) := by
      have hsq : |v s j| ^ 2 ≤ Real.sqrt (w s j ^ 2 + v s j ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), sq_abs]; linarith [sq_nonneg (w s j)]
      nlinarith [abs_nonneg (v s j), Real.sqrt_nonneg (w s j ^ 2 + v s j ^ 2)]
    have hr_le := neuron_norm_le_exp_mul hη hsum (Nat.le_of_succ_le hs) j
    have hstep : |reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η (w s) (v s) j - w s j| ≤
        η * ‖g_s‖ * (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) := by
      rw [show reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η (w s) (v s) j - w s j =
          -(η * reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ (w s) (v s) j) by
        rw [reluGradStepW_def]; ring, abs_neg, abs_mul, abs_of_nonneg hη]
      calc
        η * |reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ (w s) (v s) j|
          ≤ η * (|v s j| * ‖g_s‖) := by gcongr
        _ = η * ‖g_s‖ * |v s j| := by ring
        _ ≤ η * ‖g_s‖ * Real.sqrt (w s j ^ 2 + v s j ^ 2) := by gcongr
        _ ≤ η * ‖g_s‖ * (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) := by gcongr
    change |reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η (w s) (v s) j - w₀ j| ≤ _
    calc
      _ ≤ |reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η (w s) (v s) j - w s j| +
            |w s j - w₀ j| := abs_sub_le _ _ _
      _ ≤ η * ‖g_s‖ * (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) +
            (η * ∑ t ∈ Finset.range s,
              ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w t) (v t))‖) *
              (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) := add_le_add hstep ih'
      _ = (η * ∑ t ∈ Finset.range (s + 1),
            ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ (w t) (v t))‖) *
            (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) := by
          rw [Finset.sum_range_succ, mul_add]; ring

/-- **Lemma 4 (`lemma_sign_stability`) part (i), first-layer drift**:
`|w_{j,s} - w_{j,0}| ≤ e^B B r_{j,0}` for `s ≤ k + 1`. -/
theorem neuron_w_drift_le {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ}
    {w₀ v₀ : Fin m → ℝ} {k s : ℕ} (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k + 1) (j : Fin m) :
    |reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j - w₀ j| ≤
      Real.exp B * B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) := by
  have hpart := neuron_w_drift_le_partial hη hsum j s hs
  dsimp only at hpart
  have hle : η * ∑ t ∈ Finset.range s, ‖policyGrad a b q r γ σ₁Sq σ₂Sq
      (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
      fun _ _ _ ↦ norm_nonneg _) hη).trans hsum
  calc
    |reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j - w₀ j|
      ≤ _ := hpart
    _ ≤ B * (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) := by gcongr
    _ = Real.exp B * B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) := by ring

private lemma no_sign_change_of_drift_lt {w₀ w₁ w₂ : ℝ}
    (hd₁ : |w₁ - w₀| < |w₀|) (hd₂ : |w₂ - w₀| < |w₀|) :
    ¬ ((0 < w₁ ∧ w₂ < 0) ∨ (w₁ < 0 ∧ 0 < w₂)) := by
  rw [abs_lt] at hd₁ hd₂
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases le_or_gt 0 w₀ with h0 | h0
  · rw [abs_of_nonneg h0] at hd₁ hd₂; linarith
  · rw [abs_of_neg h0] at hd₁ hd₂; linarith
  · rw [abs_of_nonneg h0] at hd₁ hd₂; linarith
  · rw [abs_of_neg h0] at hd₁ hd₂; linarith

/-- **Lemma 4 (`lemma_sign_stability`) part (ii), crossing-set inclusion**:
every sign-crossing neuron during `s = 0, …, k` lies in `𝓢_w ∪ 𝓢_v`. -/
theorem crossingSet_subset_badSet {a b q r γ σ₁Sq σ₂Sq K₀ η B V : ℝ} {m : ℕ}
    {w₀ v₀ : Fin m → ℝ} {k s : ℕ} (hB : 0 < B) (hBB : Real.exp B * B < 1) (hV : 0 < V)
    (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k) :
    crossPosToNeg (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s)
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ (s + 1)) ∪
      crossNegToPos (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s)
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ (s + 1)) ⊆
      initSmallWSet w₀ (badWThreshold B V) ∪ initLargeVSet v₀ V := by
  intro j hj
  by_contra hnot
  simp only [Finset.mem_union, mem_initSmallWSet, mem_initLargeVSet, not_or, not_le, not_lt] at hnot
  rcases hnot with ⟨hw0_gt, hv0_le⟩
  set α := Real.exp B * B
  have hα_pos : 0 < α := mul_pos (Real.exp_pos B) hB
  have h1α_pos : 0 < 1 - α ^ 2 := sub_pos.mpr (by nlinarith)
  have hdenom_eq : Real.sqrt (1 - Real.exp (2 * B) * B ^ 2) = Real.sqrt (1 - α ^ 2) := by
    congr 1; rw [two_mul, Real.exp_add, sq]; dsimp only [α]; ring
  have hsqrt_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr h1α_pos
  have hτ_mul : α * (V / Real.sqrt m) < Real.sqrt (1 - α ^ 2) * |w₀ j| := by
    rw [badWThreshold_def, hdenom_eq] at hw0_gt
    have h1 := mul_lt_mul_of_pos_left hw0_gt hsqrt_pos
    have hcancel : Real.sqrt (1 - α ^ 2) * (α / Real.sqrt (1 - α ^ 2) * V / Real.sqrt m) =
        α * (V / Real.sqrt m) := by field_simp [hsqrt_pos.ne']
    rwa [hcancel] at h1
  have hm_pos : (0 : ℝ) < m :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))
  have hV_div_nn : 0 ≤ V / Real.sqrt m := div_nonneg hV.le (Real.sqrt_nonneg _)
  have hsq1 : (α * (V / Real.sqrt m)) ^ 2 < (Real.sqrt (1 - α ^ 2) * |w₀ j|) ^ 2 := by
    nlinarith [mul_nonneg hα_pos.le hV_div_nn, mul_nonneg hsqrt_pos.le (abs_nonneg (w₀ j))]
  simp only [mul_pow, Real.sq_sqrt h1α_pos.le, sq_abs] at hsq1
  have hv0_sq : v₀ j ^ 2 ≤ (V / Real.sqrt m) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v₀ j)]
  have hsq2 : (α * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) ^ 2 < |w₀ j| ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; nlinarith [sq_pos_of_pos hα_pos]
  have hr_lt : α * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) < |w₀ j| := by
    nlinarith [mul_nonneg hα_pos.le (Real.sqrt_nonneg (w₀ j ^ 2 + v₀ j ^ 2)), abs_nonneg (w₀ j)]
  rw [Finset.mem_union, mem_crossPosToNeg, mem_crossNegToPos] at hj
  exact no_sign_change_of_drift_lt
    ((neuron_w_drift_le hη hsum (Nat.le_succ_of_le hs) j).trans_lt hr_lt)
    ((neuron_w_drift_le hη hsum (Nat.succ_le_succ hs) j).trans_lt hr_lt) hj

/-- **Lemma 4 (`lemma_sign_stability`) part (ii), crossing-mass bound**:
`Ξ_s ≤ Ξ_* = e^{2B} (M_w + M_v)` for `s = 0, …, k`. -/
theorem crossingMass_le_bound {a b q r γ σ₁Sq σ₂Sq K₀ η B V M_w M_v : ℝ} {m : ℕ}
    {w₀ v₀ : Fin m → ℝ} {k s : ℕ} (hB : 0 < B) (hBB : Real.exp B * B < 1) (hV : 0 < V)
    (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hMw : initBadMassW w₀ v₀ (badWThreshold B V) ≤ M_w)
    (hMv : initBadMassV w₀ v₀ V ≤ M_v)
    (hs : s ≤ k) :
    crossingMass (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s)
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ (s + 1))
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) ≤
      crossingMassBound B M_w M_v := by
  let w := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
  let v := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
  have hsub := crossingSet_subset_badSet (a := a) (b := b) (q := q) (r := r)
    (γ := γ) (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (K₀ := K₀) hB hBB hV hη hsum hs
  have hv_sq : ∀ j : Fin m, v s j ^ 2 ≤ Real.exp (2 * B) * (w₀ j ^ 2 + v₀ j ^ 2) := by
    intro j
    have hr := neuron_norm_le_exp_mul hη hsum (Nat.le_succ_of_le hs) j
    have hsq : Real.sqrt (w s j ^ 2 + v s j ^ 2) ^ 2 ≤
        (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (w s j ^ 2 + v s j ^ 2)]
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      at hsq
    push_cast at hsq; nlinarith [sq_nonneg (w s j)]
  rw [crossingMass_def, crossingMassBound_def]
  calc
    ∑ j ∈ crossPosToNeg (w s) (w (s + 1)) ∪ crossNegToPos (w s) (w (s + 1)), v s j ^ 2
      ≤ ∑ j ∈ initSmallWSet w₀ (badWThreshold B V) ∪ initLargeVSet v₀ V, v s j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ j ∈ initSmallWSet w₀ (badWThreshold B V) ∪ initLargeVSet v₀ V,
          Real.exp (2 * B) * (w₀ j ^ 2 + v₀ j ^ 2) := Finset.sum_le_sum fun j _ ↦ hv_sq j
    _ = Real.exp (2 * B) *
          ∑ j ∈ initSmallWSet w₀ (badWThreshold B V) ∪ initLargeVSet v₀ V,
            (w₀ j ^ 2 + v₀ j ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp (2 * B) * (initBadMassW w₀ v₀ (badWThreshold B V) + initBadMassV w₀ v₀ V) := by
        rw [initBadMassW_def, initBadMassV_def]; gcongr; rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg
          (s := initSmallWSet w₀ (badWThreshold B V) ∩ initLargeVSet v₀ V)
          (fun j _ ↦ show 0 ≤ w₀ j ^ 2 + v₀ j ^ 2 by positivity)]
    _ ≤ Real.exp (2 * B) * (M_w + M_v) := by gcongr

end Papers.arxiv_2604_22138
