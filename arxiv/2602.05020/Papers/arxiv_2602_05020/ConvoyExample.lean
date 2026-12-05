module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lars Grüne and Mario Sperl,
"Decaying Sensitivity of the Zero Solution for a Class of Nonlinear Optimal Control Problems",
arXiv:2602.05020 (v2), https://arxiv.org/abs/2602.05020.
Original paper copyright (c) 2026 Lars Grüne and Mario Sperl, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2602.05020/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2602_05020.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Vehicle Convoy Model and Asymptotic Controllability Verification

This module formalizes the vehicle-convoy model and theoretical verification in Section 5
(`\label{sec:numerics}`, Figure 1 `\label{fig:convoy_graph}`) and Remark 1
(`\label{rem:dimension_independent}`) of Grüne and Sperl (`arXiv:2602.05020v2`):

1. **Vehicle convoy dynamics and feedback linearization (`\label{sec:numerics}`)**:
   Subsystem dimensions `convoyStateDim` (`n_i = 2`) and `convoyCtrlDim` (`m_i = 1`), nonlinear
   double-integrator dynamics with viscous and quadratic drag `convoyVectorField`, and exact
   feedback linearization `convoyFeedback`.
2. **Quadratic cost matrices and dimension-independent spectral bounds**:
   Block-diagonal control matrix `convoyControlMatrix` and tridiagonal-block state coupling matrix
   `convoyStateMatrix`, proving symmetry, exact quadratic-form expansion
   `stateCost_convoyStateMatrix_eq`, positive definiteness (`convoyStateMatrix_posDef`,
   `convoyControlMatrix_posDef`), coercivity `mu_le_stateCost_convoyStateMatrix` with
   `μ = min 1 γ`, and dimension-independent Euclidean operator-norm bounds
   `convoyStateMatrix_opNorm_le` (`M_Q = 5 + γ`) and `convoyControlMatrix_opNorm_le` (`M_R = δ`).
3. **Sequential coupling graph and graph distance (`\label{fig:convoy_graph}`)**:
   Characterization `couplingGraph_convoyStateMatrix_adj` of adjacency by `|i - j| = 1` and exact
   path-graph distance `graphDist_convoyStateMatrix` equal to `|i - j|`.
4. **Closed-loop exponential decay and asymptotic controllability**:
   Lyapunov energy decay `convoy_closedLoop_exp_decay` for the feedback-linearized damped
   oscillator for every `β > 0`, establishing `convoy_isAsymptoticallyControllable` on bounded
   Euclidean balls with dimension-independent constants `(C, σ)`.
5. **Dimension-independent exponential spatial decay and concrete `s = 3` witness**:
   `convoy_dimension_independent_bound`, `convoy_decaying_sensitivity` (applying
   `decaying_sensitivity_zero_solution` with `s`-independent constants), and
   `convoy_nonvacuity_witness` instantiating all hypotheses of `decaying_sensitivity_zero_solution`
   jointly on a 3-vehicle convoy.

## Main declarations

* `Papers.«arxiv-2602.05020».convoyStateDim`, `Papers.«arxiv-2602.05020».convoyCtrlDim`,
  `Papers.«arxiv-2602.05020».convoyVectorField`,
  `Papers.«arxiv-2602.05020».convoyVectorField_zero`,
  `Papers.«arxiv-2602.05020».convoyFeedback`,
  `Papers.«arxiv-2602.05020».convoyVectorField_convoyFeedback`.
* `Papers.«arxiv-2602.05020».convoyControlMatrix`,
  `Papers.«arxiv-2602.05020».convoyControlMatrix_posDef`,
  `Papers.«arxiv-2602.05020».convoyControlMatrix_opNorm_le`,
  `Papers.«arxiv-2602.05020».convoyStateMatrix`,
  `Papers.«arxiv-2602.05020».convoyStateMatrix_isSymm`,
  `Papers.«arxiv-2602.05020».stateCost_convoyStateMatrix_eq`,
  `Papers.«arxiv-2602.05020».mu_le_stateCost_convoyStateMatrix`,
  `Papers.«arxiv-2602.05020».convoyStateMatrix_posDef`,
  `Papers.«arxiv-2602.05020».convoyStateMatrix_opNorm_le`.
* `Papers.«arxiv-2602.05020».couplingGraph_convoyStateMatrix_adj`,
  `Papers.«arxiv-2602.05020».graphDist_convoyStateMatrix`.
* `Papers.«arxiv-2602.05020».convoy_isAsymptoticallyControllable`,
  `Papers.«arxiv-2602.05020».convoy_dimension_independent_bound`,
  `Papers.«arxiv-2602.05020».convoy_decaying_sensitivity`,
  `Papers.«arxiv-2602.05020».convoy_nonvacuity_witness`.

## Source correspondence

* Section 5 (`\label{sec:numerics}`, nonlinear vehicle dynamics): `convoyStateDim`,
  `convoyCtrlDim`, `convoyVectorField`, `convoyVectorField_zero`.
* Section 5 (`\label{sec:numerics}`, quadratic cost functional and matrices `Q`, `R`):
  `convoyControlMatrix`, `convoyStateMatrix`, `convoyStateMatrix_isSymm`,
  `stateCost_convoyStateMatrix_eq`, `mu_le_stateCost_convoyStateMatrix`,
  `convoyStateMatrix_posDef`, `convoyStateMatrix_opNorm_le`, `convoyControlMatrix_posDef`,
  `convoyControlMatrix_opNorm_le`.
* Section 5, Figure 1 (`\label{fig:convoy_graph}`): `couplingGraph_convoyStateMatrix_adj`,
  `graphDist_convoyStateMatrix`.
* Section 5 (`\label{sec:numerics}`, feedback linearization & Assumption 1 verification):
  `convoyFeedback`, `convoyVectorField_convoyFeedback`, `convoy_isAsymptoticallyControllable`.
* Section 3, Remark 1 (`\label{rem:dimension_independent}`) and Section 5 non-vacuity check:
  `convoy_dimension_independent_bound`, `convoy_nonvacuity_witness`.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2602_05020

/-! ### 1. Vehicle Convoy Dimensions, Nonlinear Dynamics, and Feedback Linearization -/

section Dynamics

/-- State dimension `n_i = 2` (position and velocity) for each vehicle in an `s`-vehicle convoy. -/
def convoyStateDim (s : ℕ) : Fin s → ℕ := fun _ ↦ 2

/-- Control dimension `m_i = 1` (scalar acceleration input) for each vehicle in a convoy. -/
def convoyCtrlDim (s : ℕ) : Fin s → ℕ := fun _ ↦ 1

@[simp, grind =] theorem convoyStateDim_apply (s : ℕ) (i : Fin s) : convoyStateDim s i = 2 := rfl

@[simp, grind =] theorem convoyCtrlDim_apply (s : ℕ) (i : Fin s) : convoyCtrlDim s i = 1 := rfl

/-- Nonlinear single-vehicle vector field `f_i((y_i, v_i), u_i) = (v_i, -β v_i - κ v_i |v_i| + u_i)`
with viscous damping `β` and quadratic drag `κ` (`\label{sec:numerics}`). -/
def convoyVectorField (β κ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -β * x 1 - κ * x 1 * |x 1| + u 0]

theorem convoyVectorField_def (β κ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    convoyVectorField β κ x u = ![x 1, -β * x 1 - κ * x 1 * |x 1| + u 0] := rfl

@[simp, grind =] theorem convoyVectorField_apply_zero (β κ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    convoyVectorField β κ x u 0 = x 1 := rfl

@[simp, grind =] theorem convoyVectorField_apply_one (β κ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    convoyVectorField β κ x u 1 = -β * x 1 - κ * x 1 * |x 1| + u 0 := rfl

/-- Equilibrium property `f_i(0, 0) = 0` of the vehicle vector field. -/
@[simp, grind =] theorem convoyVectorField_zero (β κ : ℝ) : convoyVectorField β κ 0 0 = 0 := by
  ext a; fin_cases a <;> simp

/-- Feedback-linearizing control law `F_i(y_i, v_i) = -y_i + κ v_i |v_i|` cancelling the quadratic
drag and introducing unit position restoring force (`\label{sec:numerics}`). -/
def convoyFeedback (κ : ℝ) (x_i : Fin 2 → ℝ) : Fin 1 → ℝ :=
  ![-x_i 0 + κ * x_i 1 * |x_i 1|]

theorem convoyFeedback_def (κ : ℝ) (x_i : Fin 2 → ℝ) :
    convoyFeedback κ x_i = ![-x_i 0 + κ * x_i 1 * |x_i 1|] := rfl

@[simp, grind =] theorem convoyFeedback_apply_zero (κ : ℝ) (x_i : Fin 2 → ℝ) :
    convoyFeedback κ x_i 0 = -x_i 0 + κ * x_i 1 * |x_i 1| := rfl

/-- Exact closed-loop feedback linearization `f_i(x_i, F_i(x_i)) = (v_i, -y_i - β v_i)`. -/
@[simp, grind =] theorem convoyVectorField_convoyFeedback (β κ : ℝ) (x_i : Fin 2 → ℝ) :
    convoyVectorField β κ x_i (convoyFeedback κ x_i) = ![x_i 1, -x_i 0 - β * x_i 1] := by
  ext a
  induction a using Fin.cases with
  | zero => simp [convoyVectorField, convoyFeedback]
  | succ a =>
    fin_cases a
    simp [convoyVectorField, convoyFeedback]
    ring

end Dynamics

/-! ### 2. Quadratic Cost Matrices and Dimension-Independent Spectral Bounds -/

section CostMatrices

/-- Block-diagonal control weight family `R_k = diag(δ)` (`\label{sec:numerics}`). -/
def convoyControlMatrix (s : ℕ) (δ : ℝ) : Fin s → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ Matrix.diagonal ![δ]

@[simp, grind =] theorem convoyControlMatrix_apply (s : ℕ) (δ : ℝ) (k : Fin s) :
    convoyControlMatrix s δ k = Matrix.diagonal ![δ] := rfl

theorem convoyControlMatrix_isSymm (s : ℕ) (δ : ℝ) (k : Fin s) :
    (convoyControlMatrix s δ k).IsSymm :=
  Matrix.isSymm_diagonal _

theorem convoyControlMatrix_posDef (s : ℕ) {δ : ℝ} (hδ : 0 < δ) (k : Fin s) :
    (convoyControlMatrix s δ k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (convoyControlMatrix_isSymm s δ k) fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext a; fin_cases a; exact h0)
  rw [star_trivial]
  simp only [convoyControlMatrix_apply, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  rw [← mul_assoc, mul_comm (v 0) δ, mul_assoc, ← sq]
  exact mul_pos hδ (sq_pos_of_ne_zero hv0)

theorem convoyControlMatrix_posSemidef (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (k : Fin s) :
    (convoyControlMatrix s δ k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (convoyControlMatrix_isSymm s δ k) fun v ↦ ?_
  rw [star_trivial]
  simp only [convoyControlMatrix_apply, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  rw [← mul_assoc, mul_comm (v 0) δ, mul_assoc, ← sq]
  exact mul_nonneg hδ (sq_nonneg _)

/-- Exact evaluation of `controlCost (convoyControlMatrix s δ) u` as `δ * ‖u‖₂²`. -/
theorem controlCost_convoyControlMatrix (s : ℕ) (δ : ℝ) (u : Fin s → Fin 1 → ℝ) :
    controlCost (convoyControlMatrix s δ) u =
      δ * (aggNorm (fun _ ↦ euclideanSubsysNorm 1) u) ^ 2 := by
  rw [controlCost_def, aggNorm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [euclideanSubsysNorm_sq]
  simp only [convoyControlMatrix_apply, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  ring

/-- Euclidean operator-norm bound `‖R u‖₂ ≤ δ ‖u‖₂` for `0 ≤ δ`. -/
theorem convoyControlMatrix_opNorm_le (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin s → Fin 1 → ℝ) :
    aggNorm (fun _ ↦ euclideanSubsysNorm 1)
        ((flatEquiv (convoyCtrlDim s)).symm
          (Matrix.blockDiagonal' (convoyControlMatrix s δ) *ᵥ flatEquiv (convoyCtrlDim s) u)) ≤
      δ * aggNorm (fun _ ↦ euclideanSubsysNorm 1) u := by
  have heq :
      (flatEquiv (convoyCtrlDim s)).symm
        (Matrix.blockDiagonal' (convoyControlMatrix s δ) *ᵥ flatEquiv (convoyCtrlDim s) u) =
      δ • u := by
    ext k a
    induction a using Fin.cases with
    | zero =>
      change (Matrix.blockDiagonal' (convoyControlMatrix s δ) *ᵥ
        flatEquiv (convoyCtrlDim s) u) ⟨k, 0⟩ = δ * u k 0
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_sigma, Finset.sum_eq_single k]
      · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.blockDiagonal'_apply_eq, convoyControlMatrix_apply, Matrix.diagonal_apply_eq]
        rfl
      · intro j _ hjk
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : (⟨k, (0 : Fin 1)⟩ : Σ i : Fin s, Fin (convoyCtrlDim s i)).1 ≠
            (⟨j, b⟩ : Σ i : Fin s, Fin (convoyCtrlDim s i)).1 := hjk.symm
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, zero_mul]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    | succ a => fin_cases a
  rw [heq, aggNorm_smul, abs_of_nonneg hδ]

/-- Tridiagonal-block state cost matrix `Q` for the vehicle convoy (`\label{sec:numerics}`).
Diagonal block `(i, i)` is `diag(d_i, γ)` where `d_i = (if i = 0 then 1 else 2) +
(if i + 1 < s then 1 else 0)` (so `2` at endpoints when `s ≥ 2`, `3` in the interior, and `1`
when `s = 1`), off-diagonal neighbor blocks `|i - j| = 1` are `diag(-1, 0)`, and all other blocks
vanish. -/
def convoyStateMatrix (s : ℕ) (γ : ℝ) :
    Matrix (Σ _ : Fin s, Fin 2) (Σ _ : Fin s, Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      Matrix.diagonal
        ![((if p.1.1 = 0 then 1 else 2) + (if p.1.1 + 1 < s then 1 else 0) : ℝ), γ] p.2 q.2
    else if p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 then
      Matrix.diagonal ![-1, 0] p.2 q.2
    else
      0

@[simp, grind =] theorem subblock_convoyStateMatrix_self (s : ℕ) (γ : ℝ) (i : Fin s) :
    subblock (convoyStateMatrix s γ) i i =
      Matrix.diagonal
        ![((if i.1 = 0 then 1 else 2) + (if i.1 + 1 < s then 1 else 0) : ℝ), γ] := by
  ext a b; simp [subblock_apply, convoyStateMatrix]

theorem subblock_convoyStateMatrix_adj (s : ℕ) (γ : ℝ) {i j : Fin s}
    (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    subblock (convoyStateMatrix s γ) i j = Matrix.diagonal ![-1, 0] := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  ext a b; simp [subblock_apply, convoyStateMatrix, hij, h]

theorem subblock_convoyStateMatrix_of_not_adj (s : ℕ) (γ : ℝ) {i j : Fin s} (hij : i ≠ j)
    (hadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) :
    subblock (convoyStateMatrix s γ) i j = 0 := by
  ext a b; simp [subblock_apply, convoyStateMatrix, hij, hadj]

/-- Symmetry of the vehicle-convoy state cost matrix `Q`. -/
theorem convoyStateMatrix_isSymm (s : ℕ) (γ : ℝ) : (convoyStateMatrix s γ).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, convoyStateMatrix, Matrix.of_apply]
  by_cases hpq : p.1 = q.1
  · rw [hpq]; simp only [↓reduceIte, Matrix.diagonal_apply]
    by_cases hab : q.2 = p.2
    · rw [hab]
    · simp [hab, Ne.symm hab]
  · have hor : (q.1.1 + 1 = p.1.1 ∨ p.1.1 + 1 = q.1.1) ↔
        (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) := or_comm
    simp only [hpq, Ne.symm hpq, ↓reduceIte, hor]
    split_ifs with hadj
    · simp only [Matrix.diagonal_apply]
      by_cases hab : q.2 = p.2
      · rw [hab]
      · simp [hab, Ne.symm hab]
    · rfl

private lemma diagonal2_mulVec_zero (d₀ d₁ : ℝ) (v : Fin 2 → ℝ) :
    (Matrix.diagonal ![d₀, d₁] *ᵥ v) 0 = d₀ * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma diagonal2_mulVec_one (d₀ d₁ : ℝ) (v : Fin 2 → ℝ) :
    (Matrix.diagonal ![d₀, d₁] *ᵥ v) 1 = d₁ * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sum_fin_lt_pred {s : ℕ} (g : Fin s → ℝ) :
    (∑ i : Fin s, if i.1 + 1 < s then g i else 0) =
      ∑ k : Fin (s - 1), g ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩ := by
  cases s with
  | zero => simp
  | succ s =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.add_lt_add_right k.2 1) h]; rfl

private lemma sum_fin_dite_lt_pred {s : ℕ} (g : ∀ i : Fin s, i.1 + 1 < s → ℝ) :
    (∑ i : Fin s, if h : i.1 + 1 < s then g i h else 0) =
      ∑ k : Fin (s - 1),
        g ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩ (Nat.add_lt_of_lt_sub k.isLt) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd (Nat.add_lt_add_right k.2 1) h

private lemma sum_fin_pos_pred {s : ℕ} (g : Fin s → ℝ) :
    (∑ i : Fin s, if 0 < i.1 then g i else 0) =
      ∑ k : Fin (s - 1), g ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := by
  cases s with
  | zero => simp
  | succ s =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceIte, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos k.1) h]; rfl

private lemma prev_term_eq_zero {s : ℕ} (x : Fin s → Fin 2 → ℝ) {i j : Fin s}
    (h : 0 < i.1 → j ≠ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩) :
    (if 0 < i.1 then
      if j = ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ then
        -x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0
      else 0 else 0) = 0 := by
  split_ifs with h0 h1
  · exact absurd h1 (h h0)
  · rfl
  · rfl

private lemma next_term_eq_zero {s : ℕ} (x : Fin s → Fin 2 → ℝ) {i j : Fin s}
    (h : ∀ hs : i.1 + 1 < s, j ≠ ⟨i.1 + 1, hs⟩) :
    (if hs : i.1 + 1 < s then
      if j = ⟨i.1 + 1, hs⟩ then -x ⟨i.1 + 1, hs⟩ 0 else 0 else 0) = 0 := by
  split_ifs with hs h2
  · exact absurd h2 (h hs)
  · rfl
  · rfl

private lemma convoy_row_mulVec (s : ℕ) (γ : ℝ) (x : Fin s → Fin 2 → ℝ) (i : Fin s) :
    (∑ j : Fin s, subblock (convoyStateMatrix s γ) i j *ᵥ x j) =
      ![((if i.1 = 0 then 1 else 2) + (if i.1 + 1 < s then 1 else 0)) * x i 0 -
          (if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0 else 0) -
          (if h : i.1 + 1 < s then x ⟨i.1 + 1, h⟩ 0 else 0),
        γ * x i 1] := by
  ext a
  induction a using Fin.cases with
  | zero =>
    change (∑ j : Fin s, subblock (convoyStateMatrix s γ) i j *ᵥ x j) 0 =
      ((if i.1 = 0 then 1 else 2) + (if i.1 + 1 < s then 1 else 0)) * x i 0 -
        (if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0 else 0) -
        (if h : i.1 + 1 < s then x ⟨i.1 + 1, h⟩ 0 else 0)
    have h_terms : ∀ j : Fin s,
        (subblock (convoyStateMatrix s γ) i j *ᵥ x j) 0 =
          (if j = i then
            ((if i.1 = 0 then 1 else 2) + (if i.1 + 1 < s then 1 else 0)) * x i 0
          else 0) +
          (if 0 < i.1 then
            if j = ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ then
              -x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0
            else 0
          else 0) +
          (if h : i.1 + 1 < s then
            if j = ⟨i.1 + 1, h⟩ then -x ⟨i.1 + 1, h⟩ 0 else 0
          else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        rw [subblock_convoyStateMatrix_self, diagonal2_mulVec_zero,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          prev_term_eq_zero x fun _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega,
          next_term_eq_zero x fun _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega,
          add_zero, add_zero]
      · have hij : i ≠ j := Ne.symm hji
        have hself0 : (if j = i then
            ((if i.1 = 0 then 1 else 2) + (if i.1 + 1 < s then 1 else 0)) * x i 0
          else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hji
        by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        · rw [subblock_convoyStateMatrix_adj s γ hadj, diagonal2_mulVec_zero, hself0, zero_add]
          rcases hadj with hnext | hprev
          · have hs : i.1 + 1 < s := by have := j.isLt; omega
            have hj_eq : j = ⟨i.1 + 1, hs⟩ := Fin.ext hnext.symm
            rw [prev_term_eq_zero x
                  (fun _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega),
              zero_add]
            split_ifs
            rw [hj_eq]; ring
          · have h0 : 0 < i.1 := by omega
            have hj_eq : j = ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ :=
              Fin.ext (by dsimp; omega)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hj_eq h),
              next_term_eq_zero x fun _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega,
              add_zero, hj_eq]
            ring
        · rw [subblock_convoyStateMatrix_of_not_adj s γ hij hadj, Matrix.zero_mulVec,
            Pi.zero_apply, hself0, zero_add,
            prev_term_eq_zero x fun _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega,
            next_term_eq_zero x fun _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega,
            add_zero]
    rw [Finset.sum_apply]
    simp_rw [h_terms, Finset.sum_add_distrib]
    by_cases h0 : 0 < i.1 <;> by_cases hs : i.1 + 1 < s <;> simp [h0, hs, sub_eq_add_neg]
  | succ a =>
    fin_cases a
    change (∑ j : Fin s, subblock (convoyStateMatrix s γ) i j *ᵥ x j) 1 = γ * x i 1
    have h_terms : ∀ j : Fin s,
        (subblock (convoyStateMatrix s γ) i j *ᵥ x j) 1 = if j = i then γ * x i 1 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; rw [subblock_convoyStateMatrix_self, diagonal2_mulVec_one,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        · rw [subblock_convoyStateMatrix_adj s γ hadj, diagonal2_mulVec_one, zero_mul]
        · rw [subblock_convoyStateMatrix_of_not_adj s γ (Ne.symm hji) hadj,
            Matrix.zero_mulVec, Pi.zero_apply]
    rw [Finset.sum_apply]; simp_rw [h_terms]; simp

/-- Exact quadratic-form identity (`\label{sec:numerics}`, lines 394–396):
`xᵀ Q x = ∑_{i=0}^{s-1} (y_i² + γ v_i²) + ∑_{i=0}^{s-2} (y_{i+1} - y_i)²`. -/
theorem stateCost_convoyStateMatrix_eq (s : ℕ) (γ : ℝ) (x : Fin s → Fin 2 → ℝ) :
    stateCost (convoyStateMatrix s γ) x =
      ∑ i : Fin s, ((x i 0) ^ 2 + γ * (x i 1) ^ 2) +
        ∑ i : Fin (s - 1),
          (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ 0 -
            x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le s 1)⟩ 0) ^ 2 := by
  rw [stateCost_eq_sum_subblock]
  have hrow : ∀ i : Fin s,
      (∑ j : Fin s, dotProduct (x i) (subblock (convoyStateMatrix s γ) i j *ᵥ x j)) =
        ((x i 0) ^ 2 + γ * (x i 1) ^ 2) +
          (if 0 < i.1 then
            (x i 0) ^ 2 - x i 0 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0
          else 0) +
          (if h : i.1 + 1 < s then (x i 0) ^ 2 - x i 0 * x ⟨i.1 + 1, h⟩ 0 else 0) := by
    intro i
    have hdot : (∑ j : Fin s, dotProduct (x i) (subblock (convoyStateMatrix s γ) i j *ᵥ x j)) =
        dotProduct (x i) (∑ j : Fin s, subblock (convoyStateMatrix s γ) i j *ᵥ x j) := by
      simp only [dotProduct, Fin.sum_univ_two, Finset.sum_apply, Finset.mul_sum,
        Finset.sum_add_distrib]
    rw [hdot, convoy_row_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> first | omega | ring
  simp_rw [hrow, Finset.sum_add_distrib]
  have hprev :
      (∑ i : Fin s,
        if 0 < i.1 then
          (x i 0) ^ 2 - x i 0 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0
        else 0) =
      ∑ k : Fin (s - 1),
        ((x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ 0) ^ 2 -
          x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ 0 *
            x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩ 0) := by
    rw [sum_fin_pos_pred]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hnext :
      (∑ i : Fin s,
        if h : i.1 + 1 < s then (x i 0) ^ 2 - x i 0 * x ⟨i.1 + 1, h⟩ 0 else 0) =
      ∑ k : Fin (s - 1),
        ((x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩ 0) ^ 2 -
          x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩ 0 *
            x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ 0) :=
    sum_fin_dite_lt_pred _
  rw [hprev, hnext, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Coercivity lower bound `min 1 γ * ‖x‖₂² ≤ xᵀ Q x` independent of the convoy size `s`. -/
theorem mu_le_stateCost_convoyStateMatrix (s : ℕ) (γ : ℝ) (x : Fin s → Fin 2 → ℝ) :
    min 1 γ * (aggNorm (fun _ ↦ euclideanSubsysNorm 2) x) ^ 2 ≤
      stateCost (convoyStateMatrix s γ) x := by
  rw [stateCost_convoyStateMatrix_eq, aggNorm_sq, Finset.mul_sum]
  have hsum1 :
      (∑ i : Fin s, min 1 γ * (euclideanSubsysNorm 2 (x i)) ^ 2) ≤
        ∑ i : Fin s, ((x i 0) ^ 2 + γ * (x i 1) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [euclideanSubsysNorm_sq]; simp only [dotProduct, Fin.sum_univ_two]
    have h1 : min 1 γ ≤ 1 := min_le_left 1 γ
    have h2 : min 1 γ ≤ γ := min_le_right 1 γ
    nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1)]
  have hsum2 : 0 ≤ ∑ i : Fin (s - 1),
      (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ 0 -
        x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le s 1)⟩ 0) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Positive definiteness of `convoyStateMatrix s γ` for every `γ > 0` and every `s : ℕ`. -/
theorem convoyStateMatrix_posDef (s : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (convoyStateMatrix s γ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (convoyStateMatrix_isSymm s γ) fun v hv ↦ ?_
  let x : Fin s → Fin 2 → ℝ := (flatEquiv (convoyStateDim s)).symm v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv (by ext ⟨i, a⟩; exact congrFun (congrFun hx0 i) a)
  have hnorm_ne : aggNorm (fun _ ↦ euclideanSubsysNorm 2) x ≠ 0 := by
    intro h0
    rw [aggNorm_def, subvecNorm_def, Real.sqrt_eq_zero
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
    apply hx_ne; ext i a
    rw [isSeparatedSeminormFamily_euclideanSubsysNorm (convoyStateDim s) i (x i)
      (sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))]
    rfl
  have hpos : 0 < min 1 γ * (aggNorm (fun _ ↦ euclideanSubsysNorm 2) x) ^ 2 :=
    mul_pos (lt_min zero_lt_one hγ) (sq_pos_of_ne_zero hnorm_ne)
  have hsc : stateCost (convoyStateMatrix s γ) x = dotProduct v (convoyStateMatrix s γ *ᵥ v) := by
    rw [stateCost_def]
    have hfv : flatEquiv (convoyStateDim s) x = v := LinearEquiv.apply_symm_apply _ v
    exact congrArg₂ dotProduct hfv (congrArg (convoyStateMatrix s γ *ᵥ ·) hfv)
  rw [star_trivial, ← hsc]
  exact hpos.trans_le (mu_le_stateCost_convoyStateMatrix s γ x)

private lemma sum_diff_sq_le_four_mul {s : ℕ} (u : Fin s → ℝ) :
    (∑ k : Fin (s - 1),
      (u ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ -
        u ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩) ^ 2) ≤
      4 * ∑ i : Fin s, (u i) ^ 2 := by
  calc
    (∑ k : Fin (s - 1),
        (u ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ -
          u ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩) ^ 2)
      ≤ ∑ k : Fin (s - 1),
          (2 * (u ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩) ^ 2 +
            2 * (u ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩) ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        nlinarith [sq_nonneg
          (u ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ +
            u ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩)]
    _ = 2 * (∑ k : Fin (s - 1), (u ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩) ^ 2) +
          2 * (∑ k : Fin (s - 1),
            (u ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (∑ i : Fin s, (u i) ^ 2) + 2 * (∑ i : Fin s, (u i) ^ 2) := by
        rw [← sum_fin_pos_pred (fun i : Fin s ↦ (u i) ^ 2),
          ← sum_fin_lt_pred (fun i : Fin s ↦ (u i) ^ 2)]
        refine add_le_add
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num))
        · split_ifs <;> simp [sq_nonneg]
        · split_ifs <;> simp [sq_nonneg]
    _ = 4 * ∑ i : Fin s, (u i) ^ 2 := by ring

/-- Dimension-independent Euclidean operator-norm bound `‖Q x‖₂ ≤ (5 + γ) ‖x‖₂` for `0 ≤ γ`. -/
theorem convoyStateMatrix_opNorm_le (s : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin s → Fin 2 → ℝ) :
    aggNorm (fun _ ↦ euclideanSubsysNorm 2)
        ((flatEquiv (convoyStateDim s)).symm
          (convoyStateMatrix s γ *ᵥ flatEquiv (convoyStateDim s) x)) ≤
      (5 + γ) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x := by
  let y : Fin s → Fin 2 → ℝ :=
    (flatEquiv (convoyStateDim s)).symm
      (convoyStateMatrix s γ *ᵥ flatEquiv (convoyStateDim s) x)
  have hy_row : ∀ i : Fin s, y i =
      ![((if i.1 = 0 then 1 else 2) + (if i.1 + 1 < s then 1 else 0)) * x i 0 -
          (if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0 else 0) -
          (if h : i.1 + 1 < s then x ⟨i.1 + 1, h⟩ 0 else 0),
        γ * x i 1] := by
    intro i; ext a
    have h1 : y i a = (∑ j : Fin s, subblock (convoyStateMatrix s γ) i j *ᵥ x j) a := by
      change (convoyStateMatrix s γ *ᵥ flatEquiv (convoyStateDim s) x) ⟨i, a⟩ =
        (∑ j : Fin s, subblock (convoyStateMatrix s γ) i j *ᵥ x j) a
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply, subblock_apply]
      rfl
    rw [h1, convoy_row_mulVec]
  let a : Fin s → ℝ := fun i ↦ x i 0
  let b : Fin s → ℝ :=
    fun i ↦ if 0 < i.1 then x i 0 - x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0 else 0
  let c : Fin s → ℝ := fun i ↦ if h : i.1 + 1 < s then x i 0 - x ⟨i.1 + 1, h⟩ 0 else 0
  have hy0_split : ∀ i : Fin s, y i 0 = a i + b i + c i := fun i ↦ by
    rw [hy_row i]; dsimp only [a, b, c, Matrix.cons_val_zero]; split_ifs <;> first | omega | ring
  have hb_sq : (∑ i : Fin s, (b i) ^ 2) ≤ 4 * ∑ i : Fin s, (x i 0) ^ 2 := by
    have h1 : (∑ i : Fin s, (b i) ^ 2) =
        ∑ i : Fin s, if 0 < i.1 then
          (x i 0 - x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.isLt⟩ 0) ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [b]; split_ifs <;> simp
    rw [h1, sum_fin_pos_pred]
    simpa using sum_diff_sq_le_four_mul (fun i : Fin s ↦ x i 0)
  have hc_sq : (∑ i : Fin s, (c i) ^ 2) ≤ 4 * ∑ i : Fin s, (x i 0) ^ 2 := by
    have h1 : (∑ i : Fin s, (c i) ^ 2) =
        ∑ i : Fin s, if h : i.1 + 1 < s then (x i 0 - x ⟨i.1 + 1, h⟩ 0) ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; split_ifs <;> simp
    rw [h1, sum_fin_dite_lt_pred]
    calc
      (∑ k : Fin (s - 1),
          (x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩ 0 -
            x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ 0) ^ 2)
        = ∑ k : Fin (s - 1),
            (x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ 0 -
              x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le s 1)⟩ 0) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ 4 * ∑ i : Fin s, (x i 0) ^ 2 := sum_diff_sq_le_four_mul (fun i : Fin s ↦ x i 0)
  have hy0_sq : (∑ i : Fin s, (y i 0) ^ 2) ≤ 25 * ∑ i : Fin s, (x i 0) ^ 2 := by
    calc
      (∑ i : Fin s, (y i 0) ^ 2)
        ≤ ∑ i : Fin s, (5 * (a i) ^ 2 + (5 / 2) * (b i) ^ 2 + (5 / 2) * (c i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hy0_split i]
          nlinarith [sq_nonneg (2 * a i - b i), sq_nonneg (2 * a i - c i), sq_nonneg (b i - c i)]
      _ = 5 * (∑ i : Fin s, (x i 0) ^ 2) + (5 / 2) * (∑ i : Fin s, (b i) ^ 2) +
            (5 / 2) * (∑ i : Fin s, (c i) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ 25 * ∑ i : Fin s, (x i 0) ^ 2 := by linarith
  have hy1_sq : (∑ i : Fin s, (y i 1) ^ 2) = γ ^ 2 * ∑ i : Fin s, (x i 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy_row i]; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hlhs :
      (aggNorm (fun _ ↦ euclideanSubsysNorm 2) y) ^ 2 =
        (∑ i : Fin s, (y i 0) ^ 2) + ∑ i : Fin s, (y i 1) ^ 2 := by
    rw [aggNorm_sq]
    simp_rw [euclideanSubsysNorm_sq, dotProduct, Fin.sum_univ_two, ← sq, Finset.sum_add_distrib]
  have hrhs :
      ((5 + γ) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x) ^ 2 =
        (5 + γ) ^ 2 * (∑ i : Fin s, (x i 0) ^ 2) + (5 + γ) ^ 2 * ∑ i : Fin s, (x i 1) ^ 2 := by
    rw [mul_pow, aggNorm_sq]
    simp_rw [euclideanSubsysNorm_sq, dotProduct, Fin.sum_univ_two, ← sq, Finset.sum_add_distrib,
      mul_add]
  have hsq :
      (aggNorm (fun _ ↦ euclideanSubsysNorm 2) y) ^ 2 ≤
        ((5 + γ) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x) ^ 2 := by
    rw [hlhs, hrhs, hy1_sq]
    have hx0_nn : 0 ≤ ∑ i : Fin s, (x i 0) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hx1_nn : 0 ≤ ∑ i : Fin s, (x i 1) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hrhs_nn : 0 ≤ (5 + γ) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x :=
    mul_nonneg (by linarith) (aggNorm_nonneg _ x)
  change aggNorm (fun _ ↦ euclideanSubsysNorm 2) y ≤
    (5 + γ) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x
  nlinarith [aggNorm_nonneg (fun _ ↦ euclideanSubsysNorm 2) y]

end CostMatrices

/-! ### 3. Sequential Coupling Graph and Graph Distance (`\label{fig:convoy_graph}`) -/

section ConvoyGraph

/-- Adjacency characterization (`\label{fig:convoy_graph}`): vehicles `i` and `j` are adjacent in
`couplingGraph (convoyStateMatrix s γ)` if and only if `|i - j| = 1`. -/
theorem couplingGraph_convoyStateMatrix_adj (s : ℕ) (γ : ℝ) (i j : Fin s) :
    (couplingGraph (convoyStateMatrix s γ)).Adj i j ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 := by
  rw [couplingGraph_adj_of_isSymm (convoyStateMatrix_isSymm s γ)]
  refine ⟨fun ⟨hij, hblk⟩ ↦ ?_, fun h1 ↦ ⟨?_, ?_⟩⟩
  · by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · omega
    · exact absurd (subblock_convoyStateMatrix_of_not_adj s γ hij hadj) hblk
  · intro heq; subst heq; simp at h1
  · have hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by omega
    rw [subblock_convoyStateMatrix_adj s γ hadj]
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this

private lemma graphDist_convoyStateMatrix_le_of_le (s : ℕ) (γ : ℝ) :
    ∀ (d : ℕ) (i j : Fin s), i.1 ≤ j.1 → j.1 - i.1 = d →
      graphDist (convoyStateMatrix s γ) i j ≤ (d : ℕ∞)
  | 0, i, j, hij, hd => by
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | d + 1, i, j, hij, hd => by
    let j' : Fin s := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j.isLt⟩
    have hadj : (couplingGraph (convoyStateMatrix s γ)).Adj j' j := by
      rw [couplingGraph_convoyStateMatrix_adj]; dsimp [j']; omega
    have h1 : graphDist (convoyStateMatrix s γ) j' j = 1 :=
      (graphDist_eq_one_iff _ j' j).mpr hadj
    have hih := graphDist_convoyStateMatrix_le_of_le s γ d i j' (by dsimp [j']; omega)
      (by dsimp [j']; omega)
    calc
      graphDist (convoyStateMatrix s γ) i j
        ≤ graphDist (convoyStateMatrix s γ) i j' + graphDist (convoyStateMatrix s γ) j' j :=
          graphDist_triangle _ i j' j
      _ ≤ (d : ℕ∞) + 1 := add_le_add hih (le_of_eq h1)
      _ = ((d + 1 : ℕ) : ℕ∞) := by simp

private lemma natAbs_sub_le_walk_length {s : ℕ} {γ : ℝ} {i j : Fin s}
    (p : (couplingGraph (convoyStateMatrix s γ)).Walk i j) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have h1 : Int.natAbs ((u : ℤ) - (v : ℤ)) = 1 :=
      (couplingGraph_convoyStateMatrix_adj s γ u v).mp hadj
    rw [SimpleGraph.Walk.length_cons]
    have htri : Int.natAbs ((u : ℤ) - (w : ℤ)) ≤
        Int.natAbs ((u : ℤ) - (v : ℤ)) + Int.natAbs ((v : ℤ) - (w : ℤ)) := by
      have : (u : ℤ) - (w : ℤ) = ((u : ℤ) - (v : ℤ)) + ((v : ℤ) - (w : ℤ)) := by ring
      rw [this]; exact Int.natAbs_add_le _ _
    omega

/-- Exact path-graph distance (`\label{fig:convoy_graph}`):
`graphDist (convoyStateMatrix s γ) i j = |i - j|` in `ℕ∞`. -/
theorem graphDist_convoyStateMatrix (s : ℕ) (γ : ℝ) (i j : Fin s) :
    graphDist (convoyStateMatrix s γ) i j = (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · by_cases hij : i.1 ≤ j.1
    · have hd : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.1 - i.1 := by omega
      rw [hd]; exact graphDist_convoyStateMatrix_le_of_le s γ (j.1 - i.1) i j hij rfl
    · rw [graphDist_comm, ← Int.natAbs_neg, neg_sub]
      have hd : Int.natAbs ((j : ℤ) - (i : ℤ)) = i.1 - j.1 := by omega
      rw [hd]; exact graphDist_convoyStateMatrix_le_of_le s γ (i.1 - j.1) j i (by omega) rfl
  · rw [graphDist_def]
    by_cases hreach : (couplingGraph (convoyStateMatrix s γ)).Reachable i j
    · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      rw [← hreach.coe_dist_eq_edist, ← hp, Nat.cast_le]
      exact natAbs_sub_le_walk_length p
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hreach]; exact le_top

end ConvoyGraph

/-! ### 4. Closed-Loop Damped Oscillator Decay and Asymptotic Controllability -/

section ControllabilityVerification

open scoped Matrix.Norms.Operator

/-- Closed-loop linear state matrix `A(β) = [[0, 1], [-1, -β]]` obtained after feedback
linearization `u_i = convoyFeedback κ x_i` (`\label{sec:numerics}`, lines 421–424). -/
noncomputable def convoyClosedLoopMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, -β]

private lemma convoyClosedLoopMatrix_mulVec (β : ℝ) (v : Fin 2 → ℝ) :
    convoyClosedLoopMatrix β *ᵥ v = ![v 1, -v 0 - β * v 1] := by
  ext a; fin_cases a
  · simp [convoyClosedLoopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [convoyClosedLoopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private noncomputable def convoyLyapunov (β : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  (1 + β ^ 2 / 2) * (v 0) ^ 2 + β * v 0 * v 1 + (v 1) ^ 2

private lemma convoyLyapunov_lower (β : ℝ) (v : Fin 2 → ℝ) :
    (1 / 2) * ((v 0) ^ 2 + (v 1) ^ 2) ≤ convoyLyapunov β v := by
  dsimp [convoyLyapunov]; nlinarith [sq_nonneg (β * v 0 + v 1)]

private lemma convoyLyapunov_upper (β : ℝ) (v : Fin 2 → ℝ) :
    convoyLyapunov β v ≤ ((3 + β ^ 2) / 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by
  dsimp [convoyLyapunov]; nlinarith [sq_nonneg (v 0 - β * v 1)]

private noncomputable def convoyEntryCLM (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma hasDerivAt_convoyClosedLoop_sol (β : ℝ) (x₀_i : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • convoyClosedLoopMatrix β) *ᵥ x₀_i)
      (convoyClosedLoopMatrix β *ᵥ (NormedSpace.exp (t • convoyClosedLoopMatrix β) *ᵥ x₀_i))
      t := by
  have hexp := hasDerivAt_exp_smul_const' (convoyClosedLoopMatrix β) t
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • convoyClosedLoopMatrix β) *ᵥ x₀_i)
        ((convoyClosedLoopMatrix β * NormedSpace.exp (t • convoyClosedLoopMatrix β)) *ᵥ x₀_i)
        t := by
    rw [hasDerivAt_pi]; intro a; simp only [Matrix.mulVec, dotProduct]
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    exact ((convoyEntryCLM a b).hasFDerivAt.comp_hasDerivAt t hexp).mul_const (x₀_i b)
  convert hcomp using 1
  exact Matrix.mulVec_mulVec _ _ _

/-- Exponential decay of the feedback-linearized damped oscillator `ẋ = A(β) x` for any `β > 0`:
`‖exp(t A(β)) x₀_i‖₂ ≤ √(3 + β²) exp(-(β / (3 + β²)) t) ‖x₀_i‖₂`. -/
theorem convoy_closedLoop_exp_decay {β : ℝ} (hβ : 0 < β) (x₀_i : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    euclideanSubsysNorm 2 (NormedSpace.exp (t • convoyClosedLoopMatrix β) *ᵥ x₀_i) ≤
      Real.sqrt (3 + β ^ 2) * Real.exp (-(β / (3 + β ^ 2)) * t) * euclideanSubsysNorm 2 x₀_i := by
  let x : ℝ → Fin 2 → ℝ := fun s ↦ NormedSpace.exp (s • convoyClosedLoopMatrix β) *ᵥ x₀_i
  let α : ℝ := 2 * β / (3 + β ^ 2)
  have hα_pos : 0 < α := by positivity
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * convoyLyapunov β (x s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (Real.exp (α * s) *
        (α * convoyLyapunov β (x s) - β * ((x s 0) ^ 2 + (x s 1) ^ 2))) s := by
    intro s
    have hx := hasDerivAt_convoyClosedLoop_sol β x₀_i s
    rw [convoyClosedLoopMatrix_mulVec] at hx
    have hx0 : HasDerivAt (fun r ↦ x r 0) (x s 1) s := by simpa using (hasDerivAt_pi.mp hx) 0
    have hx1 : HasDerivAt (fun r ↦ x r 1) (-x s 0 - β * x s 1) s := by
      simpa using (hasDerivAt_pi.mp hx) 1
    have hV : HasDerivAt (fun r ↦ convoyLyapunov β (x r))
        (-β * ((x s 0) ^ 2 + (x s 1) ^ 2)) s := by
      have h1 := ((hx0.mul hx0).const_mul (1 + β ^ 2 / 2)).add
        (((hx0.mul hx1).const_mul β).add (hx1.mul hx1))
      convert h1 using 1
      · ext r; dsimp [convoyLyapunov]; ring
      · ring
    have hexp : HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (α * s)).comp s ((hasDerivAt_id s).const_mul α)
    convert hexp.mul hV using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    rw [(hg_deriv s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
    have hVu := convoyLyapunov_upper β (x s)
    have hdenom : 0 < 3 + β ^ 2 := by positivity
    have hmul : α * convoyLyapunov β (x s) ≤ β * ((x s 0) ^ 2 + (x s 1) ^ 2) := by
      dsimp [α]; rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]; nlinarith
    linarith
  have hg_le : g t ≤ g 0 := hg_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  have hx0_eq : x 0 = x₀_i := by simp [x, NormedSpace.exp_zero]
  have hV_bound :
      (1 / 2) * ((x t 0) ^ 2 + (x t 1) ^ 2) ≤
        Real.exp (-α * t) * (((3 + β ^ 2) / 2) * ((x₀_i 0) ^ 2 + (x₀_i 1) ^ 2)) := by
    have h1 : Real.exp (α * t) * convoyLyapunov β (x t) ≤ convoyLyapunov β x₀_i := by
      simpa [g, hx0_eq] using hg_le
    have h2 : convoyLyapunov β (x t) ≤ Real.exp (-α * t) * convoyLyapunov β x₀_i := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-α * t))
      rwa [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring,
        Real.exp_zero, one_mul] at hmul
    exact (convoyLyapunov_lower β (x t)).trans
      (h2.trans (mul_le_mul_of_nonneg_left (convoyLyapunov_upper β x₀_i) (Real.exp_nonneg _)))
  have hsq :
      (euclideanSubsysNorm 2 (x t)) ^ 2 ≤
        (Real.sqrt (3 + β ^ 2) * Real.exp (-(β / (3 + β ^ 2)) * t) *
          euclideanSubsysNorm 2 x₀_i) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), euclideanSubsysNorm_sq,
      euclideanSubsysNorm_sq, ← Real.exp_nat_mul]
    simp only [dotProduct, Fin.sum_univ_two, ← sq]
    rw [show (2 : ℕ) * (-(β / (3 + β ^ 2)) * t) = -α * t by dsimp [α]; ring]
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (3 + β ^ 2) * Real.exp (-(β / (3 + β ^ 2)) * t) *
      euclideanSubsysNorm 2 x₀_i :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (apply_nonneg _ _)
  change euclideanSubsysNorm 2 (x t) ≤
    Real.sqrt (3 + β ^ 2) * Real.exp (-(β / (3 + β ^ 2)) * t) * euclideanSubsysNorm 2 x₀_i
  nlinarith [apply_nonneg (euclideanSubsysNorm 2) (x t)]

private lemma abs_fin2_le_euclideanSubsysNorm (v : Fin 2 → ℝ) (a : Fin 2) :
    |v a| ≤ euclideanSubsysNorm 2 v := by
  have h1 : |v a| ^ 2 ≤ (euclideanSubsysNorm 2 v) ^ 2 := by
    rw [euclideanSubsysNorm_sq, sq_abs, dotProduct, Fin.sum_univ_two]
    fin_cases a <;> dsimp <;> simp only [← sq] <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [abs_nonneg (v a), apply_nonneg (euclideanSubsysNorm 2) v]

/-- Asymptotic controllability (`\label{asm:expstab}`, `\label{sec:numerics}` lines 419–432) of the
vehicle convoy on any Euclidean ball `Ω = {x | ‖x‖₂ ≤ R_bound}` (`R_bound > 0`, `U _ = Set.univ`)
with dimension-independent constants `C = √(3 + β²) + κ (3 + β²) R_bound` and
`σ = β / (3 + β²)`. -/
theorem convoy_isAsymptoticallyControllable (s : ℕ) {β κ R_bound : ℝ}
    (hβ : 0 < β) (hκ : 0 ≤ κ) (hR : 0 < R_bound) :
    IsAsymptoticallyControllable
      (fun _ ↦ convoyVectorField β κ)
      {x : Fin s → Fin 2 → ℝ | aggNorm (fun _ ↦ euclideanSubsysNorm 2) x ≤ R_bound}
      (fun _ ↦ Set.univ)
      (fun _ ↦ euclideanSubsysNorm 2)
      (fun _ ↦ euclideanSubsysNorm 1)
      (Real.sqrt (3 + β ^ 2) + κ * (3 + β ^ 2) * R_bound)
      (β / (3 + β ^ 2)) := by
  intro x₀ hx₀
  let C₁ : ℝ := Real.sqrt (3 + β ^ 2)
  let σ : ℝ := β / (3 + β ^ 2)
  let C : ℝ := C₁ + κ * (3 + β ^ 2) * R_bound
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hσ_pos : 0 < σ := by positivity
  have hC₁_le_C : C₁ ≤ C := le_add_of_nonneg_right (by positivity)
  let x : ℝ → Fin s → Fin 2 → ℝ :=
    fun t i ↦ NormedSpace.exp (t • convoyClosedLoopMatrix β) *ᵥ x₀ i
  let u : ℝ → Fin s → Fin 1 → ℝ := fun t i ↦ convoyFeedback κ (x t i)
  have hx_deriv : ∀ (i : Fin s) (t : ℝ),
      HasDerivAt (fun r ↦ x r i) (convoyVectorField β κ (x t i) (u t i)) t := fun i t ↦ by
    have hd := hasDerivAt_convoyClosedLoop_sol β (x₀ i) t
    rwa [convoyClosedLoopMatrix_mulVec, ← convoyVectorField_convoyFeedback β κ (x t i)] at hd
  have hx_sol : IsSystemSol (fun _ ↦ convoyVectorField β κ) x₀ u x := fun i ↦ by
    refine isSubsysSol_of_hasDerivWithinAt (by simp [x, NormedSpace.exp_zero]) ?_
      fun t _ ↦ (hx_deriv i t).hasDerivWithinAt
    have hcont : Continuous (fun r : ℝ ↦ convoyVectorField β κ (x r i) (u r i)) := by
      have hx_cont : Continuous (fun r : ℝ ↦ x r i) :=
        continuous_iff_continuousAt.mpr fun r ↦ (hx_deriv i r).continuousAt
      rw [continuous_pi_iff]; intro a; fin_cases a
      · exact (continuous_apply 1).comp hx_cont
      · dsimp [convoyVectorField, u, convoyFeedback]; fun_prop
    exact hcont.continuousOn
  have hx₀i_le : ∀ i : Fin s, euclideanSubsysNorm 2 (x₀ i) ≤ R_bound := fun i ↦ by
    have h1 := subvecNorm_mono (fun _ ↦ euclideanSubsysNorm 2) (Finset.subset_univ {i}) x₀
    rw [subvecNorm_singleton, ← aggNorm_def] at h1
    exact h1.trans hx₀
  have hx_bound : ∀ t : ℝ, 0 ≤ t →
      aggNorm (fun _ ↦ euclideanSubsysNorm 2) (x t) ≤
        C₁ * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀ := by
    intro t ht
    have hsq :
        (aggNorm (fun _ ↦ euclideanSubsysNorm 2) (x t)) ^ 2 ≤
          (C₁ * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀) ^ 2 := by
      rw [mul_pow, mul_pow, aggNorm_sq, aggNorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := pow_le_pow_left₀ (apply_nonneg _ _) (convoy_closedLoop_exp_decay hβ (x₀ i) ht) 2
      calc
        (euclideanSubsysNorm 2 (x t i)) ^ 2
          ≤ (C₁ * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i)) ^ 2 := h1
        _ = C₁ ^ 2 * Real.exp (-σ * t) ^ 2 * (euclideanSubsysNorm 2 (x₀ i)) ^ 2 := by ring
    have hrhs_nn : 0 ≤ C₁ * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀ :=
      mul_nonneg (mul_nonneg hC₁_pos.le (Real.exp_nonneg _)) (aggNorm_nonneg _ x₀)
    change aggNorm (fun _ ↦ euclideanSubsysNorm 2) (x t) ≤
      C₁ * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀
    nlinarith [aggNorm_nonneg (fun _ ↦ euclideanSubsysNorm 2) (x t)]
  have hu_pt : ∀ (i : Fin s) {t : ℝ}, 0 ≤ t →
      euclideanSubsysNorm 1 (u t i) ≤
        C * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i) := by
    intro i t ht
    have hxi_decay : euclideanSubsysNorm 2 (x t i) ≤
        C₁ * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i) :=
      convoy_closedLoop_exp_decay hβ (x₀ i) ht
    have hexp_le : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hxi_le_R : euclideanSubsysNorm 2 (x t i) ≤ C₁ * R_bound := by
      calc
        euclideanSubsysNorm 2 (x t i)
          ≤ C₁ * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i) := hxi_decay
        _ ≤ C₁ * 1 * R_bound := by have := hx₀i_le i; gcongr
        _ = C₁ * R_bound := by ring
    have hu_norm :
        euclideanSubsysNorm 1 (u t i) =
          abs (-x t i 0 + κ * x t i 1 * abs (x t i 1)) := by
      rw [euclideanSubsysNorm_apply, Fin.sum_univ_one]
      dsimp only [u]; rw [convoyFeedback_apply_zero, Real.sqrt_sq_eq_abs]
    rw [hu_norm]
    have h0 := abs_fin2_le_euclideanSubsysNorm (x t i) 0
    have h1 := abs_fin2_le_euclideanSubsysNorm (x t i) 1
    calc
      abs (-x t i 0 + κ * x t i 1 * abs (x t i 1))
        ≤ abs (-x t i 0) + abs (κ * x t i 1 * abs (x t i 1)) := abs_add_le _ _
      _ = |x t i 0| + κ * |x t i 1| * |x t i 1| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hκ, abs_abs]
      _ ≤ euclideanSubsysNorm 2 (x t i) +
            κ * euclideanSubsysNorm 2 (x t i) * euclideanSubsysNorm 2 (x t i) := by gcongr
      _ ≤ C₁ * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i) +
            κ * (C₁ * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i)) * (C₁ * R_bound) := by
          gcongr
      _ = (C₁ + κ * (C₁ ^ 2) * R_bound) * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i) := by
          ring
      _ = C * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i) := by
          dsimp [C, C₁]; rw [Real.sq_sqrt (by positivity)]
  have hu_bound : ∀ t : ℝ, 0 ≤ t →
      aggNorm (fun _ ↦ euclideanSubsysNorm 1) (u t) ≤
        C * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀ := by
    intro t ht
    have hsq :
        (aggNorm (fun _ ↦ euclideanSubsysNorm 1) (u t)) ^ 2 ≤
          (C * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀) ^ 2 := by
      rw [mul_pow, mul_pow, aggNorm_sq, aggNorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := pow_le_pow_left₀ (apply_nonneg _ _) (hu_pt i ht) 2
      calc
        (euclideanSubsysNorm 1 (u t i)) ^ 2
          ≤ (C * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i)) ^ 2 := h1
        _ = C ^ 2 * Real.exp (-σ * t) ^ 2 * (euclideanSubsysNorm 2 (x₀ i)) ^ 2 := by ring
    have hrhs_nn : 0 ≤ C * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀ :=
      mul_nonneg (mul_nonneg (hC₁_pos.le.trans hC₁_le_C) (Real.exp_nonneg _)) (aggNorm_nonneg _ x₀)
    change aggNorm (fun _ ↦ euclideanSubsysNorm 1) (u t) ≤
      C * Real.exp (-σ * t) * aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀
    nlinarith [aggNorm_nonneg (fun _ ↦ euclideanSubsysNorm 1) (u t)]
  have hu_adm : IsAdmissibleControl (fun _ ↦ Set.univ) u := by
    refine ⟨fun i _ ↦ ?_, fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _,
      C * R_bound, fun i _ ↦ ?_⟩
    · have hcont : Continuous (fun r : ℝ ↦ u r i) := by
        have hx_cont : Continuous (fun r : ℝ ↦ x r i) :=
          continuous_iff_continuousAt.mpr fun r ↦ (hx_deriv i r).continuousAt
        rw [continuous_pi_iff]; intro a; fin_cases a; dsimp [u, convoyFeedback]; fun_prop
      exact hcont.aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
      have ht0 : 0 ≤ t := ht
      have h1 : ‖u t i‖ ≤ euclideanSubsysNorm 1 (u t i) := by
        rw [pi_norm_le_iff_of_nonneg (apply_nonneg (euclideanSubsysNorm 1) (u t i))]
        intro a; induction a using Fin.cases with
        | zero =>
          rw [euclideanSubsysNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
        | succ a => fin_cases a
      have hexp_le : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        ‖u t i‖ ≤ euclideanSubsysNorm 1 (u t i) := h1
        _ ≤ C * Real.exp (-σ * t) * euclideanSubsysNorm 2 (x₀ i) := hu_pt i ht0
        _ ≤ C * 1 * R_bound := by have := hx₀i_le i; gcongr
        _ = C * R_bound := by ring
  refine ⟨u, x, hu_adm, hx_sol, fun t ht ↦ ⟨?_, hu_bound t ht⟩⟩
  exact (hx_bound t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁_le_C (Real.exp_nonneg _))
      (aggNorm_nonneg _ x₀))

end ControllabilityVerification

/-! ### 5. Dimension-Independent Sensitivity Bound and Concrete `s = 3` Witness -/

section DimensionIndependenceAndWitness

/-- **Remark 1 (`\label{rem:dimension_independent}`) — Dimension-independent initial-perturbation
bound for the vehicle convoy**: for fixed `β > 0`, `κ ≥ 0`, `γ > 0`, `δ > 0`, and `R_bound > 0`,
every optimal convoy trajectory starting from a single-vehicle perturbation `x₀` in the ball of
radius `R_bound` satisfies Lemma 1 (`\label{lemma:inipert}`) with constants `C`, `σ`, `μ = min 1 γ`,
`M_Q = 5 + γ`, and `M_R = δ` that are completely independent of the convoy size `s`. -/
theorem convoy_dimension_independent_bound (s : ℕ) {β κ γ δ R_bound : ℝ}
    (hβ : 0 < β) (hκ : 0 ≤ κ) (hγ : 0 < γ) (hδ : 0 < δ) (hR : 0 < R_bound)
    {x₀ : Fin s → Fin 2 → ℝ}
    (hx₀ : aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀ ≤ R_bound)
    {i_star : Fin s} (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → Fin s → Fin 2 → ℝ} {u_star : ℝ → Fin s → Fin 1 → ℝ}
    (hopt : IsOptimalProcess (fun _ ↦ convoyVectorField β κ) (fun _ ↦ Set.univ)
      (convoyStateMatrix s γ) (convoyControlMatrix s δ) x₀ x_star u_star) :
    let C : ℝ := Real.sqrt (3 + β ^ 2) + κ * (3 + β ^ 2) * R_bound
    let σ : ℝ := β / (3 + β ^ 2)
    trajCost (convoyStateMatrix s γ) (convoyControlMatrix s δ) x_star u_star ≠ ⊤ ∧
      l2AggENNormSq (fun _ ↦ euclideanSubsysNorm 2) x_star ≠ ⊤ ∧
      l2AggNorm (fun _ ↦ euclideanSubsysNorm 2) x_star ≤
        Real.sqrt (((5 + γ) + δ) / (2 * σ * min 1 γ)) * C *
          euclideanSubsysNorm 2 (x₀ i_star) := by
  dsimp only
  exact l2AggNorm_le_of_single_perturbation_euclidean
    (by positivity) (by positivity) (lt_min zero_lt_one hγ) (by linarith) hδ.le
    (mu_le_stateCost_convoyStateMatrix s γ)
    (convoyStateMatrix_opNorm_le s hγ.le)
    (convoyControlMatrix_posSemidef s hδ.le)
    (convoyControlMatrix_opNorm_le s hδ.le)
    (convoy_isAsymptoticallyControllable s hβ hκ hR)
    hx₀ hx₀_supp hopt

/-- **End-to-end exponential spatial decay on the vehicle convoy (`\label{thm:main}`,
`\label{sec:numerics}`)**: for any convoy size `s`, single-vehicle perturbation `x₀` supported at
`i_star`, and target vehicle `j : Fin s`,
`‖x_star_j‖_{L_2} ≤ S * ρ ^ |i_star - j| * |x_{0, i_star}|`, with `S` and `ρ < 1` independent of
`s`. -/
theorem convoy_decaying_sensitivity (s : ℕ) {β κ γ δ R_bound : ℝ}
    (hβ : 0 < β) (hκ : 0 ≤ κ) (hγ : 0 < γ) (hδ : 0 < δ) (hR : 0 < R_bound)
    {x₀ : Fin s → Fin 2 → ℝ}
    (hx₀ : aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀ ≤ R_bound)
    {i_star : Fin s} (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → Fin s → Fin 2 → ℝ} {u_star : ℝ → Fin s → Fin 1 → ℝ}
    (hopt : IsOptimalProcess (fun _ ↦ convoyVectorField β κ) (fun _ ↦ Set.univ)
      (convoyStateMatrix s γ) (convoyControlMatrix s δ) x₀ x_star u_star)
    (j : Fin s) :
    let C : ℝ := Real.sqrt (3 + β ^ 2) + κ * (3 + β ^ 2) * R_bound
    let σ : ℝ := β / (3 + β ^ 2)
    let μ : ℝ := min 1 γ
    let M_Q : ℝ := 5 + γ
    l2SubvecNorm (fun _ ↦ euclideanSubsysNorm 2) {j} x_star ≤
      sensitivityScale C σ μ M_Q δ *
        (sensitivityRate C σ μ M_Q δ) ^ Int.natAbs ((i_star : ℤ) - (j : ℤ)) *
        euclideanSubsysNorm 2 (x₀ i_star) := by
  dsimp only
  have h := (decaying_sensitivity_singleton
    (by positivity : 0 < Real.sqrt (3 + β ^ 2) + κ * (3 + β ^ 2) * R_bound)
    (by positivity : 0 < β / (3 + β ^ 2))
    (lt_min zero_lt_one hγ)
    (by linarith : 0 < 5 + γ)
    hδ
    (fun _ ↦ convoyVectorField_zero β κ)
    (fun _ ↦ Set.mem_univ _)
    (convoyStateMatrix_posDef s hγ).posSemidef
    (mu_le_stateCost_convoyStateMatrix s γ)
    (convoyStateMatrix_opNorm_le s hγ.le)
    (convoyControlMatrix_posSemidef s hδ.le)
    (convoyControlMatrix_opNorm_le s hδ.le)
    (convoy_isAsymptoticallyControllable s hβ hκ hR)
    hx₀ hx₀_supp hopt j).2
  rwa [graphDist_convoyStateMatrix, enatPow_coe] at h

/-- Concrete non-vacuity witness on a 3-vehicle convoy (`s = 3`, `β = 2`, `κ = 1`, `γ = 1`,
`δ = 1`, `R_bound = 2`) with non-degenerate single-vehicle initial perturbation
`x₀ 0 = ![1, 1] ≠ 0` (`\label{sec:numerics}`, line 436): verifies simultaneously that `x₀` is
nonzero, lies in `Ω`, is supported at `i_star = 0`, `graphDist Q 0 2 = 2`, and every hypothesis of
`decaying_sensitivity_zero_solution` holds jointly. -/
theorem convoy_nonvacuity_witness :
    let s : ℕ := 3
    let i_star : Fin s := ⟨0, by decide⟩
    let j_end : Fin s := ⟨2, by decide⟩
    let x₀ : Fin s → Fin 2 → ℝ := fun i ↦ if i = i_star then ![1, 1] else 0
    let Ω : Set (Fin s → Fin 2 → ℝ) :=
      {x | aggNorm (fun _ ↦ euclideanSubsysNorm 2) x ≤ 2}
    let C : ℝ := Real.sqrt 7 + 14
    let σ : ℝ := 2 / 7
    x₀ i_star ≠ 0 ∧
      0 < euclideanSubsysNorm 2 (x₀ i_star) ∧
      x₀ ∈ Ω ∧
      (∀ i : Fin s, i ≠ i_star → x₀ i = 0) ∧
      graphDist (convoyStateMatrix s 1) i_star j_end = 2 ∧
      IsAsymptoticallyControllable (fun _ ↦ convoyVectorField 2 1) Ω (fun _ ↦ Set.univ)
        (fun _ ↦ euclideanSubsysNorm 2) (fun _ ↦ euclideanSubsysNorm 1) C σ ∧
      ∀ {x_star : ℝ → Fin s → Fin 2 → ℝ} {u_star : ℝ → Fin s → Fin 1 → ℝ},
        IsOptimalProcess (fun _ ↦ convoyVectorField 2 1) (fun _ ↦ Set.univ)
          (convoyStateMatrix s 1) (convoyControlMatrix s 1) x₀ x_star u_star →
        l2SubvecNorm (fun _ ↦ euclideanSubsysNorm 2) {j_end} x_star ≤
          sensitivityScale C σ 1 6 1 * (sensitivityRate C σ 1 6 1) ^ 2 *
            euclideanSubsysNorm 2 (x₀ i_star) := by
  intro s i_star j_end x₀ Ω C σ
  have hx₀_ne : x₀ i_star ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [x₀] at this
  have hx₀_norm : euclideanSubsysNorm 2 (x₀ i_star) = Real.sqrt 2 := by
    rw [euclideanSubsysNorm_apply]; simp [x₀, Fin.sum_univ_two]; norm_num
  have hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0 :=
    fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hx₀_mem : x₀ ∈ Ω := by
    change aggNorm (fun _ ↦ euclideanSubsysNorm 2) x₀ ≤ 2
    rw [aggNorm_eq_of_single_support (fun _ ↦ euclideanSubsysNorm 2) hx₀_supp, hx₀_norm]
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
  have hctrl : IsAsymptoticallyControllable (fun _ ↦ convoyVectorField 2 1) Ω (fun _ ↦ Set.univ)
      (fun _ ↦ euclideanSubsysNorm 2) (fun _ ↦ euclideanSubsysNorm 1) C σ := by
    have h := convoy_isAsymptoticallyControllable 3 (β := 2) (κ := 1) (R_bound := 2)
      (by norm_num) (by norm_num) (by norm_num)
    convert h using 2 <;> norm_num [C, σ]
  refine ⟨hx₀_ne, ?_, hx₀_mem, hx₀_supp, ?_, hctrl, fun hopt ↦ ?_⟩
  · rw [hx₀_norm]; exact Real.sqrt_pos.mpr (by norm_num)
  · rw [graphDist_convoyStateMatrix]; decide
  · have hb := convoy_decaying_sensitivity 3 (β := 2) (κ := 1) (γ := 1) (δ := 1)
      (R_bound := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx₀_mem hx₀_supp hopt j_end
    have hdist : Int.natAbs ((i_star : ℤ) - (j_end : ℤ)) = 2 := by decide
    rw [hdist] at hb
    convert hb using 4 <;> norm_num [C, σ]

end DimensionIndependenceAndWitness

end Papers.arxiv_2602_05020
