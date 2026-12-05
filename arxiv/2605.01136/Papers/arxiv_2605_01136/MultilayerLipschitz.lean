module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01136.MultilayerParams
public import Papers.arxiv_2605_01136.RepresentationGeometry

/-!
# Multilayer GNN Uniform Hidden-State and Gradient Lipschitz Bounds

This module formalizes the automatic uniform hidden-state Frobenius bound derived from
Assumption (A4) via `frobNorm_gnnHidden_le`, the recursive forward/backward/gradient Lipschitz
constants, and the multilayer gradient Lipschitz bounds with respect to parameters (Lemma 5) and
polynomial graph filters (Lemma 6) from Sanjukta Krishnagopal, *Spectral Graph Sparsification
Preserves Representation Geometry in Graph Neural Networks* (`arXiv:2605.01136v2`), under standard
Lean axioms.

## Main declarations

* `uniformHiddenBound`, `uniformHiddenBound_def`, `uniformHiddenBound_nonneg`,
  `frobNorm_gnnHidden_le_uniform`: automatic uniform hidden-state bound across all layers `k ≤ K`
  derived from (A4), (A5), (A6'), and weight bounds `‖W_k‖₂ ≤ R`.
* `multilayerGradLipThetaConst`, `multilayerGradLipThetaConst_def`,
  `multilayerGradLipThetaConst_pos`, `paramFrobNorm_multilayerGrad_sub_left_le`,
  `multilayerGrad_lipschitz_theta_of_hidden_bound`, `multilayerGrad_lipschitz_theta`:
  parameter-Lipschitz bound for `∇_Θ J(Θ; L)` (Lemma 5).
* `multilayerGradLipFilterConst`, `multilayerGradLipFilterConst_def`,
  `multilayerGradLipFilterConst_pos`, `paramFrobNorm_multilayerGrad_sub_right_le`,
  `multilayerGrad_lipschitz_filters_of_hidden_bound`, `multilayerGrad_lipschitz_filters`:
  filter-Lipschitz bound for `∇_Θ J(Θ; L)` (Lemma 6).

## Source correspondence

* Appendix A.7, Lemma 5 (`\label{lem:multilayer_grad_lipschitz_theta}`):
  `paramFrobNorm_multilayerGrad_sub_left_le`, `multilayerGrad_lipschitz_theta_of_hidden_bound`,
  `multilayerGrad_lipschitz_theta`.
* Appendix A.7, Lemma 6 (`\label{lem:multilayer_grad_lipschitz_filters}`):
  `paramFrobNorm_multilayerGrad_sub_right_le`,
  `multilayerGrad_lipschitz_filters_of_hidden_bound`, `multilayerGrad_lipschitz_filters`.
* Section 2.5, Assumption (A7') and Appendix A.7 (`\label{app:multilayer_training_stability}`):
  `uniformHiddenBound`, `frobNorm_gnnHidden_le_uniform`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix
open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Uniform Hidden-State Bound from Assumption (A4) -/

/-- Uniform hidden-state Frobenius-norm upper bound across layers `0, …, K`, computed from
Assumption (A4) (`‖X‖_F ≤ B_X`), (A5) (`‖L‖₂ ≤ B_L`), (A6') (`|σ_k'| ≤ B_{σ'_k}`), and the weight
bound `‖W_k‖₂ ≤ R`. -/
def uniformHiddenBound (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (B_σ' : ℕ → ℝ) (B_X R B_L : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), hiddenFrobBound n d p σ B_σ' B_X R B_L k

/-- Definitional unfolding of `uniformHiddenBound`. -/
theorem uniformHiddenBound_def (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (B_σ' : ℕ → ℝ) (B_X R B_L : ℝ) (K : ℕ) :
    uniformHiddenBound n d p σ B_σ' B_X R B_L K =
      ∑ k ∈ Finset.range (K + 1), hiddenFrobBound n d p σ B_σ' B_X R B_L k := by
  rfl

/-- `uniformHiddenBound` is nonnegative under nonnegative bounds. -/
theorem uniformHiddenBound_nonneg (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (B_σ' : ℕ → ℝ) {B_X R B_L : ℝ} {K : ℕ}
    (hB_X : 0 ≤ B_X) (hR : 0 ≤ R) (hB_L : 0 ≤ B_L) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k) :
    0 ≤ uniformHiddenBound n d p σ B_σ' B_X R B_L K := by
  rw [uniformHiddenBound_def]
  refine Finset.sum_nonneg fun k hk ↦ hiddenFrobBound_nonneg n d p σ B_σ' hB_X hR hB_L ?_
  intro j hj
  exact hB_σ' j (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Under Assumptions (A4), (A5), (A6'), and uniform weight bounds `‖W_k‖₂ ≤ R` (`k < K`), every
hidden state `H^{(k)}` (`k ≤ K`) is bounded in Frobenius norm by `uniformHiddenBound`. -/
theorem frobNorm_gnnHidden_le_uniform {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ} {σ : ℕ → ℝ → ℝ}
    {B_σ' : ℕ → ℝ} {B_X R B_L : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k))
    (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} (hX : frobNorm X ≤ B_X) (hR : 0 ≤ R)
    {Θ : ParamTuple d} (hΘ : ∀ k < K, opNorm (Θ k) ≤ R) :
    ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k) ≤
      uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K := by
  intro k hk
  have hBX : 0 ≤ B_X := (frobNorm_nonneg X).trans hX
  have hBL : 0 ≤ B_L := (opNorm_nonneg L).trans hL
  have hstep : frobNorm (gnnHidden d p σ Θ L X k) ≤
      hiddenFrobBound (Fintype.card V) d p σ B_σ' B_X R B_L k :=
    frobNorm_gnnHidden_le d p σ B_σ' Θ L X hX hR hL
      (fun j hj ↦ hB_σ' j (lt_of_lt_of_le hj hk))
      (fun j hj ↦ abs_sub_le_of_contDiff_one_abs_deriv_le
        (hσ_c1 j (lt_of_lt_of_le hj hk)) (hσ'_bdd j (lt_of_lt_of_le hj hk)))
      (fun j hj ↦ hΘ j (lt_of_lt_of_le hj hk))
  refine hstep.trans ?_
  rw [uniformHiddenBound_def]
  refine Finset.single_le_sum
    (f := fun j ↦ hiddenFrobBound (Fintype.card V) d p σ B_σ' B_X R B_L j)
    (fun j hj ↦ hiddenFrobBound_nonneg (Fintype.card V) d p σ B_σ' hBX hR hBL ?_)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  intro r hr
  exact hB_σ' r (lt_of_lt_of_le hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-! ### Multilayer Forward, Backward, and Gradient Lipschitz Constants -/

/-- Recursive layerwise Lipschitz factor for the forward hidden states `H^{(k)}` in `Θ`. -/
def fwdThetaLipConst (p : ℕ → Polynomial ℝ) (B_σ' : ℕ → ℝ) (B_L R B_H : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    B_σ' k * (polyNormBound (p k) B_L * R * fwdThetaLipConst p B_σ' B_L R B_H k +
      polyNormBound (p k) B_L * B_H)

/-- Recursive layerwise Lipschitz factor for the preactivations `U_k` in `Θ`. -/
def preactThetaLipConst (p : ℕ → Polynomial ℝ) (B_σ' : ℕ → ℝ) (B_L R B_H : ℝ) (k : ℕ) : ℝ :=
  polyNormBound (p k) B_L * R * fwdThetaLipConst p B_σ' B_L R B_H k +
    polyNormBound (p k) B_L * B_H

/-- Recursive layerwise Lipschitz factor for the forward hidden states `H^{(k)}` in the filters. -/
def fwdFilterLipConst (p : ℕ → Polynomial ℝ) (B_σ' : ℕ → ℝ) (B_L R B_H : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    B_σ' k * (B_H * R + polyNormBound (p k) B_L * R * fwdFilterLipConst p B_σ' B_L R B_H k)

/-- Recursive layerwise Lipschitz factor for the preactivations `U_k` in the filters. -/
def preactFilterLipConst (p : ℕ → Polynomial ℝ) (B_σ' : ℕ → ℝ) (B_L R B_H : ℝ) (k : ℕ) : ℝ :=
  B_H * R + polyNormBound (p k) B_L * R * fwdFilterLipConst p B_σ' B_L R B_H k

/-- Downward recursive Frobenius-norm bound on the backpropagated state gradients `Δ_k`. -/
def bwdDeltaNormBound (p : ℕ → Polynomial ℝ) (B_σ' : ℕ → ℝ) (B_L R B_H B_Y : ℝ)
    (K k : ℕ) : ℝ :=
  if _hk : k < K then
    polyNormBound (p k) B_L * B_σ' k * R * bwdDeltaNormBound p B_σ' B_L R B_H B_Y K (k + 1)
  else B_H + B_Y
termination_by K - k

/-- Downward recursive Lipschitz factor for the backpropagated state gradients `Δ_k` in `Θ`. -/
def bwdThetaLipConst (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ) (B_L R B_H B_Y : ℝ)
    (K k : ℕ) : ℝ :=
  if _hk : k < K then
    let M_k := polyNormBound (p k) B_L
    let D_next := bwdDeltaNormBound p B_σ' B_L R B_H B_Y K (k + 1)
    let G_lip := B_σ' k * bwdThetaLipConst p B_σ' L_σ' B_L R B_H B_Y K (k + 1) +
      D_next * L_σ' k * preactThetaLipConst p B_σ' B_L R B_H k
    M_k * (G_lip * R + B_σ' k * D_next)
  else fwdThetaLipConst p B_σ' B_L R B_H K
termination_by K - k

/-- Layer-`k` weight-gradient block Lipschitz factor with respect to `Θ`. -/
def gradBlockThetaLipConst (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ) (B_L R B_H B_Y : ℝ)
    (K k : ℕ) : ℝ :=
  let M_k := polyNormBound (p k) B_L
  let D_next := bwdDeltaNormBound p B_σ' B_L R B_H B_Y K (k + 1)
  let G_lip := B_σ' k * bwdThetaLipConst p B_σ' L_σ' B_L R B_H B_Y K (k + 1) +
    D_next * L_σ' k * preactThetaLipConst p B_σ' B_L R B_H k
  fwdThetaLipConst p B_σ' B_L R B_H k * M_k * (B_σ' k * D_next) + B_H * M_k * G_lip

/-- Explicit Lipschitz constant `L_Θ > 0` for the multilayer parameter gradient `∇_Θ J(Θ; L)`. -/
def multilayerGradLipThetaConst (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ)
    (B_L R B_H B_Y : ℝ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, |gradBlockThetaLipConst p B_σ' L_σ' B_L R B_H B_Y K k|) + 1

/-- Definitional unfolding of `multilayerGradLipThetaConst`. -/
theorem multilayerGradLipThetaConst_def (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ)
    (B_L R B_H B_Y : ℝ) (K : ℕ) :
    multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K =
      (∑ k ∈ Finset.range K, |gradBlockThetaLipConst p B_σ' L_σ' B_L R B_H B_Y K k|) + 1 := by
  rfl

/-- Downward recursive Lipschitz factor for `Δ_k` with respect to the polynomial graph filters. -/
def bwdFilterLipConst (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ) (B_L R B_H B_Y : ℝ)
    (K k : ℕ) : ℝ :=
  if _hk : k < K then
    let M_k := polyNormBound (p k) B_L
    let D_next := bwdDeltaNormBound p B_σ' B_L R B_H B_Y K (k + 1)
    let G_lip := B_σ' k * bwdFilterLipConst p B_σ' L_σ' B_L R B_H B_Y K (k + 1) +
      D_next * L_σ' k * preactFilterLipConst p B_σ' B_L R B_H k
    B_σ' k * D_next * R + M_k * R * G_lip
  else fwdFilterLipConst p B_σ' B_L R B_H K
termination_by K - k

/-- Layer-`k` weight-gradient block Lipschitz factor with respect to the graph filters. -/
def gradBlockFilterLipConst (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ) (B_L R B_H B_Y : ℝ)
    (K k : ℕ) : ℝ :=
  let M_k := polyNormBound (p k) B_L
  let D_next := bwdDeltaNormBound p B_σ' B_L R B_H B_Y K (k + 1)
  let G_lip := B_σ' k * bwdFilterLipConst p B_σ' L_σ' B_L R B_H B_Y K (k + 1) +
    D_next * L_σ' k * preactFilterLipConst p B_σ' B_L R B_H k
  fwdFilterLipConst p B_σ' B_L R B_H k * M_k * (B_σ' k * D_next) +
    B_H * (B_σ' k * D_next) + B_H * M_k * G_lip

/-- Explicit Lipschitz constant `L_S > 0` for `∇_Θ J(Θ; L)` in the polynomial graph filters. -/
def multilayerGradLipFilterConst (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ)
    (B_L R B_H B_Y : ℝ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, |gradBlockFilterLipConst p B_σ' L_σ' B_L R B_H B_Y K k|) + 1

/-- Definitional unfolding of `multilayerGradLipFilterConst`. -/
theorem multilayerGradLipFilterConst_def (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ)
    (B_L R B_H B_Y : ℝ) (K : ℕ) :
    multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K =
      (∑ k ∈ Finset.range K, |gradBlockFilterLipConst p B_σ' L_σ' B_L R B_H B_Y K k|) + 1 := by
  rfl

/-- The multilayer parameter-Lipschitz constant `multilayerGradLipThetaConst` is positive. -/
theorem multilayerGradLipThetaConst_pos (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ)
    (B_L R B_H B_Y : ℝ) (K : ℕ) :
    0 < multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K := by
  rw [multilayerGradLipThetaConst_def]
  positivity

/-- The multilayer filter-Lipschitz constant `multilayerGradLipFilterConst` is positive. -/
theorem multilayerGradLipFilterConst_pos (p : ℕ → Polynomial ℝ) (B_σ' L_σ' : ℕ → ℝ)
    (B_L R B_H B_Y : ℝ) (K : ℕ) :
    0 < multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K := by
  rw [multilayerGradLipFilterConst_def]
  positivity

/-! ### Multilayer Gradient Lipschitz Lemmas (Lemmas 5 and 6) -/

private theorem opNorm_transpose_le' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix m n ℝ} {r : ℝ} (h : opNorm A ≤ r) : opNorm Aᵀ ≤ r :=
  (opNorm_transpose A).symm ▸ h

private theorem opNorm_transpose_sub_le' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A B : Matrix m n ℝ} {r : ℝ} (h : opNorm (A - B) ≤ r) :
    opNorm (Aᵀ - Bᵀ) ≤ r := by
  rw [← Matrix.transpose_sub, opNorm_transpose]
  exact h

private theorem frobNorm_transpose_le' {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {r : ℝ} (h : frobNorm A ≤ r) : frobNorm Aᵀ ≤ r :=
  (frobNorm_transpose A).symm ▸ h

private theorem frobNorm_transpose_sub_le' {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} {r : ℝ} (h : frobNorm (A - B) ≤ r) : frobNorm (Aᵀ - Bᵀ) ≤ r := by
  rw [← Matrix.transpose_sub, frobNorm_transpose]
  exact h

private theorem frobNorm_gnnPreactivation_sub_left_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' : ℕ → ℝ} {B_L R B_H : ℝ} {K k : ℕ} (hk : k < K)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) {X : Matrix V (Fin (d 0)) ℝ}
    {Θ Φ : ParamTuple d} (hΘ_k : opNorm (Θ k) ≤ R)
    (hΦ_H : frobNorm (gnnHidden d p σ Φ L X k) ≤ B_H)
    (hH_diff : frobNorm (gnnHidden d p σ Θ L X k - gnnHidden d p σ Φ L X k) ≤
      fwdThetaLipConst p B_σ' B_L R B_H k * paramFrobNorm K (Θ - Φ)) :
    frobNorm (gnnPreactivation d p σ Θ L X k - gnnPreactivation d p σ Φ L X k) ≤
      preactThetaLipConst p B_σ' B_L R B_H k * paramFrobNorm K (Θ - Φ) := by
  rw [gnnPreactivation_def, gnnPreactivation_def, Matrix.mul_assoc, Matrix.mul_assoc]
  have hmain := frobNorm_mul3_sub_assoc_right_le (opNorm_polyFilter_le (p k) hL) hΦ_H hH_diff
    hΘ_k (frobNorm_le_paramFrobNorm hk (Θ - Φ))
  unfold preactThetaLipConst
  linarith

private theorem frobNorm_gnnHidden_sub_left_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' : ℕ → ℝ} {B_L R B_H : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) {X : Matrix V (Fin (d 0)) ℝ}
    {Θ Φ : ParamTuple d} (hΘ : ∀ k < K, opNorm (Θ k) ≤ R)
    (hΦ_H : ∀ k < K, frobNorm (gnnHidden d p σ Φ L X k) ≤ B_H) :
    ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k - gnnHidden d p σ Φ L X k) ≤
      fwdThetaLipConst p B_σ' B_L R B_H k * paramFrobNorm K (Θ - Φ) := by
  intro k
  induction k with
  | zero => intro _; simp [fwdThetaLipConst]
  | succ k ih =>
    intro hk
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    have hpre := frobNorm_gnnPreactivation_sub_left_le hk_lt hL (hΘ k hk_lt) (hΦ_H k hk_lt)
      (ih (Nat.le_of_lt hk_lt))
    rw [gnnHidden_succ, gnnHidden_succ, ← gnnPreactivation_def, ← gnnPreactivation_def,
      fwdThetaLipConst]
    exact (frobNorm_map_sub_map_le (hB_σ' k hk_lt)
      (abs_sub_le_of_contDiff_one_abs_deriv_le (hσ_c1 k hk_lt) (hσ'_bdd k hk_lt)) _ _).trans
      ((mul_le_mul_of_nonneg_left hpre (hB_σ' k hk_lt)).trans_eq
        (by unfold preactThetaLipConst; ring))

private theorem frobNorm_gnnPreactivation_sub_right_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' : ℕ → ℝ} {B_L R B_H : ℝ} {K k : ℕ} (hk : k < K)
    {L Ltilde : Matrix V V ℝ} (hLtilde : opNorm Ltilde ≤ B_L) {X : Matrix V (Fin (d 0)) ℝ}
    {Θ : ParamTuple d} (hΘ_k : opNorm (Θ k) ≤ R)
    (hΘ_H : frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H)
    (hH_diff : frobNorm (gnnHidden d p σ Θ L X k - gnnHidden d p σ Θ Ltilde X k) ≤
      fwdFilterLipConst p B_σ' B_L R B_H k *
        ∑ j ∈ Finset.range K, opNorm (polyFilter (p j) L - polyFilter (p j) Ltilde)) :
    frobNorm (gnnPreactivation d p σ Θ L X k - gnnPreactivation d p σ Θ Ltilde X k) ≤
      preactFilterLipConst p B_σ' B_L R B_H k *
        ∑ j ∈ Finset.range K, opNorm (polyFilter (p j) L - polyFilter (p j) Ltilde) := by
  rw [gnnPreactivation_def, gnnPreactivation_def, Matrix.mul_assoc, Matrix.mul_assoc]
  have hSk_le := Finset.single_le_sum
    (fun j _ ↦ opNorm_nonneg (polyFilter (p j) L - polyFilter (p j) Ltilde))
    (Finset.mem_range.mpr hk)
  have hmain := frobNorm_mul3_sub_assoc_first_two_le (opNorm_polyFilter_le (p k) hLtilde)
    hSk_le hΘ_H hH_diff hΘ_k
  unfold preactFilterLipConst
  linarith

private theorem frobNorm_gnnHidden_sub_right_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' : ℕ → ℝ} {B_L R B_H : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    {L Ltilde : Matrix V V ℝ} (hLtilde : opNorm Ltilde ≤ B_L) {X : Matrix V (Fin (d 0)) ℝ}
    {Θ : ParamTuple d} (hΘ : ∀ k < K, opNorm (Θ k) ≤ R)
    (hΘ_H : ∀ k < K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H) :
    ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k - gnnHidden d p σ Θ Ltilde X k) ≤
      fwdFilterLipConst p B_σ' B_L R B_H k *
        ∑ j ∈ Finset.range K, opNorm (polyFilter (p j) L - polyFilter (p j) Ltilde) := by
  intro k
  induction k with
  | zero => intro _; simp [fwdFilterLipConst]
  | succ k ih =>
    intro hk
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    have hpre := frobNorm_gnnPreactivation_sub_right_le hk_lt hLtilde (hΘ k hk_lt)
      (hΘ_H k hk_lt) (ih (Nat.le_of_lt hk_lt))
    rw [gnnHidden_succ, gnnHidden_succ, ← gnnPreactivation_def, ← gnnPreactivation_def,
      fwdFilterLipConst]
    exact (frobNorm_map_sub_map_le (hB_σ' k hk_lt)
      (abs_sub_le_of_contDiff_one_abs_deriv_le (hσ_c1 k hk_lt) (hσ'_bdd k hk_lt)) _ _).trans
      ((mul_le_mul_of_nonneg_left hpre (hB_σ' k hk_lt)).trans_eq
        (by unfold preactFilterLipConst; ring))

private theorem frobNorm_gnnBackpropDelta_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' : ℕ → ℝ} {B_L R B_H B_Y : ℝ} {K : ℕ}
    (hB_σ' : ∀ k < K, 0 ≤ B_σ' k) (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) {X : Matrix V (Fin (d 0)) ℝ}
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y) {Θ : ParamTuple d}
    (hΘ : ∀ k < K, opNorm (Θ k) ≤ R) (hHK : frobNorm (gnnHidden d p σ Θ L X K) ≤ B_H) :
    ∀ k ≤ K, frobNorm (gnnBackpropDelta d p σ Θ K L X Y k) ≤
      bwdDeltaNormBound p B_σ' B_L R B_H B_Y K k := by
  intro k hk
  rw [bwdDeltaNormBound]
  split_ifs with hlt
  · rw [gnnBackpropDelta_of_lt d p σ Θ K L X Y hlt, ← Matrix.mul_assoc]
    have hnext := frobNorm_gnnBackpropDelta_le hB_σ' hσ'_bdd hL hY hΘ hHK (k + 1) hlt
    have hG := (frobNorm_hadamard_le_of_abs_le (gnnBackpropDelta d p σ Θ K L X Y (k + 1))
      ((gnnPreactivation d p σ Θ L X k).map (deriv (σ k))) (hB_σ' k hlt)
      (fun _ _ ↦ hσ'_bdd k hlt _)).trans (mul_le_mul_of_nonneg_left hnext (hB_σ' k hlt))
    have hmain := frobNorm_mul3_op_frob_op
      (opNorm_transpose_le' (opNorm_polyFilter_le (p k) hL)) hG
      (opNorm_transpose_le' (hΘ k hlt))
    linarith
  · have heq : k = K := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst heq
    rw [gnnBackpropDelta_self, gnnFinal_def]
    exact (frobNorm_sub_le _ _).trans (add_le_add hHK hY)
termination_by k => K - k

omit [DecidableEq V] in
private theorem frobNorm_hadamard_backprop_le {m : ℕ} {σ_k : ℝ → ℝ} {B_σ'_k D_next : ℝ}
    (hB_σ' : 0 ≤ B_σ'_k) (hσ'_bdd : ∀ u : ℝ, |deriv σ_k u| ≤ B_σ'_k)
    {Δ U : Matrix V (Fin m) ℝ} (hΔ : frobNorm Δ ≤ D_next) :
    frobNorm (Δ ⊙ U.map (deriv σ_k)) ≤ B_σ'_k * D_next :=
  (frobNorm_hadamard_le_of_abs_le Δ (U.map (deriv σ_k)) hB_σ'
    (fun _ _ ↦ hσ'_bdd _)).trans (mul_le_mul_of_nonneg_left hΔ hB_σ')

omit [DecidableEq V] in
private theorem frobNorm_hadamard_backprop_sub_le {m : ℕ} {σ_k : ℝ → ℝ}
    {B_σ'_k L_σ'_k D_next C_delta C_pre E : ℝ}
    (hB_σ' : 0 ≤ B_σ'_k) (hσ'_bdd : ∀ u : ℝ, |deriv σ_k u| ≤ B_σ'_k)
    (hL_σ' : 0 ≤ L_σ'_k) (hσ'_lip : ∀ u v : ℝ, |deriv σ_k u - deriv σ_k v| ≤ L_σ'_k * |u - v|)
    {Δ₁ Δ₂ U₁ U₂ : Matrix V (Fin m) ℝ} (hΔ₂ : frobNorm Δ₂ ≤ D_next)
    (hΔ_diff : frobNorm (Δ₁ - Δ₂) ≤ C_delta * E) (hU_diff : frobNorm (U₁ - U₂) ≤ C_pre * E) :
    frobNorm (Δ₁ ⊙ U₁.map (deriv σ_k) - Δ₂ ⊙ U₂.map (deriv σ_k)) ≤
      (B_σ'_k * C_delta + D_next * L_σ'_k * C_pre) * E := by
  have hsplit : Δ₁ ⊙ U₁.map (deriv σ_k) - Δ₂ ⊙ U₂.map (deriv σ_k) =
      (Δ₁ - Δ₂) ⊙ U₁.map (deriv σ_k) + Δ₂ ⊙ (U₁.map (deriv σ_k) - U₂.map (deriv σ_k)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply, Matrix.map_apply]
    ring
  rw [hsplit]
  have h1 := (frobNorm_hadamard_le_of_abs_le (Δ₁ - Δ₂) (U₁.map (deriv σ_k)) hB_σ'
    (fun _ _ ↦ hσ'_bdd _)).trans (mul_le_mul_of_nonneg_left hΔ_diff hB_σ')
  have h2 := (frobNorm_hadamard_le_mul Δ₂ (U₁.map (deriv σ_k) - U₂.map (deriv σ_k))).trans
    ((mul_le_mul hΔ₂ (frobNorm_map_sub_map_le hL_σ' hσ'_lip U₁ U₂) (frobNorm_nonneg _)
      ((frobNorm_nonneg _).trans hΔ₂)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_diff hL_σ')
        ((frobNorm_nonneg _).trans hΔ₂)))
  exact (frobNorm_add_le _ _).trans (by linarith)

private theorem frobNorm_gnnBackpropDelta_sub_left_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_L R B_H B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) {X : Matrix V (Fin (d 0)) ℝ}
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y) {Θ Φ : ParamTuple d}
    (hΘ : ∀ k < K, opNorm (Θ k) ≤ R) (hΦ : ∀ k < K, opNorm (Φ k) ≤ R)
    (hΦ_H : ∀ k ≤ K, frobNorm (gnnHidden d p σ Φ L X k) ≤ B_H) :
    ∀ k ≤ K, frobNorm (gnnBackpropDelta d p σ Θ K L X Y k -
        gnnBackpropDelta d p σ Φ K L X Y k) ≤
      bwdThetaLipConst p B_σ' L_σ' B_L R B_H B_Y K k * paramFrobNorm K (Θ - Φ) := by
  intro k hk
  rw [bwdThetaLipConst]
  split_ifs with hlt
  · rw [gnnBackpropDelta_of_lt d p σ Θ K L X Y hlt, gnnBackpropDelta_of_lt d p σ Φ K L X Y hlt]
    have hnext := frobNorm_gnnBackpropDelta_sub_left_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hL hY hΘ hΦ hΦ_H (k + 1) hlt
    have hΔ_Φ := frobNorm_gnnBackpropDelta_le hB_σ' hσ'_bdd hL hY hΦ (hΦ_H K le_rfl) (k + 1) hlt
    have hH_diff := frobNorm_gnnHidden_sub_left_le hσ_c1 hB_σ' hσ'_bdd hL hΘ
      (fun j hj ↦ hΦ_H j (Nat.le_of_lt hj)) k (Nat.le_of_lt hlt)
    have hU_diff := frobNorm_gnnPreactivation_sub_left_le hlt hL (hΘ k hlt)
      (hΦ_H k (Nat.le_of_lt hlt)) hH_diff
    have hG_diff := frobNorm_hadamard_backprop_sub_le (hB_σ' k hlt) (hσ'_bdd k hlt)
      (hL_σ' k hlt) (hσ'_lip k hlt) hΔ_Φ hnext hU_diff
    have hmain := frobNorm_mul3_sub_assoc_right_le
      (opNorm_transpose_le' (opNorm_polyFilter_le (p k) hL))
      (frobNorm_hadamard_backprop_le (hB_σ' k hlt) (hσ'_bdd k hlt) hΔ_Φ) hG_diff
      (opNorm_transpose_le' (hΘ k hlt))
      (frobNorm_transpose_sub_le' (frobNorm_le_paramFrobNorm hlt (Θ - Φ)))
    linarith
  · have heq : k = K := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst heq
    rw [gnnBackpropDelta_self, gnnBackpropDelta_self, sub_sub_sub_cancel_right, gnnFinal_def,
      gnnFinal_def]
    exact frobNorm_gnnHidden_sub_left_le hσ_c1 hB_σ' hσ'_bdd hL hΘ
      (fun j hj ↦ hΦ_H j (Nat.le_of_lt hj)) k le_rfl
termination_by k => K - k

/-- Explicit parameter-Lipschitz bound for the multilayer GNN gradient (Appendix A.7, Lemma 5):
`‖∇_Θ J(Θ; L) - ∇_Θ J(Φ; L)‖_F ≤ L_Θ ‖Θ - Φ‖_F`. -/
theorem paramFrobNorm_multilayerGrad_sub_left_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_L R B_H B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) {X : Matrix V (Fin (d 0)) ℝ}
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y) {Θ Φ : ParamTuple d}
    (hΘ : ∀ k < K, opNorm (Θ k) ≤ R) (hΦ : ∀ k < K, opNorm (Φ k) ≤ R)
    (hΘ_H : ∀ k < K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H)
    (hΦ_H : ∀ k ≤ K, frobNorm (gnnHidden d p σ Φ L X k) ≤ B_H) :
    paramFrobNorm K (multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K L X Y Φ) ≤
      multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K * paramFrobNorm K (Θ - Φ) := by
  have hP_nonneg := paramFrobNorm_nonneg K (Θ - Φ)
  refine (paramFrobNorm_le_sum_frobNorm K _).trans ?_
  have hsum : ∑ k ∈ Finset.range K,
        frobNorm ((multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K L X Y Φ) k) ≤
      (∑ k ∈ Finset.range K, |gradBlockThetaLipConst p B_σ' L_σ' B_L R B_H B_Y K k|) *
        paramFrobNorm K (Θ - Φ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hlt : k < K := Finset.mem_range.mp hk
    change frobNorm (multilayerGrad d p σ K L X Y Θ k - multilayerGrad d p σ K L X Y Φ k) ≤ _
    rw [multilayerGrad_apply_of_lt d p σ K L X Y Θ hlt,
      multilayerGrad_apply_of_lt d p σ K L X Y Φ hlt]
    have hH_diff := frobNorm_gnnHidden_sub_left_le hσ_c1 hB_σ' hσ'_bdd hL hΘ
      (fun j hj ↦ hΦ_H j (Nat.le_of_lt hj)) k (Nat.le_of_lt hlt)
    have hU_diff := frobNorm_gnnPreactivation_sub_left_le hlt hL (hΘ k hlt)
      (hΦ_H k (Nat.le_of_lt hlt)) hH_diff
    have hΔ_diff := frobNorm_gnnBackpropDelta_sub_left_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hL hY hΘ hΦ hΦ_H (k + 1) hlt
    have hΔ_Φ := frobNorm_gnnBackpropDelta_le hB_σ' hσ'_bdd hL hY hΦ (hΦ_H K le_rfl) (k + 1) hlt
    have hG_diff := frobNorm_hadamard_backprop_sub_le (hB_σ' k hlt) (hσ'_bdd k hlt)
      (hL_σ' k hlt) (hσ'_lip k hlt) hΔ_Φ hΔ_diff hU_diff
    have hmain := frobNorm_mul3_sub_outer_le (frobNorm_transpose_le' (hΘ_H k hlt))
      (frobNorm_transpose_sub_le' hH_diff)
      (opNorm_transpose_le' (opNorm_polyFilter_le (p k) hL))
      (frobNorm_hadamard_backprop_le (hB_σ' k hlt) (hσ'_bdd k hlt) hΔ_Φ) hG_diff
    have habs := mul_le_mul_of_nonneg_right
      (le_abs_self (gradBlockThetaLipConst p B_σ' L_σ' B_L R B_H B_Y K k)) hP_nonneg
    unfold gradBlockThetaLipConst at habs ⊢
    linarith
  rw [multilayerGradLipThetaConst_def]
  linarith

/-- Existential form of the multilayer parameter-Lipschitz lemma given an explicit uniform
hidden-state bound `B_H`. -/
theorem multilayerGrad_lipschitz_theta_of_hidden_bound {d : ℕ → ℕ} (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_L R B_H B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (X : Matrix V (Fin (d 0)) ℝ)
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y) :
    ∃ L_Θ > 0, ∀ {Θ Φ : ParamTuple d},
      (∀ k < K, opNorm (Θ k) ≤ R) → (∀ k < K, opNorm (Φ k) ≤ R) →
      (∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H) →
      (∀ k ≤ K, frobNorm (gnnHidden d p σ Φ L X k) ≤ B_H) →
      paramFrobNorm K (multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K L X Y Φ) ≤
        L_Θ * paramFrobNorm K (Θ - Φ) :=
  ⟨multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerGradLipThetaConst_pos p B_σ' L_σ' B_L R B_H B_Y K,
    fun hΘ hΦ hΘ_H hΦ_H ↦ paramFrobNorm_multilayerGrad_sub_left_le hσ_c1 hB_σ' hσ'_bdd
      hL_σ' hσ'_lip hL hY hΘ hΦ (fun k hk ↦ hΘ_H k (Nat.le_of_lt hk)) hΦ_H⟩

/-- Existential form of the multilayer parameter-Lipschitz lemma (Appendix A.7, Lemma 5),
deriving the uniform hidden-state bound automatically from Assumptions (A4), (A5), (A6'), and
(A7') via `frobNorm_gnnHidden_le_uniform`. -/
theorem multilayerGrad_lipschitz_theta {d : ℕ → ℕ} (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_X B_L R B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    (hR : 0 ≤ R) {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y) :
    ∃ L_Θ > 0, ∀ {Θ Φ : ParamTuple d},
      (∀ k < K, opNorm (Θ k) ≤ R) → (∀ k < K, opNorm (Φ k) ≤ R) →
      paramFrobNorm K (multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K L X Y Φ) ≤
        L_Θ * paramFrobNorm K (Θ - Φ) := by
  let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
  refine ⟨multilayerGradLipThetaConst p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerGradLipThetaConst_pos p B_σ' L_σ' B_L R B_H B_Y K, fun {Θ Φ} hΘ hΦ ↦ ?_⟩
  have hΘ_H : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H :=
    frobNorm_gnnHidden_le_uniform hσ_c1 hB_σ' hσ'_bdd hL hX hR hΘ
  have hΦ_H : ∀ k ≤ K, frobNorm (gnnHidden d p σ Φ L X k) ≤ B_H :=
    frobNorm_gnnHidden_le_uniform hσ_c1 hB_σ' hσ'_bdd hL hX hR hΦ
  exact paramFrobNorm_multilayerGrad_sub_left_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
    hL hY hΘ hΦ (fun k hk ↦ hΘ_H k (Nat.le_of_lt hk)) hΦ_H

private theorem frobNorm_gnnBackpropDelta_sub_right_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_L R B_H B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y)
    {Θ : ParamTuple d} (hΘ : ∀ k < K, opNorm (Θ k) ≤ R)
    (hHL : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H)
    (hHLtilde : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ Ltilde X k) ≤ B_H) :
    ∀ k ≤ K, frobNorm (gnnBackpropDelta d p σ Θ K L X Y k -
        gnnBackpropDelta d p σ Θ K Ltilde X Y k) ≤
      bwdFilterLipConst p B_σ' L_σ' B_L R B_H B_Y K k *
        ∑ j ∈ Finset.range K, opNorm (polyFilter (p j) L - polyFilter (p j) Ltilde) := by
  intro k hk
  rw [bwdFilterLipConst]
  split_ifs with hlt
  · rw [gnnBackpropDelta_of_lt d p σ Θ K L X Y hlt,
      gnnBackpropDelta_of_lt d p σ Θ K Ltilde X Y hlt]
    have hnext := frobNorm_gnnBackpropDelta_sub_right_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hL hLtilde hY hΘ hHL hHLtilde (k + 1) hlt
    have hΔ_L := frobNorm_gnnBackpropDelta_le hB_σ' hσ'_bdd hL hY hΘ (hHL K le_rfl) (k + 1) hlt
    have hΔ_Ltilde := frobNorm_gnnBackpropDelta_le hB_σ' hσ'_bdd hLtilde hY hΘ
      (hHLtilde K le_rfl) (k + 1) hlt
    have hH_diff := frobNorm_gnnHidden_sub_right_le hσ_c1 hB_σ' hσ'_bdd hLtilde hΘ
      (fun j hj ↦ hHL j (Nat.le_of_lt hj)) k (Nat.le_of_lt hlt)
    have hU_diff := frobNorm_gnnPreactivation_sub_right_le hlt hLtilde (hΘ k hlt)
      (hHL k (Nat.le_of_lt hlt)) hH_diff
    have hG_diff := frobNorm_hadamard_backprop_sub_le (hB_σ' k hlt) (hσ'_bdd k hlt)
      (hL_σ' k hlt) (hσ'_lip k hlt) hΔ_Ltilde hnext hU_diff
    have hSk_le := opNorm_transpose_sub_le' (Finset.single_le_sum
      (fun j _ ↦ opNorm_nonneg (polyFilter (p j) L - polyFilter (p j) Ltilde))
      (Finset.mem_range.mpr hlt))
    have hmain := frobNorm_mul3_sub_assoc_first_two_le
      (opNorm_transpose_le' (opNorm_polyFilter_le (p k) hLtilde)) hSk_le
      (frobNorm_hadamard_backprop_le (hB_σ' k hlt) (hσ'_bdd k hlt) hΔ_L)
      hG_diff (opNorm_transpose_le' (hΘ k hlt))
    linarith
  · have heq : k = K := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst heq
    rw [gnnBackpropDelta_self, gnnBackpropDelta_self, sub_sub_sub_cancel_right, gnnFinal_def,
      gnnFinal_def]
    exact frobNorm_gnnHidden_sub_right_le hσ_c1 hB_σ' hσ'_bdd hLtilde hΘ
      (fun j hj ↦ hHL j (Nat.le_of_lt hj)) k le_rfl
termination_by k => K - k

/-- Explicit filter-Lipschitz bound for the multilayer GNN gradient (Appendix A.7, Lemma 6):
`‖∇_Θ J(Θ; L) - ∇_Θ J(Θ; Ltilde)‖_F ≤ L_S ∑_{k=0}^{K-1} ‖p_k(L) - p_k(Ltilde)‖₂`. -/
theorem paramFrobNorm_multilayerGrad_sub_right_le {d : ℕ → ℕ} {p : ℕ → Polynomial ℝ}
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_L R B_H B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y)
    {Θ : ParamTuple d} (hΘ : ∀ k < K, opNorm (Θ k) ≤ R)
    (hHL : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H)
    (hHLtilde : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ Ltilde X k) ≤ B_H) :
    paramFrobNorm K (multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K Ltilde X Y Θ) ≤
      multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K *
        ∑ k ∈ Finset.range K, opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde) := by
  let S_sum := ∑ j ∈ Finset.range K, opNorm (polyFilter (p j) L - polyFilter (p j) Ltilde)
  have hS_nonneg : 0 ≤ S_sum := Finset.sum_nonneg fun _ _ ↦ opNorm_nonneg _
  refine (paramFrobNorm_le_sum_frobNorm K _).trans ?_
  have hsum : ∑ k ∈ Finset.range K,
        frobNorm ((multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K Ltilde X Y Θ) k) ≤
      (∑ k ∈ Finset.range K, |gradBlockFilterLipConst p B_σ' L_σ' B_L R B_H B_Y K k|) * S_sum := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hlt : k < K := Finset.mem_range.mp hk
    change frobNorm (multilayerGrad d p σ K L X Y Θ k - multilayerGrad d p σ K Ltilde X Y Θ k) ≤ _
    rw [multilayerGrad_apply_of_lt d p σ K L X Y Θ hlt,
      multilayerGrad_apply_of_lt d p σ K Ltilde X Y Θ hlt]
    have hH_diff := frobNorm_gnnHidden_sub_right_le hσ_c1 hB_σ' hσ'_bdd hLtilde hΘ
      (fun j hj ↦ hHL j (Nat.le_of_lt hj)) k (Nat.le_of_lt hlt)
    have hU_diff := frobNorm_gnnPreactivation_sub_right_le hlt hLtilde (hΘ k hlt)
      (hHL k (Nat.le_of_lt hlt)) hH_diff
    have hΔ_diff := frobNorm_gnnBackpropDelta_sub_right_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hL hLtilde hY hΘ hHL hHLtilde (k + 1) hlt
    have hΔ_L := frobNorm_gnnBackpropDelta_le hB_σ' hσ'_bdd hL hY hΘ (hHL K le_rfl) (k + 1) hlt
    have hΔ_Ltilde := frobNorm_gnnBackpropDelta_le hB_σ' hσ'_bdd hLtilde hY hΘ
      (hHLtilde K le_rfl) (k + 1) hlt
    have hG_diff := frobNorm_hadamard_backprop_sub_le (hB_σ' k hlt) (hσ'_bdd k hlt)
      (hL_σ' k hlt) (hσ'_lip k hlt) hΔ_Ltilde hΔ_diff hU_diff
    have hSk_le := opNorm_transpose_sub_le' (Finset.single_le_sum
      (fun j _ ↦ opNorm_nonneg (polyFilter (p j) L - polyFilter (p j) Ltilde))
      (Finset.mem_range.mpr hlt))
    have hmain := frobNorm_mul3_sub_all_le
      (frobNorm_transpose_le' (hHLtilde k (Nat.le_of_lt hlt)))
      (frobNorm_transpose_sub_le' hH_diff)
      (opNorm_transpose_le' (opNorm_polyFilter_le (p k) hL))
      (opNorm_transpose_le' (opNorm_polyFilter_le (p k) hLtilde)) hSk_le
      (frobNorm_hadamard_backprop_le (hB_σ' k hlt) (hσ'_bdd k hlt) hΔ_L) hG_diff
    have habs := mul_le_mul_of_nonneg_right
      (le_abs_self (gradBlockFilterLipConst p B_σ' L_σ' B_L R B_H B_Y K k)) hS_nonneg
    unfold gradBlockFilterLipConst at habs ⊢
    linarith
  rw [multilayerGradLipFilterConst_def]
  linarith

/-- Existential form of the multilayer filter-Lipschitz lemma given an explicit uniform
hidden-state bound `B_H`. -/
theorem multilayerGrad_lipschitz_filters_of_hidden_bound {d : ℕ → ℕ} (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_L R B_H B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    (X : Matrix V (Fin (d 0)) ℝ) {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y) :
    ∃ L_S > 0, ∀ {Θ : ParamTuple d},
      (∀ k < K, opNorm (Θ k) ≤ R) →
      (∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H) →
      (∀ k ≤ K, frobNorm (gnnHidden d p σ Θ Ltilde X k) ≤ B_H) →
      paramFrobNorm K (multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K Ltilde X Y Θ) ≤
        L_S * ∑ k ∈ Finset.range K, opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde) :=
  ⟨multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerGradLipFilterConst_pos p B_σ' L_σ' B_L R B_H B_Y K,
    fun hΘ hHL hHLtilde ↦ paramFrobNorm_multilayerGrad_sub_right_le hσ_c1 hB_σ' hσ'_bdd
      hL_σ' hσ'_lip hL hLtilde hY hΘ hHL hHLtilde⟩

/-- Existential form of the multilayer filter-Lipschitz lemma (Appendix A.7, Lemma 6), deriving
the uniform hidden-state bound automatically from Assumptions (A4), (A5), (A6'), and (A7') via
`frobNorm_gnnHidden_le_uniform`. -/
theorem multilayerGrad_lipschitz_filters {d : ℕ → ℕ} (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} {B_σ' L_σ' : ℕ → ℝ} {B_X B_L R B_Y : ℝ} {K : ℕ}
    (hσ_c1 : ∀ k < K, ContDiff ℝ 1 (σ k)) (hB_σ' : ∀ k < K, 0 ≤ B_σ' k)
    (hσ'_bdd : ∀ k < K, ∀ u : ℝ, |deriv (σ k) u| ≤ B_σ' k)
    (hL_σ' : ∀ k < K, 0 ≤ L_σ' k)
    (hσ'_lip : ∀ k < K, ∀ u v : ℝ, |deriv (σ k) u - deriv (σ k) v| ≤ L_σ' k * |u - v|)
    (hR : 0 ≤ R) {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin (d 0)) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin (d K)) ℝ} (hY : frobNorm Y ≤ B_Y) :
    ∃ L_S > 0, ∀ {Θ : ParamTuple d},
      (∀ k < K, opNorm (Θ k) ≤ R) →
      paramFrobNorm K (multilayerGrad d p σ K L X Y Θ - multilayerGrad d p σ K Ltilde X Y Θ) ≤
        L_S * ∑ k ∈ Finset.range K, opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde) := by
  let B_H := uniformHiddenBound (Fintype.card V) d p σ B_σ' B_X R B_L K
  refine ⟨multilayerGradLipFilterConst p B_σ' L_σ' B_L R B_H B_Y K,
    multilayerGradLipFilterConst_pos p B_σ' L_σ' B_L R B_H B_Y K, fun {Θ} hΘ ↦ ?_⟩
  have hHL : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ L X k) ≤ B_H :=
    frobNorm_gnnHidden_le_uniform hσ_c1 hB_σ' hσ'_bdd hL hX hR hΘ
  have hHLtilde : ∀ k ≤ K, frobNorm (gnnHidden d p σ Θ Ltilde X k) ≤ B_H :=
    frobNorm_gnnHidden_le_uniform hσ_c1 hB_σ' hσ'_bdd hLtilde hX hR hΘ
  exact paramFrobNorm_multilayerGrad_sub_right_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
    hL hLtilde hY hΘ hHL hHLtilde

end Papers.arxiv_2605_01136
