module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Qiu, Filippos Fotiadis, Xinjie Liu,
   Christian Ellis, Jesse Milzman, Wesley Suttle, Ufuk Topcu, David Fridovich-Keil,
   "Linear-Quadratic Gaussian Games with Distributed Sparse Estimation", arXiv:2603.17202 (v1),
   https://arxiv.org/abs/2603.17202. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2603_17202.CovarianceSparsity
public import Papers.arxiv_2603_17202.ErrorPropagation
public import Papers.arxiv_2603_17202.GroupLassoConic

import Mathlib.Algebra.Order.Star.Real

/-!
# Three-Robot Double-Integrator Formation Game Instance

Concrete intended-domain instantiation of the 3-robot 2-D double-integrator formation game from
Section IV (`experiment.tex`) of Qiu et al. (`arXiv:2603.17202v1`), establishing joint non-vacuity,
exact Section IV quadratic stage/terminal objectives, spectral covariance bounds, and Theorem 1
group-lasso reset threshold witnesses.

## Main declarations

* Dynamics & covariances: `doubleIntegratorA`, `doubleIntegratorB`, `robotProcessCov`,
  `robotPriorCovBlock`, `robotProcessCov_posSemidef`, `robotPriorCovBlock_posDef`,
  `robotPriorCovBlock_posSemidef`, `formationStateDim`, `formationCtrlDim`, `formationObsDim`,
  `formationPriorCov`, `formationPriorCov_posSemidef`, `formationPriorCov_posDef`,
  `formationStateEquiv12`, `formationObsCov`, `formationObsCov_posDef`,
  `formationObsCov_posSemidef`, `formationObsMatrix`.
* Section IV objectives: `robotPos`, `formationRefPath1`, `formationRefDisp`,
  `formationStateCostMat`, `formationStateCostVec`, `formationCtrlCostMat`.
* Concrete game & cost identities: `formationLQGame`, `formationLQGame_stateCostMat_posSemidef`,
  `formationLQGame_ctrlCostMat_posSemidef`, `formationLQGame_agentStageCost_leader_eq`,
  `formationLQGame_agentStageCost_follower_eq`, `formationLQGame_agentStageCost_eq`,
  `formationLQGame_agentTerminalCost_leader_eq`, `formationLQGame_agentTerminalCost_follower_eq`,
  `formationLQGame_agentTerminalCost_eq`, `formationLQGame_agentQuadraticCost_leader_eq`,
  `formationLQGame_agentQuadraticCost_follower_eq`, `formationLQGame_agentQuadraticCost_eq`.
* Non-vacuity, spectral bounds & Theorem 1 witnesses: `formationLQGame_initCov_posDef`,
  `formationLQGame_indV_posDef`, `formationObsCov_sigmaMin_add_pos`, `formationObsCov_sigmaMin_ge`,
  `formationObsCov_sigmaMax_le`, `formationLQGame_adaptiveLambda_pos`,
  `formationLQGame_reset_threshold_witness`,
  `formationLQGame_reset_threshold_unconditional_witness`,
  `formationLQGame_interagent_reset_triggered`.

## Source correspondence

Corresponds to `experiment.tex` (`\label{sec:experiment}`,
Simulation Setup, lines 20–43).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17202

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Double-integrator dynamics and noise covariances -/

/-- Discrete-time 2-D double-integrator state transition matrix `A = [[I₂, Δt I₂], [0, I₂]]`. -/
def doubleIntegratorA (dt : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦ if r = c then 1 else if (r = 0 ∧ c = 2) ∨ (r = 1 ∧ c = 3) then dt else 0

/-- Discrete-time 2-D double-integrator control matrix `B = [[(Δt^2 / 2) I₂], [Δt I₂]]`. -/
noncomputable def doubleIntegratorB (dt : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) then dt ^ 2 / 2
    else if (r = 2 ∧ c = 0) ∨ (r = 3 ∧ c = 1) then dt else 0

/-- Single-robot process noise covariance `W_t^i = diag(0, 0, 1.2^2, 1.2^2)`. -/
noncomputable def robotProcessCov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![0, 0, (6 / 5 : ℝ) ^ 2, (6 / 5 : ℝ) ^ 2]

/-- Single-robot prior/observation covariance block `diag(0.25^2, 0.25^2, 1.2^2, 1.2^2)`. -/
noncomputable def robotPriorCovBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(1 / 4 : ℝ) ^ 2, (1 / 4 : ℝ) ^ 2, (6 / 5 : ℝ) ^ 2, (6 / 5 : ℝ) ^ 2]

/-- Positive semidefiniteness of `robotProcessCov`. -/
theorem robotProcessCov_posSemidef : robotProcessCov.PosSemidef := by
  unfold robotProcessCov; refine Matrix.PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num

/-- Positive definiteness of `robotPriorCovBlock`. -/
theorem robotPriorCovBlock_posDef : robotPriorCovBlock.PosDef := by
  unfold robotPriorCovBlock; refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num

/-- Positive semidefiniteness of `robotPriorCovBlock`. -/
theorem robotPriorCovBlock_posSemidef : robotPriorCovBlock.PosSemidef :=
  robotPriorCovBlock_posDef.posSemidef

/-- State dimension map `n_i = 4` for the `N = 3` formation robots. -/
abbrev formationStateDim : Fin 3 → ℕ := fun _ ↦ 4

/-- Control dimension map `m_i = 2` for the `N = 3` formation robots. -/
abbrev formationCtrlDim : Fin 3 → ℕ := fun _ ↦ 2

/-- Observation dimension map `p_i = 12` (full interagent state dimension) for each robot. -/
abbrev formationObsDim : Fin 3 → ℕ := fun _ ↦ 12

/-- Joint prior covariance `Σ_{x,1}^- = I₃ ⊗ diag(0.25^2 I₂, 1.2^2 I₂)`. -/
noncomputable def formationPriorCov :
    Matrix (PlayerBlockIdx formationStateDim) (PlayerBlockIdx formationStateDim) ℝ :=
  depBlockDiagonal fun _ ↦ robotPriorCovBlock

/-- Positive semidefiniteness of `formationPriorCov`. -/
theorem formationPriorCov_posSemidef : formationPriorCov.PosSemidef :=
  depBlockDiagonal_posSemidef fun _ ↦ robotPriorCovBlock_posSemidef

private lemma robotPriorCovBlock_apply (r c : Fin 4) : robotPriorCovBlock r c =
    if r = c then (if r.1 < 2 then (1 / 16 : ℝ) else (36 / 25 : ℝ)) else 0 := by
  fin_cases r <;> fin_cases c <;> simp [robotPriorCovBlock] <;> norm_num

private lemma formationPriorCov_eq_diagonal :
    formationPriorCov = Matrix.diagonal fun p : PlayerBlockIdx formationStateDim ↦
      if p.2.1 < 2 then (1 / 16 : ℝ) else (36 / 25 : ℝ) := by
  ext ⟨a, r⟩ ⟨b, c⟩; simp only [formationPriorCov, depBlockDiagonal_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp [robotPriorCovBlock_apply]
  · simp [hab]

/-- Positive definiteness of `formationPriorCov`. -/
theorem formationPriorCov_posDef : formationPriorCov.PosDef := by
  rw [formationPriorCov_eq_diagonal]
  refine Matrix.PosDef.diagonal fun p ↦ ?_; split_ifs <;> norm_num

/-- Canonical index equivalence `PlayerBlockIdx formationStateDim ≃ Fin 12`. -/
noncomputable def formationStateEquiv12 : PlayerBlockIdx formationStateDim ≃ Fin 12 :=
  (playerBlockFinEquiv formationStateDim).trans (finCongr rfl)

/-- Individual observation covariance `V_t^i ∈ ℝ^{12 × 12}` reindexed from `formationPriorCov`. -/
noncomputable def formationObsCov : Matrix (Fin 12) (Fin 12) ℝ :=
  formationPriorCov.submatrix formationStateEquiv12.symm formationStateEquiv12.symm

/-- Positive definiteness of `formationObsCov`. -/
theorem formationObsCov_posDef : formationObsCov.PosDef :=
  formationPriorCov_posDef.submatrix formationStateEquiv12.symm.injective

/-- Positive semidefiniteness of `formationObsCov`. -/
theorem formationObsCov_posSemidef : formationObsCov.PosSemidef := formationObsCov_posDef.posSemidef

/-- Interagent observation matrix `C_t^i = I_{12}` identifying `Fin 12` with state blocks. -/
noncomputable def formationObsMatrix : Matrix (Fin 12) (PlayerBlockIdx formationStateDim) ℝ :=
  Matrix.of fun r p ↦ if r = formationStateEquiv12 p then 1 else 0

/-! ### 2. Reference trajectory, inter-robot displacements, and quadratic objectives -/

/-- Extract the 2-D position vector `[p_x^i, p_y^i]^⊤` of robot `i` from the joint state. -/
def robotPos (x : PlayerBlockIdx formationStateDim → ℝ) (i : Fin 3) : Fin 2 → ℝ :=
  fun c ↦ x ⟨i, c.castAdd 2⟩

/-- Definitional expansion of `robotPos`. -/
theorem robotPos_def (x : PlayerBlockIdx formationStateDim → ℝ) (i : Fin 3) :
    robotPos x i = fun c ↦ x ⟨i, c.castAdd 2⟩ := rfl

/-- Entrywise evaluation of `robotPos`. -/
@[simp] theorem robotPos_apply (x : PlayerBlockIdx formationStateDim → ℝ) (i : Fin 3)
    (c : Fin 2) : robotPos x i c = x ⟨i, c.castAdd 2⟩ := rfl

/-- Reference path `p_{k,\mathrm{ref}}^1 = (30 cos(k Δt), 30 sin(3 k Δt))` (`Δt = 0.05`,
`k = s.1 + 1`). -/
noncomputable def formationRefPath1 (k : ℕ) : Fin 2 → ℝ :=
  ![30 * Real.cos ((k : ℝ) * (1 / 20 : ℝ)), 30 * Real.sin (3 * (k : ℝ) * (1 / 20 : ℝ))]

/-- Definitional expansion of `formationRefPath1`. -/
theorem formationRefPath1_def (k : ℕ) : formationRefPath1 k =
    ![30 * Real.cos ((k : ℝ) * (1 / 20 : ℝ)), 30 * Real.sin (3 * (k : ℝ) * (1 / 20 : ℝ))] := rfl

/-- Reference inter-robot displacement `d_{\mathrm{ref}}^{ij} ∈ ℝ^2` (`experiment.tex`, line 38). -/
def formationRefDisp (i j : Fin 3) : Fin 2 → ℝ :=
  if i = 1 ∧ j = 0 then ![-2, -2] else if i = 2 ∧ j = 0 then ![2, -2]
  else if i = 1 ∧ j = 2 then ![4, 0] else if i = 2 ∧ j = 1 then ![-4, 0] else 0

/-- Definitional expansion of `formationRefDisp`. -/
theorem formationRefDisp_def (i j : Fin 3) : formationRefDisp i j =
    if i = 1 ∧ j = 0 then ![-2, -2] else if i = 2 ∧ j = 0 then ![2, -2]
    else if i = 1 ∧ j = 2 then ![4, 0] else if i = 2 ∧ j = 1 then ![-4, 0] else 0 := rfl

/-- Quadratic state cost matrix `Q_s^i` for robot `i` at time `s : Fin 151`
(`experiment.tex`, lines 31–37). -/
def formationStateCostMat (_s : Fin 151) (i : Fin 3) :
    Matrix (PlayerBlockIdx formationStateDim) (PlayerBlockIdx formationStateDim) ℝ :=
  if i = 0 then Matrix.of fun p q ↦ if p = q ∧ p.1 = 0 ∧ p.2.1 < 2 then 2 else 0
  else Matrix.of fun p q ↦ if p.2 = q.2 ∧ p.2.1 < 2 then
    if p.1 = i ∧ q.1 = i then 4 else if p.1 ≠ i ∧ q.1 = p.1 then 2
    else if (p.1 = i ∧ q.1 ≠ i) ∨ (p.1 ≠ i ∧ q.1 = i) then -2 else 0 else 0

/-- Linear state cost vector `q_s^i` for robot `i` at time `s : Fin 151` (`k = s.1 + 1`). -/
noncomputable def formationStateCostVec (s : Fin 151) (i : Fin 3) :
    PlayerBlockIdx formationStateDim → ℝ := fun p ↦
  if h : p.2.1 < 2 then
    if i = 0 then if p.1 = 0 then -2 * formationRefPath1 (s.1 + 1) ⟨p.2.1, h⟩ else 0
    else if p.1 = i then -2 * ∑ j ∈ Finset.univ.erase i, formationRefDisp i j ⟨p.2.1, h⟩
      else 2 * formationRefDisp i p.1 ⟨p.2.1, h⟩
  else 0

/-- Quadratic control cost matrix `R_t^i` for robot `i` at stage `t : Fin 150`
(`experiment.tex`, lines 31–37). -/
def formationCtrlCostMat (_t : Fin 150) (i : Fin 3) :
    Matrix (PlayerBlockIdx formationCtrlDim) (PlayerBlockIdx formationCtrlDim) ℝ :=
  Matrix.diagonal fun p ↦ if p.1 = i then (if i = 0 then (2 : ℝ) else 4) else 0

private lemma sum_erase_one (g : Fin 3 → ℝ) :
    ∑ j ∈ Finset.univ.erase (1 : Fin 3), g j = g 0 + g 2 := by
  have h := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (1 : Fin 3))
  rw [Fin.sum_univ_three] at h; linarith

private lemma sum_erase_two (g : Fin 3 → ℝ) :
    ∑ j ∈ Finset.univ.erase (2 : Fin 3), g j = g 0 + g 1 := by
  have h := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (2 : Fin 3))
  rw [Fin.sum_univ_three] at h; linarith

private lemma fin4_lt2_facts : ((0 : Fin 4) : ℕ) < 2 ∧ ((1 : Fin 4) : ℕ) < 2 ∧
    ¬((2 : Fin 4) : ℕ) < 2 ∧ ¬((3 : Fin 4) : ℕ) < 2 := by decide

private lemma fin3_eq_facts : ((0 : Fin 3) = 1 ↔ False) ∧ ((0 : Fin 3) = 2 ↔ False) ∧
    ((1 : Fin 3) = 0 ↔ False) ∧ ((1 : Fin 3) = 2 ↔ False) ∧
    ((2 : Fin 3) = 0 ↔ False) ∧ ((2 : Fin 3) = 1 ↔ False) := by decide

private lemma sum_fin4_ite_lt2 (f : Fin 4 → ℝ) :
    (∑ r : Fin 4, if r.1 < 2 then f r else 0) = ∑ r : Fin 2, f (r.castAdd 2) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [fin4_lt2_facts.1, fin4_lt2_facts.2.1, fin4_lt2_facts.2.2.1, fin4_lt2_facts.2.2.2,
    ↓reduceIte, add_zero]; rfl

private lemma formationStateCostMat_zero_eq_diagonal (s : Fin 151) :
    formationStateCostMat s 0 = Matrix.diagonal fun p : PlayerBlockIdx formationStateDim ↦
      if p.1 = 0 ∧ p.2.1 < 2 then (2 : ℝ) else 0 := by
  ext p q; simp only [formationStateCostMat, ↓reduceIte, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q <;> simp [hpq]

private lemma formationStateCostMat_dotProduct_zero (s : Fin 151)
    (x : PlayerBlockIdx formationStateDim → ℝ) :
    x ⬝ᵥ (formationStateCostMat s 0 *ᵥ x) = 2 * ∑ c : Fin 2, robotPos x 0 c ^ 2 := by
  rw [formationStateCostMat_zero_eq_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sigma]
  rw [Finset.sum_eq_single 0]
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, robotPos, sq]; norm_num; ring
  · intro b _ hb; simp [hb]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

private lemma formationStateCostMat_dotProduct_ne_zero (s : Fin 151) {i : Fin 3} (hi : i ≠ 0)
    (x : PlayerBlockIdx formationStateDim → ℝ) :
    x ⬝ᵥ (formationStateCostMat s i *ᵥ x) =
      2 * ∑ j ∈ Finset.univ.erase i, ∑ c : Fin 2, (robotPos x i c - robotPos x j c) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, formationStateCostMat,
    ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), Matrix.of_apply, Finset.mul_sum, ← mul_assoc,
    Fintype.sum_sigma]
  have h1 : ∀ a : Fin 3, ∀ r : Fin 4, ∀ b : Fin 3, (∑ t : Fin 4, x ⟨a, r⟩ * (if r = t ∧ r.1 < 2
      then if a = i ∧ b = i then 4 else if a ≠ i ∧ b = a then 2
      else if a = i ∧ b ≠ i ∨ a ≠ i ∧ b = i then -2 else 0 else 0) * x ⟨b, t⟩) = if r.1 < 2 then
      x ⟨a, r⟩ * (if a = i ∧ b = i then 4 else if a ≠ i ∧ b = a then 2
      else if a = i ∧ b ≠ i ∨ a ≠ i ∧ b = i then -2 else 0) * x ⟨b, r⟩ else 0 := fun a r b ↦ by
    rw [Finset.sum_eq_single r]; · by_cases hr : r.1 < 2 <;> simp [hr]
    · intro t _ htr; simp [Ne.symm htr]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  simp_rw [h1]; rw [Finset.sum_comm]
  have hinner : ∀ a : Fin 3, (∑ r : Fin 4, ∑ b : Fin 3, if r.1 < 2 then x ⟨a, r⟩ * (if a = i ∧
      b = i then 4 else if a ≠ i ∧ b = a then 2 else if a = i ∧ b ≠ i ∨ a ≠ i ∧ b = i then -2
      else 0) * x ⟨b, r⟩ else 0) = ∑ r : Fin 2, ∑ b : Fin 3, x ⟨a, r.castAdd 2⟩ * (if a = i ∧
      b = i then 4 else if a ≠ i ∧ b = a then 2 else if a = i ∧ b ≠ i ∨ a ≠ i ∧ b = i then -2
      else 0) * x ⟨b, r.castAdd 2⟩ := fun a ↦ by
    have hsplit : ∀ r : Fin 4, (∑ b : Fin 3, if r.1 < 2 then x ⟨a, r⟩ * (if a = i ∧ b = i then 4
        else if a ≠ i ∧ b = a then 2 else if a = i ∧ b ≠ i ∨ a ≠ i ∧ b = i then -2 else 0) *
        x ⟨b, r⟩ else 0) = if r.1 < 2 then ∑ b : Fin 3, x ⟨a, r⟩ * (if a = i ∧ b = i then 4
        else if a ≠ i ∧ b = a then 2 else if a = i ∧ b ≠ i ∨ a ≠ i ∧ b = i then -2 else 0) *
        x ⟨b, r⟩ else 0 := fun r ↦ by by_cases hr : r.1 < 2 <;> simp [hr]
    simp_rw [hsplit]; exact sum_fin4_ite_lt2 _
  simp_rw [hinner, Fin.sum_univ_two, Fin.sum_univ_three, robotPos_apply]
  rcases (by fin_cases i <;> simp_all : i = 1 ∨ i = 2) with rfl | rfl
  · simp_rw [sum_erase_one]; simp only [Fin.isValue, fin3_eq_facts, ne_eq, not_false_eq_true,
      not_true_eq_false, ↓reduceIte, and_self, and_true, and_false, or_self, or_true, true_or]; ring
  · simp_rw [sum_erase_two]; simp only [Fin.isValue, fin3_eq_facts, ne_eq, not_false_eq_true,
      not_true_eq_false, ↓reduceIte, and_self, and_true, and_false, or_self, or_true, true_or]; ring

private lemma formationStateCostVec_dotProduct_zero (s : Fin 151)
    (x : PlayerBlockIdx formationStateDim → ℝ) : formationStateCostVec s 0 ⬝ᵥ x =
      -2 * ∑ c : Fin 2, formationRefPath1 (s.1 + 1) c * robotPos x 0 c := by
  simp only [dotProduct, formationStateCostVec, Fintype.sum_sigma]; rw [Finset.sum_eq_single 0]
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, robotPos]; norm_num; ring
  · intro b _ hb; simp [hb]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

private lemma formationStateCostVec_dotProduct_ne_zero (s : Fin 151) {i : Fin 3} (hi : i ≠ 0)
    (x : PlayerBlockIdx formationStateDim → ℝ) : formationStateCostVec s i ⬝ᵥ x =
      -2 * ∑ j ∈ Finset.univ.erase i, ∑ c : Fin 2,
        formationRefDisp i j c * (robotPos x i c - robotPos x j c) := by
  simp only [dotProduct, formationStateCostVec, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim),
    Fintype.sum_sigma]
  have h1 : ∀ a : Fin 3, (∑ r : Fin 4, (if h : r.1 < 2 then if a = i then
      -2 * ∑ j ∈ Finset.univ.erase i, formationRefDisp i j ⟨r.1, h⟩
      else 2 * formationRefDisp i a ⟨r.1, h⟩ else 0) * x ⟨a, r⟩) =
      ∑ c : Fin 2, (if a = i then -2 * ∑ j ∈ Finset.univ.erase i, formationRefDisp i j c
        else 2 * formationRefDisp i a c) * x ⟨a, c.castAdd 2⟩ := fun a ↦ by
    rw [Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [fin4_lt2_facts.1, fin4_lt2_facts.2.1, fin4_lt2_facts.2.2.1, fin4_lt2_facts.2.2.2,
      ↓reduceDIte, zero_mul, add_zero]; rfl
  simp_rw [h1, Fin.sum_univ_three, Fin.sum_univ_two, robotPos_apply]
  rcases (by fin_cases i <;> simp_all : i = 1 ∨ i = 2) with rfl | rfl
  · simp_rw [sum_erase_one]; simp only [Fin.isValue, fin3_eq_facts, ↓reduceIte]; ring
  · simp_rw [sum_erase_two]; simp only [Fin.isValue, fin3_eq_facts, ↓reduceIte]; ring

private lemma formationCtrlCostMat_dotProduct (t : Fin 150) (i : Fin 3)
    (u : PlayerBlockIdx formationCtrlDim → ℝ) : u ⬝ᵥ (formationCtrlCostMat t i *ᵥ u) =
      (if i = 0 then (2 : ℝ) else 4) * ∑ c : Fin 2, playerBlock u i c ^ 2 := by
  simp only [formationCtrlCostMat, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, playerBlock_apply, sq]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
  · intro b _ hb; simp [hb]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

private lemma formationFollowerQuad_eq {i : Fin 3} (hi : i ≠ 0)
    (x : PlayerBlockIdx formationStateDim → ℝ) (s : Fin 151) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (formationStateCostMat s i *ᵥ x) + 2 * (formationStateCostVec s i ⬝ᵥ x))
      + ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) =
      ∑ j ∈ Finset.univ.erase i,
        ∑ c : Fin 2, (robotPos x i c - robotPos x j c - formationRefDisp i j c) ^ 2 := by
  rw [formationStateCostMat_dotProduct_ne_zero s hi x,
    formationStateCostVec_dotProduct_ne_zero s hi x]
  simp only [Fin.sum_univ_two, dotProduct]
  rcases (by fin_cases i <;> simp_all : i = 1 ∨ i = 2) with rfl | rfl
  · simp_rw [sum_erase_one]; ring
  · simp_rw [sum_erase_two]; ring

private lemma formationLeaderQuad_eq (x : PlayerBlockIdx formationStateDim → ℝ) (s : Fin 151) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (formationStateCostMat s 0 *ᵥ x) + 2 * (formationStateCostVec s 0 ⬝ᵥ x))
      + (formationRefPath1 (s.1 + 1) ⬝ᵥ formationRefPath1 (s.1 + 1)) =
      ∑ c : Fin 2, (robotPos x 0 c - formationRefPath1 (s.1 + 1) c) ^ 2 := by
  rw [formationStateCostMat_dotProduct_zero, formationStateCostVec_dotProduct_zero]
  simp only [Fin.sum_univ_two, dotProduct]; ring

/-! ### 3. Concrete 3-robot formation `LQGame 3`, objective checks, and non-vacuity -/

/-- Concrete 3-robot 2-D double-integrator formation game (`T = 150`, `Δt = 0.05`) from Section IV
of `arXiv:2603.17202v1`, parameterized by feedback Nash gains `(Γ_t, α_t)`. -/
noncomputable def formationLQGame
    (indGamma : Fin 150 → ∀ _ : Fin 3, Matrix (Fin 2) (PlayerBlockIdx formationStateDim) ℝ)
    (indAlpha : Fin 150 → ∀ _ : Fin 3, Fin 2 → ℝ) : LQGame 3 where
  horizon := 150; stateDim := formationStateDim; ctrlDim := formationCtrlDim
  obsDim := formationObsDim; indA := fun _ _ ↦ doubleIntegratorA (1 / 20 : ℝ)
  indB := fun _ _ ↦ doubleIntegratorB (1 / 20 : ℝ); indW := fun _ _ ↦ robotProcessCov
  indW_posSemidef := fun _ _ ↦ robotProcessCov_posSemidef; initMean := 0
  initCov := formationPriorCov; initCov_posSemidef := formationPriorCov_posSemidef
  stateCostMat := formationStateCostMat; stateCostVec := formationStateCostVec
  ctrlCostMat := formationCtrlCostMat; ctrlCostVec := fun _ _ ↦ 0
  indC := fun _ _ ↦ formationObsMatrix; indV := fun _ _ ↦ formationObsCov
  indV_posSemidef := fun _ _ ↦ formationObsCov_posSemidef
  indGamma := indGamma; indAlpha := indAlpha

section
variable (indGamma : Fin 150 → ∀ _ : Fin 3, Matrix (Fin 2) (PlayerBlockIdx formationStateDim) ℝ)
  (indAlpha : Fin 150 → ∀ _ : Fin 3, Fin 2 → ℝ)

/-- Positive semidefiniteness of every state cost matrix `Q_s^i` in `formationLQGame`. -/
theorem formationLQGame_stateCostMat_posSemidef (s : Fin 151) (i : Fin 3) :
    ((formationLQGame indGamma indAlpha).stateCostMat s i).PosSemidef := by
  change (formationStateCostMat s i).PosSemidef
  by_cases hi : i = 0
  · subst hi; rw [formationStateCostMat_zero_eq_diagonal]
    refine Matrix.PosSemidef.diagonal fun p ↦ ?_; split_ifs <;> norm_num
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
    · ext ⟨a, r⟩ ⟨b, t⟩; simp only [Matrix.conjTranspose_apply, star_trivial,
        formationStateCostMat, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), Matrix.of_apply]
      by_cases hrt : r = t
      · subst hrt; by_cases hr2 : r.1 < 2
        · simp only [hr2, and_self, ↓reduceIte]; by_cases ha : a = i <;> by_cases hb : b = i
          · simp [ha, hb]
          · simp [ha, hb, Ne.symm hb]
          · simp [ha, hb, Ne.symm ha]
          · by_cases hab : a = b
            · subst hab; simp [ha]
            · simp [ha, hb, hab, Ne.symm hab]
        · simp [hr2]
      · simp [hrt, Ne.symm hrt]
    · simp only [star_trivial, formationStateCostMat_dotProduct_ne_zero s hi x]; positivity

/-- Positive semidefiniteness of every control cost matrix `R_t^i` in `formationLQGame`. -/
theorem formationLQGame_ctrlCostMat_posSemidef (t : Fin 150) (i : Fin 3) :
    ((formationLQGame indGamma indAlpha).ctrlCostMat t i).PosSemidef := by
  change (formationCtrlCostMat t i).PosSemidef
  refine Matrix.PosSemidef.diagonal fun p ↦ ?_; split_ifs <;> norm_num

/-- Stage cost identity for leading robot R1 (`i = 0`) in `formationLQGame`
(`experiment.tex`, line 33). -/
theorem formationLQGame_agentStageCost_leader_eq (t : Fin 150)
    (x : PlayerBlockIdx formationStateDim → ℝ) (u : PlayerBlockIdx formationCtrlDim → ℝ) :
    (formationLQGame indGamma indAlpha).agentStageCost t 0 x u +
        (formationRefPath1 (t.1 + 1) ⬝ᵥ formationRefPath1 (t.1 + 1)) =
      ∑ c : Fin 2, (robotPos x 0 c - formationRefPath1 (t.1 + 1) c) ^ 2 +
        ∑ c : Fin 2, (playerBlock u 0 c) ^ 2 := by
  change (1 / 2 : ℝ) * ((x ⬝ᵥ (formationStateCostMat t.castSucc 0 *ᵥ x) + 2 *
      (formationStateCostVec t.castSucc 0 ⬝ᵥ x)) + (u ⬝ᵥ (formationCtrlCostMat t 0 *ᵥ u) +
      2 * ((0 : PlayerBlockIdx formationCtrlDim → ℝ) ⬝ᵥ u))) +
      (formationRefPath1 (t.1 + 1) ⬝ᵥ formationRefPath1 (t.1 + 1)) = _
  rw [zero_dotProduct, formationCtrlCostMat_dotProduct]
  have hl := formationLeaderQuad_eq x t.castSucc
  simp only [Fin.val_castSucc, ↓reduceIte] at hl ⊢; linarith

/-- Stage cost identity for following robots R2 and R3 (`i ≠ 0`) in `formationLQGame`
(`experiment.tex`, line 34). -/
theorem formationLQGame_agentStageCost_follower_eq (t : Fin 150) {i : Fin 3} (hi : i ≠ 0)
    (x : PlayerBlockIdx formationStateDim → ℝ) (u : PlayerBlockIdx formationCtrlDim → ℝ) :
    (formationLQGame indGamma indAlpha).agentStageCost t i x u +
        ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) =
      ∑ j ∈ Finset.univ.erase i, (∑ c : Fin 2, (robotPos x i c - robotPos x j c -
          formationRefDisp i j c) ^ 2 + ∑ c : Fin 2, (playerBlock u i c) ^ 2) := by
  change (1 / 2 : ℝ) * ((x ⬝ᵥ (formationStateCostMat t.castSucc i *ᵥ x) + 2 *
      (formationStateCostVec t.castSucc i ⬝ᵥ x)) + (u ⬝ᵥ (formationCtrlCostMat t i *ᵥ u) +
      2 * ((0 : PlayerBlockIdx formationCtrlDim → ℝ) ⬝ᵥ u))) +
      ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) = _
  rw [zero_dotProduct, formationCtrlCostMat_dotProduct, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
  have hf := formationFollowerQuad_eq hi x t.castSucc
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith

/-- Combined Section IV stage cost verification for every robot `i : Fin 3`. -/
theorem formationLQGame_agentStageCost_eq (t : Fin 150) (i : Fin 3)
    (x : PlayerBlockIdx formationStateDim → ℝ) (u : PlayerBlockIdx formationCtrlDim → ℝ) :
    (i = 0 → (formationLQGame indGamma indAlpha).agentStageCost t 0 x u +
        (formationRefPath1 (t.1 + 1) ⬝ᵥ formationRefPath1 (t.1 + 1)) =
      ∑ c : Fin 2, (robotPos x 0 c - formationRefPath1 (t.1 + 1) c) ^ 2 +
        ∑ c : Fin 2, (playerBlock u 0 c) ^ 2) ∧
    (i ≠ 0 → (formationLQGame indGamma indAlpha).agentStageCost t i x u +
        ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) =
      ∑ j ∈ Finset.univ.erase i, (∑ c : Fin 2, (robotPos x i c - robotPos x j c -
          formationRefDisp i j c) ^ 2 + ∑ c : Fin 2, (playerBlock u i c) ^ 2)) :=
  ⟨fun _ ↦ formationLQGame_agentStageCost_leader_eq indGamma indAlpha t x u,
    fun hi ↦ formationLQGame_agentStageCost_follower_eq indGamma indAlpha t hi x u⟩

/-- Terminal cost identity for leading robot R1 (`i = 0`, `k = 151`) in `formationLQGame`. -/
theorem formationLQGame_agentTerminalCost_leader_eq (x : PlayerBlockIdx formationStateDim → ℝ) :
    (formationLQGame indGamma indAlpha).agentTerminalCost 0 x +
        (formationRefPath1 151 ⬝ᵥ formationRefPath1 151) =
      ∑ c : Fin 2, (robotPos x 0 c - formationRefPath1 151 c) ^ 2 :=
  formationLeaderQuad_eq x (Fin.last 150)

/-- Terminal cost identity for following robots R2 and R3 (`i ≠ 0`) in `formationLQGame`. -/
theorem formationLQGame_agentTerminalCost_follower_eq {i : Fin 3} (hi : i ≠ 0)
    (x : PlayerBlockIdx formationStateDim → ℝ) :
    (formationLQGame indGamma indAlpha).agentTerminalCost i x +
        ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) =
      ∑ j ∈ Finset.univ.erase i,
        ∑ c : Fin 2, (robotPos x i c - robotPos x j c - formationRefDisp i j c) ^ 2 :=
  formationFollowerQuad_eq hi x (Fin.last 150)

/-- Combined Section IV terminal cost verification for every robot `i : Fin 3`. -/
theorem formationLQGame_agentTerminalCost_eq (i : Fin 3)
    (x : PlayerBlockIdx formationStateDim → ℝ) :
    (i = 0 → (formationLQGame indGamma indAlpha).agentTerminalCost 0 x +
        (formationRefPath1 151 ⬝ᵥ formationRefPath1 151) =
      ∑ c : Fin 2, (robotPos x 0 c - formationRefPath1 151 c) ^ 2) ∧
    (i ≠ 0 → (formationLQGame indGamma indAlpha).agentTerminalCost i x +
        ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) =
      ∑ j ∈ Finset.univ.erase i,
        ∑ c : Fin 2, (robotPos x i c - robotPos x j c - formationRefDisp i j c) ^ 2) :=
  ⟨fun _ ↦ formationLQGame_agentTerminalCost_leader_eq indGamma indAlpha x,
    fun hi ↦ formationLQGame_agentTerminalCost_follower_eq indGamma indAlpha hi x⟩

/-- Finite-horizon trajectory cost identity for leading robot R1 (`i = 0`) in `formationLQGame`. -/
theorem formationLQGame_agentQuadraticCost_leader_eq
    (x : Fin 151 → PlayerBlockIdx formationStateDim → ℝ)
    (u : Fin 150 → PlayerBlockIdx formationCtrlDim → ℝ) :
    (formationLQGame indGamma indAlpha).agentQuadraticCost 0 x u +
        ∑ s : Fin 151, (formationRefPath1 (s.1 + 1) ⬝ᵥ formationRefPath1 (s.1 + 1)) =
      (∑ t : Fin 150, (∑ c : Fin 2, (robotPos (x t.castSucc) 0 c -
          formationRefPath1 (t.1 + 1) c) ^ 2 + ∑ c : Fin 2, (playerBlock (u t) 0 c) ^ 2)) +
        ∑ c : Fin 2, (robotPos (x (Fin.last 150)) 0 c - formationRefPath1 151 c) ^ 2 := by
  change (∑ t : Fin 150, (formationLQGame indGamma indAlpha).agentStageCost t 0 (x t.castSucc)
      (u t)) + (formationLQGame indGamma indAlpha).agentTerminalCost 0 (x (Fin.last 150)) +
      ∑ s : Fin 151, (formationRefPath1 (s.1 + 1) ⬝ᵥ formationRefPath1 (s.1 + 1)) = _
  rw [Fin.sum_univ_castSucc (n := 150)
    (fun s : Fin 151 ↦ formationRefPath1 (s.1 + 1) ⬝ᵥ formationRefPath1 (s.1 + 1))]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hsum := Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ)
    ↦ formationLQGame_agentStageCost_leader_eq indGamma indAlpha t (x t.castSucc) (u t))
  have hterm := formationLQGame_agentTerminalCost_leader_eq indGamma indAlpha (x (Fin.last 150))
  linarith

/-- Finite-horizon trajectory cost identity for following robots R2 and R3 (`i ≠ 0`). -/
theorem formationLQGame_agentQuadraticCost_follower_eq {i : Fin 3} (hi : i ≠ 0)
    (x : Fin 151 → PlayerBlockIdx formationStateDim → ℝ)
    (u : Fin 150 → PlayerBlockIdx formationCtrlDim → ℝ) :
    (formationLQGame indGamma indAlpha).agentQuadraticCost i x u +
        (151 : ℝ) * ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) =
      (∑ t : Fin 150, ∑ j ∈ Finset.univ.erase i, (∑ c : Fin 2, (robotPos (x t.castSucc) i c -
          robotPos (x t.castSucc) j c - formationRefDisp i j c) ^ 2 +
          ∑ c : Fin 2, (playerBlock (u t) i c) ^ 2)) +
        ∑ j ∈ Finset.univ.erase i, ∑ c : Fin 2, (robotPos (x (Fin.last 150)) i c -
          robotPos (x (Fin.last 150)) j c - formationRefDisp i j c) ^ 2 := by
  let C : ℝ := ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j)
  change (∑ t : Fin 150, (formationLQGame indGamma indAlpha).agentStageCost t i (x t.castSucc)
      (u t)) + (formationLQGame indGamma indAlpha).agentTerminalCost i (x (Fin.last 150)) +
      (151 : ℝ) * C = _
  have h1 := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦
    formationLQGame_agentStageCost_follower_eq indGamma indAlpha t hi (x t.castSucc) (u t)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h1
  have hterm := formationLQGame_agentTerminalCost_follower_eq indGamma indAlpha hi
    (x (Fin.last 150))
  dsimp only [C] at h1 hterm ⊢; linarith

/-- Combined Section IV finite-horizon trajectory cost verification for every robot `i : Fin 3`. -/
theorem formationLQGame_agentQuadraticCost_eq (i : Fin 3)
    (x : Fin 151 → PlayerBlockIdx formationStateDim → ℝ)
    (u : Fin 150 → PlayerBlockIdx formationCtrlDim → ℝ) :
    (i = 0 → (formationLQGame indGamma indAlpha).agentQuadraticCost 0 x u +
        ∑ s : Fin 151, (formationRefPath1 (s.1 + 1) ⬝ᵥ formationRefPath1 (s.1 + 1)) =
      (∑ t : Fin 150, (∑ c : Fin 2, (robotPos (x t.castSucc) 0 c -
          formationRefPath1 (t.1 + 1) c) ^ 2 + ∑ c : Fin 2, (playerBlock (u t) 0 c) ^ 2)) +
        ∑ c : Fin 2, (robotPos (x (Fin.last 150)) 0 c - formationRefPath1 151 c) ^ 2) ∧
    (i ≠ 0 → (formationLQGame indGamma indAlpha).agentQuadraticCost i x u +
        (151 : ℝ) * ∑ j ∈ Finset.univ.erase i, (formationRefDisp i j ⬝ᵥ formationRefDisp i j) =
      (∑ t : Fin 150, ∑ j ∈ Finset.univ.erase i, (∑ c : Fin 2, (robotPos (x t.castSucc) i c -
          robotPos (x t.castSucc) j c - formationRefDisp i j c) ^ 2 +
          ∑ c : Fin 2, (playerBlock (u t) i c) ^ 2)) +
        ∑ j ∈ Finset.univ.erase i, ∑ c : Fin 2, (robotPos (x (Fin.last 150)) i c -
          robotPos (x (Fin.last 150)) j c - formationRefDisp i j c) ^ 2) :=
  ⟨fun _ ↦ formationLQGame_agentQuadraticCost_leader_eq indGamma indAlpha x u,
    fun hi ↦ formationLQGame_agentQuadraticCost_follower_eq indGamma indAlpha hi x u⟩

/-- Positive definiteness of the joint initial state covariance of `formationLQGame`. -/
theorem formationLQGame_initCov_posDef : (formationLQGame indGamma indAlpha).initCov.PosDef :=
  formationPriorCov_posDef

/-- Positive definiteness of every individual observation noise covariance `V_t^i`. -/
theorem formationLQGame_indV_posDef (t : Fin 151) (i : Fin 3) :
    ((formationLQGame indGamma indAlpha).indV t i).PosDef := formationObsCov_posDef

/-- Control-adaptive regularization `λ_{t+1}^{ij}` with paper parameters `L₁ = 1000`, `L₂ = 250`
is strictly positive for every robot pair `(i, j)`. -/
theorem formationLQGame_adaptiveLambda_pos (t : Fin 150) (i j : Fin 3) :
    0 < adaptiveAgentLambda (formationLQGame indGamma indAlpha) 1000 250 t i j :=
  adaptiveAgentLambda_pos (formationLQGame indGamma indAlpha) (by norm_num) (by norm_num) t i j

/-- Direct `LQGame.interagent_reset_triggered` specialization of Theorem 1 to
`formationLQGame indGamma indAlpha` via `formationStateEquiv12.symm`. -/
theorem formationLQGame_interagent_reset_triggered (t : Fin 151) (i : Fin 3)
    {priorCov : Matrix (Fin 3 × PlayerBlockIdx formationStateDim)
      (Fin 3 × PlayerBlockIdx formationStateDim) ℝ}
    (hcov : priorCov.PosSemidef) {rTh : ℝ} (hr1 : rTh ≤ 1) {lam : Fin 3 → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {KHat : Matrix (Fin 12) (PlayerBlockIdx formationStateDim) ℝ}
    (hmin : let G := formationLQGame indGamma indAlpha
      let eState := playerBlockFinEquiv G.stateDim
      let Ci := (G.indC t i).submatrix formationStateEquiv12 eState.symm
      let SigmaBar := (indPriorCov i priorCov).submatrix eState.symm eState.symm
      let Vi := (G.indV t i).submatrix formationStateEquiv12 formationStateEquiv12
      ∀ K, groupLassoObj (Ci * SigmaBar * Ciᵀ + Vi) (SigmaBar * Ciᵀ) lam KHat ≤
        groupLassoObj (Ci * SigmaBar * Ciᵀ + Vi) (SigmaBar * Ciᵀ) lam K)
    (hreg : let G := formationLQGame indGamma indAlpha
      Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ lam ≤ (2 * (1 - rTh) / Real.sqrt 3) *
        (sigmaMin (indPriorCov i priorCov) * (sigmaMin (indPriorCov i priorCov) +
          sigmaMin (G.indV t i)) ^ 2 / (sigmaMax (indPriorCov i priorCov) +
          sigmaMax (G.indV t i)))) :
    let G := formationLQGame indGamma indAlpha
    let eState := playerBlockFinEquiv G.stateDim
    let KStar := (optimalGain (G.indC t i) (indPriorCov i priorCov)
      (G.indV t i)).submatrix eState.symm formationStateEquiv12
    (∀ j : Fin 3, rTh * ‖sensorColBlock KStar j‖ ≤ ‖sensorColBlock KHat j‖) ∧
    (∀ j : Fin 3, thresholdResetBlock rTh (sensorColBlock KHat j) (sensorColBlock KStar j) =
      sensorColBlock KStar j) ∧ thresholdResetGain rTh KHat KStar = KStar := by
  let G : LQGame 3 := {
    horizon := 150, stateDim := formationStateDim, ctrlDim := formationCtrlDim,
    obsDim := fun _ ↦ 12, indA := fun _ _ ↦ doubleIntegratorA (1 / 20 : ℝ),
    indB := fun _ _ ↦ doubleIntegratorB (1 / 20 : ℝ), indW := fun _ _ ↦ robotProcessCov,
    indW_posSemidef := fun _ _ ↦ robotProcessCov_posSemidef, initMean := 0,
    initCov := formationPriorCov, initCov_posSemidef := formationPriorCov_posSemidef,
    stateCostMat := formationStateCostMat, stateCostVec := formationStateCostVec,
    ctrlCostMat := formationCtrlCostMat, ctrlCostVec := fun _ _ ↦ 0,
    indC := fun _ _ ↦ formationObsMatrix, indV := fun _ _ ↦ formationObsCov,
    indV_posSemidef := fun _ _ ↦ formationObsCov_posSemidef,
    indGamma := indGamma, indAlpha := indAlpha }
  have hC : G.indC t i = Matrix.of fun r p ↦ if formationStateEquiv12.symm r = p then 1 else 0 := by
    ext r p; simp [G, formationObsMatrix, Equiv.symm_apply_eq]
  have hS : (G.indC t i * indPriorCov i priorCov * (G.indC t i)ᵀ + G.indV t i).PosDef := by
    dsimp only [G]; rw [add_comm]; refine formationObsCov_posDef.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (indPriorCov_posSemidef i hcov).mul_mul_conjTranspose_same formationObsMatrix
  exact LQGame.interagent_reset_triggered G t i (by decide) (fun _ ↦ by norm_num) hcov
    formationStateEquiv12.symm hC hS hr1 hlam hmin hreg
end

/-- Strict positivity of `σ_min(Σ) + σ_min(V)` for the formation game covariance matrices. -/
theorem formationObsCov_sigmaMin_add_pos : 0 < sigmaMin formationObsCov +
    sigmaMin formationObsCov := by
  have hmin : 0 < sigmaMin formationObsCov := by
    rw [sigmaMin_eq_minEigenvalue_of_posSemidef formationObsCov_posSemidef]
    exact formationObsCov_posDef.minEigenvalue_pos
  linarith

private lemma formationPriorCov_dotProduct_bounds (x : PlayerBlockIdx formationStateDim → ℝ) :
    (1 / 16 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (formationPriorCov *ᵥ x) ∧
      x ⬝ᵥ (formationPriorCov *ᵥ x) ≤ (36 / 25 : ℝ) * (x ⬝ᵥ x) := by
  rw [formationPriorCov_eq_diagonal]; simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun p _ ↦ ?_, Finset.sum_le_sum fun p _ ↦ ?_⟩ <;>
  · have hsq : 0 ≤ x p * x p := mul_self_nonneg (x p); split_ifs <;> nlinarith

private lemma dotProduct_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    let v := (hA.eigenvectorBasis i).ofLp
    v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues i := by
  intro v; have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.norm_eq_one i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [dotProduct, v, Real.norm_eq_abs, sq] using h1
  refine ⟨hv_norm, ?_⟩
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]

/-- Exact spectral lower bound `(1/16 : ℝ) ≤ σ_min(formationObsCov)` (since `0.25^2 = 1/16`). -/
theorem formationObsCov_sigmaMin_ge : (1 / 16 : ℝ) ≤ sigmaMin formationObsCov := by
  rw [formationObsCov, sigmaMin_submatrix_equiv]
  have : Nonempty (PlayerBlockIdx formationStateDim) := ⟨⟨0, 0⟩⟩
  rw [sigmaMin_eq_minEigenvalue_of_posSemidef formationPriorCov_posSemidef]
  have hH := formationPriorCov_posSemidef.isHermitian
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  have hv := dotProduct_eigenvectorBasis hH i
  have hlow := (formationPriorCov_dotProduct_bounds (hH.eigenvectorBasis i).ofLp).1
  rw [hv.1, hv.2, hi] at hlow; linarith

/-- Exact spectral upper bound `σ_max(formationObsCov) ≤ (36/25 : ℝ)` (since `1.2^2 = 36/25`). -/
theorem formationObsCov_sigmaMax_le : sigmaMax formationObsCov ≤ (36 / 25 : ℝ) := by
  rw [formationObsCov, sigmaMax_submatrix_equiv]
  have : Nonempty (PlayerBlockIdx formationStateDim) := ⟨⟨0, 0⟩⟩
  rw [sigmaMax_eq_maxEigenvalue_of_posSemidef formationPriorCov_posSemidef]
  have hH := formationPriorCov_posSemidef.isHermitian
  obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hv := dotProduct_eigenvectorBasis hH i
  have hup := (formationPriorCov_dotProduct_bounds (hH.eigenvectorBasis i).ofLp).2
  rw [hv.1, hv.2, hi] at hup; linarith

/-- Joint non-vacuity witness for Theorem 1 (`reset_triggered_of_regularization_le`) on
`formationObsCov` (`N = 3`, `n_i = 4`, `r_th = 1/2`). -/
theorem formationLQGame_reset_threshold_witness {lam : Fin 3 → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {KHat : Matrix (Fin 12) (Fin 12) ℝ} (hmin : ∀ K,
      interagentGroupLassoObj formationObsCov formationObsCov formationStateEquiv12 lam KHat ≤
      interagentGroupLassoObj formationObsCov formationObsCov formationStateEquiv12 lam K)
    (hreg : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ lam ≤
      (2 * (1 - (1 / 2 : ℝ)) / Real.sqrt 3) * (sigmaMin formationObsCov *
        (sigmaMin formationObsCov + sigmaMin formationObsCov) ^ 2 /
        (sigmaMax formationObsCov + sigmaMax formationObsCov))) (j : Fin 3) :
    (1 / 2 : ℝ) * ‖interagentBlock formationStateEquiv12
        (formationObsCov * (formationObsCov + formationObsCov)⁻¹) j‖ ≤
      ‖interagentBlock formationStateEquiv12 KHat j‖ :=
  reset_triggered_of_regularization_le (by decide) (fun _ ↦ by norm_num)
    formationObsCov_posSemidef formationObsCov_posSemidef
    (formationObsCov_posDef.add_posSemidef formationObsCov_posSemidef) (by norm_num)
    formationStateEquiv12 hlam hmin hreg j

/-- **Unconditional non-vacuity witness for Theorem 1**: explicit strictly positive weights
`lam := fun _ ↦ 1 / 10000` admit an interagent group lasso minimizer `KHat` triggering full
hard-thresholding reset to `KStar` at `r_th = 1 / 2`. -/
theorem formationLQGame_reset_threshold_unconditional_witness :
    let lam : Fin 3 → ℝ := fun _ ↦ (1 / 10000 : ℝ)
    let KStar := optimalGain (1 : Matrix (Fin 12) (Fin 12) ℝ) formationObsCov formationObsCov
    (∀ j : Fin 3, 0 < lam j) ∧ ∃ KHat : Matrix (Fin 12) (Fin 12) ℝ,
      (∀ K, interagentGroupLassoObj formationObsCov formationObsCov formationStateEquiv12 lam KHat ≤
        interagentGroupLassoObj formationObsCov formationObsCov formationStateEquiv12 lam K) ∧
      (∀ j : Fin 3, (1 / 2 : ℝ) * ‖interagentBlock formationStateEquiv12 KStar j‖ ≤
        ‖interagentBlock formationStateEquiv12 KHat j‖) ∧
      thresholdResetGain (1 / 2) (KHat.submatrix id formationStateEquiv12)
        (KStar.submatrix id formationStateEquiv12) = KStar.submatrix id formationStateEquiv12 := by
  intro lam KStar
  have hlam_pos : ∀ j : Fin 3, 0 < lam j := fun _ ↦ by norm_num [lam]
  have hlam : ∀ j : Fin 3, 0 ≤ lam j := fun j ↦ (hlam_pos j).le
  have hS : (formationObsCov + formationObsCov).PosDef :=
    formationObsCov_posDef.add_posSemidef formationObsCov_posSemidef
  obtain ⟨KHat, hmin⟩ := exists_interagentGroupLasso_minimizer hS formationStateEquiv12 hlam
  have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ lam = (1 / 10000 : ℝ) :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' lam (Finset.mem_univ (0 : Fin 3)))
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  have hfac1 : (1 / 2 : ℝ) ≤ 2 * (1 - (1 / 2 : ℝ)) / Real.sqrt 3 := by
    rw [le_div_iff₀ hsqrt3_pos]; linarith
  have hsmin : (1 / 16 : ℝ) ≤ sigmaMin formationObsCov := formationObsCov_sigmaMin_ge
  have hsmax : sigmaMax formationObsCov ≤ (36 / 25 : ℝ) := formationObsCov_sigmaMax_le
  have hsmax_pos : 0 < sigmaMax formationObsCov :=
    (by norm_num : (0 : ℝ) < 1 / 16).trans_le (hsmin.trans (sigmaMin_le_sigmaMax formationObsCov))
  have hfac2 : (25 / 73728 : ℝ) ≤ sigmaMin formationObsCov * (sigmaMin formationObsCov +
      sigmaMin formationObsCov) ^ 2 / (sigmaMax formationObsCov + sigmaMax formationObsCov) := by
    rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  have hreg : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ lam ≤
      (2 * (1 - (1 / 2 : ℝ)) / Real.sqrt 3) * (sigmaMin formationObsCov *
        (sigmaMin formationObsCov + sigmaMin formationObsCov) ^ 2 /
        (sigmaMax formationObsCov + sigmaMax formationObsCov)) := by rw [hsup]; nlinarith
  refine ⟨hlam_pos, KHat, hmin, fun j ↦ ?_, ?_⟩
  · simpa only [KStar, optimalGain_one] using reset_triggered_of_regularization_le (by decide)
      (fun _ ↦ by norm_num) formationObsCov_posSemidef formationObsCov_posSemidef hS (by norm_num)
      formationStateEquiv12 hlam hmin hreg j
  · exact (thresholdReset_triggered_of_regularization_le (by decide) (fun _ ↦ by norm_num)
      formationObsCov_posSemidef formationObsCov_posSemidef hS (by norm_num)
      formationStateEquiv12 hlam hmin hreg).2

end Papers.arxiv_2603_17202
