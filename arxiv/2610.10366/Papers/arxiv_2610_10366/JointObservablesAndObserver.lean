module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanru Bai, Yuanchao Xu, Fengyi Li, "Koopman
   Observers for Diffusion Acceleration: Correcting Feature Forecasts with Shallow
   Measurements", arXiv:2610.10366 (v1), https://arxiv.org/abs/2610.10366. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Increment Observables, Offline Ridge Identification, and Luenberger Observer

Formalizes the normalized shallow and deep feature increment observables, selector matrices `J`
and `H`, offline EDMD operator and residual gain ridge regression objectives, the
prediction-correction Koopman observer update, exact shallow measurement assimilation, the
fused affine representation, the periodic full-refresh schedule and step counts, and the online
computational cost model.

## Main declarations

- `Papers.«arxiv-2610.10366».normalizedIncrement` / `Papers.«arxiv-2610.10366».jointIncrement` /
  `Papers.«arxiv-2610.10366».deepSelector` / `Papers.«arxiv-2610.10366».shallowSelector`:
  normalized shallow/deep increment observables and block selectors `J = [I_r 0]`, `H = [0 I_r]`.
- `Papers.«arxiv-2610.10366».operatorRidgeObjective` /
  `Papers.«arxiv-2610.10366».gainRidgeObjective` /
  `Papers.«arxiv-2610.10366».gainRidgeObjective_sub_eq_trace`: offline EDMD operator and
  residual-gain ridge regression objectives and exact excess-objective trace identity.
- `Papers.«arxiv-2610.10366».observerGainMatrix` / `Papers.«arxiv-2610.10366».observerPrior` /
  `Papers.«arxiv-2610.10366».shallowInnovation` /
  `Papers.«arxiv-2610.10366».observerCorrectedState` /
  `Papers.«arxiv-2610.10366».reconstructDeepFeature`: observer prediction-correction step,
  exact shallow assimilation `H v̂_k = y_k`, and fused affine update equivalence.
- `Papers.«arxiv-2610.10366».isFullStep` / `Papers.«arxiv-2610.10366».fullStepCount` /
  `Papers.«arxiv-2610.10366».partialStepCount` / `Papers.«arxiv-2610.10366».onlineSamplingCost`:
  full-evaluation schedule for maximum partial run length `s`, exact counts on the 50-step
  grid for `s ∈ {2, 3, 4}`, and online cost model.

## Source correspondence

- `arXiv:2610.10366v1`, Section 4 (`\label{sec:method}`): Equations
  `\eqref{eq:joint_increments}`, `\eqref{eq:operator_identification}`,
  `\eqref{eq:gain_identification}`, `\eqref{eq:observer_prediction}`,
  `\eqref{eq:observer_correction}`, `\eqref{eq:observer_cost}`, shallow assimilation
  `H v̂_k = y_k`, and fused affine update.
- `arXiv:2610.10366v1`, Appendix C (`\label{app:refresh}`): refresh schedule and full/partial
  step counts `(28, 22)`, `(23, 27)`, and `(20, 30)` for `s ∈ {2, 3, 4}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10366

open Matrix

section JointObservables

/-- Normalized projected feature increment `(1 / σ) • (Pᵀ *ᵥ (f_curr - f_prev))` in `Fin r → ℝ`. -/
noncomputable def normalizedIncrement {C r : ℕ} (P : Matrix (Fin C) (Fin r) ℝ) (σ : ℝ)
    (fPrev fCurr : Fin C → ℝ) : Fin r → ℝ :=
  σ⁻¹ • (Pᵀ *ᵥ (fCurr - fPrev))

/-- Joint shallow-deep increment vector `v_k = [u_k; y_k]` indexed by `Fin r ⊕ Fin r`. -/
def jointIncrement {r : ℕ} (u y : Fin r → ℝ) : Fin r ⊕ Fin r → ℝ :=
  Sum.elim u y

/-- Deep component selector matrix `J = [I_r  0] : Matrix (Fin r) (Fin r ⊕ Fin r) ℝ`. -/
def deepSelector (r : ℕ) : Matrix (Fin r) (Fin r ⊕ Fin r) ℝ :=
  Matrix.of fun i ↦ Sum.elim ((1 : Matrix (Fin r) (Fin r) ℝ) i) 0

/-- Shallow component selector matrix `H = [0  I_r] : Matrix (Fin r) (Fin r ⊕ Fin r) ℝ`. -/
def shallowSelector (r : ℕ) : Matrix (Fin r) (Fin r ⊕ Fin r) ℝ :=
  Matrix.of fun i ↦ Sum.elim 0 ((1 : Matrix (Fin r) (Fin r) ℝ) i)

/-- Applying `deepSelector r` extracts the upper (`Sum.inl`) component of a joint vector. -/
@[simp]
theorem deepSelector_mulVec {r : ℕ} (v : Fin r ⊕ Fin r → ℝ) :
    deepSelector r *ᵥ v = v ∘ Sum.inl := by
  ext i
  have h1 := congrFun (Matrix.one_mulVec (v ∘ Sum.inl)) i
  simpa [deepSelector, mulVec, dotProduct, Fintype.sum_sum_type] using h1

/-- Applying `shallowSelector r` extracts the lower (`Sum.inr`) component of a joint vector. -/
@[simp]
theorem shallowSelector_mulVec {r : ℕ} (v : Fin r ⊕ Fin r → ℝ) :
    shallowSelector r *ᵥ v = v ∘ Sum.inr := by
  ext i
  have h1 := congrFun (Matrix.one_mulVec (v ∘ Sum.inr)) i
  simpa [shallowSelector, mulVec, dotProduct, Fintype.sum_sum_type] using h1

/-- `deepSelector r` applied to `jointIncrement u y` yields `u`. -/
theorem deepSelector_mulVec_jointIncrement {r : ℕ} (u y : Fin r → ℝ) :
    deepSelector r *ᵥ jointIncrement u y = u := by
  ext i
  simp [jointIncrement]

/-- `shallowSelector r` applied to `jointIncrement u y` yields `y`. -/
theorem shallowSelector_mulVec_jointIncrement {r : ℕ} (u y : Fin r → ℝ) :
    shallowSelector r *ᵥ jointIncrement u y = y := by
  ext i
  simp [jointIncrement]

/-- Any joint vector `v : Fin r ⊕ Fin r → ℝ` decomposes into `jointIncrement (J *ᵥ v) (H *ᵥ v)`. -/
theorem jointIncrement_selectors_eq {r : ℕ} (v : Fin r ⊕ Fin r → ℝ) :
    jointIncrement (deepSelector r *ᵥ v) (shallowSelector r *ᵥ v) = v := by
  ext (i | i) <;> simp [jointIncrement]

/-- Rescaling and projecting back recovers the orthogonal projection of the feature increment:
`σ_d • (P_d *ᵥ (J *ᵥ v_k)) = (P_d * P_dᵀ) *ᵥ (d_k - d_{k-1})` whenever `σ_d ≠ 0`. -/
theorem rescale_project_deepSelector_eq {C r : ℕ} (P : Matrix (Fin C) (Fin r) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (y : Fin r → ℝ) (dPrev dCurr : Fin C → ℝ) :
    σ • (P *ᵥ (deepSelector r *ᵥ jointIncrement (normalizedIncrement P σ dPrev dCurr) y)) =
      (P * Pᵀ) *ᵥ (dCurr - dPrev) := by
  rw [deepSelector_mulVec_jointIncrement, normalizedIncrement, mulVec_smul,
    smul_smul, mul_inv_cancel₀ hσ, one_smul, mulVec_mulVec]

end JointObservables

section OfflineIdentification

/-- Offline EDMD-style ridge objective for transition parameters `(A, b)`:
`(1 / M) ∑_{j < M} ‖v_curr j - (A v_prev j + b)‖₂² + λ (‖A - I‖_F² + ‖b‖₂²)`. -/
noncomputable def operatorRidgeObjective {r : ℕ} (M : ℕ) (lam : ℝ)
    (vPrev vCurr : ℕ → Fin r ⊕ Fin r → ℝ)
    (A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
    (b : Fin r ⊕ Fin r → ℝ) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ j ∈ Finset.range M, ∑ i : Fin r ⊕ Fin r,
      (vCurr j i - (A *ᵥ vPrev j + b) i) ^ 2 +
    lam * (∑ i : Fin r ⊕ Fin r, ∑ j : Fin r ⊕ Fin r,
        (A i j - (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) i j) ^ 2 +
      ∑ i : Fin r ⊕ Fin r, (b i) ^ 2)

/-- `operatorRidgeObjective` is nonnegative whenever `0 ≤ lam`. -/
theorem operatorRidgeObjective_nonneg {r : ℕ} (M : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (vPrev vCurr : ℕ → Fin r ⊕ Fin r → ℝ)
    (A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
    (b : Fin r ⊕ Fin r → ℝ) :
    0 ≤ operatorRidgeObjective M lam vPrev vCurr A b := by
  unfold operatorRidgeObjective
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact mul_nonneg hlam (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Offline residual gain ridge regression objective for `L : Matrix (Fin r) (Fin r) ℝ`:
`(1 / M) ∑_{j < M} ‖J ρ_j - L H ρ_j‖₂² + γ ‖L‖_F²`. -/
noncomputable def gainRidgeObjective {r : ℕ} (M : ℕ) (gamma : ℝ)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) (L : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ j ∈ Finset.range M, ∑ i : Fin r,
      ((deepSelector r *ᵥ rho j) i - (L *ᵥ (shallowSelector r *ᵥ rho j)) i) ^ 2 +
    gamma * ∑ i : Fin r, ∑ k : Fin r, (L i k) ^ 2

/-- `gainRidgeObjective` is nonnegative whenever `0 ≤ gamma`. -/
theorem gainRidgeObjective_nonneg {r : ℕ} (M : ℕ) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) (L : Matrix (Fin r) (Fin r) ℝ) :
    0 ≤ gainRidgeObjective M gamma rho L := by
  unfold gainRidgeObjective
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact mul_nonneg hgamma
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical cross-second-moment matrix `(1 / M) ∑_{j < M} (J ρ_j) (H ρ_j)ᵀ`. -/
noncomputable def empiricalResidualCrossCov {r : ℕ} (M : ℕ)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
    vecMulVec (deepSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j)

/-- Empirical shallow residual second-moment matrix `(1 / M) ∑_{j < M} (H ρ_j) (H ρ_j)ᵀ`. -/
noncomputable def empiricalResidualShallowCov {r : ℕ} (M : ℕ)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
    vecMulVec (shallowSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j)

/-- `empiricalResidualShallowCov` is symmetric and positive semidefinite. -/
theorem empiricalResidualShallowCov_posSemidef {r : ℕ} (M : ℕ)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) :
    (empiricalResidualShallowCov M rho).PosSemidef := by
  unfold empiricalResidualShallowCov
  refine PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine posSemidef_sum (Finset.range M) fun j _ ↦ ?_
  simpa using posSemidef_vecMulVec_self_star (shallowSelector r *ᵥ rho j)

private lemma trace_mul_vecMulVec_transpose {r : ℕ}
    (K : Matrix (Fin r) (Fin r) ℝ) (u y : Fin r → ℝ) :
    (K * (vecMulVec u y)ᵀ).trace = ∑ i : Fin r, u i * (K *ᵥ y) i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma trace_mul_vecMulVec_mul_transpose {r : ℕ}
    (K : Matrix (Fin r) (Fin r) ℝ) (y : Fin r → ℝ) :
    (K * vecMulVec y y * Kᵀ).trace = ∑ i : Fin r, (K *ᵥ y) i ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma trace_mul_transpose_self {r : ℕ} (K : Matrix (Fin r) (Fin r) ℝ) :
    (K * Kᵀ).trace = ∑ i : Fin r, ∑ k : Fin r, (K i k) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma gainRidgeObjective_eq_trace {r : ℕ} (M : ℕ) (gamma : ℝ)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) (K : Matrix (Fin r) (Fin r) ℝ) :
    gainRidgeObjective M gamma rho K =
      ((M : ℝ)⁻¹) * ∑ j ∈ Finset.range M, ∑ i : Fin r,
          ((deepSelector r *ᵥ rho j) i) ^ 2 -
        2 * (K * (empiricalResidualCrossCov M rho)ᵀ).trace +
        (K * (empiricalResidualShallowCov M rho +
          gamma • (1 : Matrix (Fin r) (Fin r) ℝ)) * Kᵀ).trace := by
  have hpoint : ∀ j ∈ Finset.range M,
      ∑ i : Fin r,
        ((deepSelector r *ᵥ rho j) i - (K *ᵥ (shallowSelector r *ᵥ rho j)) i) ^ 2 =
      (∑ i : Fin r, ((deepSelector r *ᵥ rho j) i) ^ 2) -
        2 * (K * (vecMulVec (deepSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j))ᵀ).trace +
        (K * vecMulVec (shallowSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j) * Kᵀ).trace := by
    intro j _
    rw [trace_mul_vecMulVec_transpose, trace_mul_vecMulVec_mul_transpose, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  unfold gainRidgeObjective empiricalResidualCrossCov empiricalResidualShallowCov
  rw [Finset.sum_congr rfl hpoint]
  have h1 :
      (K * (((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
          vecMulVec (deepSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j))ᵀ).trace =
      ((M : ℝ)⁻¹) * ∑ j ∈ Finset.range M,
        (K * (vecMulVec (deepSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j))ᵀ).trace := by
    rw [transpose_smul, transpose_sum, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum,
      smul_eq_mul]
  have h2 :
      (K * (((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
          vecMulVec (shallowSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j) +
        gamma • (1 : Matrix (Fin r) (Fin r) ℝ)) * Kᵀ).trace =
      ((M : ℝ)⁻¹) * ∑ j ∈ Finset.range M,
        (K * vecMulVec (shallowSelector r *ᵥ rho j) (shallowSelector r *ᵥ rho j) * Kᵀ).trace +
        gamma * (K * Kᵀ).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, trace_smul, trace_sum, smul_eq_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]
  rw [h1, h2, trace_mul_transpose_self]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add, Finset.mul_sum]
  ring_nf

/-- Exact quadratic expansion of `gainRidgeObjective` around any matrix `L` satisfying the
ridge normal equation `L * (Σ_yy + γ I_r) = Σ_uy`:
`J_gain(L') - J_gain(L) = tr((L' - L) (Σ_yy + γ I_r) (L' - L)ᵀ)`. -/
theorem gainRidgeObjective_sub_eq_trace {r : ℕ} (M : ℕ) (gamma : ℝ)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) {L : Matrix (Fin r) (Fin r) ℝ}
    (hnormal : L * (empiricalResidualShallowCov M rho + gamma • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      empiricalResidualCrossCov M rho)
    (L' : Matrix (Fin r) (Fin r) ℝ) :
    gainRidgeObjective M gamma rho L' - gainRidgeObjective M gamma rho L =
      ((L' - L) * (empiricalResidualShallowCov M rho +
        gamma • (1 : Matrix (Fin r) (Fin r) ℝ)) * (L' - L)ᵀ).trace := by
  set S := empiricalResidualShallowCov M rho + gamma • (1 : Matrix (Fin r) (Fin r) ℝ)
  have hsymm : S.IsSymm :=
    (empiricalResidualShallowCov_posSemidef M rho).isHermitian.add (isSymm_one.smul gamma)
  have hnormalT : S * Lᵀ = (empiricalResidualCrossCov M rho)ᵀ := by
    have hT := congrArg Matrix.transpose hnormal
    simpa [S, transpose_mul, hsymm.eq] using hT
  have hcross_symm : (L * S * L'ᵀ).trace = (L' * S * Lᵀ).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hsymm.eq,
      Matrix.mul_assoc]
  have hnormal_tr : (L' * S * Lᵀ).trace = (L' * (empiricalResidualCrossCov M rho)ᵀ).trace := by
    rw [Matrix.mul_assoc, hnormalT]
  have hnormal_tr_L : (L * S * Lᵀ).trace = (L * (empiricalResidualCrossCov M rho)ᵀ).trace := by
    rw [Matrix.mul_assoc, hnormalT]
  rw [gainRidgeObjective_eq_trace M gamma rho L', gainRidgeObjective_eq_trace M gamma rho L]
  simp only [S, sub_mul, mul_sub, transpose_sub, trace_sub] at hcross_symm hnormal_tr hnormal_tr_L ⊢
  linarith

/-- Global optimality of the ridge normal-equation solution `L` for `gainRidgeObjective`
whenever `0 ≤ gamma`. -/
theorem gainRidgeObjective_le_of_normal {r : ℕ} (M : ℕ) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (rho : ℕ → Fin r ⊕ Fin r → ℝ) {L : Matrix (Fin r) (Fin r) ℝ}
    (hnormal : L * (empiricalResidualShallowCov M rho + gamma • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      empiricalResidualCrossCov M rho)
    (L' : Matrix (Fin r) (Fin r) ℝ) :
    gainRidgeObjective M gamma rho L ≤ gainRidgeObjective M gamma rho L' := by
  have hpsd : (empiricalResidualShallowCov M rho +
      gamma • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef :=
    (empiricalResidualShallowCov_posSemidef M rho).add (PosSemidef.one.smul hgamma)
  have htr : 0 ≤ ((L' - L) * (empiricalResidualShallowCov M rho +
      gamma • (1 : Matrix (Fin r) (Fin r) ℝ)) * (L' - L)ᵀ).trace :=
    (hpsd.mul_mul_conjTranspose_same (L' - L)).trace_nonneg
  linarith [gainRidgeObjective_sub_eq_trace M gamma rho hnormal L']

end OfflineIdentification

section KoopmanObserverUpdate

/-- Vertical observer gain matrix `L_k = [L_k^d; I_r] : Matrix (Fin r ⊕ Fin r) (Fin r) ℝ`. -/
def observerGainMatrix {r : ℕ} (Ld : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin r) (Fin r) ℝ :=
  Matrix.of (Sum.elim Ld (1 : Matrix (Fin r) (Fin r) ℝ))

/-- Left-multiplying `observerGainMatrix Ld` by `shallowSelector r` yields `I_r` (`H L_k = I_r`). -/
@[simp]
theorem shallowSelector_mul_observerGainMatrix {r : ℕ} (Ld : Matrix (Fin r) (Fin r) ℝ) :
    shallowSelector r * observerGainMatrix Ld = 1 := by
  ext i j
  simp [shallowSelector, observerGainMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
    Sum.elim, Matrix.one_apply]

/-- Left-multiplying `observerGainMatrix Ld` by `deepSelector r` yields `Ld` (`J L_k = L_k^d`). -/
@[simp]
theorem deepSelector_mul_observerGainMatrix {r : ℕ} (Ld : Matrix (Fin r) (Fin r) ℝ) :
    deepSelector r * observerGainMatrix Ld = Ld := by
  ext i j
  simp [deepSelector, observerGainMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
    Sum.elim, Matrix.one_apply]

/-- Multiplying `observerGainMatrix Ld` by `ν` yields `[Ld *ᵥ ν; ν]`. -/
@[simp]
theorem observerGainMatrix_mulVec {r : ℕ} (Ld : Matrix (Fin r) (Fin r) ℝ) (ν : Fin r → ℝ) :
    observerGainMatrix Ld *ᵥ ν = jointIncrement (Ld *ᵥ ν) ν := by
  ext (i | i) <;> simp [observerGainMatrix, jointIncrement, mulVec, dotProduct,
    Sum.elim, Matrix.one_apply]

/-- Prior predicted joint increment `v̄_k = A_{k-1} v̂_{k-1} + b_{k-1}`. -/
def observerPrior {r : ℕ} (A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
    (b vHatPrev : Fin r ⊕ Fin r → ℝ) : Fin r ⊕ Fin r → ℝ :=
  A *ᵥ vHatPrev + b

/-- Shallow measurement innovation `ν_k = y_k - H v̄_k`. -/
def shallowInnovation (r : ℕ) (vBar : Fin r ⊕ Fin r → ℝ) (y : Fin r → ℝ) : Fin r → ℝ :=
  y - shallowSelector r *ᵥ vBar

/-- Observation-corrected joint increment estimate `v̂_k = v̄_k + L_k ν_k`. -/
def observerCorrectedState {r : ℕ} (Ld : Matrix (Fin r) (Fin r) ℝ)
    (vBar : Fin r ⊕ Fin r → ℝ) (y : Fin r → ℝ) : Fin r ⊕ Fin r → ℝ :=
  vBar + observerGainMatrix Ld *ᵥ shallowInnovation r vBar y

/-- Reconstructed deep feature `d̂_k = d̂_{k-1} + σ_d P_d J v̂_k`. -/
def reconstructDeepFeature {C r : ℕ} (P : Matrix (Fin C) (Fin r) ℝ) (σ : ℝ)
    (dHatPrev : Fin C → ℝ) (vHat : Fin r ⊕ Fin r → ℝ) : Fin C → ℝ :=
  dHatPrev + σ • (P *ᵥ (deepSelector r *ᵥ vHat))

/-- Exact shallow assimilation: `H v̂_k = y_k` for every gain `Ld` and prior `v̄_k`. -/
theorem shallowSelector_mulVec_observerCorrectedState {r : ℕ}
    (Ld : Matrix (Fin r) (Fin r) ℝ) (vBar : Fin r ⊕ Fin r → ℝ) (y : Fin r → ℝ) :
    shallowSelector r *ᵥ observerCorrectedState Ld vBar y = y := by
  unfold observerCorrectedState shallowInnovation
  rw [mulVec_add, mulVec_mulVec, shallowSelector_mul_observerGainMatrix, one_mulVec]
  abel

/-- Algebraically fused affine form of the observer update:
`v̂_k = (I_{2r} - L_k H)(A_{k-1} v̂_{k-1} + b_{k-1}) + L_k y_k`. -/
theorem observerCorrectedState_eq_fused {r : ℕ}
    (Ld : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
    (b vHatPrev : Fin r ⊕ Fin r → ℝ) (y : Fin r → ℝ) :
    observerCorrectedState Ld (observerPrior A b vHatPrev) y =
      (1 - observerGainMatrix Ld * shallowSelector r) *ᵥ (A *ᵥ vHatPrev + b) +
        observerGainMatrix Ld *ᵥ y := by
  unfold observerCorrectedState shallowInnovation observerPrior
  rw [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
  abel

end KoopmanObserverUpdate

section RefreshScheduleAndCost

/-- Full-evaluation step predicate on the 50-step grid: step `k` is fully evaluated iff
`k < 4`, `48 ≤ k`, or `(k - 2) mod (s + 2) < 2`. -/
def isFullStep (s k : ℕ) : Bool :=
  decide (k < 4 ∨ 48 ≤ k ∨ (k - 2) % (s + 2) < 2)

/-- Number of full-evaluation steps on `0, …, 49` under schedule parameter `s`. -/
def fullStepCount (s : ℕ) : ℕ :=
  ((Finset.range 50).filter fun k ↦ isFullStep s k = true).card

/-- Number of partial-evaluation steps on `0, …, 49` under schedule parameter `s`. -/
def partialStepCount (s : ℕ) : ℕ :=
  ((Finset.range 50).filter fun k ↦ isFullStep s k = false).card

/-- Full and partial step counts partition the 50-step grid: `m + (50 - m) = 50`. -/
theorem fullStepCount_add_partialStepCount (s : ℕ) :
    fullStepCount s + partialStepCount s = 50 := by
  unfold fullStepCount partialStepCount
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range 50)
    (p := fun k ↦ isFullStep s k = true)
  simpa using h

/-- For `s = 2`, the schedule performs `28` full evaluations and `22` partial steps. -/
theorem full_partial_counts_s2 : fullStepCount 2 = 28 ∧ partialStepCount 2 = 22 := by
  decide

/-- For `s = 3`, the schedule performs `23` full evaluations and `27` partial steps. -/
theorem full_partial_counts_s3 : fullStepCount 3 = 23 ∧ partialStepCount 3 = 27 := by
  decide

/-- For `s = 4`, the schedule performs `20` full evaluations and `30` partial steps. -/
theorem full_partial_counts_s4 : fullStepCount 4 = 20 ∧ partialStepCount 4 = 30 := by
  decide

private def lastFullBefore (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if isFullStep s (k + 1) then k + 1 else lastFullBefore s k

/-- Every partial step `k ∈ {0, …, 49}` under `s ∈ {2, 3, 4}` is preceded by an initialization
pair `(a - 1, a)` of consecutive full evaluations within horizon `1 ≤ k - a ≤ s`. -/
theorem exists_initPair_before_partial {s : ℕ} (hs : s = 2 ∨ s = 3 ∨ s = 4)
    {k : ℕ} (hk50 : k < 50) (hpart : isFullStep s k = false) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ k - a ≤ s ∧
      isFullStep s (a - 1) = true ∧ isFullStep s a = true ∧
      ∀ i ∈ Finset.range 50, a < i → i ≤ k → isFullStep s i = false := by
  have hbound : ∀ s₀ ∈ ({2, 3, 4} : Finset ℕ), ∀ k₀ ∈ Finset.range 50,
      isFullStep s₀ k₀ = false →
      let a := lastFullBefore s₀ k₀
      1 ≤ a ∧ a < k₀ ∧ k₀ - a ≤ s₀ ∧
        isFullStep s₀ (a - 1) = true ∧ isFullStep s₀ a = true ∧
        ∀ i ∈ Finset.range 50, a < i → i ≤ k₀ → isFullStep s₀ i = false := by
    decide
  rcases hs with rfl | rfl | rfl
  · exact ⟨lastFullBefore 2 k, hbound 2 (by simp) k (Finset.mem_range.mpr hk50) hpart⟩
  · exact ⟨lastFullBefore 3 k, hbound 3 (by simp) k (Finset.mem_range.mpr hk50) hpart⟩
  · exact ⟨lastFullBefore 4 k, hbound 4 (by simp) k (Finset.mem_range.mpr hk50) hpart⟩

/-- Approximate online computational cost `T_online = m T_full + (N - m) T_partial`. -/
def onlineSamplingCost (m N : ℕ) (tFull tPartial : ℝ) : ℝ :=
  (m : ℝ) * tFull + ((N - m : ℕ) : ℝ) * tPartial

end RefreshScheduleAndCost

end Papers.arxiv_2610_10366
