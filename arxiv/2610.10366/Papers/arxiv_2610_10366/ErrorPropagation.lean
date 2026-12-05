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

public import «Papers».arxiv_2610_10366.JointObservablesAndObserver
public import «Papers».arxiv_2610_10366.SamplingAndKoopman

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error Propagation Identities for Koopman Feature Observers

Formalizes the closed-loop joint increment estimation error identity, vanishing of the shallow
estimation error component, the block-partitioned Luenberger observer deep-error recursion,
its specialization to block-diagonal / channelwise dynamics, the multi-step unrolled episode
recursion, and the telescoping deep-feature reconstruction error accumulation over an episode.

## Main declarations

- `Papers.«arxiv-2610.10366».observer_error_identity`: closed-loop joint estimation error
  identity `e_k = (I_{2r} - L_k H)(A_{k-1} e_{k-1} + ρ_k)`.
- `Papers.«arxiv-2610.10366».shallow_error_eq_zero` /
  `Papers.«arxiv-2610.10366».observer_error_eq_elim_zero`: vanishing of the shallow component
  `H e_k = 0` and decomposition `e_k = [e_k^u; 0]`.
- `Papers.«arxiv-2610.10366».observer_deep_error_recursion` /
  `Papers.«arxiv-2610.10366».observer_deep_error_recursion_of_blockDiag`: Luenberger observer
  deep error recursion
  `e_k^u = (A_{k-1}^{uu} - L_k^d A_{k-1}^{yu}) e_{k-1}^u + (ρ_k^u - L_k^d ρ_k^y)`
  and its block-diagonal specialization `A_{k-1}^{yu} = 0`.
- `Papers.«arxiv-2610.10366».closedLoopTransition` /
  `Papers.«arxiv-2610.10366».unrolled_deep_error_eq`: multi-step unrolled episode deep error
  sum from exact reinitialization `e_a^u = 0`.
- `Papers.«arxiv-2610.10366».single_step_deep_feature_error_decomp` /
  `Papers.«arxiv-2610.10366».deep_feature_error_accumulation` /
  `Papers.«arxiv-2610.10366».deep_feature_error_accumulation_of_orthonormal_basis`:
  telescoping deep feature error decomposition `d_k - d̂_k` and subspace-drift vanishing when
  `P_d P_dᵀ = I`.

## Source correspondence

- `arXiv:2610.10366v1`, Section 4.5 (`\label{sec:method_error}`) and Appendix A
  (`\label{app:proof}`): Equations `\eqref{eq:observer_error_identity}`,
  `\eqref{eq:deep_error_recursion}`, `\eqref{eq:deep_feature_accumulation}`, block-diagonal
  case `A_{k-1}^{yu} = 0`, and full-rank basis case `r = C_d`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10366

open Matrix

section JointAndDeepErrorRecursion

/-- Closed-loop joint increment estimation error identity:
`v_k - v̂_k = (I_{2r} - L_k H)(A_{k-1}(v_{k-1} - v̂_{k-1}) + ρ_k)` where
`ρ_k = v_k - (A_{k-1} v_{k-1} + b_{k-1})` and `y_k = H v_k`. -/
theorem observer_error_identity {r : ℕ}
    (Ld : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
    (b vPrev vHatPrev vCurr : Fin r ⊕ Fin r → ℝ) :
    vCurr - observerCorrectedState Ld (observerPrior A b vHatPrev)
        (shallowSelector r *ᵥ vCurr) =
      (1 - observerGainMatrix Ld * shallowSelector r) *ᵥ
        (A *ᵥ (vPrev - vHatPrev) + (vCurr - (A *ᵥ vPrev + b))) := by
  simp only [observerCorrectedState_eq_fused, sub_mulVec, one_mulVec, mulVec_sub, mulVec_add,
    mulVec_mulVec]
  abel

/-- At every observation-corrected step, the shallow estimation error vanishes:
`H (v_k - v̂_k) = 0`. -/
theorem shallow_error_eq_zero {r : ℕ}
    (Ld : Matrix (Fin r) (Fin r) ℝ)
    (vBar vCurr : Fin r ⊕ Fin r → ℝ) :
    shallowSelector r *ᵥ
        (vCurr - observerCorrectedState Ld vBar (shallowSelector r *ᵥ vCurr)) = 0 := by
  rw [mulVec_sub, shallowSelector_mulVec_observerCorrectedState, sub_self]

/-- Any joint error vector `e` with `H e = 0` has the block form `[J e; 0]`. -/
theorem observer_error_eq_elim_zero {r : ℕ} {e : Fin r ⊕ Fin r → ℝ}
    (hH : shallowSelector r *ᵥ e = 0) :
    e = jointIncrement (deepSelector r *ᵥ e) 0 := by
  rw [← hH]
  exact (jointIncrement_selectors_eq e).symm

/-- Block-matrix algebraic identity for the Luenberger deep-error step: when
`A = fromBlocks Auu Auy Ayu Ayy` and `H ePrev = 0`, the upper block of
`(I_{2r} - L_k H)(A ePrev + ρ)` equals `(Auu - L_k^d Ayu)(J ePrev) + (J ρ - L_k^d H ρ)`. -/
theorem deep_block_error_step {r : ℕ}
    (Ld : Matrix (Fin r) (Fin r) ℝ)
    (Auu Auy Ayu Ayy : Matrix (Fin r) (Fin r) ℝ)
    {ePrev : Fin r ⊕ Fin r → ℝ} (hH : shallowSelector r *ᵥ ePrev = 0)
    (rho : Fin r ⊕ Fin r → ℝ) :
    deepSelector r *ᵥ
        ((1 - observerGainMatrix Ld * shallowSelector r) *ᵥ
          (fromBlocks Auu Auy Ayu Ayy *ᵥ ePrev + rho)) =
      (Auu - Ld * Ayu) *ᵥ (deepSelector r *ᵥ ePrev) +
        (deepSelector r *ᵥ rho - Ld *ᵥ (shallowSelector r *ᵥ rho)) := by
  have hePrev_inr : ePrev ∘ Sum.inr = 0 := by
    simpa [shallowSelector_mulVec] using hH
  have hA : fromBlocks Auu Auy Ayu Ayy *ᵥ ePrev =
      jointIncrement (Auu *ᵥ (ePrev ∘ Sum.inl)) (Ayu *ᵥ (ePrev ∘ Sum.inl)) := by
    rw [fromBlocks_mulVec, hePrev_inr, mulVec_zero, mulVec_zero, add_zero, add_zero]
    rfl
  rw [hA, sub_mulVec, one_mulVec, mulVec_sub, mulVec_add, mulVec_add, mulVec_add,
    mulVec_mulVec _ (deepSelector r), ← Matrix.mul_assoc, deepSelector_mul_observerGainMatrix,
    ← mulVec_mulVec _ Ld (shallowSelector r),
    mulVec_mulVec _ (deepSelector r), ← Matrix.mul_assoc, deepSelector_mul_observerGainMatrix,
    ← mulVec_mulVec _ Ld (shallowSelector r),
    deepSelector_mulVec_jointIncrement, shallowSelector_mulVec_jointIncrement,
    deepSelector_mulVec, shallowSelector_mulVec, sub_mulVec, mulVec_mulVec]
  rw [deepSelector_mulVec]
  abel

/-- Block-partitioned Luenberger observer deep-error recursion:
`e_k^u = (A_{k-1}^{uu} - L_k^d A_{k-1}^{yu}) e_{k-1}^u + (ρ_k^u - L_k^d ρ_k^y)`
whenever `H(v_{k-1} - v̂_{k-1}) = 0`. -/
theorem observer_deep_error_recursion {r : ℕ}
    (Ld : Matrix (Fin r) (Fin r) ℝ)
    (Auu Auy Ayu Ayy : Matrix (Fin r) (Fin r) ℝ)
    (b vPrev vHatPrev vCurr : Fin r ⊕ Fin r → ℝ)
    (hH : shallowSelector r *ᵥ (vPrev - vHatPrev) = 0) :
    deepSelector r *ᵥ
        (vCurr - observerCorrectedState Ld
          (observerPrior (fromBlocks Auu Auy Ayu Ayy) b vHatPrev)
          (shallowSelector r *ᵥ vCurr)) =
      (Auu - Ld * Ayu) *ᵥ (deepSelector r *ᵥ (vPrev - vHatPrev)) +
        (deepSelector r *ᵥ (vCurr - (fromBlocks Auu Auy Ayu Ayy *ᵥ vPrev + b)) -
          Ld *ᵥ (shallowSelector r *ᵥ (vCurr - (fromBlocks Auu Auy Ayu Ayy *ᵥ vPrev + b)))) := by
  rw [observer_error_identity]
  exact deep_block_error_step Ld Auu Auy Ayu Ayy hH _

/-- Special case of `observer_deep_error_recursion` for block-diagonal (in particular,
channelwise) dynamics `A_{k-1}^{yu} = 0`: the coupling term vanishes and
`e_k^u = A_{k-1}^{uu} e_{k-1}^u + (ρ_k^u - L_k^d ρ_k^y)`. -/
theorem observer_deep_error_recursion_of_blockDiag {r : ℕ}
    (Ld : Matrix (Fin r) (Fin r) ℝ)
    (Auu Auy Ayy : Matrix (Fin r) (Fin r) ℝ)
    (b vPrev vHatPrev vCurr : Fin r ⊕ Fin r → ℝ)
    (hH : shallowSelector r *ᵥ (vPrev - vHatPrev) = 0) :
    deepSelector r *ᵥ
        (vCurr - observerCorrectedState Ld
          (observerPrior (fromBlocks Auu Auy 0 Ayy) b vHatPrev)
          (shallowSelector r *ᵥ vCurr)) =
      Auu *ᵥ (deepSelector r *ᵥ (vPrev - vHatPrev)) +
        (deepSelector r *ᵥ (vCurr - (fromBlocks Auu Auy 0 Ayy *ᵥ vPrev + b)) -
          Ld *ᵥ (shallowSelector r *ᵥ (vCurr - (fromBlocks Auu Auy 0 Ayy *ᵥ vPrev + b)))) := by
  rw [observer_deep_error_recursion Ld Auu Auy 0 Ayy b vPrev vHatPrev vCurr hH]
  simp

end JointAndDeepErrorRecursion

section MultiStepEpisodeUnrolling

/-- Closed-loop transition product `Φ_{j → k} = F_{k-1} ⋯ F_j` for time-varying matrices
`F : ℕ → Matrix (Fin r) (Fin r) ℝ` with `j ≤ k`. -/
def closedLoopTransition {r : ℕ} (F : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) :
    ℕ → Matrix (Fin r) (Fin r) ℝ
  | 0 => 1
  | k + 1 => if j ≤ k then F k * closedLoopTransition F j k else 1

/-- At `k = j`, the closed-loop transition product is the identity matrix `1`. -/
@[simp]
theorem closedLoopTransition_self {r : ℕ} (F : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) :
    closedLoopTransition F j j = 1 := by
  cases j with
  | zero => rfl
  | succ n => simp [closedLoopTransition]

/-- Forward step of `closedLoopTransition` for `j ≤ k`: `Φ_{j → k+1} = F_k * Φ_{j → k}`. -/
theorem closedLoopTransition_succ {r : ℕ} (F : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {j k : ℕ} (hjk : j ≤ k) :
    closedLoopTransition F j (k + 1) = F k * closedLoopTransition F j k := by
  simp [closedLoopTransition, hjk]

/-- Multi-step unrolled Luenberger deep-error recursion over an episode `a ≤ k` initialized
with `e^u a = 0` and evolving by `e^u (i + 1) = F i *ᵥ e^u i + η (i + 1)`:
`e^u k = ∑ j ∈ Finset.Ioc a k, closedLoopTransition F j k *ᵥ η j`. -/
theorem unrolled_deep_error_eq {r : ℕ} (F : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (eU η : ℕ → Fin r → ℝ) (a : ℕ)
    (hinit : eU a = 0)
    (hstep : ∀ i, a ≤ i → eU (i + 1) = F i *ᵥ eU i + η (i + 1)) :
    ∀ k, a ≤ k → eU k = ∑ j ∈ Finset.Ioc a k, closedLoopTransition F j k *ᵥ η j := by
  intro k hak
  induction k, hak using Nat.le_induction with
  | base => simp [hinit]
  | succ k hak ih =>
    rw [hstep k hak, ih, Finset.sum_Ioc_succ_top hak,
      closedLoopTransition_self, one_mulVec, mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Ioc.mp hj).2
    rw [closedLoopTransition_succ F hjk, mulVec_mulVec]

end MultiStepEpisodeUnrolling

section DeepFeatureAccumulation

/-- Single-step deep-feature reconstruction error decomposition:
`(d_i - d̂_i) - (d_{i-1} - d̂_{i-1}) =`
`σ_d • (P_d *ᵥ (J (v_i - v̂_i))) + (I - P_d P_dᵀ) *ᵥ (d_i - d_{i-1})` whenever `σ_d ≠ 0`. -/
theorem single_step_deep_feature_error_decomp {C r : ℕ}
    (P : Matrix (Fin C) (Fin r) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (dPrev dCurr dHatPrev : Fin C → ℝ)
    (yCurr : Fin r → ℝ) (vHatCurr : Fin r ⊕ Fin r → ℝ) :
    (dCurr - reconstructDeepFeature P σ dHatPrev vHatCurr) - (dPrev - dHatPrev) =
      σ • (P *ᵥ (deepSelector r *ᵥ
        (jointIncrement (normalizedIncrement P σ dPrev dCurr) yCurr - vHatCurr))) +
      (1 - P * Pᵀ) *ᵥ (dCurr - dPrev) := by
  have hproj := rescale_project_deepSelector_eq P hσ yCurr dPrev dCurr
  unfold reconstructDeepFeature
  rw [mulVec_sub, mulVec_sub, smul_sub, sub_mulVec, one_mulVec, ← hproj]
  abel

/-- Telescoping deep-feature error accumulation along an episode `a ≤ k` starting from exact
reinitialization `d̂_a = d_a`:
`d_k - d̂_k = σ_d • (P_d *ᵥ ∑ i ∈ Finset.Ioc a k, J (v_i - v̂_i)) + (I - P_d P_dᵀ) *ᵥ (d_k - d_a)`.
-/
theorem deep_feature_error_accumulation {C r : ℕ}
    (P : Matrix (Fin C) (Fin r) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (d dHat : ℕ → Fin C → ℝ)
    (y : ℕ → Fin r → ℝ) (vHat : ℕ → Fin r ⊕ Fin r → ℝ)
    (a : ℕ) (hinit : dHat a = d a)
    (hrec : ∀ i, a < i → dHat i = reconstructDeepFeature P σ (dHat (i - 1)) (vHat i)) :
    ∀ k, a ≤ k →
      d k - dHat k =
        σ • (P *ᵥ ∑ i ∈ Finset.Ioc a k,
          deepSelector r *ᵥ
            (jointIncrement (normalizedIncrement P σ (d (i - 1)) (d i)) (y i) - vHat i)) +
        (1 - P * Pᵀ) *ᵥ (d k - d a) := by
  intro k hak
  induction k, hak using Nat.le_induction with
  | base => simp [hinit]
  | succ k hak ih =>
    have hk_gt : a < k + 1 := Nat.lt_succ_of_le hak
    have hstep := single_step_deep_feature_error_decomp P hσ (d k) (d (k + 1))
      (dHat k) (y (k + 1)) (vHat (k + 1))
    have hrec_k : dHat (k + 1) = reconstructDeepFeature P σ (dHat k) (vHat (k + 1)) := by
      simpa using hrec (k + 1) hk_gt
    rw [← hrec_k] at hstep
    have hsplit : d (k + 1) - dHat (k + 1) =
        ((d (k + 1) - dHat (k + 1)) - (d k - dHat k)) + (d k - dHat k) := by
      abel
    rw [hsplit, hstep, ih, Finset.sum_Ioc_succ_top hak, mulVec_add, smul_add]
    have hsub : (1 - P * Pᵀ) *ᵥ (d (k + 1) - d k) + (1 - P * Pᵀ) *ᵥ (d k - d a) =
        (1 - P * Pᵀ) *ᵥ (d (k + 1) - d a) := by
      rw [← mulVec_add, sub_add_sub_cancel]
    calc
      (σ • P *ᵥ deepSelector r *ᵥ
          (jointIncrement (normalizedIncrement P σ (d k) (d (k + 1))) (y (k + 1)) -
            vHat (k + 1)) +
        (1 - P * Pᵀ) *ᵥ (d (k + 1) - d k)) +
      (σ • P *ᵥ ∑ x ∈ Finset.Ioc a k,
          deepSelector r *ᵥ
            (jointIncrement (normalizedIncrement P σ (d (x - 1)) (d x)) (y x) - vHat x) +
        (1 - P * Pᵀ) *ᵥ (d k - d a))
        = (σ • P *ᵥ ∑ x ∈ Finset.Ioc a k,
            deepSelector r *ᵥ
              (jointIncrement (normalizedIncrement P σ (d (x - 1)) (d x)) (y x) - vHat x) +
          σ • P *ᵥ deepSelector r *ᵥ
            (jointIncrement (normalizedIncrement P σ (d k) (d (k + 1))) (y (k + 1)) -
              vHat (k + 1))) +
          ((1 - P * Pᵀ) *ᵥ (d (k + 1) - d k) + (1 - P * Pᵀ) *ᵥ (d k - d a)) := by
          abel
      _ = _ := by rw [hsub]; simp

/-- Full-rank / square orthonormal basis corollary (`r = C_d`, `P_d P_dᵀ = I`): the subspace
drift term `(I - P_d P_dᵀ)(d_k - d_a)` vanishes identically, so
`d_k - d̂_k = σ_d • (P_d *ᵥ ∑ i ∈ Finset.Ioc a k, J (v_i - v̂_i))`. -/
theorem deep_feature_error_accumulation_of_orthonormal_basis {C r : ℕ}
    (P : Matrix (Fin C) (Fin r) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hortho : P * Pᵀ = 1)
    (d dHat : ℕ → Fin C → ℝ)
    (y : ℕ → Fin r → ℝ) (vHat : ℕ → Fin r ⊕ Fin r → ℝ)
    (a : ℕ) (hinit : dHat a = d a)
    (hrec : ∀ i, a < i → dHat i = reconstructDeepFeature P σ (dHat (i - 1)) (vHat i))
    {k : ℕ} (hak : a ≤ k) :
    d k - dHat k =
      σ • (P *ᵥ ∑ i ∈ Finset.Ioc a k,
        deepSelector r *ᵥ
          (jointIncrement (normalizedIncrement P σ (d (i - 1)) (d i)) (y i) - vHat i)) := by
  rw [deep_feature_error_accumulation P hσ d dHat y vHat a hinit hrec k hak, hortho,
    sub_self, zero_mulVec, add_zero]

end DeepFeatureAccumulation

end Papers.arxiv_2610_10366
