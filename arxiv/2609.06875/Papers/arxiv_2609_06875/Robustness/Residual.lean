module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import Papers.arxiv_2609_06875.Reduction

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Residual Accumulation, Hankel Decomposition, and Singular-Value Gaps

This module formalizes the residual-accumulation setup (Assumption 4,
Eqs. `\label{eq:approx_closure}`–`\label{eq:residual_accumulation}`) and singular-value gap /
Weyl separation estimates needed for Section III-D of Sutavani and
Vaidya, *"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"*
(`arXiv:2609.06875v1`, `arxiv_final.tex`):

* One-step closure residual `stepResidual` (`η_t = z_{t+1} - A z_t`) and iterated residual
  accumulation `accumulatedResidual` (`trajectory_eq_pow_add_accumulatedResidual`).
* Segment-level and Hankel-operator splitting into ideal and residual parts (`idealStackedSegment`,
  `residualStackedSegment`, `idealHankelMap`, `residualHankelMap`,
  `liftedHankelMap_eq_idealHankelMap_add_residualHankelMap`, `residualHankelMap_single_one`),
  together with the exact factorization `idealHankelMap_eq_finiteHorizonPropagation_comp`
  ($\bar{H}_L(\mathcal{D}) = \mathcal{O}_L(A) Z_{\mathcal{D}}$) and ideal dominant behavior
  `idealDominantBehavior`.
* Singular-value gap `singularValueGap`, automatic rank admissibility
  `le_finrank_of_singularValueGap_pos`, Weyl separation `wedin_separation_ge`, gap persistence
  `singularValueGap_pos_of_norm_sub_lt`, and dominant-gap inheritance
  `hasDominantSingularGap_of_singularValueGap_pos` and `hasDominantSingularGap_of_norm_sub_lt`.

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open Module
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Linear Recursion with Residual and Residual Accumulation -/

section ResidualAccumulation

variable {N : ℕ}

/-- One-step closure residual `η_t := z_{t+1} - A z_t` along a lifted sequence `z : ℕ → ℝ^N`
with respect to a linear operator `A : ℝ^N →ₗ[ℝ] ℝ^N` (Assumption 4,
Eq. `\label{eq:approx_closure}`). -/
def stepResidual (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (z : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  z (t + 1) - A (z t)

/-- Unfolding lemma for `stepResidual`. -/
theorem stepResidual_def (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (z : ℕ → EuclideanSpace ℝ (Fin N)) :
    stepResidual A z = fun t ↦ z (t + 1) - A (z t) :=
  (rfl)

@[simp, grind =]
theorem stepResidual_apply (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (z : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    stepResidual A z t = z (t + 1) - A (z t) :=
  (rfl)

/-- **Eq.:** `z_{t+1} = A z_t + η_t` where `η_t = stepResidual A z t`.
-/
theorem step_eq_linear_add_residual
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (z : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    z (t + 1) = A (z t) + stepResidual A z t := by
  rw [stepResidual_apply, add_sub_cancel]

/-- Accumulated closure residual `∑_{s=0}^{k-1} A^{k-1-s} η_{t+s}` over `k` steps starting from
time `t` (Eq. `\label{eq:residual_accumulation}`). -/
noncomputable def accumulatedResidual
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (η : ℕ → EuclideanSpace ℝ (Fin N)) (t k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  ∑ s ∈ Finset.range k, (A ^ (k - 1 - s)) (η (t + s))

/-- Unfolding lemma for `accumulatedResidual`. -/
theorem accumulatedResidual_def
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (η : ℕ → EuclideanSpace ℝ (Fin N)) (t k : ℕ) :
    accumulatedResidual A η t k =
      ∑ s ∈ Finset.range k, (A ^ (k - 1 - s)) (η (t + s)) :=
  (rfl)

@[simp, grind =]
theorem accumulatedResidual_zero
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (η : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    accumulatedResidual A η t 0 = 0 := by
  simp [accumulatedResidual_def]

/-- Recurrence relation for `accumulatedResidual` at `k + 1`. -/
theorem accumulatedResidual_succ
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (η : ℕ → EuclideanSpace ℝ (Fin N)) (t k : ℕ) :
    accumulatedResidual A η t (k + 1) =
      A (accumulatedResidual A η t k) + η (t + k) := by
  rw [accumulatedResidual_def, accumulatedResidual_def, Finset.sum_range_succ, map_sum]
  have hsub : k + 1 - 1 - k = 0 := by omega
  rw [hsub, pow_zero]
  change (∑ x ∈ Finset.range k, (A ^ (k + 1 - 1 - x)) (η (t + x))) + η (t + k) =
    (∑ x ∈ Finset.range k, A ((A ^ (k - 1 - x)) (η (t + x)))) + η (t + k)
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s < k := Finset.mem_range.mp hs
  have hexp : k + 1 - 1 - s = (k - 1 - s) + 1 := by omega
  rw [hexp, pow_succ']
  rfl

/-- **Eq.:** iterating `z_{t+1} = A z_t + η_t` gives
`z_{t+k} = A^k z_t + ∑_{s=0}^{k-1} A^{k-1-s} η_{t+s}` for all `t, k : ℕ`. -/
theorem trajectory_eq_pow_add_accumulatedResidual
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (z η : ℕ → EuclideanSpace ℝ (Fin N))
    (hrec : ∀ τ, z (τ + 1) = A (z τ) + η τ) (t k : ℕ) :
    z (t + k) = (A ^ k) (z t) + accumulatedResidual A η t k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, hrec (t + k), ih, map_add, accumulatedResidual_succ, pow_succ']
    change A ((A ^ k) (z t)) + A (accumulatedResidual A η t k) + η (t + k) =
      A ((A ^ k) (z t)) + (A (accumulatedResidual A η t k) + η (t + k))
    abel

/-- Ideal length-`L` stacked segment generated by the linear recursion `z_{k} = A^k z_0` from
initial lifted state `z₀`. -/
noncomputable def idealStackedSegment
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (z₀ : EuclideanSpace ℝ (Fin N)) : LiftedSegmentSpace L N :=
  WithLp.toLp 2 (fun p : Fin L × Fin N ↦ ((A ^ p.1.1) z₀) p.2)

/-- Unfolding lemma for `idealStackedSegment`. -/
theorem idealStackedSegment_def
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (z₀ : EuclideanSpace ℝ (Fin N)) :
    idealStackedSegment A L z₀ =
      WithLp.toLp 2 (fun p : Fin L × Fin N ↦ ((A ^ p.1.1) z₀) p.2) :=
  (rfl)

@[simp, grind =]
theorem idealStackedSegment_apply
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (z₀ : EuclideanSpace ℝ (Fin N)) (p : Fin L × Fin N) :
    idealStackedSegment A L z₀ p = ((A ^ p.1.1) z₀) p.2 :=
  (rfl)

/-- The ideal length-`L` stacked segment from `z₀` equals `finiteHorizonPropagation A L z₀`. -/
theorem idealStackedSegment_eq_finiteHorizonPropagation
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (z₀ : EuclideanSpace ℝ (Fin N)) :
    idealStackedSegment A L z₀ = finiteHorizonPropagation A L z₀ := by
  ext p
  simp

/-- Stacked length-`L` residual segment generated by accumulated closure residuals starting at
time `t`. -/
noncomputable def residualStackedSegment
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (η : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) : LiftedSegmentSpace L N :=
  WithLp.toLp 2 (fun p : Fin L × Fin N ↦ (accumulatedResidual A η t p.1.1) p.2)

/-- Unfolding lemma for `residualStackedSegment`. -/
theorem residualStackedSegment_def
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (η : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    residualStackedSegment A L η t =
      WithLp.toLp 2 (fun p : Fin L × Fin N ↦ (accumulatedResidual A η t p.1.1) p.2) :=
  (rfl)

@[simp, grind =]
theorem residualStackedSegment_apply
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (η : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) (p : Fin L × Fin N) :
    residualStackedSegment A L η t p = (accumulatedResidual A η t p.1.1) p.2 :=
  (rfl)

/-- Segment-level decomposition: if `z_{τ+1} = A z_τ + η_τ` for all `τ`, then the stacked lifted
segment `stackedVec L z t` splits into the ideal segment and the residual segment. -/
theorem stackedVec_eq_idealStackedSegment_add_residualStackedSegment
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L : ℕ) (z η : ℕ → EuclideanSpace ℝ (Fin N))
    (hrec : ∀ τ, z (τ + 1) = A (z τ) + η τ) (t : ℕ) :
    stackedVec L z t = idealStackedSegment A L (z t) + residualStackedSegment A L η t := by
  ext p
  simp only [stackedVec_apply, PiLp.add_apply, idealStackedSegment_apply,
    residualStackedSegment_apply]
  rw [trajectory_eq_pow_add_accumulatedResidual A z η hrec t p.1.1, PiLp.add_apply]

end ResidualAccumulation

/-! ### 2. Hankel Decomposition and Ideal Dominant Behavior -/

section HankelDecomposition

variable {n N : ℕ} {ι : Type*} [Fintype ι]

/-- Ideal multi-rollout lifted Hankel operator `\bar H_L(D)` generated by the ideal linear
recursion `A` from the same initial lifted states `ψ(D.segment s 0)` as `liftedHankelMap D ψ L`
(Assumption 4). -/
noncomputable def idealHankelMap (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] LiftedSegmentSpace L N where
  toFun w := ∑ s : ι, w s • idealStackedSegment A L (ψ (D.segment s 0))
  map_add' w₁ w₂ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- Unfolding lemma for `idealHankelMap`. -/
theorem idealHankelMap_def (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (w : EuclideanSpace ℝ ι) :
    idealHankelMap D ψ A L w =
      ∑ s : ι, w s • idealStackedSegment A L (ψ (D.segment s 0)) :=
  (rfl)

@[grind =]
theorem idealHankelMap_apply (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (w : EuclideanSpace ℝ ι) :
    idealHankelMap D ψ A L w =
      ∑ s : ι, w s • idealStackedSegment A L (ψ (D.segment s 0)) :=
  (rfl)

@[simp, grind =]
theorem idealHankelMap_single [DecidableEq ι] (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (s : ι) (c : ℝ) :
    idealHankelMap D ψ A L (EuclideanSpace.single s c) =
      c • idealStackedSegment A L (ψ (D.segment s 0)) := by
  simp [idealHankelMap_apply, PiLp.single_apply]

/-- **Factorization of the ideal Hankel operator** (Assumption 4):
`\bar H_L(D) = O_L(A) ∘ Z_D`, linking `idealHankelMap` directly to `finiteHorizonPropagation` and
`initialLiftedStateMap`. -/
theorem idealHankelMap_eq_finiteHorizonPropagation_comp (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    idealHankelMap D ψ A L = finiteHorizonPropagation A L ∘ₗ initialLiftedStateMap D ψ := by
  apply LinearMap.ext
  intro w
  rw [idealHankelMap_apply, LinearMap.comp_apply, initialLiftedStateMap_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, idealStackedSegment_eq_finiteHorizonPropagation]

/-- Residual Hankel perturbation operator `E_L(D) := H_L(D) - \bar H_L(D)` (Assumption 4). -/
noncomputable def residualHankelMap (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] LiftedSegmentSpace L N :=
  liftedHankelMap D ψ L - idealHankelMap D ψ A L

/-- Unfolding lemma for `residualHankelMap`. -/
theorem residualHankelMap_def (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    residualHankelMap D ψ A L = liftedHankelMap D ψ L - idealHankelMap D ψ A L :=
  (rfl)

/-- **Assumption 4:** `H_L(D) = \bar H_L(D) + E_L(D)`. -/
theorem liftedHankelMap_eq_idealHankelMap_add_residualHankelMap (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    liftedHankelMap D ψ L = idealHankelMap D ψ A L + residualHankelMap D ψ A L := by
  rw [residualHankelMap_def, add_sub_cancel]

/-- Each column `s` of the residual Hankel operator `E_L(D)` stacks the accumulated closure
residuals along segment `D.segment s` starting from offset `0`. -/
theorem residualHankelMap_single_one [DecidableEq ι] (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) (s : ι) :
    residualHankelMap D ψ A L (EuclideanSpace.single s 1) =
      residualStackedSegment A L (stepResidual A (liftedState ψ (D.segment s))) 0 := by
  rw [residualHankelMap_def, LinearMap.sub_apply, liftedHankelMap_single, idealHankelMap_single,
    one_smul, one_smul]
  have hseg : stackedSegment ψ L (D.segment s) 0 =
      idealStackedSegment A L (ψ (D.segment s 0)) +
        residualStackedSegment A L (stepResidual A (liftedState ψ (D.segment s))) 0 := by
    rw [stackedSegment_eq_stackedVec]
    have hrec : ∀ τ, liftedState ψ (D.segment s) (τ + 1) =
        A (liftedState ψ (D.segment s) τ) + stepResidual A (liftedState ψ (D.segment s)) τ :=
      step_eq_linear_add_residual A (liftedState ψ (D.segment s))
    simpa [liftedState_apply] using
      stackedVec_eq_idealStackedSegment_add_residualStackedSegment A L
        (liftedState ψ (D.segment s)) (stepResidual A (liftedState ψ (D.segment s))) hrec 0
  rw [hseg, add_sub_cancel_left]

/-- Ideal dominant `r`-dimensional lifted behavior `\bar{\mathcal{B}}_{L,r}(D)` associated with
the ideal Hankel operator `\bar H_L(D)` (Theorem 3). -/
noncomputable def idealDominantBehavior (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L r : ℕ) :
    Submodule ℝ (LiftedSegmentSpace L N) :=
  dominantLeftSingularSubspace (idealHankelMap D ψ A L) r

/-- Unfolding lemma for `idealDominantBehavior`. -/
theorem idealDominantBehavior_def (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L r : ℕ) :
    idealDominantBehavior D ψ A L r =
      dominantLeftSingularSubspace (idealHankelMap D ψ A L) r :=
  (rfl)

end HankelDecomposition

/-! ### 3. Singular-Value Gap and Weyl Separation Estimates -/

section SingularValueGap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The singular-value gap `Δ := σ_{r-1}(H) - σ_r(H)` (0-indexed in Lean, corresponding to the
paper's `σ_r - σ_{r+1}`) at truncation rank `r` (Eq. `\label{eq:robustness_gap_condition}`),
returning `0` when `r = 0`. -/
noncomputable def singularValueGap (Hbar : E →ₗ[ℝ] F) (r : ℕ) : ℝ :=
  if r = 0 then 0 else Hbar.singularValues (r - 1) - Hbar.singularValues r

/-- Unfolding lemma for `singularValueGap`. -/
theorem singularValueGap_def (Hbar : E →ₗ[ℝ] F) (r : ℕ) :
    singularValueGap Hbar r =
      if r = 0 then 0 else Hbar.singularValues (r - 1) - Hbar.singularValues r :=
  (rfl)

@[simp, grind =]
theorem singularValueGap_zero (Hbar : E →ₗ[ℝ] F) :
    singularValueGap Hbar 0 = 0 := by
  simp [singularValueGap_def]

/-- When `r ≠ 0`, `singularValueGap Hbar r = Hbar.singularValues (r - 1) - Hbar.singularValues r`.
-/
theorem singularValueGap_of_ne_zero (Hbar : E →ₗ[ℝ] F) {r : ℕ} (hr : r ≠ 0) :
    singularValueGap Hbar r = Hbar.singularValues (r - 1) - Hbar.singularValues r := by
  simp [singularValueGap_def, hr]

/-- Nonnegativity of `singularValueGap`. -/
theorem singularValueGap_nonneg (Hbar : E →ₗ[ℝ] F) (r : ℕ) :
    0 ≤ singularValueGap Hbar r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [singularValueGap_of_ne_zero Hbar hr0]
    exact sub_nonneg.mpr (Hbar.singularValues_antitone (Nat.sub_le r 1))

/-- A strictly positive singular-value gap `0 < singularValueGap H r` automatically implies
`r ≤ Module.finrank ℝ F`, because all singular values at index `≥ Module.finrank ℝ F` vanish. -/
theorem le_finrank_of_singularValueGap_pos {H : E →ₗ[ℝ] F} {r : ℕ}
    (hΔ : 0 < singularValueGap H r) :
    r ≤ Module.finrank ℝ F := by
  by_contra hgt
  have hlt : Module.finrank ℝ F < r := not_le.mp hgt
  have hr0 : r ≠ 0 := by omega
  have hge : Module.finrank ℝ F ≤ r - 1 := by omega
  rw [singularValueGap_of_ne_zero H hr0, H.singularValues_of_finrank_le_right hge] at hΔ
  linarith [H.singularValues_nonneg r]

/-- A strictly positive singular-value gap `0 < singularValueGap Hbar r` implies
`HasDominantSingularGap Hbar r`. -/
theorem hasDominantSingularGap_of_singularValueGap_pos {Hbar : E →ₗ[ℝ] F} {r : ℕ}
    (hΔ : 0 < singularValueGap Hbar r) :
    HasDominantSingularGap Hbar r := by
  rw [hasDominantSingularGap_iff]
  refine ⟨le_finrank_of_singularValueGap_pos hΔ, fun hr0 _ ↦ ?_⟩
  rw [singularValueGap_of_ne_zero Hbar hr0.ne', sub_pos] at hΔ
  exact hΔ

/-- **Weyl separation estimate** (proof of Theorem 3): if `0 < singularValueGap Hbar r`, then
`singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖ ≤ σ_{r-1}(Hbar) - σ_r(H)`. -/
theorem wedin_separation_ge (Hbar H : E →ₗ[ℝ] F) {r : ℕ}
    (hΔ : 0 < singularValueGap Hbar r) :
    singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖ ≤
      Hbar.singularValues (r - 1) - H.singularValues r := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hΔ
  rw [singularValueGap_of_ne_zero Hbar hr0]
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le H Hbar r
  have hle : H.singularValues r - Hbar.singularValues r ≤
      ‖(H - Hbar).toContinuousLinearMap‖ :=
    (abs_le.mp hweyl).2
  linarith

/-- Under the gap condition `‖(H - Hbar).toContinuousLinearMap‖ < singularValueGap Hbar r / 2`
(Eq. `\label{eq:robustness_gap_condition}`), the perturbed operator `H` inherits a strictly positive
singular-value gap `0 < singularValueGap H r`. -/
theorem singularValueGap_pos_of_norm_sub_lt {Hbar H : E →ₗ[ℝ] F} {r : ℕ}
    (hΔ : 0 < singularValueGap Hbar r)
    (hE : ‖(H - Hbar).toContinuousLinearMap‖ < singularValueGap Hbar r / 2) :
    0 < singularValueGap H r := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hΔ
  rw [singularValueGap_of_ne_zero Hbar hr0] at hΔ hE
  rw [singularValueGap_of_ne_zero H hr0]
  have h1 := LinearMap.abs_singularValues_sub_singularValues_le H Hbar (r - 1)
  have h2 := LinearMap.abs_singularValues_sub_singularValues_le H Hbar r
  have hlow1 : Hbar.singularValues (r - 1) - ‖(H - Hbar).toContinuousLinearMap‖ ≤
      H.singularValues (r - 1) := by
    linarith [(abs_le.mp h1).1]
  have hup2 : H.singularValues r ≤
      Hbar.singularValues r + ‖(H - Hbar).toContinuousLinearMap‖ := by
    linarith [(abs_le.mp h2).2]
  linarith

/-- Under `‖(H - Hbar).toContinuousLinearMap‖ < singularValueGap Hbar r / 2`, the perturbed
operator `H` satisfies `HasDominantSingularGap H r`. -/
theorem hasDominantSingularGap_of_norm_sub_lt {Hbar H : E →ₗ[ℝ] F} {r : ℕ}
    (hΔ : 0 < singularValueGap Hbar r)
    (hE : ‖(H - Hbar).toContinuousLinearMap‖ < singularValueGap Hbar r / 2) :
    HasDominantSingularGap H r :=
  hasDominantSingularGap_of_singularValueGap_pos (singularValueGap_pos_of_norm_sub_lt hΔ hE)

end SingularValueGap

end Papers.arxiv_2609_06875
