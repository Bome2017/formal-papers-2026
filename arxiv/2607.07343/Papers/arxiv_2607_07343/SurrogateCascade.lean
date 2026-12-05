module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswin Chandrasekaran, "Latency-Aware Bid
   Acceptance under Operational Feasibility: A Public Benchmark with Hindsight Ceilings",
   arXiv:2607.07343 (v1), https://arxiv.org/abs/2607.07343v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2607_07343.Formulation
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Ridge Surrogate and Parametric Surrogate–Rollout Cascade

This module formalizes the dependency-free linear ridge surrogate (Section 6.1), the
feasibility-guarded surrogate policy, the two-trigger surrogate–rollout cascade (Section 6.2,
Eqs. (9)–(10)), and all four parts of Proposition 4 (`prop:cascade`) on cascade limit behaviour,
monotonicity, continuity, and expected decision latency from `arXiv:2607.07343v1`. All results
are proved under standard Lean axioms.

## Main declarations

- `ridgePenaltyMatrix`, `ridgeGramMatrix`, `ridgeObjective`: diagonal ridge penalty matrix
  `Λ = diag(0, λ, …, λ)` with unregularized intercept, Gram matrix `Xᵀ X + Λ`, and objective.
- `ridgeGramMatrix_posDef`, `ridge_normal_equations_minimizer`: strict positive definiteness of
  the ridge Gram matrix and global optimality of the normal equations `(Xᵀ X + Λ) w = Xᵀ y`.
- `scoreMargin`, `surrogateDetPolicy`: signed score margin `Δ_θ(s)` and feasibility-guarded
  surrogate policy `π^S_θ`.
- `originAvailCount`, `cascadeEscalates`, `cascadePolicy`, `rolloutShare`, `expectedLatency`:
  available origin truck count `n_o(s)`, escalation indicator `E(s; β, κ)`, cascade policy
  `π^{β, κ}_θ`, rollout-call share `φ(β, κ)`, and expected decision latency `L(β, κ)`.
- `cascade_eq_surrogate_ae_of_no_atom_zero`, `exists_scarcity_trigger_non_null`,
  `cascade_eventually_eq_rollout`, `tendsto_cascadePolicy_atTop`,
  `cascade_eq_rollout_of_ge_fleetSize`, `rolloutShare_monotone_beta`, `rolloutShare_monotone_kappa`,
  `rolloutShare_continuousWithinAt_Ici`, `rolloutShare_continuousAt_of_no_atom`,
  `expectedLatency_monotone_beta`, `expectedLatency_monotone_kappa`, `expectedLatency_bounds`:
  Proposition 4 (`prop:cascade`).

## Source correspondence

- Section 6.1: `ridgePenaltyMatrix`, `ridgeGramMatrix`, `ridgeObjective`,
  `ridgeGramMatrix_posDef`, `ridge_normal_equations_minimizer`, `scoreMargin`,
  `surrogateDetPolicy`.
- Section 6.2 (`Eqs. (9)–(10)`): `originAvailCount`, `originAvailCount_le_fleetSize`,
  `cascadeEscalates`, `cascadePolicy`, `rolloutShare`, `expectedLatency`.
- Section 6.2 (`prop:cascade`, Proposition 4):
  - Part (a): `rolloutShare_zero_neg_one_eq_zero`, `cascade_eq_surrogate_ae_of_no_atom_zero`,
    `exists_scarcity_trigger_non_null`.
  - Part (b): `cascade_eventually_eq_rollout`, `tendsto_cascadePolicy_atTop`,
    `cascade_eq_rollout_of_ge_fleetSize`.
  - Part (c): `rolloutShare_monotone_beta`, `rolloutShare_monotone_kappa`,
    `rolloutShare_continuousWithinAt_Ici`, `rolloutShare_continuousAt_of_no_atom`.
  - Part (d): `expectedLatency_monotone_beta`, `expectedLatency_monotone_kappa`,
    `expectedLatency_bounds`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_07343

open MeasureTheory Filter Topology
open scoped ENNReal Matrix

public section

/-! ### Section 6.1: Ridge Regression Normal Equations & Surrogate Policy -/

/-- Diagonal ridge penalty matrix `Λ = diag(0, λ, …, λ)` leaving the prepended intercept `j = 0`
unregularized while penalizing all `d` standardized features with weight `λ` (`λ = 0.25` in v0.3,
Section 6.1). -/
noncomputable def ridgePenaltyMatrix (d : ℕ) (lam : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal (fun j ↦ if j = 0 then 0 else lam)

lemma ridgePenaltyMatrix_def (d : ℕ) (lam : ℝ) :
    ridgePenaltyMatrix d lam = Matrix.diagonal (fun j ↦ if j = 0 then 0 else lam) := by
  unfold ridgePenaltyMatrix; rfl

@[simp]
lemma ridgePenaltyMatrix_apply_zero (d : ℕ) (lam : ℝ) : ridgePenaltyMatrix d lam 0 0 = 0 := by
  simp [ridgePenaltyMatrix_def]

@[simp]
lemma ridgePenaltyMatrix_apply_diag_of_ne_zero {d : ℕ} (lam : ℝ) {j : Fin (d + 1)} (hj : j ≠ 0) :
    ridgePenaltyMatrix d lam j j = lam := by
  simp [ridgePenaltyMatrix_def, hj]

/-- Regularized ridge Gram matrix `Xᵀ X + Λ` with unregularized intercept column (Section 6.1). -/
noncomputable def ridgeGramMatrix {N d : ℕ} (X : Matrix (Fin N) (Fin (d + 1)) ℝ) (lam : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Xᵀ * X + ridgePenaltyMatrix d lam

lemma ridgeGramMatrix_def {N d : ℕ} (X : Matrix (Fin N) (Fin (d + 1)) ℝ) (lam : ℝ) :
    ridgeGramMatrix X lam = Xᵀ * X + ridgePenaltyMatrix d lam := by
  unfold ridgeGramMatrix; rfl

/-- Penalized ridge least-squares objective `‖X w - y‖₂² + wᵀ Λ w` (Section 6.1). -/
noncomputable def ridgeObjective {N d : ℕ} (X : Matrix (Fin N) (Fin (d + 1)) ℝ)
    (y : Fin N → ℝ) (lam : ℝ) (w : Fin (d + 1) → ℝ) : ℝ :=
  (∑ i : Fin N, ((X *ᵥ w) i - y i) ^ 2) + star w ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ w)

lemma ridgeObjective_def {N d : ℕ} (X : Matrix (Fin N) (Fin (d + 1)) ℝ)
    (y : Fin N → ℝ) (lam : ℝ) (w : Fin (d + 1) → ℝ) :
    ridgeObjective X y lam w =
      (∑ i : Fin N, ((X *ᵥ w) i - y i) ^ 2) + star w ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ w) := by
  unfold ridgeObjective; rfl

private lemma dotProduct_transpose_mul_self_mulVec {N d : ℕ}
    (X : Matrix (Fin N) (Fin (d + 1)) ℝ) (w : Fin (d + 1) → ℝ) :
    w ⬝ᵥ ((Xᵀ * X) *ᵥ w) = ∑ i : Fin N, ((X *ᵥ w) i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

private lemma dotProduct_ridgePenaltyMatrix_mulVec {d : ℕ} (lam : ℝ) (w : Fin (d + 1) → ℝ) :
    w ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ w) =
      ∑ j : Fin (d + 1), (if j = 0 then 0 else lam) * (w j) ^ 2 := by
  simp only [ridgePenaltyMatrix_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_ridgeGramMatrix_nonneg {N d : ℕ}
    (X : Matrix (Fin N) (Fin (d + 1)) ℝ) {lam : ℝ} (hLam : 0 ≤ lam) (w : Fin (d + 1) → ℝ) :
    0 ≤ w ⬝ᵥ (ridgeGramMatrix X lam *ᵥ w) := by
  rw [ridgeGramMatrix_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_transpose_mul_self_mulVec, dotProduct_ridgePenaltyMatrix_mulVec]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _))
  split_ifs <;> linarith

/-- With positive regularization `λ > 0`, nonempty training set `N > 0`, and constant intercept
column `X_{i, 0} = 1`, the ridge Gram matrix `Xᵀ X + Λ` is symmetric positive definite, so the
normal equations `(Xᵀ X + Λ) w = Xᵀ y` admit a unique solution (Section 6.1). -/
theorem ridgeGramMatrix_posDef {N d : ℕ} (X : Matrix (Fin N) (Fin (d + 1)) ℝ) (lam : ℝ)
    (hLam : 0 < lam) (hN : 0 < N) (hIntercept : ∀ i : Fin N, X i 0 = 1) :
    (ridgeGramMatrix X lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [ridgeGramMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_add]
    have hGram : (Xᵀ * X)ᴴ = Xᵀ * X := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
    have hPen : (ridgePenaltyMatrix d lam)ᴴ = ridgePenaltyMatrix d lam := by
      rw [ridgePenaltyMatrix_def]
      exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
    rw [hGram, hPen]
  · intro w hw; simp only [star_trivial]
    by_contra hNotPos; push Not at hNotPos
    have hZero : w ⬝ᵥ (ridgeGramMatrix X lam *ᵥ w) = 0 :=
      le_antisymm hNotPos (dotProduct_ridgeGramMatrix_nonneg X (le_of_lt hLam) w)
    rw [ridgeGramMatrix_def, Matrix.add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_self_mulVec, dotProduct_ridgePenaltyMatrix_mulVec] at hZero
    have hPenNonneg : ∀ j : Fin (d + 1), 0 ≤ (if j = 0 then 0 else lam) * (w j) ^ 2 := by
      intro j; refine mul_nonneg ?_ (sq_nonneg _); split_ifs <;> linarith
    have hPenSumNonneg : 0 ≤ ∑ j : Fin (d + 1), (if j = 0 then 0 else lam) * (w j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ hPenNonneg j
    have hDataSumNonneg : 0 ≤ ∑ i : Fin N, ((X *ᵥ w) i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hDataZero : ∑ i : Fin N, ((X *ᵥ w) i) ^ 2 = 0 := by linarith
    have hPenZero : ∑ j : Fin (d + 1), (if j = 0 then 0 else lam) * (w j) ^ 2 = 0 := by linarith
    have hwTail : ∀ j : Fin (d + 1), j ≠ 0 → w j = 0 := by
      intro j hj
      have hjTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hPenNonneg j)).mp
        hPenZero j (Finset.mem_univ j)
      simp only [hj, ↓reduceIte, mul_eq_zero, sq_eq_zero_iff] at hjTerm
      rcases hjTerm with h0 | h0 <;> linarith
    let i0 : Fin N := ⟨0, hN⟩
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp
      hDataZero i0 (Finset.mem_univ i0)
    rw [sq_eq_zero_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      hIntercept i0, one_mul] at hi0
    have hTail : ∑ j : Fin d, X i0 j.succ * w j.succ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hwTail j.succ (Fin.succ_ne_zero j), mul_zero]
    rw [hTail, add_zero] at hi0
    apply hw; ext j; by_cases hj : j = 0
    · subst hj; exact hi0
    · exact hwTail j hj

/-- Exact quadratic expansion of `ridgeObjective` around any reference vector `wStar`. -/
theorem ridgeObjective_sub_eq {N d : ℕ} (X : Matrix (Fin N) (Fin (d + 1)) ℝ)
    (y : Fin N → ℝ) (lam : ℝ) (w wStar : Fin (d + 1) → ℝ) :
    ridgeObjective X y lam w - ridgeObjective X y lam wStar =
      (w - wStar) ⬝ᵥ (ridgeGramMatrix X lam *ᵥ (w - wStar)) +
        2 * ((w - wStar) ⬝ᵥ ((ridgeGramMatrix X lam *ᵥ wStar) - (Xᵀ *ᵥ y))) := by
  set δ : Fin (d + 1) → ℝ := w - wStar
  have hw : w = wStar + δ := by simp [δ]
  rw [ridgeObjective_def, ridgeObjective_def, hw]
  simp only [star_trivial]
  have hData :
      (∑ i : Fin N, ((X *ᵥ (wStar + δ)) i - y i) ^ 2) -
        ∑ i : Fin N, ((X *ᵥ wStar) i - y i) ^ 2 =
      δ ⬝ᵥ ((Xᵀ * X) *ᵥ δ) + 2 * (δ ⬝ᵥ ((Xᵀ * X) *ᵥ wStar - Xᵀ *ᵥ y)) := by
    rw [← Finset.sum_sub_distrib, dotProduct_transpose_mul_self_mulVec]
    have hLin : δ ⬝ᵥ ((Xᵀ * X) *ᵥ wStar - Xᵀ *ᵥ y) =
        ∑ i : Fin N, (X *ᵥ δ) i * ((X *ᵥ wStar) i - y i) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      simp only [dotProduct, Pi.sub_apply]
    rw [hLin, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.mulVec_add, Pi.add_apply]; ring
  have hPen :
      (wStar + δ) ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ (wStar + δ)) -
        wStar ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ wStar) =
      δ ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ δ) +
        2 * (δ ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ wStar)) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have hSymm : wStar ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ δ) =
        δ ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ wStar) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ridgePenaltyMatrix_def,
        Matrix.diagonal_transpose, dotProduct_comm]
    linarith
  rw [ridgeGramMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.add_mulVec]
  have hCross : δ ⬝ᵥ ((Xᵀ * X) *ᵥ wStar + ridgePenaltyMatrix d lam *ᵥ wStar - Xᵀ *ᵥ y) =
      δ ⬝ᵥ ((Xᵀ * X) *ᵥ wStar - Xᵀ *ᵥ y) + δ ⬝ᵥ (ridgePenaltyMatrix d lam *ᵥ wStar) := by
    have hRearrange : (Xᵀ * X) *ᵥ wStar + ridgePenaltyMatrix d lam *ᵥ wStar - Xᵀ *ᵥ y =
        ((Xᵀ * X) *ᵥ wStar - Xᵀ *ᵥ y) + ridgePenaltyMatrix d lam *ᵥ wStar := by ext j; simp; ring
    rw [hRearrange, dotProduct_add]
  linarith

/-- Any solution `wStar` to the ridge normal equations `(Xᵀ X + Λ) wStar = Xᵀ y` globally
minimizes `ridgeObjective X y lam` whenever `0 ≤ lam` (Section 6.1). -/
theorem ridge_normal_equations_minimizer {N d : ℕ} (X : Matrix (Fin N) (Fin (d + 1)) ℝ)
    (y : Fin N → ℝ) (lam : ℝ) (hLam : 0 ≤ lam) (wStar : Fin (d + 1) → ℝ)
    (hNormal : (ridgeGramMatrix X lam) *ᵥ wStar = Xᵀ *ᵥ y) (w : Fin (d + 1) → ℝ) :
    ridgeObjective X y lam wStar ≤ ridgeObjective X y lam w := by
  have hSub := ridgeObjective_sub_eq X y lam w wStar
  rw [hNormal, sub_self, dotProduct_zero, mul_zero, add_zero] at hSub
  have hQuad := dotProduct_ridgeGramMatrix_nonneg X hLam (w - wStar)
  linarith

/-- Signed surrogate score margin `Δ_θ(s) = V̂_θ(s, 1) - V̂_θ(s, 0)` (Section 6.2). -/
noncomputable def scoreMargin {State : Type*} (scoreAct1 scoreAct0 : State → ℝ) (s : State) : ℝ :=
  scoreAct1 s - scoreAct0 s

lemma scoreMargin_def {State : Type*} (scoreAct1 scoreAct0 : State → ℝ) (s : State) :
    scoreMargin scoreAct1 scoreAct0 s = scoreAct1 s - scoreAct0 s := by
  unfold scoreMargin; rfl

/-- Feasibility-guarded deterministic surrogate policy `π^S_θ` (Section 6.1): accepts iff
`Δ_θ(s) > 0` and the copied-fleet operational feasibility probe returns `ok`. -/
noncomputable def surrogateDetPolicy {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (scoreAct1 scoreAct0 : SystemState Market K → ℝ) :
    DetPolicy Market K :=
  fun s ↦ decide (0 < scoreMargin scoreAct1 scoreAct0 s) &&
    (feasibilityMap params s.fleet s.load).ok

lemma surrogateDetPolicy_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (scoreAct1 scoreAct0 : SystemState Market K → ℝ) :
    surrogateDetPolicy params scoreAct1 scoreAct0 =
      fun s ↦ decide (0 < scoreMargin scoreAct1 scoreAct0 s) &&
        (feasibilityMap params s.fleet s.load).ok := by
  unfold surrogateDetPolicy; rfl

lemma surrogateDetPolicy_eq_true_iff {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (scoreAct1 scoreAct0 : SystemState Market K → ℝ)
    (s : SystemState Market K) :
    surrogateDetPolicy params scoreAct1 scoreAct0 s = true ↔
      0 < scoreMargin scoreAct1 scoreAct0 s ∧
        (feasibilityMap params s.fleet s.load).ok = true := by
  simp [surrogateDetPolicy_def]

/-- The feasibility guard ensures `π^S_θ` is invariant under `feasibilityAwarePolicy`, so it
incurs zero L1 service-failure penalties (Sections 4.1 and 6.1). -/
theorem surrogateDetPolicy_toPolicy_feasibilityAware {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (scoreAct1 scoreAct0 : SystemState Market K → ℝ) :
    feasibilityAwarePolicy params (surrogateDetPolicy params scoreAct1 scoreAct0).toPolicy =
      (surrogateDetPolicy params scoreAct1 scoreAct0).toPolicy := by
  ext s
  simp only [feasibilityAwarePolicy_acceptProb, DetPolicy.toPolicy_acceptProb,
    surrogateDetPolicy_def, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hOk : (feasibilityMap params s.fleet s.load).ok = true <;> simp [hOk]

/-! ### Section 6.2: Parametric Surrogate–Rollout Cascade (`Eqs. (9)–(10)`) -/

/-- Count `n_o(s) = |{k : ℓ^(k)_t = o(s), τ^(k)_t ≤ t}|` of trucks in the candidate load's
origin market immediately available at decision time `t` (Eq. (9)). -/
noncomputable def originAvailCount {Market : Type*} [DecidableEq Market] {K : ℕ}
    (s : SystemState Market K) : ℕ :=
  (Finset.univ.filter (fun k : Fin K ↦
    (s.fleet k).market = s.load.origin ∧ (s.fleet k).availTime ≤ s.time)).card

lemma originAvailCount_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (s : SystemState Market K) :
    originAvailCount s =
      (Finset.univ.filter (fun k : Fin K ↦
        (s.fleet k).market = s.load.origin ∧ (s.fleet k).availTime ≤ s.time)).card := by
  unfold originAvailCount; rfl

/-- The immediately available origin truck count `n_o(s)` never exceeds the fleet size `K`. -/
theorem originAvailCount_le_fleetSize {Market : Type*} [DecidableEq Market] {K : ℕ}
    (s : SystemState Market K) :
    originAvailCount s ≤ K := by
  rw [originAvailCount_def]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Cascade escalation condition `E(s; β, κ) = 1{|Δ_θ(s)| ≤ β} ∨ 1{n_o(s) ≤ κ}` (Eq. (10)). -/
def cascadeEscalates {State : Type*} (margin : State → ℝ) (availCount : State → ℕ)
    (beta : ℝ) (kappa : ℤ) (s : State) : Prop :=
  |margin s| ≤ beta ∨ (availCount s : ℤ) ≤ kappa

lemma cascadeEscalates_def {State : Type*} (margin : State → ℝ) (availCount : State → ℕ)
    (beta : ℝ) (kappa : ℤ) (s : State) :
    cascadeEscalates margin availCount beta kappa s =
      (|margin s| ≤ beta ∨ (availCount s : ℤ) ≤ kappa) := by
  unfold cascadeEscalates; rfl

lemma cascadeEscalates_mono_beta {State : Type*} (margin : State → ℝ) (availCount : State → ℕ)
    {beta₁ beta₂ : ℝ} (hBeta : beta₁ ≤ beta₂) (kappa : ℤ) (s : State)
    (h : cascadeEscalates margin availCount beta₁ kappa s) :
    cascadeEscalates margin availCount beta₂ kappa s := by
  rw [cascadeEscalates_def] at h ⊢
  exact h.elim (fun hM ↦ Or.inl (le_trans hM hBeta)) Or.inr

lemma cascadeEscalates_mono_kappa {State : Type*} (margin : State → ℝ) (availCount : State → ℕ)
    (beta : ℝ) {kappa₁ kappa₂ : ℤ} (hKappa : kappa₁ ≤ kappa₂) (s : State)
    (h : cascadeEscalates margin availCount beta kappa₁ s) :
    cascadeEscalates margin availCount beta kappa₂ s := by
  rw [cascadeEscalates_def] at h ⊢
  exact h.elim Or.inl (fun hK ↦ Or.inr (le_trans hK hKappa))

private lemma measurableSet_cascadeEscalates {State : Type*} [MeasurableSpace State]
    {margin : State → ℝ} {availCount : State → ℕ}
    (hMargin : Measurable margin) (hAvail : Measurable availCount)
    (beta : ℝ) (kappa : ℤ) :
    MeasurableSet {s : State | cascadeEscalates margin availCount beta kappa s} := by
  have hSet : {s : State | cascadeEscalates margin availCount beta kappa s} =
      {s : State | |margin s| ≤ beta} ∪ {s : State | (availCount s : ℤ) ≤ kappa} := by
    ext s; simp [cascadeEscalates_def]
  rw [hSet]
  exact MeasurableSet.union (hMargin.norm measurableSet_Iic)
    (((measurable_from_nat (α := ℤ)).comp hAvail) measurableSet_Iic)

/-- Parametric surrogate–rollout cascade policy `π^{β, κ}_θ` (Section 6.2): queries the
rollout teacher `π^R` whenever `E(s; β, κ)` holds, and otherwise acts via `π^S_θ`. -/
noncomputable def cascadePolicy {State Action : Type*} (margin : State → ℝ)
    (availCount : State → ℕ) (piRollout piSurrogate : State → Action)
    (beta : ℝ) (kappa : ℤ) (s : State) : Action := by
  classical
  exact if cascadeEscalates margin availCount beta kappa s then piRollout s else piSurrogate s

lemma cascadePolicy_def {State Action : Type*} (margin : State → ℝ)
    (availCount : State → ℕ) (piRollout piSurrogate : State → Action)
    (beta : ℝ) (kappa : ℤ) (s : State) :
    cascadePolicy margin availCount piRollout piSurrogate beta kappa s = by
      classical
      exact if cascadeEscalates margin availCount beta kappa s then
        piRollout s else piSurrogate s := by
  unfold cascadePolicy; rfl

lemma cascadePolicy_of_escalates {State Action : Type*} (margin : State → ℝ)
    (availCount : State → ℕ) (piRollout piSurrogate : State → Action)
    (beta : ℝ) (kappa : ℤ) {s : State}
    (hEsc : cascadeEscalates margin availCount beta kappa s) :
    cascadePolicy margin availCount piRollout piSurrogate beta kappa s = piRollout s := by
  classical
  simp [cascadePolicy_def, hEsc]

lemma cascadePolicy_of_not_escalates {State Action : Type*} (margin : State → ℝ)
    (availCount : State → ℕ) (piRollout piSurrogate : State → Action)
    (beta : ℝ) (kappa : ℤ) {s : State}
    (hNotEsc : ¬ cascadeEscalates margin availCount beta kappa s) :
    cascadePolicy margin availCount piRollout piSurrogate beta kappa s = piSurrogate s := by
  classical
  simp [cascadePolicy_def, hNotEsc]

/-- Cascade rollout-call share `φ(β, κ) = ℙ(E(s; β, κ) = 1)` (Proposition 4). -/
noncomputable def rolloutShare {State : Type*} [MeasurableSpace State] (μ : Measure State)
    (margin : State → ℝ) (availCount : State → ℕ) (beta : ℝ) (kappa : ℤ) : ℝ :=
  μ.real {s : State | cascadeEscalates margin availCount beta kappa s}

lemma rolloutShare_def {State : Type*} [MeasurableSpace State] (μ : Measure State)
    (margin : State → ℝ) (availCount : State → ℕ) (beta : ℝ) (kappa : ℤ) :
    rolloutShare μ margin availCount beta kappa =
      μ.real {s : State | cascadeEscalates margin availCount beta kappa s} := by
  unfold rolloutShare; rfl

lemma rolloutShare_nonneg {State : Type*} [MeasurableSpace State] (μ : Measure State)
    (margin : State → ℝ) (availCount : State → ℕ) (beta : ℝ) (kappa : ℤ) :
    0 ≤ rolloutShare μ margin availCount beta kappa := by
  rw [rolloutShare_def]; exact ENNReal.toReal_nonneg

lemma rolloutShare_le_one {State : Type*} [MeasurableSpace State] (μ : Measure State)
    [IsProbabilityMeasure μ] (margin : State → ℝ) (availCount : State → ℕ)
    (beta : ℝ) (kappa : ℤ) :
    rolloutShare μ margin availCount beta kappa ≤ 1 := by
  rw [rolloutShare_def, Measure.real]
  calc (μ {s : State | cascadeEscalates margin availCount beta kappa s}).toReal
    _ ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by simp

/-- Expected per-decision latency `L(β, κ) = (1 - φ) L_S + φ L_R` (Proposition 4(d)). -/
noncomputable def expectedLatency (L_S L_R phi : ℝ) : ℝ :=
  (1 - phi) * L_S + phi * L_R

lemma expectedLatency_def (L_S L_R phi : ℝ) :
    expectedLatency L_S L_R phi = (1 - phi) * L_S + phi * L_R := by
  unfold expectedLatency; rfl

/-! ### Section 6.2: Cascade Limit Behaviour (Proposition 4) -/

/-- Proposition 4(a), rollout share: with the scarcity trigger disabled (`κ = -1`), `β = 0`, and
`ℙ(Δ_θ(s) = 0) = 0`, the rollout-call share `φ(0, -1)` vanishes. -/
theorem rolloutShare_zero_neg_one_eq_zero {State : Type*} [MeasurableSpace State]
    (μ : Measure State) (margin : State → ℝ) (availCount : State → ℕ)
    (hNoAtom : μ {s : State | margin s = 0} = 0) :
    rolloutShare μ margin availCount 0 (-1) = 0 := by
  have hSet : {s : State | cascadeEscalates margin availCount 0 (-1) s} =
      {s : State | margin s = 0} := by
    ext s
    have hNonneg : (0 : ℤ) ≤ (availCount s : ℤ) := Int.natCast_nonneg _
    have hNotLe : ¬ ((availCount s : ℤ) ≤ -1) := by omega
    simp [cascadeEscalates_def, hNotLe]
  rw [rolloutShare_def, hSet, Measure.real, hNoAtom, ENNReal.toReal_zero]

/-- Proposition 4(a), almost-sure reduction: with `κ = -1`, `β = 0`, and `ℙ(Δ_θ(s) = 0) = 0`,
`π^{0, -1}_θ = π^S_θ` `μ`-almost everywhere. -/
theorem cascade_eq_surrogate_ae_of_no_atom_zero {State Action : Type*} [MeasurableSpace State]
    (μ : Measure State) (margin : State → ℝ) (availCount : State → ℕ)
    (piRollout piSurrogate : State → Action)
    (hNoAtom : μ {s : State | margin s = 0} = 0) :
    ∀ᵐ s ∂μ,
      cascadePolicy margin availCount piRollout piSurrogate 0 (-1) s = piSurrogate s := by
  rw [ae_iff]
  have hSub : {s : State |
      ¬ cascadePolicy margin availCount piRollout piSurrogate 0 (-1) s = piSurrogate s} ⊆
      {s : State | margin s = 0} := by
    intro s hs; simp only [Set.mem_ofPred_eq] at hs ⊢; by_contra hNe
    apply hs; apply cascadePolicy_of_not_escalates
    have hNonneg : (0 : ℤ) ≤ (availCount s : ℤ) := Int.natCast_nonneg _
    have hNotLe : ¬ ((availCount s : ℤ) ≤ -1) := by omega
    simp [cascadeEscalates_def, hNe, hNotLe]
  exact measure_mono_null hSub hNoAtom

/-- Proposition 4(a), scarcity non-reduction witness: even when `ℙ(Δ_θ(s) = 0) = 0` and `β = 0`,
activating the scarcity trigger at `κ = 0` yields positive rollout-call share `φ(0, 0) > 0`
and `π^{0, 0}_θ ≠ π^S_θ` whenever empty origin markets occur with positive probability. -/
theorem exists_scarcity_trigger_non_null :
    ∃ (μ : Measure (Fin 2)) (margin : Fin 2 → ℝ) (availCount : Fin 2 → ℕ)
      (piRollout piSurrogate : Fin 2 → Bool),
      IsProbabilityMeasure μ ∧
      μ {s : Fin 2 | margin s = 0} = 0 ∧
      rolloutShare μ margin availCount 0 0 = 1 / 2 ∧
      0 < rolloutShare μ margin availCount 0 0 ∧
      cascadePolicy margin availCount piRollout piSurrogate 0 0 ≠ piSurrogate := by
  let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  let margin : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else -1
  let availCount : Fin 2 → ℕ := fun s ↦ if s = 0 then 0 else 2
  let piRollout : Fin 2 → Bool := fun _ ↦ true
  let piSurrogate : Fin 2 → Bool := fun _ ↦ false
  have hProb : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hNoAtom : μ {s : Fin 2 | margin s = 0} = 0 := by
    have hEmpty : {s : Fin 2 | margin s = 0} = ∅ := by ext s; fin_cases s <;> simp [margin]
    rw [hEmpty, measure_empty]
  have hEscSet : {s : Fin 2 | cascadeEscalates margin availCount 0 0 s} = ({0} : Set (Fin 2)) := by
    ext s; fin_cases s <;> simp [cascadeEscalates_def, margin, availCount]
  have hShare : rolloutShare μ margin availCount 0 0 = 1 / 2 := by
    rw [rolloutShare_def, hEscSet, Measure.real]
    have hMeas : μ ({0} : Set (Fin 2)) = 1 / 2 := by simp [μ]
    rw [hMeas]; norm_num
  have hNe : cascadePolicy margin availCount piRollout piSurrogate 0 0 ≠ piSurrogate := by
    intro hEq; have h0 := congrFun hEq 0
    have hEsc0 : cascadeEscalates margin availCount 0 0 0 := by
      simp [cascadeEscalates_def, availCount]
    rw [cascadePolicy_of_escalates margin availCount piRollout piSurrogate 0 0 hEsc0] at h0
    simp [piRollout, piSurrogate] at h0
  exact ⟨μ, margin, availCount, piRollout, piSurrogate, hProb, hNoAtom, hShare, by linarith, hNe⟩

/-- Proposition 4(b), pointwise eventual stabilization: for every state `s` and threshold `κ`,
`π^{β, κ}_θ(s) = π^R(s)` for all sufficiently large `β` (specifically `β ≥ |Δ_θ(s)|`). -/
theorem cascade_eventually_eq_rollout {State Action : Type*} (margin : State → ℝ)
    (availCount : State → ℕ) (piRollout piSurrogate : State → Action)
    (kappa : ℤ) (s : State) :
    ∀ᶠ beta in atTop,
      cascadePolicy margin availCount piRollout piSurrogate beta kappa s = piRollout s := by
  filter_upwards [eventually_ge_atTop |margin s|] with beta hBeta
  exact cascadePolicy_of_escalates margin availCount piRollout piSurrogate beta kappa (Or.inl hBeta)

/-- Proposition 4(b), pointwise limit as `β → ∞`: for every state `s` and threshold `κ`,
`lim_{β → ∞} π^{β, κ}_θ(s) = π^R(s)`. -/
theorem tendsto_cascadePolicy_atTop {State Action : Type*} [TopologicalSpace Action]
    (margin : State → ℝ) (availCount : State → ℕ)
    (piRollout piSurrogate : State → Action) (kappa : ℤ) (s : State) :
    Tendsto (fun beta ↦ cascadePolicy margin availCount piRollout piSurrogate beta kappa s)
      atTop (nhds (piRollout s)) :=
  tendsto_const_nhds.congr'
    (EventuallyEq.symm
      (cascade_eventually_eq_rollout margin availCount piRollout piSurrogate kappa s))

/-- Proposition 4(b), scarcity saturation: whenever `κ ≥ K` (at least the fleet size `K`),
`n_o(s) ≤ K ≤ κ` holds in every state `s`, so `π^{β, κ}_θ = π^R` identically. -/
theorem cascade_eq_rollout_of_ge_fleetSize {Market Action : Type*} [DecidableEq Market] {K : ℕ}
    (margin : SystemState Market K → ℝ)
    (piRollout piSurrogate : SystemState Market K → Action)
    (beta : ℝ) {kappa : ℤ} (hKappa : (K : ℤ) ≤ kappa) :
    cascadePolicy margin originAvailCount piRollout piSurrogate beta kappa = piRollout := by
  ext s; apply cascadePolicy_of_escalates; right
  exact le_trans (Int.ofNat_le.mpr (originAvailCount_le_fleetSize s)) hKappa

/-- Proposition 4(c), monotonicity in `β`: for fixed `κ`, `β ↦ φ(β, κ)` is non-decreasing. -/
theorem rolloutShare_monotone_beta {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    (margin : State → ℝ) (availCount : State → ℕ) (kappa : ℤ) :
    Monotone (fun beta ↦ rolloutShare μ margin availCount beta kappa) := by
  intro beta₁ beta₂ hBeta; dsimp only; rw [rolloutShare_def, rolloutShare_def]
  exact measureReal_mono (fun s hs ↦ cascadeEscalates_mono_beta margin availCount hBeta kappa s hs)

/-- Proposition 4(c), monotonicity in `κ`: for fixed `β`, `κ ↦ φ(β, κ)` is non-decreasing. -/
theorem rolloutShare_monotone_kappa {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    (margin : State → ℝ) (availCount : State → ℕ) (beta : ℝ) :
    Monotone (fun kappa ↦ rolloutShare μ margin availCount beta kappa) := by
  intro kappa₁ kappa₂ hKappa; dsimp only; rw [rolloutShare_def, rolloutShare_def]
  exact measureReal_mono
    (fun s hs ↦ cascadeEscalates_mono_kappa margin availCount beta hKappa s hs)

private lemma tendsto_rolloutShare_add_one_div {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    {margin : State → ℝ} {availCount : State → ℕ}
    (hMargin : Measurable margin) (hAvail : Measurable availCount)
    (beta₀ : ℝ) (kappa : ℤ) :
    Tendsto (fun n : ℕ ↦ rolloutShare μ margin availCount (beta₀ + 1 / (n + 1 : ℝ)) kappa)
      atTop (nhds (rolloutShare μ margin availCount beta₀ kappa)) := by
  let E : ℕ → Set State := fun n ↦
    {s : State | cascadeEscalates margin availCount (beta₀ + 1 / (n + 1 : ℝ)) kappa s}
  let E₀ : Set State := {s : State | cascadeEscalates margin availCount beta₀ kappa s}
  have hAnti : Antitone E := by
    intro m n hmn s hs; apply cascadeEscalates_mono_beta margin availCount _ kappa s hs
    have hDiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1)
    linarith
  have hInter : (⋂ n : ℕ, E n) = E₀ := by
    ext s; simp only [Set.mem_iInter, E, E₀, Set.mem_ofPred_eq, cascadeEscalates_def]
    refine ⟨fun hAll ↦ ?_, fun h0 n ↦ ?_⟩
    · by_cases hK : (availCount s : ℤ) ≤ kappa
      · exact Or.inr hK
      · left; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        rcases hAll n with hM | hK'
        · linarith
        · exact False.elim (hK hK')
    · have hNonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rcases h0 with hM | hK
      · exact Or.inl (by linarith)
      · exact Or.inr hK
  have hMeas : ∀ n : ℕ, NullMeasurableSet (E n) μ := fun n ↦
    (measurableSet_cascadeEscalates hMargin hAvail
      (beta₀ + 1 / (n + 1 : ℝ)) kappa).nullMeasurableSet
  have hTendsto :=
    MeasureTheory.tendsto_measure_iInter_atTop hMeas hAnti ⟨0, measure_ne_top μ (E 0)⟩
  rw [hInter] at hTendsto
  simpa only [rolloutShare_def, Measure.real, Function.comp_def, E, E₀] using
    (ENNReal.tendsto_toReal (measure_ne_top μ E₀)).comp hTendsto

/-- Proposition 4(c), right-continuity in `β`: for fixed `κ`, `β ↦ φ(β, κ)` is
right-continuous at every `β₀ ∈ ℝ`. -/
theorem rolloutShare_continuousWithinAt_Ici {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    {margin : State → ℝ} {availCount : State → ℕ}
    (hMargin : Measurable margin) (hAvail : Measurable availCount)
    (beta₀ : ℝ) (kappa : ℤ) :
    ContinuousWithinAt (fun beta ↦ rolloutShare μ margin availCount beta kappa)
      (Set.Ici beta₀) beta₀ := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_rolloutShare_add_one_div μ hMargin hAvail beta₀ kappa) ε hε
  have hN0 := hN N le_rfl
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  refine ⟨δ, by positivity, fun beta hBetaMem hDist ↦ ?_⟩
  rw [Set.mem_Ici] at hBetaMem
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hBetaMem)] at hDist
  have hMono := rolloutShare_monotone_beta μ margin availCount kappa
  have hLow := hMono hBetaMem
  have hHigh := hMono (show beta ≤ beta₀ + 1 / ((N : ℝ) + 1) by dsimp [δ] at hDist; linarith)
  rw [Real.dist_eq] at hN0 ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hLow)]
  rw [abs_of_nonneg (sub_nonneg.mpr (le_trans hLow hHigh))] at hN0
  linarith

private lemma tendsto_rolloutShare_sub_one_div {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    {margin : State → ℝ} {availCount : State → ℕ}
    (hMargin : Measurable margin) (hAvail : Measurable availCount)
    (beta₀ : ℝ) (kappa : ℤ)
    (hNoAtom : μ {s : State | |margin s| = beta₀} = 0) :
    Tendsto (fun n : ℕ ↦ rolloutShare μ margin availCount (beta₀ - 1 / (n + 1 : ℝ)) kappa)
      atTop (nhds (rolloutShare μ margin availCount beta₀ kappa)) := by
  let F : ℕ → Set State := fun n ↦
    {s : State | cascadeEscalates margin availCount (beta₀ - 1 / (n + 1 : ℝ)) kappa s}
  let F₀ : Set State := {s : State | |margin s| < beta₀ ∨ (availCount s : ℤ) ≤ kappa}
  let E₀ : Set State := {s : State | cascadeEscalates margin availCount beta₀ kappa s}
  have hMono : Monotone F := by
    intro m n hmn s hs; apply cascadeEscalates_mono_beta margin availCount _ kappa s hs
    have hDiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1)
    linarith
  have hUnion : (⋃ n : ℕ, F n) = F₀ := by
    ext s; simp only [Set.mem_iUnion, F, F₀, Set.mem_ofPred_eq, cascadeEscalates_def]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hM | hK⟩
      · have hPos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact Or.inl (by linarith)
      · exact Or.inr hK
    · rintro (hLt | hK)
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hLt)
        exact ⟨n, Or.inl (by linarith)⟩
      · exact ⟨0, Or.inr hK⟩
  have hTendsto := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hMono
  rw [hUnion] at hTendsto
  have hMeasF₀ : NullMeasurableSet F₀ μ := by
    have hEq : F₀ =
        {s : State | |margin s| < beta₀} ∪ {s : State | (availCount s : ℤ) ≤ kappa} := by
      ext s; simp [F₀]
    rw [hEq]
    exact (MeasurableSet.union (hMargin.norm measurableSet_Iio)
      (((measurable_from_nat (α := ℤ)).comp hAvail) measurableSet_Iic)).nullMeasurableSet
  have hSub : F₀ ⊆ E₀ := fun s hs ↦ hs.elim (fun h ↦ Or.inl (le_of_lt h)) Or.inr
  have hDiffSub : E₀ \ F₀ ⊆ {s : State | |margin s| = beta₀} := by
    intro s ⟨hE, hNotF⟩; simp only [F₀, Set.mem_ofPred_eq, not_or, not_lt] at hNotF
    rcases hE with hLe | hK
    · exact le_antisymm hLe hNotF.1
    · exact False.elim (hNotF.2 hK)
  have hMeasEq : μ F₀ = μ E₀ := by
    refine le_antisymm (measure_mono hSub) ?_
    calc μ E₀ ≤ μ (F₀ ∪ (E₀ \ F₀)) :=
          measure_mono (fun s hs ↦ by by_cases h : s ∈ F₀ <;> simp [h, hs])
      _ ≤ μ F₀ + μ (E₀ \ F₀) := measure_union_le _ _
      _ = μ F₀ := by rw [measure_mono_null hDiffSub hNoAtom, add_zero]
  rw [hMeasEq] at hTendsto
  simpa only [rolloutShare_def, Measure.real, Function.comp_def, F, E₀] using
    (ENNReal.tendsto_toReal (measure_ne_top μ E₀)).comp hTendsto

/-- Proposition 4(c), continuity at non-atoms: `β ↦ φ(β, κ)` is continuous at every `β₀ ∈ ℝ`
such that `ℙ(|Δ_θ(s)| = β₀) = 0`. -/
theorem rolloutShare_continuousAt_of_no_atom {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    {margin : State → ℝ} {availCount : State → ℕ}
    (hMargin : Measurable margin) (hAvail : Measurable availCount)
    (beta₀ : ℝ) (kappa : ℤ)
    (hNoAtom : μ {s : State | |margin s| = beta₀} = 0) :
    ContinuousAt (fun beta ↦ rolloutShare μ margin availCount beta kappa) beta₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (tendsto_rolloutShare_add_one_div μ hMargin hAvail beta₀ kappa) ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_rolloutShare_sub_one_div μ hMargin hAvail beta₀ kappa hNoAtom) ε hε
  have hR0 := hN₁ N₁ le_rfl
  have hL0 := hN₂ N₂ le_rfl
  let δ₁ : ℝ := 1 / ((N₁ : ℝ) + 1)
  let δ₂ : ℝ := 1 / ((N₂ : ℝ) + 1)
  refine ⟨min δ₁ δ₂, lt_min (by positivity) (by positivity), fun beta hDist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hDist
  have hLt₁ : beta - beta₀ < δ₁ := lt_of_lt_of_le hDist.2 (min_le_left _ _)
  have hLt₂ : -δ₂ < beta - beta₀ := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hDist.1
  have hMono := rolloutShare_monotone_beta μ margin availCount kappa
  have hLowVal :=
    hMono (show beta₀ - 1 / ((N₂ : ℝ) + 1) ≤ beta by dsimp [δ₂] at hLt₂; linarith)
  have hHighVal :=
    hMono (show beta ≤ beta₀ + 1 / ((N₁ : ℝ) + 1) by dsimp [δ₁] at hLt₁; linarith)
  have hLe₁ :=
    hMono (le_add_of_nonneg_right (a := beta₀) (by positivity : (0 : ℝ) ≤ 1 / ((N₁ : ℝ) + 1)))
  have hLe₂ := hMono (sub_le_self beta₀ (by positivity : (0 : ℝ) ≤ 1 / ((N₂ : ℝ) + 1)))
  rw [Real.dist_eq] at hR0 hL0 ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hLe₁)] at hR0
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hLe₂)] at hL0
  rw [abs_lt]; constructor <;> linarith

/-- Proposition 4(d), latency monotonicity in `β`: when `L_S ≤ L_R`, expected decision latency
`β ↦ L(β, κ)` is non-decreasing. -/
theorem expectedLatency_monotone_beta {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    (margin : State → ℝ) (availCount : State → ℕ)
    {L_S L_R : ℝ} (hLat : L_S ≤ L_R) (kappa : ℤ) :
    Monotone
      (fun beta ↦ expectedLatency L_S L_R (rolloutShare μ margin availCount beta kappa)) := by
  intro beta₁ beta₂ hBeta; dsimp only
  have hShare := rolloutShare_monotone_beta μ margin availCount kappa hBeta
  rw [expectedLatency_def, expectedLatency_def]
  have hDiff : 0 ≤ (rolloutShare μ margin availCount beta₂ kappa -
      rolloutShare μ margin availCount beta₁ kappa) * (L_R - L_S) :=
    mul_nonneg (sub_nonneg.mpr hShare) (sub_nonneg.mpr hLat)
  linarith

/-- Proposition 4(d), latency monotonicity in `κ`: when `L_S ≤ L_R`, expected decision latency
`κ ↦ L(β, κ)` is non-decreasing. -/
theorem expectedLatency_monotone_kappa {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsFiniteMeasure μ]
    (margin : State → ℝ) (availCount : State → ℕ)
    {L_S L_R : ℝ} (hLat : L_S ≤ L_R) (beta : ℝ) :
    Monotone
      (fun kappa ↦ expectedLatency L_S L_R (rolloutShare μ margin availCount beta kappa)) := by
  intro kappa₁ kappa₂ hKappa; dsimp only
  have hShare := rolloutShare_monotone_kappa μ margin availCount beta hKappa
  rw [expectedLatency_def, expectedLatency_def]
  have hDiff : 0 ≤ (rolloutShare μ margin availCount beta kappa₂ -
      rolloutShare μ margin availCount beta kappa₁) * (L_R - L_S) :=
    mul_nonneg (sub_nonneg.mpr hShare) (sub_nonneg.mpr hLat)
  linarith

/-- Proposition 4(d), latency range bounds: on a probability space with `L_S ≤ L_R`, expected
decision latency satisfies `L_S ≤ L(β, κ) ≤ L_R`. -/
theorem expectedLatency_bounds {State : Type*} [MeasurableSpace State]
    (μ : Measure State) [IsProbabilityMeasure μ]
    (margin : State → ℝ) (availCount : State → ℕ)
    {L_S L_R : ℝ} (hLat : L_S ≤ L_R) (beta : ℝ) (kappa : ℤ) :
    L_S ≤ expectedLatency L_S L_R (rolloutShare μ margin availCount beta kappa) ∧
      expectedLatency L_S L_R (rolloutShare μ margin availCount beta kappa) ≤ L_R := by
  have h0 := rolloutShare_nonneg μ margin availCount beta kappa
  have h1 := rolloutShare_le_one μ margin availCount beta kappa
  rw [expectedLatency_def]
  have hLower : 0 ≤ rolloutShare μ margin availCount beta kappa * (L_R - L_S) :=
    mul_nonneg h0 (sub_nonneg.mpr hLat)
  have hUpper : 0 ≤ (1 - rolloutShare μ margin availCount beta kappa) * (L_R - L_S) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hLat)
  exact ⟨by linarith, by linarith⟩

end

end Papers.arxiv_2607_07343
