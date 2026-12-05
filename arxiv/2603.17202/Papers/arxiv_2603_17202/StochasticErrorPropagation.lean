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

public import Papers.arxiv_2603_17202.ErrorPropagation

import Mathlib.Probability.HasLawExists
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stochastic Closed-Loop Covariance Propagation for Distributed LQG Games

Stochastic closed-loop realization trajectory, `MemLp 2` / uncorrelatedness induction, and exact
covariance propagation theorems for eqs. (9c)–(9d) and (10a)–(10b) of Qiu et al.
(`arXiv:2603.17202v1`, `sensor_selection.tex` `eqn:prior_cov_update`/`eqn:post_cov_update`/
`eqn:joseph`, `lqgg.tex` `eqn:lqgg_initial_cond`), plus `replicated_process_noise_cov_witness`
and `exists_gaussianNoiseModel_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2603_17202

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Closed-loop LQG game trajectory and pathwise error recurrences -/

/-- Instantaneous closed-loop joint state and agents' prior/posterior estimates at step `k`. -/
@[ext] structure ClosedLoopRealizationState {N : ℕ} (G : LQGame N) where
  /-- True joint state `x_k ∈ ℝ^n`. -/
  x : PlayerBlockIdx G.stateDim → ℝ
  /-- Individual agents' prior state estimates `x̂_k^{i-} ∈ ℝ^n`. -/
  xHatPrior : Fin N → PlayerBlockIdx G.stateDim → ℝ
  /-- Individual agents' posterior state estimates `x̂_k^i ∈ ℝ^n`. -/
  xHatPost : Fin N → PlayerBlockIdx G.stateDim → ℝ

namespace LQGame

section Trajectory

variable {N : ℕ} (G : LQGame N) {Ω : Type*}
  (xHatPrior0 : Fin N → PlayerBlockIdx G.stateDim → ℝ)
  (K : Fin (G.horizon + 1) → ∀ i : Fin N,
    Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
  (x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ)
  (w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ)
  (v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ)

/-- Closed-loop stochastic LQG trajectory `G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk`
at discrete time `k ≤ G.horizon`. -/
def closedLoopTrajectory : (k : ℕ) → k ≤ G.horizon → Ω → ClosedLoopRealizationState G
  | 0, _ => fun ω ↦
      { x := x₁ ω, xHatPrior := xHatPrior0
        xHatPost := fun i ↦ G.indPostEst 0 i (xHatPrior0 i) (K 0 i)
          (G.agentObservation 0 i (x₁ ω) (playerBlock (v 0 ω) i)) }
  | k + 1, hk => fun ω ↦
      let prev := closedLoopTrajectory k (Nat.le_of_succ_le hk) ω
      let t : Fin G.horizon := ⟨k, Nat.lt_of_succ_le hk⟩
      let xNext := G.jointStep t prev.x
        (concatBlocks fun j ↦ G.agentControl t j (prev.xHatPost j)) (w t ω)
      let xHatPriorNext := fun i ↦ G.indPriorEst t (prev.xHatPost i)
      { x := xNext, xHatPrior := xHatPriorNext
        xHatPost := fun i ↦ G.indPostEst t.succ i (xHatPriorNext i) (K t.succ i)
          (G.agentObservation t.succ i xNext (playerBlock (v t.succ ω) i)) }

/-- Definitional evaluation of `closedLoopTrajectory` at `k = 0`. -/
@[simp] theorem closedLoopTrajectory_zero (hk : 0 ≤ G.horizon) (ω : Ω) :
    G.closedLoopTrajectory xHatPrior0 K x₁ w v 0 hk ω =
      { x := x₁ ω, xHatPrior := xHatPrior0
        xHatPost := fun i ↦ G.indPostEst 0 i (xHatPrior0 i) (K 0 i)
          (G.agentObservation 0 i (x₁ ω) (playerBlock (v 0 ω) i)) } := rfl

/-- Definitional step evaluation of `closedLoopTrajectory` at `k + 1`. -/
@[simp] theorem closedLoopTrajectory_succ (k : ℕ) (hk : k + 1 ≤ G.horizon) (ω : Ω) :
    G.closedLoopTrajectory xHatPrior0 K x₁ w v (k + 1) hk ω =
      let prev := G.closedLoopTrajectory xHatPrior0 K x₁ w v k (Nat.le_of_succ_le hk) ω
      let t : Fin G.horizon := ⟨k, Nat.lt_of_succ_le hk⟩
      let xNext := G.jointStep t prev.x
        (concatBlocks fun j ↦ G.agentControl t j (prev.xHatPost j)) (w t ω)
      let xHatPriorNext := fun i ↦ G.indPriorEst t (prev.xHatPost i)
      { x := xNext, xHatPrior := xHatPriorNext
        xHatPost := fun i ↦ G.indPostEst t.succ i (xHatPriorNext i) (K t.succ i)
          (G.agentObservation t.succ i xNext (playerBlock (v t.succ ω) i)) } := rfl

/-- Stacked joint prior estimation error `e_k^-` along the closed-loop trajectory. -/
def jointPriorErr (k : ℕ) (hk : k ≤ G.horizon) (ω : Ω) : Fin N × PlayerBlockIdx G.stateDim → ℝ :=
  let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω; jointError st.x st.xHatPrior
/-- Definitional expansion of `jointPriorErr`. -/
theorem jointPriorErr_def (k : ℕ) (hk : k ≤ G.horizon) (ω : Ω) :
    G.jointPriorErr xHatPrior0 K x₁ w v k hk ω =
      let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω; jointError st.x st.xHatPrior :=
  rfl

/-- Stacked joint posterior estimation error `e_k` along the closed-loop trajectory. -/
def jointPostErr (k : ℕ) (hk : k ≤ G.horizon) (ω : Ω) : Fin N × PlayerBlockIdx G.stateDim → ℝ :=
  let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω; jointError st.x st.xHatPost
/-- Definitional expansion of `jointPostErr`. -/
theorem jointPostErr_def (k : ℕ) (hk : k ≤ G.horizon) (ω : Ω) :
    G.jointPostErr xHatPrior0 K x₁ w v k hk ω =
      let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω; jointError st.x st.xHatPost :=
  rfl

/-- Agent `i`'s individual prior estimation error `e_k^{i-}` along the trajectory. -/
def indPriorErr (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N) (ω : Ω) :
    PlayerBlockIdx G.stateDim → ℝ :=
  let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω; indError st.x (st.xHatPrior i)
/-- Definitional expansion of `indPriorErr`. -/
theorem indPriorErr_def (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N) (ω : Ω) :
    G.indPriorErr xHatPrior0 K x₁ w v k hk i ω =
      let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω
      indError st.x (st.xHatPrior i) := rfl

/-- Agent `i`'s individual posterior estimation error `e_k^i` along the trajectory. -/
def indPostErr (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N) (ω : Ω) :
    PlayerBlockIdx G.stateDim → ℝ :=
  let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω; indError st.x (st.xHatPost i)
/-- Definitional expansion of `indPostErr`. -/
theorem indPostErr_def (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N) (ω : Ω) :
    G.indPostErr xHatPrior0 K x₁ w v k hk i ω =
      let st := G.closedLoopTrajectory xHatPrior0 K x₁ w v k hk ω
      indError st.x (st.xHatPost i) := rfl

/-- Extracting agent `i`'s prior error via `agentErrorSelector` recovers `indPriorErr`. -/
theorem agentErrorSelector_mulVec_jointPriorErr (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N)
    (ω : Ω) : agentErrorSelector G.stateDim i *ᵥ G.jointPriorErr xHatPrior0 K x₁ w v k hk ω =
      G.indPriorErr xHatPrior0 K x₁ w v k hk i ω := by
  rw [jointPriorErr_def, indPriorErr_def]; exact agentErrorSelector_mulVec_jointError i _ _

/-- Extracting agent `i`'s posterior error via `agentErrorSelector` recovers `indPostErr`. -/
theorem agentErrorSelector_mulVec_jointPostErr (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N)
    (ω : Ω) : agentErrorSelector G.stateDim i *ᵥ G.jointPostErr xHatPrior0 K x₁ w v k hk ω =
      G.indPostErr xHatPrior0 K x₁ w v k hk i ω := by
  rw [jointPostErr_def, indPostErr_def]; exact agentErrorSelector_mulVec_jointError i _ _

/-- Initial prior joint error equals `repNoiseVec N (x₁ ω) - fun p ↦ xHatPrior0 p.1 p.2`. -/
theorem jointPriorErr_zero (hk : 0 ≤ G.horizon) (ω : Ω) :
    G.jointPriorErr xHatPrior0 K x₁ w v 0 hk ω =
      repNoiseVec N (x₁ ω) - fun p : Fin N × PlayerBlockIdx G.stateDim ↦ xHatPrior0 p.1 p.2 := by
  ext ⟨i, r⟩
  simp [jointPriorErr_def, closedLoopTrajectory_zero, jointError_apply, indError_def,
    repNoiseVec_apply]

/-- Pathwise prior joint error update along the trajectory (eq. (9a)):
`e_{k+1}^- = (𝒜_t + ℬ_t) e_k + (1_N ⊗ I_n) w_t`. -/
theorem jointPriorErr_succ (k : ℕ) (hk : k + 1 ≤ G.horizon) (ω : Ω) :
    G.jointPriorErr xHatPrior0 K x₁ w v (k + 1) hk ω =
      (G.augA ⟨k, Nat.lt_of_succ_le hk⟩ + G.augB ⟨k, Nat.lt_of_succ_le hk⟩) *ᵥ
          G.jointPostErr xHatPrior0 K x₁ w v k (Nat.le_of_succ_le hk) ω +
        repNoiseVec N (w ⟨k, Nat.lt_of_succ_le hk⟩ ω) := by
  rw [jointPriorErr_def, jointPostErr_def, closedLoopTrajectory_succ]
  exact G.jointPriorError_update_eq ⟨k, Nat.lt_of_succ_le hk⟩ _ _ (w ⟨k, Nat.lt_of_succ_le hk⟩ ω)
    _ rfl

/-- Pathwise posterior joint error update along the trajectory (eq. (9b)):
`e_k = (I_{Nn} - 𝒦_k) e_k^- - 𝕂_k v_k`. -/
theorem jointPostErr_eq (k : ℕ) (hk : k ≤ G.horizon) (ω : Ω) :
    G.jointPostErr xHatPrior0 K x₁ w v k hk ω =
      (1 - G.augKC ⟨k, Nat.lt_succ_of_le hk⟩ (K ⟨k, Nat.lt_succ_of_le hk⟩)) *ᵥ
          G.jointPriorErr xHatPrior0 K x₁ w v k hk ω -
        G.augK ⟨k, Nat.lt_succ_of_le hk⟩ (K ⟨k, Nat.lt_succ_of_le hk⟩) *ᵥ
          v ⟨k, Nat.lt_succ_of_le hk⟩ ω := by
  cases k with
  | zero =>
    rw [jointPostErr_def, jointPriorErr_def, closedLoopTrajectory_zero]
    simpa [concatBlocks_playerBlock] using
      G.jointPostError_update_eq 0 (x₁ ω) xHatPrior0 (K 0) (fun i ↦ playerBlock (v 0 ω) i)
  | succ k =>
    rw [jointPostErr_def, jointPriorErr_def, closedLoopTrajectory_succ]
    simpa [Fin.succ, concatBlocks_playerBlock] using G.jointPostError_update_eq
      (⟨k, Nat.lt_of_succ_le hk⟩ : Fin G.horizon).succ _ _ (K (Fin.succ ⟨k, Nat.lt_of_succ_le hk⟩))
      (fun i ↦ playerBlock (v (Fin.succ ⟨k, Nat.lt_of_succ_le hk⟩) ω) i)

end Trajectory

end LQGame

/-! ### 2. Covariance and uncorrelatedness helper lemmas -/

section CovarianceHelpers

/-- Adding a deterministic constant vector preserves `vecCov`. -/
theorem vecCov_add_const_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ι → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P)
    (c : ι → ℝ) : vecCov P (fun ω ↦ X ω + c) = vecCov P X := vecCov_add_const hX c

/-- Subtracting a deterministic constant vector preserves `vecCov`. -/
theorem vecCov_sub_const_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ι → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P)
    (c : ι → ℝ) : vecCov P (fun ω ↦ X ω - c) = vecCov P X := vecCov_sub_const hX c

private lemma memLp_repNoiseVec {Ω : Type*} {N : ℕ} {d : Fin N → ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → PlayerBlockIdx d → ℝ} (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 P)
    (p : Fin N × PlayerBlockIdx d) : MemLp (fun ω ↦ repNoiseVec N (X ω) p) 2 P := hX p.2

private lemma vecCov_repNoiseVec {Ω : Type*} {N : ℕ} {d : Fin N → ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → PlayerBlockIdx d → ℝ) :
    vecCov P (fun ω ↦ repNoiseVec N (X ω)) = repNoiseCov N (vecCov P X) := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl

private lemma isVecUncorrelated_repNoiseVec_left {Ω κ : Type*} {N : ℕ} {d : Fin N → ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → PlayerBlockIdx d → ℝ} {Y : Ω → κ → ℝ}
    (hXY : IsVecUncorrelated P X Y) : IsVecUncorrelated P (fun ω ↦ repNoiseVec N (X ω)) Y :=
  fun ⟨_, r⟩ j ↦ hXY r j

/-- Subtracting a deterministic constant vector preserves `IsVecUncorrelated` on the left. -/
theorem isVecUncorrelated_sub_const_left {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hXY : IsVecUncorrelated P X Y) (c : ι → ℝ) : IsVecUncorrelated P (fun ω ↦ X ω - c) Y :=
  isVecUncorrelated_sub_left hX (fun _ ↦ memLp_const _) hY hXY (isVecUncorrelated_const_left c Y)

private lemma vecCov_sub_of_isVecUncorrelated {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (hXY : IsVecUncorrelated P X Y) :
    vecCov P (fun ω ↦ X ω - Y ω) = vecCov P X + vecCov P Y := by
  have hnegY : ∀ i, MemLp (fun ω ↦ (-Y ω) i) 2 P := fun i ↦ (hY i).neg
  rw [show (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + -Y ω from funext fun ω ↦ sub_eq_add_neg _ _,
    vecCov_add_of_isVecUncorrelated hX hnegY (isVecUncorrelated_neg_right hXY)]
  congr 1; ext i j
  change cov[fun ω ↦ -Y ω i, fun ω ↦ -Y ω j; P] = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P]
  simp [covariance_fun_neg_left, covariance_fun_neg_right]

end CovarianceHelpers

/-! ### 3. Stochastic `MemLp 2` and uncorrelatedness induction -/

namespace LQGame

section StochasticPropagation

variable {N : ℕ} (G : LQGame N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (xHatPrior0 : Fin N → PlayerBlockIdx G.stateDim → ℝ)
  (K : Fin (G.horizon + 1) → ∀ i : Fin N,
    Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
  {x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ}
  {w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ}
  {v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ}

private lemma extendFinSeq_at {α : Type*} [Zero α] {m : ℕ} (f : Fin m → α) (j : Fin m) :
    extendFinSeq f j.1 = f j := dite_eq_left j.isLt

private lemma extendFinSeq_eq_zero {α : Type*} [Zero α] {m : ℕ} (f : Fin m → α) {k : ℕ}
    (hk : ¬k < m) : extendFinSeq f k = 0 := dite_eq_right hk

private lemma memLp_w_of_gaussian (hG : G.IsGaussianNoiseModel P x₁ w v) (j : Fin G.horizon)
    (r : PlayerBlockIdx G.stateDim) : MemLp (fun ω ↦ w j ω r) 2 P := by
  have h := hG.isSecondOrder.2.1 j.1 r; rwa [extendFinSeq_at w j] at h

private lemma memLp_v_of_gaussian (hG : G.IsGaussianNoiseModel P x₁ w v)
    (j : Fin (G.horizon + 1)) (r : PlayerBlockIdx G.obsDim) : MemLp (fun ω ↦ v j ω r) 2 P := by
  have h := hG.isSecondOrder.2.2.1 j.1 r; rwa [extendFinSeq_at v j] at h

private lemma vecCov_w_of_gaussian (hG : G.IsGaussianNoiseModel P x₁ w v) (t : Fin G.horizon) :
    vecCov P (w t) = G.jointW t := by
  have h := hG.isSecondOrder.2.2.2.2.2.2.2.1 t.1
  rwa [extendFinSeq_at w t, extendFinSeq_at G.jointW t] at h

private lemma vecCov_v_of_gaussian (hG : G.IsGaussianNoiseModel P x₁ w v)
    (t : Fin (G.horizon + 1)) : vecCov P (v t) = G.jointV t := by
  have h := hG.isSecondOrder.2.2.2.2.2.2.2.2.1 t.1
  rwa [extendFinSeq_at v t, extendFinSeq_at G.jointV t] at h

private lemma isVecUncorrelated_w_v (hG : G.IsGaussianNoiseModel P x₁ w v)
    (i : Fin G.horizon) (j : Fin (G.horizon + 1)) : IsVecUncorrelated P (w i) (v j) := by
  have h := hG.isSecondOrder.2.2.2.2.2.2.2.2.2.2.2.1 i.1 j.1
  rwa [extendFinSeq_at w i, extendFinSeq_at v j] at h

private lemma isVecUncorrelated_v_v (hG : G.IsGaussianNoiseModel P x₁ w v)
    {i j : Fin (G.horizon + 1)} (hij : i ≠ j) : IsVecUncorrelated P (v i) (v j) := by
  have h := hG.isSecondOrder.2.2.2.2.2.2.2.2.2.2.2.2.2 i.1 j.1 (Fin.val_ne_of_ne hij)
  rwa [extendFinSeq_at v i, extendFinSeq_at v j] at h

private lemma jointPostStep_stochastic (hG : G.IsGaussianNoiseModel P x₁ w v)
    {k : ℕ} (hk : k ≤ G.horizon)
    (hprior_m : ∀ p, MemLp (fun ω ↦ G.jointPriorErr xHatPrior0 K x₁ w v k hk ω p) 2 P)
    (hprior_w : ∀ j : Fin G.horizon, k ≤ j.1 →
      IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v k hk) (w j))
    (hprior_v : ∀ j : Fin (G.horizon + 1), k ≤ j.1 →
      IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v k hk) (v j)) :
    (∀ p, MemLp (fun ω ↦ G.jointPostErr xHatPrior0 K x₁ w v k hk ω p) 2 P) ∧
    (∀ j : Fin G.horizon, k ≤ j.1 →
      IsVecUncorrelated P (G.jointPostErr xHatPrior0 K x₁ w v k hk) (w j)) ∧
    (∀ j : Fin (G.horizon + 1), k < j.1 →
      IsVecUncorrelated P (G.jointPostErr xHatPrior0 K x₁ w v k hk) (v j)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let tNext : Fin (G.horizon + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hpost_eq : G.jointPostErr xHatPrior0 K x₁ w v k hk = fun ω ↦
      (1 - G.augKC tNext (K tNext)) *ᵥ G.jointPriorErr xHatPrior0 K x₁ w v k hk ω -
        G.augK tNext (K tNext) *ᵥ v tNext ω :=
    funext fun ω ↦ G.jointPostErr_eq xHatPrior0 K x₁ w v k hk ω
  have hv_m := memLp_v_of_gaussian G hG tNext
  refine ⟨fun p ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;> rw [hpost_eq]
  · exact (memLp_mulVec _ hprior_m p).sub (memLp_mulVec _ hv_m p)
  · exact isVecUncorrelated_sub_left (memLp_mulVec _ hprior_m) (memLp_mulVec _ hv_m)
      (memLp_w_of_gaussian G hG j) (isVecUncorrelated_mulVec_left hprior_m
        (memLp_w_of_gaussian G hG j) (hprior_w j hj) _)
      (isVecUncorrelated_mulVec_left hv_m (memLp_w_of_gaussian G hG j)
        (isVecUncorrelated_w_v G hG j tNext).symm _)
  · exact isVecUncorrelated_sub_left (memLp_mulVec _ hprior_m) (memLp_mulVec _ hv_m)
      (memLp_v_of_gaussian G hG j) (isVecUncorrelated_mulVec_left hprior_m
        (memLp_v_of_gaussian G hG j) (hprior_v j (Nat.le_of_lt hj)) _)
      (isVecUncorrelated_mulVec_left hv_m (memLp_v_of_gaussian G hG j)
        (isVecUncorrelated_v_v G hG (Fin.ne_of_val_ne (Nat.ne_of_lt hj))) _)

private theorem jointErr_stochastic_properties (hG : G.IsGaussianNoiseModel P x₁ w v)
    (k : ℕ) (hk : k ≤ G.horizon) :
    (∀ p, MemLp (fun ω ↦ G.jointPriorErr xHatPrior0 K x₁ w v k hk ω p) 2 P) ∧
    (∀ p, MemLp (fun ω ↦ G.jointPostErr xHatPrior0 K x₁ w v k hk ω p) 2 P) ∧
    (∀ j : Fin G.horizon, k ≤ j.1 →
      IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v k hk) (w j)) ∧
    (∀ j : Fin (G.horizon + 1), k ≤ j.1 →
      IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v k hk) (v j)) ∧
    (∀ j : Fin G.horizon, k ≤ j.1 →
      IsVecUncorrelated P (G.jointPostErr xHatPrior0 K x₁ w v k hk) (w j)) ∧
    (∀ j : Fin (G.horizon + 1), k < j.1 →
      IsVecUncorrelated P (G.jointPostErr xHatPrior0 K x₁ w v k hk) (v j)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hx₁_m := hG.isSecondOrder.1
  induction k with
  | zero =>
    have hprior0_eq : G.jointPriorErr xHatPrior0 K x₁ w v 0 hk = fun ω ↦
        repNoiseVec N (x₁ ω) - fun p : Fin N × PlayerBlockIdx G.stateDim ↦ xHatPrior0 p.1 p.2 :=
      funext fun ω ↦ G.jointPriorErr_zero xHatPrior0 K x₁ w v hk ω
    have hprior_m : ∀ p, MemLp (fun ω ↦ G.jointPriorErr xHatPrior0 K x₁ w v 0 hk ω p) 2 P :=
      fun p ↦ by rw [hprior0_eq]; exact (memLp_repNoiseVec hx₁_m p).sub (memLp_const _)
    have hprior_w : ∀ j : Fin G.horizon, 0 ≤ j.1 →
        IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v 0 hk) (w j) := fun j _ ↦ by
      have hx₁w := hG.isSecondOrder.2.2.2.2.2.2.2.2.2.1 j.1
      rw [extendFinSeq_at w j] at hx₁w; rw [hprior0_eq]
      exact isVecUncorrelated_sub_const_left (memLp_repNoiseVec hx₁_m)
        (memLp_w_of_gaussian G hG j) (isVecUncorrelated_repNoiseVec_left hx₁w) _
    have hprior_v : ∀ j : Fin (G.horizon + 1), 0 ≤ j.1 →
        IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v 0 hk) (v j) := fun j _ ↦ by
      have hx₁v := hG.isSecondOrder.2.2.2.2.2.2.2.2.2.2.1 j.1
      rw [extendFinSeq_at v j] at hx₁v; rw [hprior0_eq]
      exact isVecUncorrelated_sub_const_left (memLp_repNoiseVec hx₁_m)
        (memLp_v_of_gaussian G hG j) (isVecUncorrelated_repNoiseVec_left hx₁v) _
    have hp := G.jointPostStep_stochastic xHatPrior0 K hG hk hprior_m hprior_w hprior_v
    exact ⟨hprior_m, hp.1, hprior_w, hprior_v, hp.2.1, hp.2.2⟩
  | succ k ih =>
    have hk_le : k ≤ G.horizon := Nat.le_of_succ_le hk
    obtain ⟨_, ih_m, _, _, ih_w, ih_v⟩ := ih hk_le
    let t : Fin G.horizon := ⟨k, Nat.lt_of_succ_le hk⟩
    have hprior_eq : G.jointPriorErr xHatPrior0 K x₁ w v (k + 1) hk = fun ω ↦
        (G.augA t + G.augB t) *ᵥ G.jointPostErr xHatPrior0 K x₁ w v k hk_le ω +
          repNoiseVec N (w t ω) := funext fun ω ↦ G.jointPriorErr_succ xHatPrior0 K x₁ w v k hk ω
    have hw_rep_m := memLp_repNoiseVec (memLp_w_of_gaussian G hG t)
    have hprior_m : ∀ p, MemLp (fun ω ↦ G.jointPriorErr xHatPrior0 K x₁ w v (k + 1) hk ω p) 2 P :=
      fun p ↦ by rw [hprior_eq]; exact (memLp_mulVec _ ih_m p).add (hw_rep_m p)
    have hprior_w : ∀ j : Fin G.horizon, k + 1 ≤ j.1 →
        IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v (k + 1) hk) (w j) := fun j hj ↦ by
      have hww := hG.isSecondOrder.2.2.2.2.2.2.2.2.2.2.2.2.1 t.1 j.1
        (Fin.val_ne_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj)))
      rw [extendFinSeq_at w t, extendFinSeq_at w j] at hww; rw [hprior_eq]
      exact isVecUncorrelated_add_left (memLp_mulVec _ ih_m) hw_rep_m (memLp_w_of_gaussian G hG j)
        (isVecUncorrelated_mulVec_left ih_m (memLp_w_of_gaussian G hG j)
          (ih_w j (Nat.le_of_succ_le hj)) _) (isVecUncorrelated_repNoiseVec_left hww)
    have hprior_v : ∀ j : Fin (G.horizon + 1), k + 1 ≤ j.1 →
        IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v (k + 1) hk) (v j) := fun j hj ↦ by
      rw [hprior_eq]
      exact isVecUncorrelated_add_left (memLp_mulVec _ ih_m) hw_rep_m (memLp_v_of_gaussian G hG j)
        (isVecUncorrelated_mulVec_left ih_m (memLp_v_of_gaussian G hG j) (ih_v j hj) _)
        (isVecUncorrelated_repNoiseVec_left (isVecUncorrelated_w_v G hG t j))
    have hp := G.jointPostStep_stochastic xHatPrior0 K hG hk hprior_m hprior_w hprior_v
    exact ⟨hprior_m, hp.1, hprior_w, hprior_v, hp.2.1, hp.2.2⟩

/-- Coordinatewise `L²(P)` membership of `jointPriorErr` for every `k ≤ G.horizon`. -/
theorem memLp_jointPriorErr (hG : G.IsGaussianNoiseModel P x₁ w v) (k : ℕ) (hk : k ≤ G.horizon)
    (p : Fin N × PlayerBlockIdx G.stateDim) :
    MemLp (fun ω ↦ G.jointPriorErr xHatPrior0 K x₁ w v k hk ω p) 2 P :=
  (G.jointErr_stochastic_properties xHatPrior0 K hG k hk).1 p

/-- Coordinatewise `L²(P)` membership of `jointPostErr` for every `k ≤ G.horizon`. -/
theorem memLp_jointPostErr (hG : G.IsGaussianNoiseModel P x₁ w v) (k : ℕ) (hk : k ≤ G.horizon)
    (p : Fin N × PlayerBlockIdx G.stateDim) :
    MemLp (fun ω ↦ G.jointPostErr xHatPrior0 K x₁ w v k hk ω p) 2 P :=
  (G.jointErr_stochastic_properties xHatPrior0 K hG k hk).2.1 p

/-- `jointPriorErr` at step `k` is uncorrelated with future process noise `w_j` (`k ≤ j`). -/
theorem isVecUncorrelated_jointPriorErr_w (hG : G.IsGaussianNoiseModel P x₁ w v) {k : ℕ}
    (hk : k ≤ G.horizon) {j : Fin G.horizon} (hkj : k ≤ j.1) :
    IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v k hk) (w j) :=
  (G.jointErr_stochastic_properties xHatPrior0 K hG k hk).2.2.1 j hkj

/-- `jointPriorErr` at step `k` is uncorrelated with observation noise `v_j` (`k ≤ j`). -/
theorem isVecUncorrelated_jointPriorErr_v (hG : G.IsGaussianNoiseModel P x₁ w v) {k : ℕ}
    (hk : k ≤ G.horizon) {j : Fin (G.horizon + 1)} (hkj : k ≤ j.1) :
    IsVecUncorrelated P (G.jointPriorErr xHatPrior0 K x₁ w v k hk) (v j) :=
  (G.jointErr_stochastic_properties xHatPrior0 K hG k hk).2.2.2.1 j hkj

/-- `jointPostErr` at step `k` is uncorrelated with process noise `w_j` (`k ≤ j`). -/
theorem isVecUncorrelated_jointPostErr_w (hG : G.IsGaussianNoiseModel P x₁ w v) {k : ℕ}
    (hk : k ≤ G.horizon) {j : Fin G.horizon} (hkj : k ≤ j.1) :
    IsVecUncorrelated P (G.jointPostErr xHatPrior0 K x₁ w v k hk) (w j) :=
  (G.jointErr_stochastic_properties xHatPrior0 K hG k hk).2.2.2.2.1 j hkj

/-- `jointPostErr` at step `k` is uncorrelated with strictly future noise `v_j` (`k < j`). -/
theorem isVecUncorrelated_jointPostErr_v (hG : G.IsGaussianNoiseModel P x₁ w v) {k : ℕ}
    (hk : k ≤ G.horizon) {j : Fin (G.horizon + 1)} (hkj : k < j.1) :
    IsVecUncorrelated P (G.jointPostErr xHatPrior0 K x₁ w v k hk) (v j) :=
  (G.jointErr_stochastic_properties xHatPrior0 K hG k hk).2.2.2.2.2 j hkj

/-! ### 4. Exact stochastic covariance propagation and Joseph extraction (eqs. (9c)–(10b)) -/

/-- Initial joint prior error covariance at `k = 0`: `Cov(e_1^-) = (1_N 1_Nᵀ) ⊗ Σ_{x,1}^-`. -/
theorem vecCov_jointPriorErr_zero (hG : G.IsGaussianNoiseModel P x₁ w v) (hk : 0 ≤ G.horizon) :
    vecCov P (G.jointPriorErr xHatPrior0 K x₁ w v 0 hk) = repNoiseCov N G.initCov := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [show G.jointPriorErr xHatPrior0 K x₁ w v 0 hk = fun ω ↦
      repNoiseVec N (x₁ ω) - fun p : Fin N × PlayerBlockIdx G.stateDim ↦ xHatPrior0 p.1 p.2
    from funext fun ω ↦ G.jointPriorErr_zero xHatPrior0 K x₁ w v hk ω,
    vecCov_sub_const_eq (fun p ↦ (memLp_repNoiseVec hG.isSecondOrder.1 p).integrable one_le_two),
    vecCov_repNoiseVec, hG.isSecondOrder.2.2.2.2.2.2.1]

/-- Exact stochastic joint prior covariance propagation (**eq. (9c)**):
`Cov(e_{k+1}^-) = (𝒜_t + ℬ_t) Cov(e_k) (𝒜_t + ℬ_t)ᵀ + (1_N 1_Nᵀ) ⊗ W_t`. -/
theorem vecCov_jointPriorErr_succ (hG : G.IsGaussianNoiseModel P x₁ w v)
    (k : ℕ) (hk : k + 1 ≤ G.horizon) :
    vecCov P (G.jointPriorErr xHatPrior0 K x₁ w v (k + 1) hk) =
      G.jointPriorCovUpdate ⟨k, Nat.lt_of_succ_le hk⟩
        (vecCov P (G.jointPostErr xHatPrior0 K x₁ w v k (Nat.le_of_succ_le hk))) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let t : Fin G.horizon := ⟨k, Nat.lt_of_succ_le hk⟩
  have hpost_m := G.memLp_jointPostErr xHatPrior0 K hG k (Nat.le_of_succ_le hk)
  have hw_rep_m := memLp_repNoiseVec (memLp_w_of_gaussian G hG t)
  have hunc := isVecUncorrelated_mulVec_left hpost_m hw_rep_m (fun p ⟨_, r⟩ ↦
    G.isVecUncorrelated_jointPostErr_w xHatPrior0 K hG (Nat.le_of_succ_le hk) (j := t)
      (le_refl k) p r) (G.augA t + G.augB t)
  rw [show G.jointPriorErr xHatPrior0 K x₁ w v (k + 1) hk = fun ω ↦
      (G.augA t + G.augB t) *ᵥ G.jointPostErr xHatPrior0 K x₁ w v k (Nat.le_of_succ_le hk) ω +
        repNoiseVec N (w t ω) from funext fun ω ↦ G.jointPriorErr_succ xHatPrior0 K x₁ w v k hk ω,
    vecCov_add_of_isVecUncorrelated (memLp_mulVec _ hpost_m) hw_rep_m hunc,
    vecCov_mulVec (G.augA t + G.augB t) hpost_m, vecCov_repNoiseVec,
    vecCov_w_of_gaussian G hG t]; rfl

/-- Exact stochastic joint posterior covariance propagation (**eq. (9d)**):
`Cov(e_k) = (I_{Nn} - 𝒦_k) Cov(e_k^-) (I_{Nn} - 𝒦_k)ᵀ + 𝕂_k V_k 𝕂_kᵀ`. -/
theorem vecCov_jointPostErr_eq (hG : G.IsGaussianNoiseModel P x₁ w v)
    (k : ℕ) (hk : k ≤ G.horizon) :
    vecCov P (G.jointPostErr xHatPrior0 K x₁ w v k hk) =
      G.jointPostCovUpdate ⟨k, Nat.lt_succ_of_le hk⟩ (K ⟨k, Nat.lt_succ_of_le hk⟩)
        (vecCov P (G.jointPriorErr xHatPrior0 K x₁ w v k hk)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let tNext : Fin (G.horizon + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hprior_m := G.memLp_jointPriorErr xHatPrior0 K hG k hk
  have hv_m := memLp_v_of_gaussian G hG tNext
  have hunc := isVecUncorrelated_mulVec_right
    (memLp_mulVec (1 - G.augKC tNext (K tNext)) hprior_m) hv_m
    (isVecUncorrelated_mulVec_left hprior_m hv_m
      (G.isVecUncorrelated_jointPriorErr_v xHatPrior0 K hG hk (j := tNext) (le_refl k))
      (1 - G.augKC tNext (K tNext))) (G.augK tNext (K tNext))
  rw [show G.jointPostErr xHatPrior0 K x₁ w v k hk = fun ω ↦
      (1 - G.augKC tNext (K tNext)) *ᵥ G.jointPriorErr xHatPrior0 K x₁ w v k hk ω -
        G.augK tNext (K tNext) *ᵥ v tNext ω
    from funext fun ω ↦ G.jointPostErr_eq xHatPrior0 K x₁ w v k hk ω,
    vecCov_sub_of_isVecUncorrelated (memLp_mulVec _ hprior_m) (memLp_mulVec _ hv_m) hunc,
    vecCov_mulVec (1 - G.augKC tNext (K tNext)) hprior_m,
    vecCov_mulVec (G.augK tNext (K tNext)) hv_m, vecCov_v_of_gaussian G hG tNext]; rfl

/-- Exact individual prior estimation error covariance extraction (**eq. (10a)**):
`Cov(e_k^{i-}) = F^i Cov(e_k^-) F^{i⊤}`. -/
theorem vecCov_indPriorErr_eq (hG : G.IsGaussianNoiseModel P x₁ w v)
    (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N) :
    vecCov P (G.indPriorErr xHatPrior0 K x₁ w v k hk i) =
      indPriorCov i (vecCov P (G.jointPriorErr xHatPrior0 K x₁ w v k hk)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [show G.indPriorErr xHatPrior0 K x₁ w v k hk i = fun ω ↦
      agentErrorSelector G.stateDim i *ᵥ G.jointPriorErr xHatPrior0 K x₁ w v k hk ω
    from funext fun ω ↦
      (G.agentErrorSelector_mulVec_jointPriorErr xHatPrior0 K x₁ w v k hk i ω).symm,
    vecCov_mulVec (agentErrorSelector G.stateDim i) (G.memLp_jointPriorErr xHatPrior0 K hG k hk)]
  rfl

/-- Exact individual posterior estimation error covariance via Joseph form (**eq. (10b)**):
`Cov(e_k^i) = indPostCovJoseph (C_k^i) (V_k^i) Cov(e_k^{i-}) (K_k^i)`. -/
theorem vecCov_indPostErr_eq_joseph (hG : G.IsGaussianNoiseModel P x₁ w v)
    (k : ℕ) (hk : k ≤ G.horizon) (i : Fin N) :
    vecCov P (G.indPostErr xHatPrior0 K x₁ w v k hk i) =
      indPostCovJoseph (G.indC ⟨k, Nat.lt_succ_of_le hk⟩ i)
        (G.indV ⟨k, Nat.lt_succ_of_le hk⟩ i)
        (vecCov P (G.indPriorErr xHatPrior0 K x₁ w v k hk i)) (K ⟨k, Nat.lt_succ_of_le hk⟩ i) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [show G.indPostErr xHatPrior0 K x₁ w v k hk i = fun ω ↦
      agentErrorSelector G.stateDim i *ᵥ G.jointPostErr xHatPrior0 K x₁ w v k hk ω
    from funext fun ω ↦
      (G.agentErrorSelector_mulVec_jointPostErr xHatPrior0 K x₁ w v k hk i ω).symm,
    vecCov_mulVec (agentErrorSelector G.stateDim i) (G.memLp_jointPostErr xHatPrior0 K hG k hk),
    G.vecCov_jointPostErr_eq xHatPrior0 K hG k hk,
    G.extract_jointPostCov_eq_joseph ⟨k, Nat.lt_succ_of_le hk⟩ i (K ⟨k, Nat.lt_succ_of_le hk⟩),
    G.vecCov_indPriorErr_eq xHatPrior0 K hG k hk i]

end StochasticPropagation

end LQGame

/-! ### 5. Replicated process noise covariance counterexample and non-vacuity witnesses -/

/-- Replicated process noise covariance counterexample witness (`N = 2`, scalar individual
states `d = fun _ ↦ 1`,
`A = B = 0`, `W_t = I_2`): for uncorrelated unit-variance process noise `w` with covariance
`W = 1`, the stacked prior error covariance equals `repNoiseCov 2 1`, whose cross-agent entry
`((0, r), (1, r))` equals `1 ≠ 0` — differing from `depBlockDiagonal (fun _ ↦ 1)`. -/
theorem replicated_process_noise_cov_witness :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let r : PlayerBlockIdx d := ⟨0, 0⟩
    let G : LQGame 2 :=
      { horizon := 1, stateDim := d, ctrlDim := fun _ ↦ 1, obsDim := fun _ ↦ 1
        indA := fun _ _ ↦ 0, indB := fun _ _ ↦ 0, indW := fun _ _ ↦ 1
        indW_posSemidef := fun _ _ ↦ Matrix.PosSemidef.one
        initMean := 0, initCov := 0, initCov_posSemidef := Matrix.PosSemidef.zero
        stateCostMat := fun _ _ ↦ 0, stateCostVec := fun _ _ ↦ 0
        ctrlCostMat := fun _ _ ↦ 0, ctrlCostVec := fun _ _ ↦ 0
        indC := fun _ _ ↦ 0, indV := fun _ _ ↦ 1, indV_posSemidef := fun _ _ ↦ Matrix.PosSemidef.one
        indGamma := fun _ _ ↦ 0, indAlpha := fun _ _ ↦ 0 }
    let P : Measure (Bool × Bool) := (1 / 4 : ENNReal) •
      (Measure.dirac (true, true) + Measure.dirac (true, false) +
       Measure.dirac (false, true) + Measure.dirac (false, false))
    let w : Bool × Bool → PlayerBlockIdx d → ℝ :=
      fun b p ↦ if p.1 = 0 then (if b.1 then 1 else -1) else (if b.2 then 1 else -1)
    IsProbabilityMeasure P ∧ vecCov P w = 1 ∧
      vecCov P (fun b ↦ G.jointPriorErr 0 (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ w)
        (fun _ _ ↦ 0) 1 (le_refl 1) b) = repNoiseCov 2 (1 : Matrix (PlayerBlockIdx d) _ ℝ) ∧
      (repNoiseCov 2 (1 : Matrix (PlayerBlockIdx d) _ ℝ)) (0, r) (1, r) = 1 ∧
      depBlockDiagonal (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ⟨0, 0⟩ ⟨1, 0⟩ = 0 ∧
      (repNoiseCov 2 (1 : Matrix (PlayerBlockIdx d) _ ℝ)) (0, r) (1, r) ≠ 0 := by
  intro d r G P w
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩
  have hP_eval (f : Bool × Bool → ℝ) : ∫ b, f b ∂P = (1 / 4 : ℝ) *
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure .of_finite .of_finite, integral_add_measure .of_finite .of_finite,
      integral_add_measure .of_finite .of_finite, integral_dirac, integral_dirac, integral_dirac,
      integral_dirac]
  have hw_cov : vecCov P w = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; rw [vecCov_apply, covariance, hP_eval, hP_eval, hP_eval]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [w] <;> norm_num
  have herr_eq (b : Bool × Bool) : G.jointPriorErr 0 (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ w)
      (fun _ _ ↦ 0) 1 (le_refl 1) b = repNoiseVec 2 (w b) := by
    rw [G.jointPriorErr_succ 0 _ _ _ _ 0 (le_refl 1) b]
    have hA0 : G.jointA 0 = 0 := by ext ⟨i, a⟩ ⟨j, c⟩; simp [G, LQGame.jointA_apply]
    have hB0 : G.jointB 0 = 0 := by ext ⟨i, a⟩ ⟨j, c⟩; simp [G, LQGame.jointB_apply]
    have hAB0 : G.augA 0 + G.augB 0 = 0 := by
      ext ⟨i, p⟩ ⟨j, q⟩; simp [LQGame.augA_apply, LQGame.augB_apply, hA0, hB0]
    simp [hAB0]
  refine ⟨hP, hw_cov, ?_, by simp, by simp [depBlockDiagonal_apply], by simp⟩
  rw [show (fun b ↦ G.jointPriorErr 0 (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ w)
      (fun _ _ ↦ 0) 1 (le_refl 1) b) = fun b ↦ repNoiseVec 2 (w b) from funext herr_eq,
    vecCov_repNoiseVec, hw_cov]

private lemma hasLaw_zero_toLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    HasLaw (fun _ : Ω ↦ WithLp.toLp 2 (0 : ι → ℝ)) (multivariateGaussian 0 0) P :=
  ⟨by fun_prop, by
    rw [Measure.map_const, measure_univ, one_smul,
      TauCeti.Probability.multivariateGaussian_zero_right]; rfl⟩

private lemma hasLaw_extendFinSeq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (f : Fin m → Ω → ι → ℝ)
    (covSeq : Fin m → Matrix ι ι ℝ)
    (hf : ∀ j : Fin m, HasLaw (fun ω ↦ WithLp.toLp 2 (f j ω))
      (multivariateGaussian 0 (covSeq j)) P) (k : ℕ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (LQGame.extendFinSeq f k ω))
      (multivariateGaussian 0 (LQGame.extendFinSeq covSeq k)) P := by
  by_cases hk : k < m
  · simpa [LQGame.extendFinSeq_at _ ⟨k, hk⟩] using hf ⟨k, hk⟩
  · simp only [LQGame.extendFinSeq_eq_zero _ hk, Pi.zero_apply]; exact hasLaw_zero_toLp P

/-- Non-vacuity witness: every `LQGame N` admits a genuine `LQGame.IsGaussianNoiseModel`
realization on a probability space `(Ω, P)` satisfying all covariance propagation theorems. -/
theorem exists_gaussianNoiseModel_witness {N : ℕ} (G : LQGame N) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ)
      (w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ)
      (v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ),
      G.IsGaussianNoiseModel P x₁ w v := by
  let S : Unit ⊕ ℕ ⊕ ℕ → Type
    | Sum.inl () => EuclideanSpace ℝ (PlayerBlockIdx G.stateDim)
    | Sum.inr (Sum.inl _) => EuclideanSpace ℝ (PlayerBlockIdx G.stateDim)
    | Sum.inr (Sum.inr _) => EuclideanSpace ℝ (PlayerBlockIdx G.obsDim)
  let mS : ∀ idx, MeasurableSpace (S idx)
    | Sum.inl () => inferInstance | Sum.inr (Sum.inl _) => inferInstance
    | Sum.inr (Sum.inr _) => inferInstance
  let μFam : (idx : Unit ⊕ ℕ ⊕ ℕ) → Measure (S idx)
    | Sum.inl () => multivariateGaussian (WithLp.toLp 2 G.initMean) G.initCov
    | Sum.inr (Sum.inl k) =>
        multivariateGaussian 0 (if hk : k < G.horizon then G.jointW ⟨k, hk⟩ else 0)
    | Sum.inr (Sum.inr k) =>
        multivariateGaussian 0 (if hk : k < G.horizon + 1 then G.jointV ⟨k, hk⟩ else 0)
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | k | k) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, hX_meas, hX_law, hX_ind, hP⟩ := exists_hasLaw_indepFun S μFam
  let x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ :=
    fun t ω ↦ (X (Sum.inr (Sum.inl t.1)) ω).ofLp
  let v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ :=
    fun t ω ↦ (X (Sum.inr (Sum.inr t.1)) ω).ofLp
  have hx₁_law : HasLaw (fun ω ↦ WithLp.toLp 2 (x₁ ω))
      (multivariateGaussian (WithLp.toLp 2 G.initMean) G.initCov) P := by
    simpa [x₁, μFam, WithLp.toLp_ofLp] using hX_law (Sum.inl ())
  have hw_law : ∀ j : Fin G.horizon, HasLaw (fun ω ↦ WithLp.toLp 2 (w j ω))
      (multivariateGaussian 0 (G.jointW j)) P := fun j ↦ by
    simpa [w, μFam, j.isLt, WithLp.toLp_ofLp] using hX_law (Sum.inr (Sum.inl j.1))
  have hv_law : ∀ j : Fin (G.horizon + 1), HasLaw (fun ω ↦ WithLp.toLp 2 (v j ω))
      (multivariateGaussian 0 (G.jointV j)) P := fun j ↦ by
    simpa [v, μFam, Nat.lt_succ_iff.mp j.isLt,
      WithLp.toLp_ofLp] using hX_law (Sum.inr (Sum.inr j.1))
  refine ⟨Ω, mΩ, P, hP, x₁, w, v, ⟨hx₁_law, hasLaw_extendFinSeq w G.jointW hw_law,
    hasLaw_extendFinSeq v G.jointV hv_law, ?_⟩⟩
  let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → S idx → ShockSpace (PlayerBlockIdx G.stateDim)
      (PlayerBlockIdx G.stateDim) (PlayerBlockIdx G.obsDim) idx
    | Sum.inl () => fun x ↦ x.ofLp
    | Sum.inr (Sum.inl k) => fun x ↦ if _ : k < G.horizon then x.ofLp else 0
    | Sum.inr (Sum.inr k) => fun x ↦ if _ : k < G.horizon + 1 then x.ofLp else 0
  have hg_meas : ∀ idx, Measurable (g idx) := by
    rintro (⟨⟨⟩⟩ | k | k)
    · exact (PiLp.continuous_ofLp 2 _).measurable
    · by_cases hk : k < G.horizon <;> simp only [g, hk, ↓reduceDIte] <;>
        first | exact (PiLp.continuous_ofLp 2 _).measurable | exact measurable_const
    · by_cases hk : k < G.horizon + 1 <;> simp only [g, hk, ↓reduceDIte] <;>
        first | exact (PiLp.continuous_ofLp 2 _).measurable | exact measurable_const
  convert hX_ind.comp g hg_meas using 1; ext idx ω; rcases idx with ⟨⟨⟩⟩ | k | k
  · rfl
  · simp only [Function.comp_apply, g, shockFamily_inr_inl]
    by_cases hk : k < G.horizon
    · simp only [hk, ↓reduceDIte]; exact congrFun (LQGame.extendFinSeq_at w ⟨k, hk⟩) ω
    · simp only [hk, ↓reduceDIte]; exact congrFun (LQGame.extendFinSeq_eq_zero w hk) ω
  · simp only [Function.comp_apply, g, shockFamily_inr_inr]
    by_cases hk : k < G.horizon + 1
    · simp only [hk, ↓reduceDIte]; exact congrFun (LQGame.extendFinSeq_at v ⟨k, hk⟩) ω
    · simp only [hk, ↓reduceDIte]; exact congrFun (LQGame.extendFinSeq_eq_zero v hk) ω

end Papers.arxiv_2603_17202
