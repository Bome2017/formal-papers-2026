module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Gould, Chih-Yuan Chiu, Antoine P.
   Leeman, Kyriakos G. Vamvoudakis, Samuel Coogan, Glen Chou, "Over-Approximating Minimizer Sets
   of Constrained Convex Programs with Parametric Uncertainty via Reachability Analysis",
   arXiv:2604.27355v1, https://arxiv.org/abs/2604.27355v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.QParameterization
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System Level Synthesis Output-Feedback Error System for Projected Gradient Descent

Formalization under standard Lean axioms of the augmented PGD state-space dynamics (`StateIdx`,
`fullPgdStep`, `outputMatrix`, `IsTrueRollout`, `IsNominalRollout`, `pgdStateRollout`),
steplength affine bounds (`steplengthSlope`, `steplengthOffset`),
causal affine output error feedback (`affineOutputFeedback`, `affineOutputFeedbackLag`,
`closedLoopRollout`, `existsUnique_closedLoopRollout`), Jacobian linearization (`jacobianState`,
`jacobianControl`, `smoothedLinearizationDisturbance`, `stackedA`, `stackedB`, `stackedC`,
`downshiftZ`), the output-feedback System Level Parameterization bijection (`SystemResponse`,
`IsSLSSystemResponse`, `sysRespFromGain`, `gainFromSysResp`, `slp_forward`, `slp_converse`,
`slpEquiv`, `blockAt`/`stateControlBlockAt`), and the PGD closed-loop error bridge
(`pgdClosedLoop_eq_sysResp`, `pgdClosedLoopBlock_eq_sum`, `exists_pgd_sls_horizon_two_witness`).

## Source correspondence

Corresponds to the SLS output-feedback error controller setup, LTV error dynamics, stacked
system response maps, and output-feedback SLP bijection in `arXiv:2604.27355`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27355

open Matrix PaperLib

/-! ### 1. Augmented State Coordinates and PGD Rollouts -/

section StateAndRollouts

/-- Augmented state coordinate index splitting decision variable `Fin n` and parameter `Fin d`. -/
abbrev StateIdx (n d : ℕ) : Type := Fin n ⊕ Fin d

/-- Pack `(ξ, θ)` into an augmented state vector `StateIdx n d → ℝ`. -/
def stateVecOfPair {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    StateIdx n d → ℝ | Sum.inl i => ξ.ofLp i | Sum.inr j => θ.ofLp j
lemma stateVecOfPair_def {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    stateVecOfPair ξ θ = Sum.elim (fun i ↦ ξ.ofLp i) (fun j ↦ θ.ofLp j) := by
  ext x; cases x <;> rfl
@[simp, grind =] lemma stateVecOfPair_inl {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) : stateVecOfPair ξ θ (Sum.inl i) = ξ.ofLp i := rfl
@[simp, grind =] lemma stateVecOfPair_inr {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) : stateVecOfPair ξ θ (Sum.inr j) = θ.ofLp j := rfl
@[simp] lemma stateVecOfPair_zero {n d : ℕ} : stateVecOfPair (0 : EuclideanSpace ℝ (Fin n))
    (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext x; cases x <;> rfl
lemma stateVecOfPair_add {n d : ℕ} (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) : stateVecOfPair (ξ₁ + ξ₂) (θ₁ + θ₂) =
      stateVecOfPair ξ₁ θ₁ + stateVecOfPair ξ₂ θ₂ := by ext x; cases x <;> rfl
lemma stateVecOfPair_sub {n d : ℕ} (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) : stateVecOfPair (ξ₁ - ξ₂) (θ₁ - θ₂) =
      stateVecOfPair ξ₁ θ₁ - stateVecOfPair ξ₂ θ₂ := by ext x; cases x <;> rfl
lemma stateVecOfPair_smul {n d : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) : stateVecOfPair (c • ξ) (c • θ) =
      c • stateVecOfPair ξ θ := by ext x; cases x <;> rfl

/-- Unpack an augmented state vector `ζ : StateIdx n d → ℝ` into `(ξ, θ)`. -/
def pairOfStateVec {n d : ℕ} (ζ : StateIdx n d → ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) :=
  (WithLp.toLp 2 (fun i ↦ ζ (Sum.inl i)), WithLp.toLp 2 (fun j ↦ ζ (Sum.inr j)))
lemma pairOfStateVec_def {n d : ℕ} (ζ : StateIdx n d → ℝ) : pairOfStateVec ζ =
    (WithLp.toLp 2 (fun i ↦ ζ (Sum.inl i)), WithLp.toLp 2 (fun j ↦ ζ (Sum.inr j))) := rfl
@[simp, grind =] lemma pairOfStateVec_fst_apply {n d : ℕ} (ζ : StateIdx n d → ℝ) (i : Fin n) :
    (pairOfStateVec ζ).1.ofLp i = ζ (Sum.inl i) := rfl
@[simp, grind =] lemma pairOfStateVec_snd_apply {n d : ℕ} (ζ : StateIdx n d → ℝ) (j : Fin d) :
    (pairOfStateVec ζ).2.ofLp j = ζ (Sum.inr j) := rfl
@[simp, grind =] lemma pairOfStateVec_stateVecOfPair {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) :
    pairOfStateVec (stateVecOfPair ξ θ) = (ξ, θ) := by ext i <;> rfl
@[simp, grind =] lemma stateVecOfPair_pairOfStateVec {n d : ℕ} (ζ : StateIdx n d → ℝ) :
    stateVecOfPair (pairOfStateVec ζ).1 (pairOfStateVec ζ).2 = ζ := by ext x; cases x <;> rfl
@[simp] lemma pairOfStateVec_zero {n d : ℕ} :
    pairOfStateVec (0 : StateIdx n d → ℝ) = 0 := by ext i <;> rfl
lemma pairOfStateVec_add {n d : ℕ} (ζ₁ ζ₂ : StateIdx n d → ℝ) :
    pairOfStateVec (ζ₁ + ζ₂) = pairOfStateVec ζ₁ + pairOfStateVec ζ₂ := by ext i <;> rfl
lemma pairOfStateVec_sub {n d : ℕ} (ζ₁ ζ₂ : StateIdx n d → ℝ) :
    pairOfStateVec (ζ₁ - ζ₂) = pairOfStateVec ζ₁ - pairOfStateVec ζ₂ := by ext i <;> rfl
lemma pairOfStateVec_smul {n d : ℕ} (c : ℝ) (ζ : StateIdx n d → ℝ) :
    pairOfStateVec (c • ζ) = c • pairOfStateVec ζ := by ext i <;> rfl

/-- Continuous linear equivalence `(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
(StateIdx n d → ℝ)`. -/
noncomputable def stateVecCLE (n d : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (StateIdx n d → ℝ) where
  toFun p := stateVecOfPair p.1 p.2
  invFun ζ := pairOfStateVec ζ
  map_add' p q := stateVecOfPair_add p.1 q.1 p.2 q.2
  map_smul' c p := stateVecOfPair_smul c p.1 p.2
  left_inv p := pairOfStateVec_stateVecOfPair p.1 p.2
  right_inv ζ := stateVecOfPair_pairOfStateVec ζ
  continuous_toFun := by
    rw [continuous_pi_iff]; rintro (i | j)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd
  continuous_invFun := Continuous.prodMk
    ((PiLp.uniformContinuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuous.comp
      (continuous_pi fun i ↦ continuous_apply (Sum.inl i)))
    ((PiLp.uniformContinuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuous.comp
      (continuous_pi fun j ↦ continuous_apply (Sum.inr j)))

lemma stateVecCLE_def (n d : ℕ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    stateVecCLE n d p = stateVecOfPair p.1 p.2 := rfl
@[simp, grind =] lemma stateVecCLE_apply (n d : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    stateVecCLE n d p = stateVecOfPair p.1 p.2 := rfl
@[simp, grind =] lemma stateVecCLE_symm_apply (n d : ℕ) (ζ : StateIdx n d → ℝ) :
    (stateVecCLE n d).symm ζ = pairOfStateVec ζ := rfl

/-- Full augmented PGD transition map `f(ζ, α) = (f_PGD(ξ, θ, α), θ)` on `StateIdx n d → ℝ`. -/
def fullPgdStep {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ : StateIdx n d → ℝ) (α : ℝ) : StateIdx n d → ℝ :=
  let p := pairOfStateVec ζ; stateVecOfPair (fPGD p.1 p.2 α) p.2
lemma fullPgdStep_def {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ : StateIdx n d → ℝ) (α : ℝ) : fullPgdStep fPGD ζ α =
      stateVecOfPair (fPGD (pairOfStateVec ζ).1 (pairOfStateVec ζ).2 α) (pairOfStateVec ζ).2 := rfl
@[simp, grind =] lemma fullPgdStep_inl {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ : StateIdx n d → ℝ) (α : ℝ) (i : Fin n) : fullPgdStep fPGD ζ α (Sum.inl i) =
      (fPGD (pairOfStateVec ζ).1 (pairOfStateVec ζ).2 α).ofLp i := rfl
@[simp, grind =] lemma fullPgdStep_inr {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ : StateIdx n d → ℝ) (α : ℝ) (j : Fin d) :
    fullPgdStep fPGD ζ α (Sum.inr j) = ζ (Sum.inr j) := rfl
lemma fullPgdStep_stateVecOfPair {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    fullPgdStep fPGD (stateVecOfPair ξ θ) α =
      stateVecOfPair (fPGD ξ θ α) θ := by simp [fullPgdStep_def]

/-- Output projection matrix `C = [I_n  0_{n × d}] : Matrix (Fin n) (StateIdx n d) ℝ`. -/
def outputMatrix (n d : ℕ) : Matrix (Fin n) (StateIdx n d) ℝ :=
  Matrix.of fun i j ↦ match j with | Sum.inl i' => if i = i' then 1 else 0 | Sum.inr _ => 0
lemma outputMatrix_def (n d : ℕ) : outputMatrix n d = Matrix.of fun i j ↦ match j with
    | Sum.inl i' => if i = i' then 1 else 0 | Sum.inr _ => 0 := rfl
@[simp, grind =] lemma outputMatrix_apply_inl (n d : ℕ) (i i' : Fin n) :
    outputMatrix n d i (Sum.inl i') = if i = i' then 1 else 0 := rfl
@[simp, grind =] lemma outputMatrix_apply_inr (n d : ℕ) (i : Fin n) (j : Fin d) :
    outputMatrix n d i (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma outputMatrix_mulVec {n d : ℕ} (ζ : StateIdx n d → ℝ) :
    outputMatrix n d *ᵥ ζ = fun i ↦ ζ (Sum.inl i) := by ext i; simp [mulVec, dotProduct]
lemma outputMatrix_mulVec_stateVecOfPair {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) :
    outputMatrix n d *ᵥ stateVecOfPair ξ θ = fun i ↦ ξ.ofLp i := by simp

/-- True finite-horizon PGD rollout predicate `ζ (k + 1) = fullPgdStep fPGD (ζ k) (α k)`. -/
def IsTrueRollout {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (ζ : Fin (N + 1) → StateIdx n d → ℝ) (α : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : Fin N, ζ k.succ = fullPgdStep fPGD (ζ k.castSucc) (α k.castSucc)
lemma isTrueRollout_def {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (ζ : Fin (N + 1) → StateIdx n d → ℝ) (α : Fin (N + 1) → ℝ) : IsTrueRollout fPGD N ζ α =
      ∀ k : Fin N, ζ k.succ = fullPgdStep fPGD (ζ k.castSucc) (α k.castSucc) := rfl
@[simp, grind =] lemma isTrueRollout_iff {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {N : ℕ} {ζ : Fin (N + 1) → StateIdx n d → ℝ} {α : Fin (N + 1) → ℝ} :
    IsTrueRollout fPGD N ζ α ↔
      ∀ k : Fin N, ζ k.succ = fullPgdStep fPGD (ζ k.castSucc) (α k.castSucc) := Iff.rfl

/-- Nominal PGD rollout predicate. -/
def IsNominalRollout {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ) : Prop :=
  IsTrueRollout fPGD N ζHat αHat
lemma isNominalRollout_def {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ) :
    IsNominalRollout fPGD N ζHat αHat = IsTrueRollout fPGD N ζHat αHat := rfl
@[simp, grind =] lemma isNominalRollout_iff {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {N : ℕ} {ζHat : Fin (N + 1) → StateIdx n d → ℝ} {αHat : Fin (N + 1) → ℝ} :
    IsNominalRollout fPGD N ζHat αHat ↔ IsTrueRollout fPGD N ζHat αHat := Iff.rfl

/-- Infinite-horizon state rollout for `fullPgdStep fPGD` via `Dynamics.stateRollout`. -/
def pgdStateRollout {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ₀ : StateIdx n d → ℝ) (α : ℕ → ℝ) : ℕ → StateIdx n d → ℝ :=
  Dynamics.stateRollout (fun _ ↦ fullPgdStep fPGD) ζ₀ α
lemma pgdStateRollout_def {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ₀ : StateIdx n d → ℝ) (α : ℕ → ℝ) :
    pgdStateRollout fPGD ζ₀ α = Dynamics.stateRollout (fun _ ↦ fullPgdStep fPGD) ζ₀ α := rfl
@[simp, grind =] lemma pgdStateRollout_zero {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ₀ : StateIdx n d → ℝ) (α : ℕ → ℝ) : pgdStateRollout fPGD ζ₀ α 0 = ζ₀ := rfl
@[simp, grind =] lemma pgdStateRollout_succ {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ₀ : StateIdx n d → ℝ) (α : ℕ → ℝ) (k : ℕ) : pgdStateRollout fPGD ζ₀ α (k + 1) =
      fullPgdStep fPGD (pgdStateRollout fPGD ζ₀ α k) (α k) := rfl

/-- Finite-horizon agreement between `IsTrueRollout` and `pgdStateRollout`. -/
theorem isTrueRollout_iff_eq_pgdStateRollout {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (ζ : Fin (N + 1) → StateIdx n d → ℝ) (α : ℕ → ℝ) :
    IsTrueRollout fPGD N ζ (fun k ↦ α k.val) ↔
      ∀ k : Fin (N + 1), ζ k = pgdStateRollout fPGD (ζ 0) α k.val := by
  let ζNat : ℕ → StateIdx n d → ℝ := fun m ↦ if hm : m < N + 1 then ζ ⟨m, hm⟩ else 0
  have hζNat : ∀ k : Fin (N + 1), ζNat k.val = ζ k := fun k ↦ by
    dsimp only [ζNat]; split_ifs with h; exacts [rfl, absurd k.isLt h]
  have htr : IsTrueRollout fPGD N ζ (fun k ↦ α k.val) ↔
      (ζNat 0 = ζ 0 ∧ ∀ m < N, ζNat (m + 1) = fullPgdStep fPGD (ζNat m) (α m)) := by
    refine ⟨fun h ↦ ⟨hζNat 0, fun m hm ↦ ?_⟩, fun ⟨_, h⟩ k ↦ ?_⟩
    · have h1 := hζNat ⟨m + 1, by omega⟩; have h2 := hζNat ⟨m, by omega⟩
      dsimp only at h1 h2; rw [h1, h2]; exact h ⟨m, hm⟩
    · have h1 := hζNat k.succ; have h2 := hζNat k.castSucc
      rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h2; rw [← h1, ← h2]; exact h k.val k.isLt
  rw [htr, Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout]
  refine ⟨fun h k ↦ by rw [← hζNat k]; exact h k.val (Nat.lt_succ_iff.mp k.isLt), fun h m hm ↦ ?_⟩
  have h1 := hζNat ⟨m, Nat.lt_succ_of_le hm⟩; dsimp only at h1
  rw [h1]; exact h ⟨m, Nat.lt_succ_of_le hm⟩

/-- Trajectory output `y_k = C ζ_k = ξ_k` along a state sequence `ζ`. -/
def trueOutput {n d N : ℕ} (ζ : Fin (N + 1) → StateIdx n d → ℝ) (k : Fin (N + 1)) :
    Fin n → ℝ := outputMatrix n d *ᵥ ζ k
lemma trueOutput_def {n d N : ℕ} (ζ : Fin (N + 1) → StateIdx n d → ℝ) (k : Fin (N + 1)) :
    trueOutput ζ k = outputMatrix n d *ᵥ ζ k := rfl
@[simp, grind =] lemma trueOutput_apply {n d N : ℕ} (ζ : Fin (N + 1) → StateIdx n d → ℝ)
    (k : Fin (N + 1)) (i : Fin n) : trueOutput ζ k i = ζ k (Sum.inl i) := by simp [trueOutput_def]

/-- Along any true PGD rollout, the parameter coordinate remains constant at `θ₀`. -/
theorem param_eq_init_of_isTrueRollout {n d N : ℕ}
    {fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ζ : Fin (N + 1) → StateIdx n d → ℝ} {α : Fin (N + 1) → ℝ}
    (hroll : IsTrueRollout fPGD N ζ α) (k : Fin (N + 1)) :
    (pairOfStateVec (ζ k)).2 = (pairOfStateVec (ζ 0)).2 := by
  obtain ⟨m, hm⟩ := k; induction m with
  | zero => rfl
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_succ_of_lt hmN); ext j
    have hcoord := congrFun (hroll ⟨m, hmN⟩) (Sum.inr j)
    simp only [Fin.succ, Fin.castSucc, fullPgdStep_inr] at hcoord
    simpa [pairOfStateVec_snd_apply, hcoord] using
      congrArg (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp j) hprev

theorem param_coord_eq_init_of_isTrueRollout {n d N : ℕ}
    {fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ζ : Fin (N + 1) → StateIdx n d → ℝ} {α : Fin (N + 1) → ℝ}
    (hroll : IsTrueRollout fPGD N ζ α) (k : Fin (N + 1)) (j : Fin d) :
    ζ k (Sum.inr j) = ζ 0 (Sum.inr j) := by
  simpa using congrArg (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp j)
    (param_eq_init_of_isTrueRollout hroll k)

theorem eq_of_isTrueRollout_eq_init_control {n d N : ℕ}
    {fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ζ₁ ζ₂ : Fin (N + 1) → StateIdx n d → ℝ} {α₁ α₂ : Fin (N + 1) → ℝ}
    (h₁ : IsTrueRollout fPGD N ζ₁ α₁) (h₂ : IsTrueRollout fPGD N ζ₂ α₂)
    (hinit : ζ₁ 0 = ζ₂ 0) (hctrl : ∀ k : Fin N, α₁ k.castSucc = α₂ k.castSucc) : ζ₁ = ζ₂ := by
  funext k; obtain ⟨m, hm⟩ := k; induction m with
  | zero => exact hinit
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_lt_succ hm
    have h1 := h₁ ⟨m, hmN⟩; have h2 := h₂ ⟨m, hmN⟩
    have hprev := ih (Nat.lt_succ_of_lt hmN); have ha := hctrl ⟨m, hmN⟩
    have hcast : (⟨m, hmN⟩ : Fin N).castSucc = ⟨m, Nat.lt_succ_of_lt hmN⟩ := rfl
    rw [hcast] at h1 h2 ha; change ζ₁ ⟨m + 1, hm⟩ = ζ₂ ⟨m + 1, hm⟩
    rw [show (⟨m + 1, hm⟩ : Fin (N + 1)) = (⟨m, hmN⟩ : Fin N).succ from rfl, h1, h2, hprev, ha]

end StateAndRollouts

/-! ### 2. Steplength Affine Bounds and Causal Affine Output Feedback -/

section SteplengthAndFeedback

/-- Affine slope vector `a_p ∈ ℝ^{(n + d) + 1}` encoding steplength box bounds on `(ζ, α)`. -/
def steplengthSlope (n d : ℕ) (p : Fin 2) : StateIdx n d ⊕ Unit → ℝ
  | Sum.inl _ => 0 | Sum.inr _ => if p = 0 then 1 else -1
lemma steplengthSlope_def (n d : ℕ) (p : Fin 2) : steplengthSlope n d p =
    Sum.elim (fun _ ↦ 0) (fun _ ↦ if p = 0 then 1 else -1) := by ext x; cases x <;> rfl
@[simp, grind =] lemma steplengthSlope_inl (n d : ℕ) (p : Fin 2) (i : StateIdx n d) :
    steplengthSlope n d p (Sum.inl i) = 0 := rfl
@[simp, grind =] lemma steplengthSlope_inr_zero (n d : ℕ) :
    steplengthSlope n d 0 (Sum.inr ()) = 1 := rfl
@[simp, grind =] lemma steplengthSlope_inr_one (n d : ℕ) :
    steplengthSlope n d 1 (Sum.inr ()) = -1 := rfl

/-- Affine offset `b_p` encoding steplength upper (`b₀ = -C_α`) and lower (`b₁ = c_α`) bounds. -/
def steplengthOffset (cAlpha CAlpha : ℝ) (p : Fin 2) : ℝ := if p = 0 then -CAlpha else cAlpha
lemma steplengthOffset_def (cAlpha CAlpha : ℝ) (p : Fin 2) :
    steplengthOffset cAlpha CAlpha p = if p = 0 then -CAlpha else cAlpha := rfl
@[simp, grind =] lemma steplengthOffset_zero (cAlpha CAlpha : ℝ) :
    steplengthOffset cAlpha CAlpha 0 = -CAlpha := rfl
@[simp, grind =] lemma steplengthOffset_one (cAlpha CAlpha : ℝ) :
    steplengthOffset cAlpha CAlpha 1 = cAlpha := rfl

theorem steplength_mem_Icc_iff_affine (n d : ℕ) (cAlpha CAlpha : ℝ)
    (ζ : StateIdx n d → ℝ) (α : ℝ) : α ∈ Set.Icc cAlpha CAlpha ↔ ∀ p : Fin 2,
      steplengthSlope n d p ⬝ᵥ Sum.elim ζ (fun _ ↦ α) + steplengthOffset cAlpha CAlpha p ≤ 0 := by
  have h0 : steplengthSlope n d 0 ⬝ᵥ Sum.elim ζ (fun _ ↦ α) = α := by simp [dotProduct]
  have h1 : steplengthSlope n d 1 ⬝ᵥ Sum.elim ζ (fun _ ↦ α) = -α := by simp [dotProduct]
  rw [Fin.forall_fin_two, h0, h1, steplengthOffset_zero, steplengthOffset_one, Set.mem_Icc]
  exact ⟨fun ⟨hc, hC⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hC, hc⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Stack a scalar horizon sequence `u : Fin T → R` onto `Fin T × Unit → R`. -/
def stackScalar {T : ℕ} {R : Type*} (u : Fin T → R) : Fin T × Unit → R := fun p ↦ u p.1
lemma stackScalar_def {T : ℕ} {R : Type*} (u : Fin T → R) : stackScalar u = fun p ↦ u p.1 := rfl
@[simp, grind =] lemma stackScalar_apply {T : ℕ} {R : Type*} (u : Fin T → R) (p : Fin T × Unit) :
    stackScalar u p = u p.1 := rfl
lemma stackScalar_zero {T : ℕ} {R : Type*} [Zero R] : stackScalar (0 : Fin T → R) = 0 := rfl
lemma stackScalar_add {T : ℕ} {R : Type*} [Add R] (u v : Fin T → R) :
    stackScalar (u + v) = stackScalar u + stackScalar v := rfl
lemma stackScalar_sub {T : ℕ} {R : Type*} [Sub R] (u v : Fin T → R) :
    stackScalar (u - v) = stackScalar u - stackScalar v := rfl
lemma stackScalar_smul {T : ℕ} {α R : Type*} [SMul α R] (c : α) (u : Fin T → R) :
    stackScalar (c • u) = c • stackScalar u := rfl
lemma stackScalar_injective {T : ℕ} {R : Type*} :
    Function.Injective (stackScalar : (Fin T → R) → (Fin T × Unit → R)) :=
  fun _ _ h ↦ funext fun k ↦ congrFun h (k, ())

/-- Recover a scalar horizon sequence `Fin T → R` from `Fin T × Unit → R`. -/
def unstackScalar {T : ℕ} {R : Type*} (v : Fin T × Unit → R) : Fin T → R := fun k ↦ v (k, ())
lemma unstackScalar_def {T : ℕ} {R : Type*} (v : Fin T × Unit → R) :
    unstackScalar v = fun k ↦ v (k, ()) := rfl
@[simp, grind =] lemma unstackScalar_apply {T : ℕ} {R : Type*} (v : Fin T × Unit → R)
    (k : Fin T) : unstackScalar v k = v (k, ()) := rfl
@[simp, grind =] lemma unstackScalar_stackScalar {T : ℕ} {R : Type*} (u : Fin T → R) :
    unstackScalar (stackScalar u) = u := rfl
@[simp, grind =] lemma stackScalar_unstackScalar {T : ℕ} {R : Type*} (v : Fin T × Unit → R) :
    stackScalar (unstackScalar v) = v := by ext ⟨k, ⟨⟩⟩; rfl

/-- Assemble a causal block lower-triangular feedback gain matrix `K_stack` from `K k j`. -/
def stackedGainMatrix {N n : ℕ} (K : Fin (N + 1) → Fin (N + 1) → (Fin n → ℝ)) :
    Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun p q ↦ if q.1 ≤ p.1 then K p.1 q.1 q.2 else 0
lemma stackedGainMatrix_def {N n : ℕ} (K : Fin (N + 1) → Fin (N + 1) → (Fin n → ℝ)) :
    stackedGainMatrix K = Matrix.of fun p q ↦ if q.1 ≤ p.1 then K p.1 q.1 q.2 else 0 := rfl
@[simp, grind =] lemma stackedGainMatrix_apply {N n : ℕ}
    (K : Fin (N + 1) → Fin (N + 1) → (Fin n → ℝ)) (p : Fin (N + 1) × Unit)
    (q : Fin (N + 1) × Fin n) :
    stackedGainMatrix K p q = if q.1 ≤ p.1 then K p.1 q.1 q.2 else 0 := rfl
theorem isBlockLowerTriangular_stackedGainMatrix {N n : ℕ}
    (K : Fin (N + 1) → Fin (N + 1) → (Fin n → ℝ)) :
    (stackedGainMatrix K).IsBlockLowerTriangular := fun _ _ _ _ hlt ↦ by simp [not_le.mpr hlt]
theorem stackedGainMatrix_of_isBlockLowerTriangular {N n : ℕ}
    {KMat : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ}
    (hK : KMat.IsBlockLowerTriangular) :
    stackedGainMatrix (fun k j i ↦ KMat (k, ()) (j, i)) = KMat := by
  ext ⟨k, ⟨⟩⟩ ⟨j, i⟩; by_cases hj : j ≤ k
  · simp [hj]
  · simp [hj, hK k j () i (lt_of_not_ge hj)]

/-- Time-indexed causal affine output error feedback law. -/
def affineOutputFeedback {N n : ℕ}
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (αHat : Fin (N + 1) → ℝ) (y yHat : Fin (N + 1) → Fin n → ℝ) (k : Fin (N + 1)) : ℝ :=
  αHat k + ∑ j ∈ Finset.Iic k, (fun i ↦ K (k, ()) (j, i)) ⬝ᵥ (y j - yHat j)
lemma affineOutputFeedback_def {N n : ℕ}
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (αHat : Fin (N + 1) → ℝ) (y yHat : Fin (N + 1) → Fin n → ℝ) (k : Fin (N + 1)) :
    affineOutputFeedback K αHat y yHat k =
      αHat k + ∑ j ∈ Finset.Iic k, (fun i ↦ K (k, ()) (j, i)) ⬝ᵥ (y j - yHat j) := rfl

/-- Lag-indexed causal affine output error feedback law. -/
def affineOutputFeedbackLag {N n : ℕ}
    (KLag : Fin (N + 1) → Fin (N + 1) → (Fin n → ℝ))
    (αHat : Fin (N + 1) → ℝ) (y yHat : Fin (N + 1) → Fin n → ℝ) (k : Fin (N + 1)) : ℝ :=
  αHat k + ∑ l ∈ Finset.Iic k,
    KLag k l ⬝ᵥ (y ⟨k.val - l.val, by omega⟩ - yHat ⟨k.val - l.val, by omega⟩)
lemma affineOutputFeedbackLag_def {N n : ℕ}
    (KLag : Fin (N + 1) → Fin (N + 1) → (Fin n → ℝ))
    (αHat : Fin (N + 1) → ℝ) (y yHat : Fin (N + 1) → Fin n → ℝ) (k : Fin (N + 1)) :
    affineOutputFeedbackLag KLag αHat y yHat k = αHat k + ∑ l ∈ Finset.Iic k,
      KLag k l ⬝ᵥ (y ⟨k.val - l.val, by omega⟩ - yHat ⟨k.val - l.val, by omega⟩) := rfl

theorem affineOutputFeedbackLag_eq_affineOutputFeedback {N n : ℕ}
    (KLag : Fin (N + 1) → Fin (N + 1) → (Fin n → ℝ))
    (αHat : Fin (N + 1) → ℝ) (y yHat : Fin (N + 1) → Fin n → ℝ) (k : Fin (N + 1)) :
    affineOutputFeedbackLag KLag αHat y yHat k =
      affineOutputFeedback (stackedGainMatrix fun k j i ↦ KLag k ⟨k.val - j.val, by omega⟩ i)
        αHat y yHat k := by
  rw [affineOutputFeedbackLag_def, affineOutputFeedback_def]; congr 1
  refine Finset.sum_bij (fun l _ ↦ ⟨k.val - l.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro l hl; rw [Finset.mem_Iic] at hl ⊢; exact Fin.mk_le_mk.mpr (Nat.sub_le k.val l.val)
  · intro l₁ hl₁ l₂ hl₂ heq; rw [Finset.mem_Iic] at hl₁ hl₂
    have hval := Fin.mk.inj heq; have h1 := Fin.le_def.mp hl₁; have h2 := Fin.le_def.mp hl₂
    exact Fin.ext (by omega)
  · intro j hj; rw [Finset.mem_Iic] at hj; have hjle := Fin.le_def.mp hj
    exact ⟨⟨k.val - j.val, by omega⟩,
      Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Nat.sub_le _ _)), Fin.ext (by simp; omega)⟩
  · intro l hl; rw [Finset.mem_Iic] at hl; have hle := Fin.le_def.mp hl
    have hjle : (⟨k.val - l.val, by omega⟩ : Fin (N + 1)) ≤ k := Fin.mk_le_mk.mpr (Nat.sub_le _ _)
    have heq : (⟨k.val - (⟨k.val - l.val, by omega⟩ : Fin (N + 1)).val, by omega⟩ :
        Fin (N + 1)) = l := Fin.ext (by simp; omega)
    simp [hjle, heq]

theorem affineOutputFeedback_sub_eq_mulVec {N n : ℕ}
    {K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ} (hK : K.IsBlockLowerTriangular)
    (αHat : Fin (N + 1) → ℝ) (y yHat : Fin (N + 1) → Fin n → ℝ) (k : Fin (N + 1)) :
    affineOutputFeedback K αHat y yHat k - αHat k =
      (K *ᵥ Matrix.stackVec (fun j ↦ y j - yHat j)) (k, ()) := by
  rw [affineOutputFeedback_def, add_sub_cancel_left, mulVec, dotProduct, Fintype.sum_prod_type,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ k),
      ∑ i : Fin n, K (k, ()) (j, i) * Matrix.stackVec (fun j ↦ y j - yHat j) (j, i) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp [hK k j () i (lt_of_not_ge (Finset.mem_filter.mp hj).2)]
  rw [hzero, add_zero, show Finset.univ.filter (· ≤ k) = Finset.Iic k by ext; simp]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [dotProduct]

/-- Structural prefix builder for causal closed-loop PGD state trajectories. -/
def closedLoopPrefix {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (ζ₀ : StateIdx n d → ℝ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ)
    (αHat : Fin (N + 1) → ℝ) : ℕ → (ℕ → StateIdx n d → ℝ)
  | 0 => fun _ ↦ ζ₀
  | m + 1 =>
    let prev := closedLoopPrefix fPGD K ζ₀ ζHat αHat m
    fun k ↦ if k ≤ m then prev k else if hm : m < N then
      fullPgdStep fPGD (prev m) (affineOutputFeedback K αHat
        (fun j ↦ outputMatrix n d *ᵥ prev j.val) (trueOutput ζHat) ⟨m, Nat.lt_succ_of_lt hm⟩)
      else ζ₀

/-- Closed-loop state trajectory generated recursively by causal feedback `K` from `ζ₀`. -/
def closedLoopState {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (ζ₀ : StateIdx n d → ℝ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ)
    (αHat : Fin (N + 1) → ℝ) (k : ℕ) : StateIdx n d → ℝ :=
  closedLoopPrefix fPGD K ζ₀ ζHat αHat k k

private lemma closedLoopPrefix_eq_state {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (ζ₀ : StateIdx n d → ℝ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ)
    (αHat : Fin (N + 1) → ℝ) {k m : ℕ} (h : k ≤ m) :
    closedLoopPrefix fPGD K ζ₀ ζHat αHat m k = closedLoopState fPGD K ζ₀ ζHat αHat k := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp h; rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · dsimp only [closedLoopPrefix]; simp [hkm, ih hkm]
    · obtain rfl : k = m + 1 := by omega
      rfl

private lemma closedLoopState_succ_lt {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (ζ₀ : StateIdx n d → ℝ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ)
    (αHat : Fin (N + 1) → ℝ) {m : ℕ} (hm : m < N) :
    closedLoopState fPGD K ζ₀ ζHat αHat (m + 1) =
      fullPgdStep fPGD (closedLoopState fPGD K ζ₀ ζHat αHat m) (affineOutputFeedback K αHat
        (fun j ↦ outputMatrix n d *ᵥ closedLoopPrefix fPGD K ζ₀ ζHat αHat m j.val)
        (trueOutput ζHat) ⟨m, Nat.lt_succ_of_lt hm⟩) := by
  have hnot : ¬ m + 1 ≤ m := Nat.not_succ_le_self _
  change closedLoopPrefix fPGD K ζ₀ ζHat αHat (m + 1) (m + 1) = _
  dsimp only [closedLoopPrefix]; simp only [hnot, ↓reduceIte, hm, ↓reduceDIte, closedLoopState]

/-- Bundled finite-horizon closed-loop trajectory `(ζ, α)` under causal affine output feedback. -/
def closedLoopRollout {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (ζ₀ : StateIdx n d → ℝ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ)
    (αHat : Fin (N + 1) → ℝ) : (Fin (N + 1) → StateIdx n d → ℝ) × (Fin (N + 1) → ℝ) :=
  let ζ : Fin (N + 1) → StateIdx n d → ℝ := fun k ↦ closedLoopState fPGD K ζ₀ ζHat αHat k.val
  (ζ, affineOutputFeedback K αHat (trueOutput ζ) (trueOutput ζHat))

private lemma affineOutputFeedback_congr_prefix {N n : ℕ}
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (αHat : Fin (N + 1) → ℝ) (y₁ y₂ yHat : Fin (N + 1) → Fin n → ℝ) (k : Fin (N + 1))
    (hy : ∀ j ≤ k, y₁ j = y₂ j) :
    affineOutputFeedback K αHat y₁ yHat k = affineOutputFeedback K αHat y₂ yHat k := by
  rw [affineOutputFeedback_def, affineOutputFeedback_def]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hy j (Finset.mem_Iic.mp hj)]

/-- Well-posedness of closed-loop PGD rollouts: unique existence matching `closedLoopRollout`. -/
theorem existsUnique_closedLoopRollout {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ)
    (ζ₀ : StateIdx n d → ℝ) (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ) :
    ∃! p : (Fin (N + 1) → StateIdx n d → ℝ) × (Fin (N + 1) → ℝ),
      p.1 0 = ζ₀ ∧ IsTrueRollout fPGD N p.1 p.2 ∧ ∀ k : Fin (N + 1),
        p.2 k = affineOutputFeedback K αHat (trueOutput p.1) (trueOutput ζHat) k := by
  refine ⟨closedLoopRollout fPGD K ζ₀ ζHat αHat, ⟨?_, ?_, fun _ ↦ rfl⟩, ?_⟩
  · change closedLoopState fPGD K ζ₀ ζHat αHat (0 : Fin (N + 1)).val = ζ₀
    rw [Fin.val_zero]; rfl
  · intro k
    have ha := affineOutputFeedback_congr_prefix K αHat
      (fun j ↦ outputMatrix n d *ᵥ closedLoopPrefix fPGD K ζ₀ ζHat αHat k.val j.val)
      (trueOutput (closedLoopRollout fPGD K ζ₀ ζHat αHat).1) (trueOutput ζHat) k.castSucc
      fun j hj ↦ by
        have hjle : j.val ≤ k.val := Fin.le_def.mp hj
        rw [closedLoopPrefix_eq_state fPGD K ζ₀ ζHat αHat hjle]; rfl
    change closedLoopState fPGD K ζ₀ ζHat αHat k.succ.val = _
    rw [Fin.val_succ, closedLoopState_succ_lt fPGD K ζ₀ ζHat αHat k.isLt]
    exact congrArg (fullPgdStep fPGD _) ha
  · rintro ⟨ζ, α⟩ ⟨hinit, hroll, hfb⟩; dsimp only at hinit hroll hfb
    have hζ : ζ = (closedLoopRollout fPGD K ζ₀ ζHat αHat).1 := by
      have hstrong : ∀ m (hm : m < N + 1),
          ζ ⟨m, hm⟩ = (closedLoopRollout fPGD K ζ₀ ζHat αHat).1 ⟨m, hm⟩ := by
        intro m; induction m using Nat.strong_induction_on with | ind m ih =>
          intro hm; rcases m with _ | m
          · simpa [closedLoopRollout, closedLoopState, closedLoopPrefix] using hinit
          · have hmN : m < N := Nat.lt_of_succ_lt_succ hm
            have haeq := affineOutputFeedback_congr_prefix K αHat (trueOutput ζ)
              (fun j ↦ outputMatrix n d *ᵥ closedLoopPrefix fPGD K ζ₀ ζHat αHat m j.val)
              (trueOutput ζHat) ⟨m, Nat.lt_of_succ_lt hm⟩ fun j hj ↦ by
                have hjle : j.val ≤ m := Fin.le_def.mp hj
                have hih := ih j.val (by omega) (by omega)
                rw [show (⟨j.val, by omega⟩ : Fin (N + 1)) = j from Fin.ext rfl] at hih
                rw [closedLoopPrefix_eq_state fPGD K ζ₀ ζHat αHat hjle]
                simp [trueOutput_def, hih]; rfl
            have hprev := ih m (Nat.lt_succ_self m) (Nat.lt_of_succ_lt hm)
            rw [show (⟨m + 1, hm⟩ : Fin (N + 1)) = (⟨m, hmN⟩ : Fin N).succ from rfl,
              hroll ⟨m, hmN⟩, show (⟨m, hmN⟩ : Fin N).castSucc = ⟨m, Nat.lt_of_succ_lt hm⟩ from rfl,
              hprev, hfb ⟨m, Nat.lt_of_succ_lt hm⟩, haeq]
            change fullPgdStep fPGD (closedLoopState fPGD K ζ₀ ζHat αHat m) _ =
              closedLoopState fPGD K ζ₀ ζHat αHat (m + 1)
            exact (closedLoopState_succ_lt fPGD K ζ₀ ζHat αHat hmN).symm
      exact funext fun k ↦ hstrong k.val k.isLt
    exact Prod.ext hζ (funext fun k ↦ by change α k = _; rw [hfb k, hζ]; rfl)

end SteplengthAndFeedback

/-! ### 3. Jacobian Linearization, Linearization Error, and Stacked LTV Matrices -/

section LinearizationAndStacking

/-- State Jacobian matrix `A(ζHat, αHat) = ∂f/∂ζ(ζHat, αHat)` via `fderiv`. -/
noncomputable def jacobianState {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) : Matrix (StateIdx n d) (StateIdx n d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun ζ ↦ f ζ αHat) ζHat (Pi.single j 1) i
lemma jacobianState_def {n d : ℕ} (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) : jacobianState f ζHat αHat =
      Matrix.of fun i j ↦ fderiv ℝ (fun ζ ↦ f ζ αHat) ζHat (Pi.single j 1) i := rfl
@[simp, grind =] lemma jacobianState_apply {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) (i j : StateIdx n d) :
    jacobianState f ζHat αHat i j = fderiv ℝ (fun ζ ↦ f ζ αHat) ζHat (Pi.single j 1) i := rfl

/-- Control Jacobian column matrix `B(ζHat, αHat) = ∂f/∂α(ζHat, αHat)` via `fderiv`. -/
noncomputable def jacobianControl {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) : Matrix (StateIdx n d) Unit ℝ :=
  Matrix.of fun i _ ↦ fderiv ℝ (fun α ↦ f ζHat α) αHat 1 i
lemma jacobianControl_def {n d : ℕ} (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) : jacobianControl f ζHat αHat =
      Matrix.of fun i _ ↦ fderiv ℝ (fun α ↦ f ζHat α) αHat 1 i := rfl
@[simp, grind =] lemma jacobianControl_apply {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) (i : StateIdx n d) (u : Unit) :
    jacobianControl f ζHat αHat i u = fderiv ℝ (fun α ↦ f ζHat α) αHat 1 i := rfl

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
  ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem jacobianState_mulVec {n d : ℕ} (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) (Δζ : StateIdx n d → ℝ) :
    jacobianState f ζHat αHat *ᵥ Δζ = fderiv ℝ (fun ζ ↦ f ζ αHat) ζHat Δζ := by
  let D := fderiv ℝ (fun ζ ↦ f ζ αHat) ζHat
  have hlin : D Δζ = ∑ j : StateIdx n d, Δζ j • D (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_single Δζ]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ D.map_smul (Δζ j) (Pi.single j 1)
  ext i; rw [mulVec, dotProduct, hlin, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change jacobianState f ζHat αHat i j * Δζ j = Δζ j * D (Pi.single j 1) i
    rw [jacobianState_apply, mul_comm]

theorem jacobianControl_mulVec {n d : ℕ} (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : StateIdx n d → ℝ) (αHat : ℝ) (Δα : Unit → ℝ) :
    jacobianControl f ζHat αHat *ᵥ Δα = fderiv ℝ (fun α ↦ f ζHat α) αHat (Δα ()) := by
  let D := fderiv ℝ (fun α ↦ f ζHat α) αHat
  ext i; have hsmul : D (Δα ()) = Δα () • D 1 := by
    simpa [smul_eq_mul, mul_one] using D.map_smul (Δα ()) (1 : ℝ)
  change ∑ u : Unit, jacobianControl f ζHat αHat i u * Δα u = D (Δα ()) i
  rw [Fintype.sum_unique, PUnit.default_eq_unit, jacobianControl_apply, hsmul]
  dsimp only [D]; simp [mul_comm]

theorem fderiv_prod_eq_jacobianState_add_jacobianControl {n d : ℕ}
    {f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ)} {ζHat : StateIdx n d → ℝ} {αHat : ℝ}
    (hf : DifferentiableAt ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζHat, αHat))
    (Δζ : StateIdx n d → ℝ) (Δα : ℝ) :
    fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζHat, αHat) (Δζ, Δα) =
      jacobianState f ζHat αHat *ᵥ Δζ + jacobianControl f ζHat αHat *ᵥ (fun _ ↦ Δα) := by
  let F : (StateIdx n d → ℝ) × ℝ → (StateIdx n d → ℝ) := fun p ↦ f p.1 p.2
  have hζ := (hf.hasFDerivAt.comp ζHat (hasFDerivAt_prodMk_left (𝕜 := ℝ) ζHat αHat)).fderiv
  have hα := (hf.hasFDerivAt.comp αHat (hasFDerivAt_prodMk_right (𝕜 := ℝ) ζHat αHat)).fderiv
  have hFζ : (F ∘ fun e ↦ (e, αHat)) = fun ζ ↦ f ζ αHat := rfl
  have hFα : (F ∘ Prod.mk ζHat) = fun α ↦ f ζHat α := rfl
  change fderiv ℝ (F ∘ fun e ↦ (e, αHat)) ζHat = _ at hζ
  change fderiv ℝ (F ∘ Prod.mk ζHat) αHat = _ at hα
  rw [hFζ] at hζ; rw [hFα] at hα
  rw [jacobianState_mulVec, jacobianControl_mulVec, hζ, hα]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [← map_add]; simp

theorem jacobianState_fullPgdStep_inr {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {ζHat : StateIdx n d → ℝ} {αHat : ℝ}
    (hdiff : DifferentiableAt ℝ (fun ζ ↦ fullPgdStep fPGD ζ αHat) ζHat)
    (j : Fin d) (l : StateIdx n d) :
    jacobianState (fullPgdStep fPGD) ζHat αHat (Sum.inr j) l =
      if l = Sum.inr j then 1 else 0 := by
  let p : (StateIdx n d → ℝ) →L[ℝ] ℝ :=
    { toFun := fun ζ ↦ ζ (Sum.inr j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, cont := continuous_apply _ }
  have hp := (p.hasFDerivAt.comp ζHat hdiff.hasFDerivAt).fderiv
  have heq : (⇑p ∘ fun ζ ↦ fullPgdStep fPGD ζ αHat) = ⇑p := rfl
  rw [heq, p.hasFDerivAt.fderiv] at hp
  simpa [jacobianState_apply, p, Pi.single_apply, eq_comm] using
    congrArg (fun L : (StateIdx n d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single l 1)) hp.symm

theorem jacobianControl_fullPgdStep_inr {n d : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {ζHat : StateIdx n d → ℝ} {αHat : ℝ}
    (hdiff : DifferentiableAt ℝ (fun α ↦ fullPgdStep fPGD ζHat α) αHat)
    (j : Fin d) (u : Unit) :
    jacobianControl (fullPgdStep fPGD) ζHat αHat (Sum.inr j) u = 0 := by
  let p : (StateIdx n d → ℝ) →L[ℝ] ℝ :=
    { toFun := fun ζ ↦ ζ (Sum.inr j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, cont := continuous_apply _ }
  have hp := (p.hasFDerivAt.comp αHat hdiff.hasFDerivAt).fderiv
  have heq : (⇑p ∘ fun α ↦ fullPgdStep fPGD ζHat α) = fun _ ↦ ζHat (Sum.inr j) := rfl
  rw [heq, (hasFDerivAt_const (ζHat (Sum.inr j)) αHat).fderiv] at hp
  simpa [jacobianControl_apply, p] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hp.symm

/-- First-order Taylor remainder `r(ζ, α, ζHat, αHat)` for dynamics `f`. -/
noncomputable def linearizationError {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζ : StateIdx n d → ℝ) (α : ℝ) (ζHat : StateIdx n d → ℝ) (αHat : ℝ) : StateIdx n d → ℝ :=
  f ζ α - f ζHat αHat -
    jacobianState f ζHat αHat *ᵥ (ζ - ζHat) - jacobianControl f ζHat αHat *ᵥ (fun _ ↦ α - αHat)

lemma linearizationError_def {n d : ℕ} (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζ : StateIdx n d → ℝ) (α : ℝ) (ζHat : StateIdx n d → ℝ) (αHat : ℝ) :
    linearizationError f ζ α ζHat αHat = f ζ α - f ζHat αHat -
      jacobianState f ζHat αHat *ᵥ (ζ - ζHat) -
      jacobianControl f ζHat αHat *ᵥ (fun _ ↦ α - αHat) := rfl

theorem stateError_succ_eq_ltv {n d : ℕ} (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζ ζHat : StateIdx n d → ℝ) (α αHat : ℝ) :
    f ζ α - f ζHat αHat = jacobianState f ζHat αHat *ᵥ (ζ - ζHat) +
      jacobianControl f ζHat αHat *ᵥ (fun _ ↦ α - αHat) + linearizationError f ζ α ζHat αHat := by
  rw [linearizationError_def]; abel

/-- Combined linearization and proxy-smoothing disturbance for comparing `fTrue` against `fRef`.
-/
noncomputable def smoothedLinearizationDisturbance {n d : ℕ}
    (fTrue fRef : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζ : StateIdx n d → ℝ) (α : ℝ) (ζHat : StateIdx n d → ℝ) (αHat : ℝ) : StateIdx n d → ℝ :=
  linearizationError fRef ζ α ζHat αHat +
    (fTrue ζ α - fRef ζ α) + (fRef ζHat αHat - fTrue ζHat αHat)

lemma smoothedLinearizationDisturbance_def {n d : ℕ}
    (fTrue fRef : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζ : StateIdx n d → ℝ) (α : ℝ) (ζHat : StateIdx n d → ℝ) (αHat : ℝ) :
    smoothedLinearizationDisturbance fTrue fRef ζ α ζHat αHat =
      linearizationError fRef ζ α ζHat αHat +
        (fTrue ζ α - fRef ζ α) + (fRef ζHat αHat - fTrue ζHat αHat) := rfl

theorem stateError_succ_eq_smoothed_ltv {n d : ℕ}
    (fTrue fRef : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζ ζHat : StateIdx n d → ℝ) (α αHat : ℝ) :
    fTrue ζ α - fTrue ζHat αHat = jacobianState fRef ζHat αHat *ᵥ (ζ - ζHat) +
      jacobianControl fRef ζHat αHat *ᵥ (fun _ ↦ α - αHat) +
      smoothedLinearizationDisturbance fTrue fRef ζ α ζHat αHat := by
  rw [smoothedLinearizationDisturbance_def, linearizationError_def]; abel

section StackedMatrices

/-- Block-diagonal state matrix `blkdiag(A_0, ..., A_{N-1}, 0)`. -/
def stackedA {N : ℕ} {s R : Type*} [Zero R] (A : Fin N → Matrix s s R) :
    Matrix (Fin (N + 1) × s) (Fin (N + 1) × s) R :=
  Matrix.blockDiagMatrixSeq fun k : Fin (N + 1) ↦ if h : k.val < N then A ⟨k.val, h⟩ else 0
lemma stackedA_def {N : ℕ} {s R : Type*} [Zero R] (A : Fin N → Matrix s s R) : stackedA A =
    Matrix.blockDiagMatrixSeq fun k : Fin (N + 1) ↦ if h : k.val < N then A ⟨k.val, h⟩ else 0 :=
  rfl
@[simp, grind =] lemma stackedA_apply {N : ℕ} {s R : Type*} [Zero R] (A : Fin N → Matrix s s R)
    (p q : Fin (N + 1) × s) : stackedA A p q =
      if p.1 = q.1 then if h : p.1.val < N then A ⟨p.1.val, h⟩ p.2 q.2 else 0 else 0 := by
  rw [stackedA_def, Matrix.blockDiagMatrixSeq_apply]; split_ifs <;> rfl
theorem isBlockLowerTriangular_stackedA {N : ℕ} {s R : Type*} [Zero R]
    (A : Fin N → Matrix s s R) : (stackedA A).IsBlockLowerTriangular :=
  fun _ _ _ _ hlt ↦ by simp [hlt.ne]
theorem stackedA_mulVec_stackVec {N : ℕ} {s R : Type*} [Semiring R] [Fintype s]
    (A : Fin N → Matrix s s R) (x : Fin (N + 1) → s → R) :
    stackedA A *ᵥ Matrix.stackVec x = Matrix.stackVec fun k : Fin (N + 1) ↦
      if h : k.val < N then A ⟨k.val, h⟩ *ᵥ x k else 0 := by
  rw [stackedA_def, Matrix.blockDiagMatrixSeq_mulVec_stackVec]
  ext ⟨k, i⟩; by_cases h : k.val < N <;> simp [h]

/-- Block-diagonal control matrix `blkdiag(B_0, ..., B_{N-1}, 0)`. -/
def stackedB {N : ℕ} {s u R : Type*} [Zero R] (B : Fin N → Matrix s u R) :
    Matrix (Fin (N + 1) × s) (Fin (N + 1) × u) R :=
  Matrix.blockDiagMatrixSeq fun k : Fin (N + 1) ↦ if h : k.val < N then B ⟨k.val, h⟩ else 0
lemma stackedB_def {N : ℕ} {s u R : Type*} [Zero R] (B : Fin N → Matrix s u R) : stackedB B =
    Matrix.blockDiagMatrixSeq fun k : Fin (N + 1) ↦ if h : k.val < N then B ⟨k.val, h⟩ else 0 :=
  rfl
@[simp, grind =] lemma stackedB_apply {N : ℕ} {s u R : Type*} [Zero R] (B : Fin N → Matrix s u R)
    (p : Fin (N + 1) × s) (q : Fin (N + 1) × u) : stackedB B p q =
      if p.1 = q.1 then if h : p.1.val < N then B ⟨p.1.val, h⟩ p.2 q.2 else 0 else 0 := by
  rw [stackedB_def, Matrix.blockDiagMatrixSeq_apply]; split_ifs <;> rfl
theorem isBlockLowerTriangular_stackedB {N : ℕ} {s u R : Type*} [Zero R]
    (B : Fin N → Matrix s u R) : (stackedB B).IsBlockLowerTriangular :=
  fun _ _ _ _ hlt ↦ by simp [hlt.ne]
theorem stackedB_mulVec_stackVec {N : ℕ} {s u R : Type*} [Semiring R] [Fintype u]
    (B : Fin N → Matrix s u R) (v : Fin (N + 1) → u → R) :
    stackedB B *ᵥ Matrix.stackVec v = Matrix.stackVec fun k : Fin (N + 1) ↦
      if h : k.val < N then B ⟨k.val, h⟩ *ᵥ v k else 0 := by
  rw [stackedB_def, Matrix.blockDiagMatrixSeq_mulVec_stackVec]
  ext ⟨k, i⟩; by_cases h : k.val < N <;> simp [h]

/-- Repeated block-diagonal output matrix `blkdiag(C, ..., C)` across `N + 1` time steps. -/
def stackedC (N : ℕ) {y s R : Type*} [Zero R] (C : Matrix y s R) :
    Matrix (Fin (N + 1) × y) (Fin (N + 1) × s) R := Matrix.blockDiagRepeat (κ := Fin (N + 1)) C
lemma stackedC_def (N : ℕ) {y s R : Type*} [Zero R] (C : Matrix y s R) :
    stackedC N C = Matrix.blockDiagRepeat (κ := Fin (N + 1)) C := rfl
@[simp, grind =] lemma stackedC_apply (N : ℕ) {y s R : Type*} [Zero R] (C : Matrix y s R)
    (p : Fin (N + 1) × y) (q : Fin (N + 1) × s) :
    stackedC N C p q = if p.1 = q.1 then C p.2 q.2 else 0 := rfl
theorem isBlockLowerTriangular_stackedC (N : ℕ) {y s R : Type*} [Zero R] (C : Matrix y s R) :
    (stackedC N C).IsBlockLowerTriangular := fun _ _ _ _ hlt ↦ by simp [hlt.ne]
theorem stackedC_mulVec_stackVec (N : ℕ) {y s R : Type*} [Semiring R] [Fintype s]
    (C : Matrix y s R) (x : Fin (N + 1) → s → R) : stackedC N C *ᵥ Matrix.stackVec x =
      Matrix.stackVec fun k ↦ C *ᵥ x k := Matrix.blockDiagRepeat_mulVec_stackVec C x

/-- Strict block downshift operator `Z` shifting block `k` down to `k + 1`. -/
def downshiftZ (T : ℕ) (s R : Type*) [Zero R] [One R] [DecidableEq s] :
    Matrix (Fin T × s) (Fin T × s) R :=
  Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0
lemma downshiftZ_def (T : ℕ) (s R : Type*) [Zero R] [One R] [DecidableEq s] :
    downshiftZ T s R =
      Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 := rfl
@[simp, grind =] lemma downshiftZ_apply (T : ℕ) (s R : Type*) [Zero R] [One R] [DecidableEq s]
    (p q : Fin T × s) :
    downshiftZ T s R p q = if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 := rfl
theorem isStrictBlockLowerTriangular_downshiftZ (T : ℕ) (s R : Type*)
    [Zero R] [One R] [DecidableEq s] : (downshiftZ T s R).IsStrictBlockLowerTriangular :=
  fun _ _ _ _ hle ↦ by simp [Nat.ne_of_lt (Nat.lt_succ_of_le (Fin.le_def.mp hle))]

@[simp] lemma downshiftZ_mulVec_zero {N : ℕ} {s R : Type*} [Semiring R] [Fintype s] [DecidableEq s]
    (v : Fin (N + 1) × s → R) (i : s) :
    (downshiftZ (N + 1) s R *ᵥ v) (0, i) = 0 := by simp [mulVec, dotProduct]
@[simp] lemma downshiftZ_mulVec_succ {N : ℕ} {s R : Type*} [Semiring R] [Fintype s] [DecidableEq s]
    (v : Fin (N + 1) × s → R) (k : Fin N) (i : s) :
    (downshiftZ (N + 1) s R *ᵥ v) (k.succ, i) = v (k.castSucc, i) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k.castSucc]
  · rw [Finset.sum_eq_single i]
    · simp [Fin.succ, Fin.castSucc]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro m _ hm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (k.succ : Fin (N + 1)).val ≠ m.val + 1 := fun hval ↦
      hm (Fin.ext (by simpa [Fin.succ, Fin.castSucc] using hval.symm))
    simp only [downshiftZ_apply, hne, false_and, ↓reduceIte, zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k.castSucc))

theorem downshiftZ_mulVec_stackVec {N : ℕ} {s R : Type*} [Semiring R] [Fintype s] [DecidableEq s]
    (x : Fin (N + 1) → s → R) : downshiftZ (N + 1) s R *ᵥ Matrix.stackVec x =
      Matrix.stackVec (Fin.cases (0 : s → R) fun k : Fin N ↦ x k.castSucc) := by
  ext p; rcases p with ⟨k, i⟩; refine Fin.cases ?_ ?_ k <;> simp

/-- Stacked disturbance vector `d_stack = (Δζ₀, d₀, ..., d_{N-1})`. -/
def stackedDisturbance {N : ℕ} {s R : Type*} (Δζ₀ : s → R) (d : Fin N → s → R) :
    Fin (N + 1) × s → R := Matrix.stackVec (Fin.cases Δζ₀ d)
lemma stackedDisturbance_def {N : ℕ} {s R : Type*} (Δζ₀ : s → R) (d : Fin N → s → R) :
    stackedDisturbance Δζ₀ d = Matrix.stackVec (Fin.cases Δζ₀ d) := rfl
@[simp, grind =] lemma stackedDisturbance_zero {N : ℕ} {s R : Type*} (Δζ₀ : s → R)
    (d : Fin N → s → R) (i : s) : stackedDisturbance Δζ₀ d (0, i) = Δζ₀ i := rfl
@[simp, grind =] lemma stackedDisturbance_succ {N : ℕ} {s R : Type*} (Δζ₀ : s → R)
    (d : Fin N → s → R) (k : Fin N) (i : s) : stackedDisturbance Δζ₀ d (k.succ, i) = d k i := rfl

/-- Stacked block-diagonal state Jacobian `blkdiag(A_0, ..., A_{N-1}, 0)`. -/
noncomputable def stackedJacobianState {n d N : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × StateIdx n d) (Fin (N + 1) × StateIdx n d) ℝ :=
  stackedA fun k : Fin N ↦ jacobianState f (ζHat k.castSucc) (αHat k.castSucc)

/-- Stacked block-diagonal control Jacobian `blkdiag(B_0, ..., B_{N-1}, 0)`. -/
noncomputable def stackedJacobianControl {n d N : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × StateIdx n d) (Fin (N + 1) × Unit) ℝ :=
  stackedB fun k : Fin N ↦ jacobianControl f (ζHat k.castSucc) (αHat k.castSucc)

/-- Stacked repeated output matrix `blkdiag(C, ..., C)` across `N + 1` steps. -/
def stackedOutputMatrix (N n d : ℕ) : Matrix (Fin (N + 1) × Fin n)
    (Fin (N + 1) × StateIdx n d) ℝ := stackedC N (outputMatrix n d)

/-- Equivalence between step-by-step LTV error dynamics and the stacked downshift equation. -/
theorem stackedStateError_eq_downshift_iff {N : ℕ} {s u R : Type*}
    [CommRing R] [Fintype s] [DecidableEq s] [Fintype u]
    (A : Fin N → Matrix s s R) (B : Fin N → Matrix s u R)
    (Δζ : Fin (N + 1) → s → R) (Δα : Fin (N + 1) → u → R) (d : Fin N → s → R) :
    (∀ k : Fin N, Δζ k.succ = A k *ᵥ Δζ k.castSucc + B k *ᵥ Δα k.castSucc + d k) ↔
      Matrix.stackVec Δζ = (downshiftZ (N + 1) s R * stackedA A) *ᵥ Matrix.stackVec Δζ +
        (downshiftZ (N + 1) s R * stackedB B) *ᵥ Matrix.stackVec Δα +
        stackedDisturbance (Δζ 0) d := by
  have hA : (downshiftZ (N + 1) s R * stackedA A) *ᵥ Matrix.stackVec Δζ =
      Matrix.stackVec (Fin.cases (0 : s → R) fun k : Fin N ↦ A k *ᵥ Δζ k.castSucc) := by
    rw [← mulVec_mulVec, stackedA_mulVec_stackVec, downshiftZ_mulVec_stackVec]
    ext p; rcases p with ⟨k, i⟩; exact Fin.cases rfl (fun m ↦ by simp [Fin.castSucc]) k
  have hB : (downshiftZ (N + 1) s R * stackedB B) *ᵥ Matrix.stackVec Δα =
      Matrix.stackVec (Fin.cases (0 : s → R) fun k : Fin N ↦ B k *ᵥ Δα k.castSucc) := by
    rw [← mulVec_mulVec, stackedB_mulVec_stackVec, downshiftZ_mulVec_stackVec]
    ext p; rcases p with ⟨k, i⟩; exact Fin.cases rfl (fun m ↦ by simp [Fin.castSucc]) k
  rw [hA, hB]; refine ⟨fun hstep ↦ ?_, fun hstack m ↦ ?_⟩
  · ext p; rcases p with ⟨k, i⟩
    exact Fin.cases (by simp) (fun m ↦ by simpa using congrFun (hstep m) i) k
  · ext i; simpa using congrFun hstack (m.succ, i)

/-- Equivalence between causal output error feedback and `Δα_stack = K *ᵥ C_stack *ᵥ Δζ_stack`.
-/
theorem stackedControlError_eq_stackedGainMatrix_iff {N n d : ℕ}
    {K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ} (hK : K.IsBlockLowerTriangular)
    (ζ ζHat : Fin (N + 1) → StateIdx n d → ℝ) (α αHat : Fin (N + 1) → ℝ) :
    (∀ k : Fin (N + 1), α k = affineOutputFeedback K αHat (trueOutput ζ) (trueOutput ζHat) k) ↔
      stackScalar (α - αHat) =
        K *ᵥ (stackedOutputMatrix N n d *ᵥ Matrix.stackVec (ζ - ζHat)) := by
  have hC : stackedOutputMatrix N n d *ᵥ Matrix.stackVec (ζ - ζHat) =
      Matrix.stackVec (fun j ↦ trueOutput ζ j - trueOutput ζHat j) := by
    rw [stackedOutputMatrix, stackedC_mulVec_stackVec]
    congr 1; funext j; simp [trueOutput_def, mulVec_sub]
  rw [hC]; refine ⟨fun hfb ↦ ?_, fun hmat k ↦ ?_⟩
  · ext ⟨k, ⟨⟩⟩
    have hk := affineOutputFeedback_sub_eq_mulVec hK αHat (trueOutput ζ) (trueOutput ζHat) k
    rw [← hfb k] at hk; simpa using hk
  · have hk := congrFun hmat (k, ())
    have hfb := affineOutputFeedback_sub_eq_mulVec hK αHat (trueOutput ζ) (trueOutput ζHat) k
    simp only [stackScalar_apply, Pi.sub_apply] at hk; linarith

end StackedMatrices
end LinearizationAndStacking

/-! ### 4. System Response Parameterization and Zhou–Tzoumas Bijection -/

section SystemLevelSynthesis

variable {T : ℕ} {s u y R : Type*}

/-- Closed-loop system response `Φ = [[Φ_{ζd}, Φ_{ζv}], [Φ_{αd}, Φ_{αv}]]`. -/
@[ext]
structure SystemResponse (T : ℕ) (s u y R : Type*) where
  /-- State-to-disturbance block `Φ_{ζd}`. -/
  zd : Matrix (Fin T × s) (Fin T × s) R
  /-- State-to-output-noise block `Φ_{ζv}`. -/
  zv : Matrix (Fin T × s) (Fin T × y) R
  /-- Control-to-disturbance block `Φ_{αd}`. -/
  ad : Matrix (Fin T × u) (Fin T × s) R
  /-- Control-to-output-noise block `Φ_{αv}`. -/
  av : Matrix (Fin T × u) (Fin T × y) R

namespace SystemResponse

/-- Assemble the four blocks of `Φ` into a single partitioned block matrix. -/
def toBlockMatrix (Φ : SystemResponse T s u y R) :
    Matrix ((Fin T × s) ⊕ (Fin T × u)) ((Fin T × s) ⊕ (Fin T × y)) R :=
  Matrix.fromBlocks Φ.zd Φ.zv Φ.ad Φ.av
lemma toBlockMatrix_def (Φ : SystemResponse T s u y R) :
    Φ.toBlockMatrix = Matrix.fromBlocks Φ.zd Φ.zv Φ.ad Φ.av := rfl

/-- Causality condition asserting that all four blocks of `Φ` are block lower-triangular. -/
def IsBlockLowerTriangular [Zero R] (Φ : SystemResponse T s u y R) : Prop :=
  Φ.zd.IsBlockLowerTriangular ∧ Φ.zv.IsBlockLowerTriangular ∧
    Φ.ad.IsBlockLowerTriangular ∧ Φ.av.IsBlockLowerTriangular
lemma isBlockLowerTriangular_def [Zero R] (Φ : SystemResponse T s u y R) :
    Φ.IsBlockLowerTriangular = (Φ.zd.IsBlockLowerTriangular ∧ Φ.zv.IsBlockLowerTriangular ∧
      Φ.ad.IsBlockLowerTriangular ∧ Φ.av.IsBlockLowerTriangular) := rfl
@[simp, grind =] lemma isBlockLowerTriangular_iff [Zero R] {Φ : SystemResponse T s u y R} :
    Φ.IsBlockLowerTriangular ↔ Φ.zd.IsBlockLowerTriangular ∧ Φ.zv.IsBlockLowerTriangular ∧
      Φ.ad.IsBlockLowerTriangular ∧ Φ.av.IsBlockLowerTriangular := Iff.rfl

/-- Admissibility of `Φ` under the affine SLP constraints. -/
def IsSLSSystemResponse [Ring R] [Fintype s] [DecidableEq s] [Fintype u] [Fintype y]
    (Z A : Matrix (Fin T × s) (Fin T × s) R) (B : Matrix (Fin T × s) (Fin T × u) R)
    (C : Matrix (Fin T × y) (Fin T × s) R) (Φ : SystemResponse T s u y R) : Prop :=
  Matrix.fromCols (1 - Z * A) (-(Z * B)) * Φ.toBlockMatrix = Matrix.fromCols 1 0 ∧
  Φ.toBlockMatrix * Matrix.fromRows (1 - Z * A) (-C) = Matrix.fromRows 1 0 ∧
  Φ.IsBlockLowerTriangular
lemma isSLSSystemResponse_def [Ring R] [Fintype s] [DecidableEq s] [Fintype u] [Fintype y]
    (Z A : Matrix (Fin T × s) (Fin T × s) R) (B : Matrix (Fin T × s) (Fin T × u) R)
    (C : Matrix (Fin T × y) (Fin T × s) R) (Φ : SystemResponse T s u y R) :
    Φ.IsSLSSystemResponse Z A B C =
      (Matrix.fromCols (1 - Z * A) (-(Z * B)) * Φ.toBlockMatrix = Matrix.fromCols 1 0 ∧
       Φ.toBlockMatrix * Matrix.fromRows (1 - Z * A) (-C) = Matrix.fromRows 1 0 ∧
       Φ.IsBlockLowerTriangular) := rfl
@[simp, grind =] lemma isSLSSystemResponse_iff [Ring R] [Fintype s] [DecidableEq s] [Fintype u]
    [Fintype y] {Z A : Matrix (Fin T × s) (Fin T × s) R} {B : Matrix (Fin T × s) (Fin T × u) R}
    {C : Matrix (Fin T × y) (Fin T × s) R} {Φ : SystemResponse T s u y R} :
    Φ.IsSLSSystemResponse Z A B C ↔
      Matrix.fromCols (1 - Z * A) (-(Z * B)) * Φ.toBlockMatrix = Matrix.fromCols 1 0 ∧
      Φ.toBlockMatrix * Matrix.fromRows (1 - Z * A) (-C) = Matrix.fromRows 1 0 ∧
      Φ.IsBlockLowerTriangular := Iff.rfl

theorem isSLSSystemResponse_iff_blocks [Ring R] [Fintype s] [DecidableEq s] [Fintype u]
    [Fintype y] {Z A : Matrix (Fin T × s) (Fin T × s) R} {B : Matrix (Fin T × s) (Fin T × u) R}
    {C : Matrix (Fin T × y) (Fin T × s) R} {Φ : SystemResponse T s u y R} :
    Φ.IsSLSSystemResponse Z A B C ↔
      ((1 - Z * A) * Φ.zd - (Z * B) * Φ.ad = 1 ∧ (1 - Z * A) * Φ.zv - (Z * B) * Φ.av = 0 ∧
       Φ.zd * (1 - Z * A) - Φ.zv * C = 1 ∧ Φ.ad * (1 - Z * A) - Φ.av * C = 0 ∧
       Φ.IsBlockLowerTriangular) := by
  rw [isSLSSystemResponse_iff, SystemResponse.toBlockMatrix_def, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_ext_iff, Matrix.fromRows_ext_iff]
  simp only [Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg]; tauto

end SystemResponse

section Bijection

/-- Output feedback gain recovered from a system response:
`K = Φ_{αv} - Φ_{αd} Φ_{ζd}⁻¹ Φ_{ζv}`. -/
noncomputable def gainFromSysResp [CommRing R] [Fintype s] [DecidableEq s]
    (Φ : SystemResponse T s u y R) : Matrix (Fin T × u) (Fin T × y) R :=
  Φ.av - Φ.ad * Φ.zd⁻¹ * Φ.zv
lemma gainFromSysResp_def [CommRing R] [Fintype s] [DecidableEq s]
    (Φ : SystemResponse T s u y R) : gainFromSysResp Φ = Φ.av - Φ.ad * Φ.zd⁻¹ * Φ.zv := rfl

section FixedDims

variable [CommRing R] [Fintype s] [DecidableEq s] [Fintype u] [Fintype y]

/-- Closed-loop denominator matrix `I - Z A - Z B K C`. -/
def sysRespClosedLoopDenom (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) : Matrix (Fin T × s) (Fin T × s) R :=
  1 - Z * A - Z * B * K * C
lemma sysRespClosedLoopDenom_def (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) :
    sysRespClosedLoopDenom Z A B C K = 1 - Z * A - Z * B * K * C := rfl

omit [DecidableEq s] in
theorem isStrictBlockLowerTriangular_closedLoopSub {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {K : Matrix (Fin T × u) (Fin T × y) R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hK : K.IsBlockLowerTriangular) :
    (Z * A + Z * B * K * C).IsStrictBlockLowerTriangular :=
  (hZ.mul_left hA).add (by simpa [Matrix.mul_assoc] using hZ.mul_left ((hB.mul hK).mul hC))

theorem isUnit_sysRespClosedLoopDenom {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {K : Matrix (Fin T × u) (Fin T × y) R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hK : K.IsBlockLowerTriangular) :
    IsUnit (sysRespClosedLoopDenom Z A B C K) := by
  rw [sysRespClosedLoopDenom_def, sub_sub]
  exact (isStrictBlockLowerTriangular_closedLoopSub hZ hA hB hC hK).isUnit_one_sub

theorem isBlockLowerTriangular_sysRespClosedLoopDenom_inv {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {K : Matrix (Fin T × u) (Fin T × y) R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hK : K.IsBlockLowerTriangular) :
    ((sysRespClosedLoopDenom Z A B C K)⁻¹).IsBlockLowerTriangular := by
  rw [sysRespClosedLoopDenom_def, sub_sub]
  exact (isStrictBlockLowerTriangular_closedLoopSub
    hZ hA hB hC hK).isBlockLowerTriangular_one_sub_inv

/-- System response `Φ(K)` induced by causal output feedback gain `K`. -/
noncomputable def sysRespFromGain (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) : SystemResponse T s u y R :=
  let M := (sysRespClosedLoopDenom Z A B C K)⁻¹
  { zd := M, zv := M * Z * B * K, ad := K * C * M, av := K * C * M * Z * B * K + K }
lemma sysRespFromGain_def (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) : sysRespFromGain Z A B C K =
      { zd := (sysRespClosedLoopDenom Z A B C K)⁻¹
        zv := (sysRespClosedLoopDenom Z A B C K)⁻¹ * Z * B * K
        ad := K * C * (sysRespClosedLoopDenom Z A B C K)⁻¹
        av := K * C * (sysRespClosedLoopDenom Z A B C K)⁻¹ * Z * B * K + K } := rfl
@[simp, grind =] lemma sysRespFromGain_zd (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) :
    (sysRespFromGain Z A B C K).zd = (sysRespClosedLoopDenom Z A B C K)⁻¹ := rfl
@[simp, grind =] lemma sysRespFromGain_zv (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) :
    (sysRespFromGain Z A B C K).zv = (sysRespClosedLoopDenom Z A B C K)⁻¹ * Z * B * K := rfl
@[simp, grind =] lemma sysRespFromGain_ad (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) :
    (sysRespFromGain Z A B C K).ad = K * C * (sysRespClosedLoopDenom Z A B C K)⁻¹ := rfl
@[simp, grind =] lemma sysRespFromGain_av (Z A : Matrix (Fin T × s) (Fin T × s) R)
    (B : Matrix (Fin T × s) (Fin T × u) R) (C : Matrix (Fin T × y) (Fin T × s) R)
    (K : Matrix (Fin T × u) (Fin T × y) R) : (sysRespFromGain Z A B C K).av =
      K * C * (sysRespClosedLoopDenom Z A B C K)⁻¹ * Z * B * K + K := rfl

theorem isBlockLowerTriangular_sysRespFromGain {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {K : Matrix (Fin T × u) (Fin T × y) R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hK : K.IsBlockLowerTriangular) :
    (sysRespFromGain Z A B C K).IsBlockLowerTriangular := by
  have hM := isBlockLowerTriangular_sysRespClosedLoopDenom_inv hZ hA hB hC hK
  exact ⟨hM, ((hM.mul hZ.isBlockLowerTriangular).mul hB).mul hK, (hK.mul hC).mul hM,
    (((((hK.mul hC).mul hM).mul hZ.isBlockLowerTriangular).mul hB).mul hK).add hK⟩

/-- **Zhou–Tzoumas SLP (forward direction)**: every block lower-triangular feedback gain `K` maps
via `sysRespFromGain` to an admissible system response and `gainFromSysResp` recovers `K`. -/
theorem slp_forward {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {K : Matrix (Fin T × u) (Fin T × y) R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hK : K.IsBlockLowerTriangular) :
    (sysRespFromGain Z A B C K).IsSLSSystemResponse Z A B C ∧
      gainFromSysResp (sysRespFromGain Z A B C K) = K := by
  set D := sysRespClosedLoopDenom Z A B C K
  have hD_det : IsUnit D.det :=
    (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_sysRespClosedLoopDenom hZ hA hB hC hK)
  have hmul : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hinv_mul : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
  have hDinv_det : IsUnit D⁻¹.det :=
    (Matrix.isUnit_iff_isUnit_det D⁻¹).mp ⟨⟨D⁻¹, D, hinv_mul, hmul⟩, rfl⟩
  have hinv_inv : (D⁻¹)⁻¹ = D := by
    calc (D⁻¹)⁻¹ = ((D⁻¹)⁻¹ * D⁻¹) * D := by rw [Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
    _ = D := by rw [Matrix.nonsing_inv_mul _ hDinv_det, Matrix.one_mul]
  have hC1 : (1 - Z * A) * D⁻¹ - (Z * B) * (K * C * D⁻¹) = 1 := by
    calc _ = D * D⁻¹ := by
          simp only [D, sysRespClosedLoopDenom_def, Matrix.sub_mul, Matrix.mul_assoc]
    _ = 1 := hmul
  have hC2 : (1 - Z * A) * (D⁻¹ * Z * B * K) - (Z * B) * (K * C * D⁻¹ * Z * B * K + K) = 0 := by
    calc _ = (D * D⁻¹) * (Z * B * K) - Z * B * K := by
          simp only [D, sysRespClosedLoopDenom_def, Matrix.mul_add, Matrix.sub_mul,
            Matrix.mul_assoc]; abel
    _ = 0 := by rw [hmul, Matrix.one_mul, sub_self]
  have hO1 : D⁻¹ * (1 - Z * A) - (D⁻¹ * Z * B * K) * C = 1 := by
    calc _ = D⁻¹ * D := by
          simp only [D, sysRespClosedLoopDenom_def, Matrix.mul_sub, Matrix.mul_assoc]
    _ = 1 := hinv_mul
  have hO2 : (K * C * D⁻¹) * (1 - Z * A) - (K * C * D⁻¹ * Z * B * K + K) * C = 0 := by
    calc _ = (K * C) * (D⁻¹ * D) - K * C := by
          simp only [D, sysRespClosedLoopDenom_def, Matrix.add_mul, Matrix.mul_sub,
            Matrix.mul_assoc]; abel
    _ = 0 := by rw [hinv_mul, Matrix.mul_one, sub_self]
  refine ⟨SystemResponse.isSLSSystemResponse_iff_blocks.mpr
    ⟨hC1, hC2, hO1, hO2, isBlockLowerTriangular_sysRespFromGain hZ hA hB hC hK⟩, ?_⟩
  rw [gainFromSysResp_def, sysRespFromGain_av, sysRespFromGain_ad, sysRespFromGain_zd,
    sysRespFromGain_zv]
  change K * C * D⁻¹ * Z * B * K + K - (K * C * D⁻¹) * (D⁻¹)⁻¹ * (D⁻¹ * Z * B * K) = K
  rw [hinv_inv, show (K * C * D⁻¹) * D * (D⁻¹ * Z * B * K) = K * C * D⁻¹ * Z * B * K by
    calc _ = (K * C) * (D⁻¹ * D) * (D⁻¹ * Z * B * K) := by simp only [Matrix.mul_assoc]
    _ = K * C * D⁻¹ * Z * B * K := by rw [hinv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
  abel

/-- Every admissible `Φ` has invertible `Φ.zd` with block lower-triangular inverse `Φ.zd⁻¹`. -/
theorem slp_converse_isUnit_zd {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {Φ : SystemResponse T s u y R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hΦ : Φ.IsSLSSystemResponse Z A B C) : IsUnit Φ.zd ∧ (Φ.zd⁻¹).IsBlockLowerTriangular := by
  obtain ⟨hC1, _, _, _, hbl⟩ := SystemResponse.isSLSSystemResponse_iff_blocks.mp hΦ
  let N : Matrix (Fin T × s) (Fin T × s) R := Z * (A * Φ.zd + B * Φ.ad)
  have hN : N.IsStrictBlockLowerTriangular := hZ.mul_left ((hA.mul hbl.1).add (hB.mul hbl.2.2.1))
  have hzd : Φ.zd = 1 + N := by
    have h1 : Φ.zd - N = 1 := by
      calc Φ.zd - N = (1 - Z * A) * Φ.zd - (Z * B) * Φ.ad := by
            simp only [N, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = 1 := hC1
    calc Φ.zd = (Φ.zd - N) + N := by abel
    _ = 1 + N := by rw [h1]
  rw [hzd]; exact ⟨hN.isUnit_one_add, hN.isBlockLowerTriangular_one_add_inv⟩

/-- **Zhou–Tzoumas SLP (converse direction)**: every admissible system response `Φ` yields a
block lower-triangular feedback gain `K = gainFromSysResp Φ`, and `sysRespFromGain` recovers `Φ`.
-/
theorem slp_converse {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {Φ : SystemResponse T s u y R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hΦ : Φ.IsSLSSystemResponse Z A B C) :
    (gainFromSysResp Φ).IsBlockLowerTriangular ∧
      sysRespFromGain Z A B C (gainFromSysResp Φ) = Φ := by
  obtain ⟨hunit, hinv_bl⟩ := slp_converse_isUnit_zd hZ hA hB hΦ
  obtain ⟨hC1, hC2, hO1, hO2, hbl⟩ := SystemResponse.isSLSSystemResponse_iff_blocks.mp hΦ
  have hK_bl : (gainFromSysResp Φ).IsBlockLowerTriangular := by
    rw [gainFromSysResp_def, sub_eq_add_neg]
    exact hbl.2.2.2.add ((hbl.2.2.1.mul hinv_bl).mul hbl.2.1).neg
  have hinv_mul : Φ.zd⁻¹ * Φ.zd = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Φ.zd).mp hunit)
  set K := gainFromSysResp Φ
  have hKC : K * C = Φ.ad * Φ.zd⁻¹ := by
    have hO1' : Φ.zd⁻¹ * (Φ.zd * (1 - Z * A) - Φ.zv * C) = Φ.zd⁻¹ * 1 := congrArg (Φ.zd⁻¹ * ·) hO1
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul, Matrix.mul_one] at hO1'
    have h1 : Φ.zd⁻¹ * Φ.zv * C = (1 - Z * A) - Φ.zd⁻¹ := by
      have hsub := congrArg (fun X ↦ (1 - Z * A) - X) hO1'
      rw [sub_sub_cancel] at hsub; simpa only [Matrix.mul_assoc] using hsub
    calc K * C = Φ.av * C - Φ.ad * (Φ.zd⁻¹ * Φ.zv * C) := by
          simp only [K, gainFromSysResp_def, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Φ.ad * (1 - Z * A) - (Φ.ad * (1 - Z * A) - Φ.ad * Φ.zd⁻¹) := by
          rw [(sub_eq_zero.mp hO2).symm, h1, Matrix.mul_sub Φ.ad (1 - Z * A) Φ.zd⁻¹]
    _ = Φ.ad * Φ.zd⁻¹ := sub_sub_cancel _ _
  set D := sysRespClosedLoopDenom Z A B C K
  have hD_zd : D * Φ.zd = 1 := by
    calc D * Φ.zd = (1 - Z * A) * Φ.zd - (Z * B) * ((K * C) * Φ.zd) := by
          simp only [D, sysRespClosedLoopDenom_def, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (1 - Z * A) * Φ.zd - (Z * B) * (Φ.ad * (Φ.zd⁻¹ * Φ.zd)) := by
          rw [hKC]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinv_mul, Matrix.mul_one]; exact hC1
  have hD_det : IsUnit D.det :=
    (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_sysRespClosedLoopDenom hZ hA hB hC hK_bl)
  have hzd_eq : D⁻¹ = Φ.zd := by
    calc D⁻¹ = (D⁻¹ * D) * Φ.zd := by rw [Matrix.mul_assoc, hD_zd, Matrix.mul_one]
    _ = Φ.zd := by rw [Matrix.nonsing_inv_mul _ hD_det, Matrix.one_mul]
  have had_eq : K * C * D⁻¹ = Φ.ad := by
    rw [hzd_eq, hKC, Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
  have hzv_eq : D⁻¹ * Z * B * K = Φ.zv := by
    have hD_zv : D * Φ.zv = Z * B * K := by
      have hΦav : Φ.av = K + K * C * Φ.zv := by
        rw [hKC]; simp only [K, gainFromSysResp_def, Matrix.mul_assoc]; abel
      have hC2' : (1 - Z * A) * Φ.zv = Z * (B * Φ.av) := by
        simpa [Matrix.mul_assoc] using sub_eq_zero.mp hC2
      calc D * Φ.zv = (1 - Z * A) * Φ.zv - Z * (B * (K * (C * Φ.zv))) := by
            simp only [D, sysRespClosedLoopDenom_def, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Z * (B * (K + K * (C * Φ.zv))) - Z * (B * (K * (C * Φ.zv))) := by
            rw [hC2', hΦav]; simp only [Matrix.mul_assoc]
      _ = Z * B * K := by rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc]; abel
    have hD_zv' : D * Φ.zv = Z * (B * K) := by simpa [Matrix.mul_assoc] using hD_zv
    calc D⁻¹ * Z * B * K = D⁻¹ * (Z * (B * K)) := by simp only [Matrix.mul_assoc]
    _ = (D⁻¹ * D) * Φ.zv := by rw [← hD_zv', Matrix.mul_assoc]
    _ = Φ.zv := by rw [Matrix.nonsing_inv_mul _ hD_det, Matrix.one_mul]
  have hav_eq : K * C * D⁻¹ * Z * B * K + K = Φ.av := by
    calc _ = Φ.ad * Φ.zd⁻¹ * Φ.zv + K := by
          rw [← hKC, ← hzv_eq]; simp only [Matrix.mul_assoc]
    _ = Φ.av := by simp only [K, gainFromSysResp_def, Matrix.mul_assoc]; abel
  exact ⟨hK_bl, SystemResponse.ext hzd_eq hzv_eq had_eq hav_eq⟩

/-- Exact equivalence between causal block lower-triangular output feedback gains and admissible
SLS system responses. -/
noncomputable def slpEquiv {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    (hZ : Z.IsStrictBlockLowerTriangular) (hA : A.IsBlockLowerTriangular)
    (hB : B.IsBlockLowerTriangular) (hC : C.IsBlockLowerTriangular) :
    {K : Matrix (Fin T × u) (Fin T × y) R // K.IsBlockLowerTriangular} ≃
      {Φ : SystemResponse T s u y R // Φ.IsSLSSystemResponse Z A B C} where
  toFun K := ⟨sysRespFromGain Z A B C K.1, (slp_forward hZ hA hB hC K.2).1⟩
  invFun Φ := ⟨gainFromSysResp Φ.1, (slp_converse hZ hA hB hC Φ.2).1⟩
  left_inv K := Subtype.ext (slp_forward hZ hA hB hC K.2).2
  right_inv Φ := Subtype.ext (slp_converse hZ hA hB hC Φ.2).2

/-- Closed-loop error trajectory solution in terms of `sysRespFromGain`. -/
theorem closedLoopError_eq_sysRespFromGain {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {K : Matrix (Fin T × u) (Fin T × y) R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hK : K.IsBlockLowerTriangular)
    {Δζ w : Fin T × s → R} {Δα : Fin T × u → R}
    (hdyn : Δζ = (Z * A) *ᵥ Δζ + (Z * B) *ᵥ Δα + w) (hctrl : Δα = K *ᵥ (C *ᵥ Δζ)) :
    Δζ = (sysRespFromGain Z A B C K).zd *ᵥ w ∧ Δα = (sysRespFromGain Z A B C K).ad *ᵥ w ∧
      (sysRespFromGain Z A B C K).toBlockMatrix *ᵥ Sum.elim w (0 : Fin T × y → R) =
        Sum.elim Δζ Δα := by
  set D := sysRespClosedLoopDenom Z A B C K
  have hD_det : IsUnit D.det :=
    (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_sysRespClosedLoopDenom hZ hA hB hC hK)
  have hDζ : D *ᵥ Δζ = w := by
    have h1 : Δζ - (Z * A) *ᵥ Δζ - (Z * B) *ᵥ Δα = w := by
      rw [sub_sub, sub_eq_iff_eq_add, add_comm w]; exact hdyn
    have hZB : (Z * B) *ᵥ Δα = (Z * B * K * C) *ᵥ Δζ := by
      rw [hctrl, mulVec_mulVec, mulVec_mulVec]
    rw [hZB] at h1; simpa [D, sysRespClosedLoopDenom_def, sub_mulVec, one_mulVec] using h1
  have hζ : Δζ = D⁻¹ *ᵥ w := by
    rw [← hDζ, mulVec_mulVec, Matrix.nonsing_inv_mul _ hD_det, one_mulVec]
  have hα : Δα = (K * C * D⁻¹) *ᵥ w := by
    rw [hctrl, hζ, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨hζ, hα, ?_⟩
  rw [SystemResponse.toBlockMatrix_def, Matrix.fromBlocks_mulVec]
  have hl : (Sum.elim w (0 : Fin T × y → R) ∘ Sum.inl) = w := rfl
  have hr : (Sum.elim w (0 : Fin T × y → R) ∘ Sum.inr) = 0 := rfl
  simp only [hl, hr, mulVec_zero, add_zero, sysRespFromGain_zd, sysRespFromGain_ad]; rw [← hζ, ← hα]

/-- Closed-loop error trajectory solution for any admissible `Φ` with gain `gainFromSysResp Φ`.
-/
theorem closedLoopError_of_isSLSSystemResponse {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {Φ : SystemResponse T s u y R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hΦ : Φ.IsSLSSystemResponse Z A B C)
    {Δζ w : Fin T × s → R} {Δα : Fin T × u → R}
    (hdyn : Δζ = (Z * A) *ᵥ Δζ + (Z * B) *ᵥ Δα + w)
    (hctrl : Δα = gainFromSysResp Φ *ᵥ (C *ᵥ Δζ)) :
    Δζ = Φ.zd *ᵥ w ∧ Δα = Φ.ad *ᵥ w ∧
      Φ.toBlockMatrix *ᵥ Sum.elim w (0 : Fin T × y → R) = Sum.elim Δζ Δα := by
  obtain ⟨hK_bl, hΦ_eq⟩ := slp_converse hZ hA hB hC hΦ
  have h := closedLoopError_eq_sysRespFromGain hZ hA hB hC hK_bl hdyn hctrl
  rwa [hΦ_eq] at h

/-- Conversely, for any admissible `Φ`, `(Φ.zd *ᵥ w, Φ.ad *ᵥ w)` satisfies both the LTV dynamics
and the affine feedback law with gain `gainFromSysResp Φ`. -/
theorem isSLSSystemResponse_closedLoop_dynamics {Z A : Matrix (Fin T × s) (Fin T × s) R}
    {B : Matrix (Fin T × s) (Fin T × u) R} {C : Matrix (Fin T × y) (Fin T × s) R}
    {Φ : SystemResponse T s u y R} (hZ : Z.IsStrictBlockLowerTriangular)
    (hA : A.IsBlockLowerTriangular) (hB : B.IsBlockLowerTriangular)
    (hC : C.IsBlockLowerTriangular) (hΦ : Φ.IsSLSSystemResponse Z A B C) (w : Fin T × s → R) :
    Φ.zd *ᵥ w = (Z * A) *ᵥ (Φ.zd *ᵥ w) + (Z * B) *ᵥ (Φ.ad *ᵥ w) + w ∧
      Φ.ad *ᵥ w = gainFromSysResp Φ *ᵥ (C *ᵥ (Φ.zd *ᵥ w)) := by
  obtain ⟨hC1, _, _, _, _⟩ := SystemResponse.isSLSSystemResponse_iff_blocks.mp hΦ
  have h1 : ((1 - Z * A) * Φ.zd - (Z * B) * Φ.ad) *ᵥ w = 1 *ᵥ w := by rw [hC1]
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, one_mulVec] at h1
  have hdyn : Φ.zd *ᵥ w = (Z * A) *ᵥ (Φ.zd *ᵥ w) + (Z * B) *ᵥ (Φ.ad *ᵥ w) + w := by
    have h2 := congrArg (· + (Z * A) *ᵥ (Φ.zd *ᵥ w) + (Z * B) *ᵥ (Φ.ad *ᵥ w)) h1
    abel_nf at h2 ⊢; exact h2
  obtain ⟨_, hΦ_eq⟩ := slp_converse hZ hA hB hC hΦ
  have had := congrArg SystemResponse.ad hΦ_eq; have hzd := congrArg SystemResponse.zd hΦ_eq
  simp only [sysRespFromGain_ad] at had; simp only [sysRespFromGain_zd] at hzd; rw [hzd] at had
  exact ⟨hdyn, by rw [← had, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]⟩

end FixedDims
end Bijection

section BlockExtraction

/-- Extract the `(k, j)` block submatrix from a block-indexed matrix `M`. -/
def blockAt {T : ℕ} {m n R : Type*} (M : Matrix (Fin T × m) (Fin T × n) R) (k j : Fin T) :
    Matrix m n R := Matrix.of fun a b ↦ M (k, a) (j, b)
lemma blockAt_def {T : ℕ} {m n R : Type*} (M : Matrix (Fin T × m) (Fin T × n) R) (k j : Fin T) :
    blockAt M k j = Matrix.of fun a b ↦ M (k, a) (j, b) := rfl
@[simp, grind =] lemma blockAt_apply {T : ℕ} {m n R : Type*}
    (M : Matrix (Fin T × m) (Fin T × n) R) (k j : Fin T) (a : m) (b : n) :
    blockAt M k j a b = M (k, a) (j, b) := rfl

/-- Vertically stacked `(k, j)` closed-loop block `[(Φ_{ζd})_{k,j}; (Φ_{αd})_{k,j}]`. -/
def stateControlBlockAt {N n d : ℕ} {R : Type*}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) R) (k j : Fin (N + 1)) :
    Matrix (StateIdx n d ⊕ Unit) (StateIdx n d) R :=
  Matrix.fromRows (blockAt Φ.zd k j) (blockAt Φ.ad k j)
lemma stateControlBlockAt_def {N n d : ℕ} {R : Type*}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) R) (k j : Fin (N + 1)) :
    stateControlBlockAt Φ k j = Matrix.fromRows (blockAt Φ.zd k j) (blockAt Φ.ad k j) := rfl
@[simp, grind =] lemma stateControlBlockAt_apply_inl {N n d : ℕ} {R : Type*}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) R) (k j : Fin (N + 1))
    (i l : StateIdx n d) : stateControlBlockAt Φ k j (Sum.inl i) l = Φ.zd (k, i) (j, l) := rfl
@[simp, grind =] lemma stateControlBlockAt_apply_inr {N n d : ℕ} {R : Type*}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) R) (k j : Fin (N + 1))
    (u : Unit) (l : StateIdx n d) :
    stateControlBlockAt Φ k j (Sum.inr u) l = Φ.ad (k, u) (j, l) := rfl

theorem blockAt_mulVec_stackVec {T : ℕ} {m n R : Type*} [Semiring R] [Fintype n]
    {M : Matrix (Fin T × m) (Fin T × n) R} (hM : M.IsBlockLowerTriangular)
    (w : Fin T → n → R) (k : Fin T) :
    (fun i ↦ (M *ᵥ Matrix.stackVec w) (k, i)) = ∑ j ∈ Finset.Iic k, blockAt M k j *ᵥ w j := by
  ext i; rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ k),
      ∑ l : n, M (k, i) (j, l) * Matrix.stackVec w (j, l) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [hM k j i l (lt_of_not_ge (Finset.mem_filter.mp hj).2)]
  rw [hzero, add_zero, show Finset.univ.filter (· ≤ k) = Finset.Iic k by ext; simp]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mulVec, dotProduct]

theorem blockAt_mulVec_stackedDisturbance {N : ℕ} {m s R : Type*} [Semiring R] [Fintype s]
    {M : Matrix (Fin (N + 1) × m) (Fin (N + 1) × s) R} (hM : M.IsBlockLowerTriangular)
    (Δζ₀ : s → R) (d : Fin N → s → R) (k : Fin (N + 1)) :
    (fun i ↦ (M *ᵥ stackedDisturbance Δζ₀ d) (k, i)) = blockAt M k 0 *ᵥ Δζ₀ +
      ∑ j : Fin k.val, blockAt M k ⟨j.val + 1, by omega⟩ *ᵥ d ⟨j.val, by omega⟩ := by
  rw [stackedDisturbance_def, blockAt_mulVec_stackVec hM,
    ← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr (Fin.zero_le k))]; congr 1
  refine Finset.sum_bij (fun (j : Fin (N + 1)) hj ↦ ⟨j.val - 1, by
    rw [Finset.mem_erase, Finset.mem_Iic] at hj
    have hne : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
    have hle := Fin.le_def.mp hj.2; omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_erase] at hj₁ hj₂
    have h1 : j₁.val ≠ 0 := fun h ↦ hj₁.1 (Fin.ext h)
    have h2 : j₂.val ≠ 0 := fun h ↦ hj₂.1 (Fin.ext h)
    exact Fin.ext (by have hv := congrArg Fin.val heq; dsimp only at hv; omega)
  · intro m _; exact ⟨⟨m.val + 1, by omega⟩, Finset.mem_erase.mpr
      ⟨Fin.succ_ne_zero ⟨m.val, by omega⟩, Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega))⟩,
      Fin.ext (by simp)⟩
  · intro j hj; rw [Finset.mem_erase] at hj; have h1 : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
    have hj_succ : j = (⟨j.val - 1, by omega⟩ : Fin N).succ := Fin.ext (by simp; omega)
    have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin (N + 1)) = j := Fin.ext (by simp; omega)
    rw [hj_eq]; conv_lhs => arg 2; rw [hj_succ]; simp only [Fin.cases_succ]

theorem closedLoopBlock_eq_sum_blocks {N n d : ℕ}
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ} (hbl : Φ.IsBlockLowerTriangular)
    {Δζ : Fin (N + 1) → StateIdx n d → ℝ} {Δα : Fin (N + 1) → ℝ}
    {Δζ₀ : StateIdx n d → ℝ} {dist : Fin N → StateIdx n d → ℝ}
    (hζ : Matrix.stackVec Δζ = Φ.zd *ᵥ stackedDisturbance Δζ₀ dist)
    (hα : stackScalar Δα = Φ.ad *ᵥ stackedDisturbance Δζ₀ dist) (k : Fin (N + 1)) :
    Sum.elim (Δζ k) (fun _ ↦ Δα k) = stateControlBlockAt Φ k 0 *ᵥ Δζ₀ +
      ∑ j : Fin k.val, stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ dist ⟨j.val, by omega⟩ := by
  have hζk := blockAt_mulVec_stackedDisturbance hbl.1 Δζ₀ dist k
  have hαk := blockAt_mulVec_stackedDisturbance hbl.2.2.1 Δζ₀ dist k
  rw [← hζ] at hζk; rw [← hα] at hαk; funext idx; rcases idx with i | u
  · simpa [stateControlBlockAt_def, Finset.sum_apply] using congrFun hζk i
  · simpa [stateControlBlockAt_def, Finset.sum_apply] using congrFun hαk u

end BlockExtraction
end SystemLevelSynthesis

/-! ### 5. PGD Closed-Loop Error Bridge and Concrete Horizon-Two Witness -/

section PGDClosedLoopBridge

/-- Closed-loop PGD state and steplength errors under causal affine output feedback equal the
system response applied to `(ζ₀ - ζHat₀, r₀, ..., r_{N-1})`. -/
theorem pgdClosedLoop_eq_sysResp {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ} (hK : K.IsBlockLowerTriangular)
    {ζ ζHat : Fin (N + 1) → StateIdx n d → ℝ} {α αHat : Fin (N + 1) → ℝ}
    (hζ : IsTrueRollout fPGD N ζ α) (hζHat : IsNominalRollout fPGD N ζHat αHat)
    (hfb : ∀ k : Fin (N + 1),
      α k = affineOutputFeedback K αHat (trueOutput ζ) (trueOutput ζHat) k) :
    let Δζ := ζ - ζHat; let Δα := α - αHat
    let Z := downshiftZ (N + 1) (StateIdx n d) ℝ
    let A := stackedJacobianState (fullPgdStep fPGD) ζHat αHat
    let B := stackedJacobianControl (fullPgdStep fPGD) ζHat αHat
    let C := stackedOutputMatrix N n d
    let r : Fin N → StateIdx n d → ℝ := fun k ↦ linearizationError (fullPgdStep fPGD)
      (ζ k.castSucc) (α k.castSucc) (ζHat k.castSucc) (αHat k.castSucc)
    let w := stackedDisturbance (Δζ 0) r; let Φ := sysRespFromGain Z A B C K
    Matrix.stackVec Δζ = Φ.zd *ᵥ w ∧ stackScalar Δα = Φ.ad *ᵥ w := by
  intro Δζ Δα Z A B C r w Φ
  have hstep : ∀ k : Fin N, Δζ k.succ =
      jacobianState (fullPgdStep fPGD) (ζHat k.castSucc) (αHat k.castSucc) *ᵥ Δζ k.castSucc +
      jacobianControl (fullPgdStep fPGD) (ζHat k.castSucc) (αHat k.castSucc) *ᵥ
        (fun _ ↦ Δα k.castSucc) + r k := fun k ↦ by
    simpa [Δζ, Δα, r, hζ k, hζHat k] using stateError_succ_eq_ltv (fullPgdStep fPGD)
      (ζ k.castSucc) (ζHat k.castSucc) (α k.castSucc) (αHat k.castSucc)
  have hdyn := (stackedStateError_eq_downshift_iff
    (fun k : Fin N ↦ jacobianState (fullPgdStep fPGD) (ζHat k.castSucc) (αHat k.castSucc))
    (fun k : Fin N ↦ jacobianControl (fullPgdStep fPGD) (ζHat k.castSucc) (αHat k.castSucc))
    Δζ (fun k _ ↦ Δα k) r).mp hstep
  have hctrl := (stackedControlError_eq_stackedGainMatrix_iff hK ζ ζHat α αHat).mp hfb
  have hres := closedLoopError_eq_sysRespFromGain
    (isStrictBlockLowerTriangular_downshiftZ (N + 1) (StateIdx n d) ℝ)
    (isBlockLowerTriangular_stackedA _) (isBlockLowerTriangular_stackedB _)
    (isBlockLowerTriangular_stackedC N (outputMatrix n d)) hK hdyn hctrl
  exact ⟨hres.1, hres.2.1⟩

/-- Blockwise PGD closed-loop error formula for any admissible system response `Φ`. -/
theorem pgdClosedLoopBlock_eq_sum {n d N : ℕ}
    (fPGD : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {ζ ζHat : Fin (N + 1) → StateIdx n d → ℝ} {α αHat : Fin (N + 1) → ℝ}
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    (hΦ : Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
      (stackedJacobianState (fullPgdStep fPGD) ζHat αHat)
      (stackedJacobianControl (fullPgdStep fPGD) ζHat αHat) (stackedOutputMatrix N n d))
    (hζ : IsTrueRollout fPGD N ζ α) (hζHat : IsNominalRollout fPGD N ζHat αHat)
    (hfb : ∀ k : Fin (N + 1),
      α k = affineOutputFeedback (gainFromSysResp Φ) αHat (trueOutput ζ) (trueOutput ζHat) k)
    (k : Fin (N + 1)) :
    let Δζ := ζ - ζHat; let Δα := α - αHat
    let r : Fin N → StateIdx n d → ℝ := fun j ↦ linearizationError (fullPgdStep fPGD)
      (ζ j.castSucc) (α j.castSucc) (ζHat j.castSucc) (αHat j.castSucc)
    Sum.elim (Δζ k) (fun _ ↦ Δα k) = stateControlBlockAt Φ k 0 *ᵥ Δζ 0 +
      ∑ j : Fin k.val, stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ r ⟨j.val, by omega⟩ := by
  intro Δζ Δα r
  obtain ⟨hK_bl, hΦ_eq⟩ := slp_converse
    (isStrictBlockLowerTriangular_downshiftZ (N + 1) (StateIdx n d) ℝ)
    (isBlockLowerTriangular_stackedA _) (isBlockLowerTriangular_stackedB _)
    (isBlockLowerTriangular_stackedC N (outputMatrix n d)) hΦ
  have hsol := pgdClosedLoop_eq_sysResp fPGD hK_bl hζ hζHat hfb
  dsimp only [stackedJacobianState, stackedJacobianControl, stackedOutputMatrix] at hsol
  rw [hΦ_eq] at hsol; exact closedLoopBlock_eq_sum_blocks hΦ.2.2 hsol.1 hsol.2 k

/-- Concrete non-degenerate horizon-2 witness on `n = 1`, `d = 1`, `N = 1` with quadratic PGD
dynamics `f_PGD(ξ, θ, α) = ξ - α (ξ - θ)` and causal feedback `K`. -/
theorem exists_pgd_sls_horizon_two_witness :
    ∃ (fPGD : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ)
      (ζ ζHat : Fin 2 → StateIdx 1 1 → ℝ) (α αHat : Fin 2 → ℝ),
      K.IsBlockLowerTriangular ∧ IsTrueRollout fPGD 1 ζ α ∧ IsNominalRollout fPGD 1 ζHat αHat ∧
      (∀ k : Fin 2, α k = affineOutputFeedback K αHat (trueOutput ζ) (trueOutput ζHat) k) ∧
      jacobianState (fullPgdStep fPGD) (ζHat 0) (αHat 0) ≠ 0 ∧
      jacobianControl (fullPgdStep fPGD) (ζHat 0) (αHat 0) ≠ 0 ∧
      downshiftZ 2 (StateIdx 1 1) ℝ *
        stackedJacobianControl (fullPgdStep fPGD) ζHat αHat * K * stackedOutputMatrix 1 1 1 ≠ 0 ∧
      linearizationError (fullPgdStep fPGD) (ζ 0) (α 0) (ζHat 0) (αHat 0) ≠ 0 ∧
      let Z := downshiftZ 2 (StateIdx 1 1) ℝ
      let A := stackedJacobianState (fullPgdStep fPGD) ζHat αHat
      let B := stackedJacobianControl (fullPgdStep fPGD) ζHat αHat
      let C := stackedOutputMatrix 1 1 1; let Φ := sysRespFromGain Z A B C K
      Φ.IsSLSSystemResponse Z A B C ∧ gainFromSysResp Φ = K ∧
      Matrix.stackVec (ζ - ζHat) = Φ.zd *ᵥ stackedDisturbance (ζ 0 - ζHat 0) (fun k ↦
        linearizationError (fullPgdStep fPGD) (ζ k.castSucc) (α k.castSucc)
          (ζHat k.castSucc) (αHat k.castSucc)) ∧
      stackScalar (α - αHat) = Φ.ad *ᵥ stackedDisturbance (ζ 0 - ζHat 0) (fun k ↦
        linearizationError (fullPgdStep fPGD) (ζ k.castSucc) (α k.castSucc)
          (ζHat k.castSucc) (αHat k.castSucc)) := by
  let fPGD : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun ξ θ α ↦ ξ - α • (ξ - θ)
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ :=
    stackedGainMatrix fun k j _ ↦ if k = 0 ∧ j = 0 then (1 / 2 : ℝ) else 1
  have hK : K.IsBlockLowerTriangular := isBlockLowerTriangular_stackedGainMatrix _
  let ζ₀ : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ 3) (fun _ ↦ 1)
  let ζHat₀ : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let αHat : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let ζHat : Fin 2 → StateIdx 1 1 → ℝ := Fin.cases ζHat₀ (fun _ ↦ fullPgdStep fPGD ζHat₀ (1 / 2))
  have hζHat : IsNominalRollout fPGD 1 ζHat αHat := fun k ↦ by fin_cases k; rfl
  obtain ⟨⟨ζ, α⟩, ⟨hζ_init, hζ_roll, hfb⟩⟩ := (existsUnique_closedLoopRollout
    fPGD K ζ₀ ζHat αHat).exists; dsimp only at hζ_init hζ_roll hfb
  let LA (α' : ℝ) : (StateIdx 1 1 → ℝ) →L[ℝ] (StateIdx 1 1 → ℝ) :=
    { toFun := fun v ↦ Sum.elim (fun _ ↦ (1 - α') * v (Sum.inl 0) + α' * v (Sum.inr 0))
        (fun _ ↦ v (Sum.inr 0))
      map_add' := fun u v ↦ by ext x; cases x with | inl _ => simp; ring | inr _ => simp
      map_smul' := fun c v ↦ by ext x; cases x with | inl _ => simp; ring | inr _ => simp
      cont := continuous_pi fun x ↦ by cases x <;> continuity }
  have hA_fderiv : ∀ (ζ' : StateIdx 1 1 → ℝ) (α' : ℝ),
      fderiv ℝ (fun z ↦ fullPgdStep fPGD z α') ζ' = LA α' := fun ζ' α' ↦ by
    have heq : (fun z ↦ fullPgdStep fPGD z α') = LA α' := by
      ext z x; cases x with
      | inl i => fin_cases i; simp [fPGD, fullPgdStep_inl, LA]; ring
      | inr j => fin_cases j; simp [LA]
    rw [heq]; exact (LA α').hasFDerivAt.fderiv
  let LB (ζ' : StateIdx 1 1 → ℝ) : ℝ →L[ℝ] (StateIdx 1 1 → ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (Sum.elim (fun _ ↦ -(ζ' (Sum.inl 0) - ζ' (Sum.inr 0))) (fun _ ↦ 0))
  have hB_fderiv : ∀ (ζ' : StateIdx 1 1 → ℝ) (α' : ℝ),
      fderiv ℝ (fun a ↦ fullPgdStep fPGD ζ' a) α' = LB ζ' := fun ζ' α' ↦ by
    let c : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ ζ' (Sum.inl 0)) (fun _ ↦ ζ' (Sum.inr 0))
    have heq : (fun a ↦ fullPgdStep fPGD ζ' a) = fun a ↦ c + LB ζ' a := by
      ext a x; cases x with
      | inl i => fin_cases i; simp [c, LB, fPGD, fullPgdStep_inl]; ring
      | inr j => fin_cases j; simp [c, LB]
    rw [heq]; exact ((LB ζ').hasFDerivAt.const_add c).fderiv
  have hA00 : jacobianState (fullPgdStep fPGD) (ζHat 0) (αHat 0) (Sum.inl 0) (Sum.inl 0) =
      (1 / 2 : ℝ) := by rw [jacobianState_apply, hA_fderiv]; simp [LA, αHat]; norm_num
  have hA01 : jacobianState (fullPgdStep fPGD) (ζHat 0) (αHat 0) (Sum.inl 0) (Sum.inr 0) =
      (1 / 2 : ℝ) := by rw [jacobianState_apply, hA_fderiv]; simp [LA, αHat]
  have hB0 : jacobianControl (fullPgdStep fPGD) (ζHat 0) (αHat 0) (Sum.inl 0) () = -1 := by
    rw [jacobianControl_apply, hB_fderiv]; simp [LB, ζHat, ζHat₀]
  have hA_ne : jacobianState (fullPgdStep fPGD) (ζHat 0) (αHat 0) ≠ 0 := fun h ↦ by
    have hv := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0); rw [hA00] at hv; norm_num at hv
  have hB_ne : jacobianControl (fullPgdStep fPGD) (ζHat 0) (αHat 0) ≠ 0 := fun h ↦ by
    have hv := congrFun (congrFun h (Sum.inl 0)) (); rw [hB0] at hv; norm_num at hv
  have hZBKC_ne : downshiftZ 2 (StateIdx 1 1) ℝ *
      stackedJacobianControl (fullPgdStep fPGD) ζHat αHat * K * stackedOutputMatrix 1 1 1 ≠ 0 := by
    intro h; have hv := congrFun (congrFun h (1, Sum.inl 0)) (0, Sum.inl 0)
    have hB0' : fderiv ℝ (fun α ↦ fullPgdStep fPGD (ζHat 0) α) (1 / 2) 1 (Sum.inl 0) = -1 := hB0
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.zero_apply, downshiftZ_apply, stackedJacobianControl,
      stackedB_apply, stackedOutputMatrix, stackedC_apply, outputMatrix_apply_inl, K,
      stackedGainMatrix_apply, Fin.isValue, PUnit.default_eq_unit, αHat] at hv
    rw [Fin.sum_univ_two] at hv; norm_num [hB0'] at hv
  have hα0 : α 0 = (3 / 2 : ℝ) := by
    rw [hfb 0, affineOutputFeedback_def, show Finset.Iic (0 : Fin 2) = {0} by decide,
      Finset.sum_singleton, dotProduct, Fin.sum_univ_one]
    simp only [Pi.sub_apply, trueOutput_apply, hζ_init, K, stackedGainMatrix_apply, le_refl,
      ↓reduceIte, Fin.isValue, ζ₀, ζHat, ζHat₀, αHat]; norm_num
  have hr0_ne : linearizationError (fullPgdStep fPGD) (ζ 0) (α 0) (ζHat 0) (αHat 0) ≠ 0 := by
    intro h; have hv := congrFun h (Sum.inl 0); rw [linearizationError_def, hζ_init] at hv
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Fin.default_eq_zero, PUnit.default_eq_unit] at hv
    have hf0 : fullPgdStep fPGD ζ₀ (α 0) (Sum.inl 0) = 0 := by
      simp [hα0, fPGD, fullPgdStep_inl, ζ₀]; norm_num
    have hfHat0 : fullPgdStep fPGD (ζHat 0) (αHat 0) (Sum.inl 0) = (1 / 2 : ℝ) := by
      simp [fPGD, fullPgdStep_inl, ζHat, ζHat₀, αHat]; norm_num
    rw [hf0, hfHat0, hA00, hA01, hB0, hα0] at hv
    simp only [ζ₀, ζHat, ζHat₀, αHat, Sum.elim_inl, Sum.elim_inr] at hv; norm_num at hv
  have hslp := slp_forward (isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ)
    (isBlockLowerTriangular_stackedA fun k ↦
      jacobianState (fullPgdStep fPGD) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedB fun k ↦
      jacobianControl (fullPgdStep fPGD) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1)) hK
  have hpgd := pgdClosedLoop_eq_sysResp fPGD hK hζ_roll hζHat hfb
  exact ⟨fPGD, K, ζ, ζHat, α, αHat, hK, hζ_roll, hζHat, hfb, hA_ne, hB_ne, hZBKC_ne, hr0_ne,
    hslp.1, hslp.2, hpgd.1, hpgd.2⟩
end PGDClosedLoopBridge
end Papers.arxiv_2604_27355
