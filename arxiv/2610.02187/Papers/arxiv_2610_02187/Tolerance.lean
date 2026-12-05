module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.Gramian
public import Papers.arxiv_2610_02187.Model
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Causal Policies, Tolerance, Causal Oracle Benchmark, and Controllability Scales

This module formalizes deterministic causal feedback policies, unique physical closed-loop
trajectories, duration-normalized error tolerance `tolerance`, the causal oracle benchmark
`oracleTolerance`, and finite-horizon controllability blocks `controllabilityBlock` from
Section 2 of Peregudin and Dinh (`arXiv:2610.02187v1`).

## Main declarations

- `IsCausalPolicy`, `predeterminedPolicy`, `IsPhysicalRun`, `existsUnique_physicalRun`: causal
  feedback policies and existence/uniqueness of closed-loop trajectories.
- `IsCertifiedLevel`, `tolerance`, `tolerance_nonneg`, `tolerance_le_sqrt_mul_l2OpNorm`,
  `tolerance_mono_kappa`: certified noise levels and normalized experiment tolerance.
- `oracleTolerance`, `oracleTolerance_nonneg`, `oracleTolerance_le_sqrt_mul_l2OpNorm`,
  `tolerance_le_oracleTolerance`: the plant-informed exact-state causal oracle benchmark.
- `controllabilityBlock`, `controllabilityBlock_mul_transpose`,
  `leastSingularValue_controllabilityBlock_mono`,
  `leastSingularValue_controllabilityBlock_minpoly_pos`: finite controllability blocks
  `\mathcal{C}_j` and positivity of `\sigma_{\min}(\mathcal{C}_d)` at the minimal-polynomial
  degree `d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 2.1 (`\label{sec:model}`, eqs. `\eqref{eq:budget-ray}`–`\eqref{eq:oracle}`):
  `IsCausalPolicy`, `predeterminedPolicy`, `IsPhysicalRun`, `IsCertifiedLevel`, `tolerance`,
  `oracleTolerance`.
- Section 2.2 (eq. `\eqref{eq:controllability}`): `controllabilityBlock`,
  `leastSingularValue_controllabilityBlock_minpoly_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Causal Policies and Physical Closed-Loop Trajectories -/

section CausalPolicies

/-- A deterministic causal feedback policy `π` over `T` steps maps observed state trajectories
`x̃_0, ..., x̃_T` to input trajectories `u_0, ..., u_{T-1}` with `‖u_t‖_∞ ≤ 1` such that `u_t`
depends only on `x̃_0, ..., x̃_t`. -/
def IsCausalPolicy {n m T : ℕ}
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ) : Prop :=
  (∀ xTilde t, ‖colVec (π xTilde) t‖ ≤ 1) ∧
  ∀ x₁ x₂ (t : Fin T),
    (∀ s : Fin (T + 1), s.1 ≤ t.1 → colVec x₁ s = colVec x₂ s) →
    colVec (π x₁) t = colVec (π x₂) t

lemma isCausalPolicy_def {n m T : ℕ}
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ) :
    IsCausalPolicy π =
      ((∀ xTilde t, ‖colVec (π xTilde) t‖ ≤ 1) ∧
       ∀ x₁ x₂ (t : Fin T),
         (∀ s : Fin (T + 1), s.1 ≤ t.1 → colVec x₁ s = colVec x₂ s) →
         colVec (π x₁) t = colVec (π x₂) t) := by rfl

lemma isCausalPolicy_iff {n m T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ} :
    IsCausalPolicy π ↔
      (∀ xTilde t, ‖colVec (π xTilde) t‖ ≤ 1) ∧
      ∀ x₁ x₂ (t : Fin T),
        (∀ s : Fin (T + 1), s.1 ≤ t.1 → colVec x₁ s = colVec x₂ s) →
        colVec (π x₁) t = colVec (π x₂) t := by
  rw [isCausalPolicy_def]

/-- Constant (predetermined) policy applying fixed input array `U` regardless of observations. -/
def predeterminedPolicy {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ :=
  fun _ ↦ U

lemma predeterminedPolicy_def {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    predeterminedPolicy (n := n) U = fun _ ↦ U := by rfl

@[simp] lemma predeterminedPolicy_apply {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ)
    (xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    predeterminedPolicy U xTilde = U := by rfl

lemma isCausalPolicy_predeterminedPolicy {n m T : ℕ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hU : ∀ t : Fin T, ‖colVec U t‖ ≤ 1) :
    IsCausalPolicy (n := n) (predeterminedPolicy U) := by
  rw [isCausalPolicy_iff]
  exact ⟨fun _ t ↦ hU t, fun _ _ _ _ ↦ rfl⟩

/-- Relation characterizing a physical trajectory `(x, xTilde, U)` generated by plant `(A, B)`,
policy `π`, process disturbance `W`, and sensor noise `V`. -/
def IsPhysicalRun {n m T : ℕ}
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) : Prop :=
  (∀ i : Fin n, x i 0 = 0) ∧
  xTilde = x + V ∧
  U = π xTilde ∧
  nextBlock x = A * prevBlock x + B * U + W

lemma isPhysicalRun_def {n m T : ℕ}
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    IsPhysicalRun π A B W V x xTilde U =
      ((∀ i : Fin n, x i 0 = 0) ∧ xTilde = x + V ∧ U = π xTilde ∧
       nextBlock x = A * prevBlock x + B * U + W) := by rfl

lemma isPhysicalRun_iff {n m T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {W : Matrix (Fin n) (Fin T) ℝ} {V : Matrix (Fin n) (Fin (T + 1)) ℝ}
    {x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ} :
    IsPhysicalRun π A B W V x xTilde U ↔
      (∀ i : Fin n, x i 0 = 0) ∧ xTilde = x + V ∧ U = π xTilde ∧
      nextBlock x = A * prevBlock x + B * U + W := by
  rw [isPhysicalRun_def]

lemma IsPhysicalRun.mem_compatibilitySet {n m T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {W : Matrix (Fin n) (Fin T) ℝ} {V : Matrix (Fin n) (Fin (T + 1)) ℝ}
    {x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {δw δv : ℝ} (hrun : IsPhysicalRun π A B W V x xTilde U)
    (hW : ‖W‖ ≤ δw) (hV : ‖V‖ ≤ δv) :
    (A, B) ∈ compatibilitySet δw δv xTilde U := by
  rw [isPhysicalRun_iff] at hrun
  exact mem_compatibilitySet_iff.mpr ⟨x, W, V, hrun.1, hrun.2.2.2, hrun.2.1, hW, hV⟩

private def closedLoopStep {n m T : ℕ}
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    ℕ → (Fin n → ℝ) × Matrix (Fin n) (Fin (T + 1)) ℝ
  | 0 =>
    let x0 : Fin n → ℝ := 0
    let M0 : Matrix (Fin n) (Fin (T + 1)) ℝ :=
      Matrix.of fun i s ↦ if s.1 = 0 then colVec V 0 i else 0
    (x0, M0)
  | k + 1 =>
    let prev := closedLoopStep π A B W V k
    if hk : k < T then
      let uk : Fin m → ℝ := colVec (π prev.2) ⟨k, hk⟩
      let xnext : Fin n → ℝ := A *ᵥ prev.1 + B *ᵥ uk + colVec W ⟨k, hk⟩
      let vnext : Fin n → ℝ := if hkp : k + 1 < T + 1 then colVec V ⟨k + 1, hkp⟩ else 0
      let Mnext : Matrix (Fin n) (Fin (T + 1)) ℝ :=
        Matrix.of fun i s ↦ if s.1 = k + 1 then xnext i + vnext i else prev.2 i s
      (xnext, Mnext)
    else prev

private lemma closedLoopStep_prefix {n m T : ℕ}
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    ∀ (k : ℕ) (s : Fin (T + 1)), s.1 ≤ k →
      (closedLoopStep π A B W V k).2 = (closedLoopStep π A B W V k).2 →
      ∀ j ≥ k, ∀ i, (closedLoopStep π A B W V j).2 i s = (closedLoopStep π A B W V k).2 i s := by
  intro k s hsk _ j hjk
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; intro i; rfl
  | succ j ih =>
    intro i
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hj_ge : k ≤ j := by omega
      have hsne : s.1 ≠ j + 1 := by omega
      dsimp only [closedLoopStep]
      by_cases hk : j < T
      · simp [hk, hsne, ih hj_ge i]
      · simp [hk, ih hj_ge i]

/-- Existence and uniqueness of the physical closed-loop trajectory generated by any causal policy
`π` under any plant `(A, B)` and error arrays `(W, V)`. -/
theorem existsUnique_physicalRun {n m T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    ∃! p : Matrix (Fin n) (Fin (T + 1)) ℝ × Matrix (Fin n) (Fin (T + 1)) ℝ ×
        Matrix (Fin m) (Fin T) ℝ,
      IsPhysicalRun π A B W V p.1 p.2.1 p.2.2 := by
  rw [isCausalPolicy_iff] at hπ
  let x : Matrix (Fin n) (Fin (T + 1)) ℝ :=
    Matrix.of fun i s ↦ (closedLoopStep π A B W V s.1).1 i
  let xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ := x + V
  let U : Matrix (Fin m) (Fin T) ℝ := π xTilde
  have hx_step_agree : ∀ (k : ℕ), k ≤ T → ∀ (s : Fin (T + 1)), s.1 ≤ k →
      colVec (closedLoopStep π A B W V k).2 s = colVec xTilde s := by
    intro k _ s hsk
    have hself := closedLoopStep_prefix π A B W V s.1 s (le_refl _) rfl k hsk
    ext i
    rw [colVec_apply, hself i, colVec_apply]
    obtain ⟨j, hj⟩ := s
    induction j with
    | zero =>
      simp [closedLoopStep, x, xTilde, colVec_apply]
    | succ j _ =>
      have hjT : j < T := by omega
      simp [closedLoopStep, hjT, hj, x, xTilde, colVec_apply]
  have hx_run : IsPhysicalRun π A B W V x xTilde U := by
    rw [isPhysicalRun_iff]
    refine ⟨fun _ ↦ rfl, rfl, rfl, ?_⟩
    ext i t
    have hprefix : ∀ s : Fin (T + 1), s.1 ≤ t.1 →
        colVec (closedLoopStep π A B W V t.1).2 s = colVec xTilde s :=
      fun s hs ↦ hx_step_agree t.1 (Nat.le_of_lt t.isLt) s hs
    have hu : colVec (π (closedLoopStep π A B W V t.1).2) t = colVec U t :=
      hπ.2 _ xTilde t hprefix
    have hcast : (closedLoopStep π A B W V t.1).1 = colVec x t.castSucc := by
      ext j
      rw [colVec_apply]
      rfl
    have hstep : colVec x t.succ =
        A *ᵥ colVec x t.castSucc + B *ᵥ colVec U t + colVec W t := by
      ext r
      rw [colVec_apply]
      change (closedLoopStep π A B W V (t.1 + 1)).1 r = _
      simp only [closedLoopStep, t.isLt, ↓reduceDIte, Fin.eta]
      rw [hu, hcast]
    have hr := congrFun hstep i
    simpa [nextBlock_apply, Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct, colVec_apply]
      using hr
  refine ⟨⟨x, xTilde, U⟩, hx_run, ?_⟩
  rintro ⟨x', xTilde', U'⟩ hx'
  rw [isPhysicalRun_iff] at hx' hx_run
  dsimp only at hx' hx_run
  have hx_eq : ∀ k (hk : k < T + 1), colVec x' ⟨k, hk⟩ = colVec x ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero =>
        ext i
        rw [colVec_apply, colVec_apply]
        change x' i 0 = x i 0
        rw [hx'.1 i, hx_run.1 i]
      | succ k =>
        let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hprev : colVec x' t.castSucc = colVec x t.castSucc :=
          ih k (Nat.lt_succ_self k) (Nat.lt_trans t.isLt (Nat.lt_succ_self T))
        have hxt_prefix : ∀ s : Fin (T + 1), s.1 ≤ t.1 → colVec xTilde' s = colVec xTilde s := by
          intro s hs
          ext i
          rw [colVec_apply, colVec_apply]
          have hs_lt : s.1 < k + 1 := Nat.lt_succ_of_le hs
          have hxs : colVec x' ⟨s.1, s.isLt⟩ i = colVec x ⟨s.1, s.isLt⟩ i :=
            congrFun (ih s.1 hs_lt s.isLt) i
          rw [colVec_apply, colVec_apply] at hxs
          have hs_eq : (⟨s.1, s.isLt⟩ : Fin (T + 1)) = s := Fin.eta s s.isLt
          rw [hs_eq] at hxs
          have hm1 := congrFun (congrFun hx'.2.1 i) s
          have hm2 := congrFun (congrFun hx_run.2.1 i) s
          simp only [Matrix.add_apply] at hm1 hm2
          linarith
        have hu_eq : colVec U' t = colVec U t := by
          rw [hx'.2.2.1, hx_run.2.2.1]
          exact hπ.2 xTilde' xTilde t hxt_prefix
        have hd1 : colVec x' t.succ =
            A *ᵥ colVec x' t.castSucc + B *ᵥ colVec U' t + colVec W t := by
          ext i
          have h := congrFun (congrFun hx'.2.2.2 i) t
          simpa [nextBlock_apply, Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct,
            colVec_apply] using h
        have hd2 : colVec x t.succ =
            A *ᵥ colVec x t.castSucc + B *ᵥ colVec U t + colVec W t := by
          ext i
          have h := congrFun (congrFun hx_run.2.2.2 i) t
          simpa [nextBlock_apply, Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct,
            colVec_apply] using h
        change colVec x' t.succ = colVec x t.succ
        rw [hd1, hd2, hprev, hu_eq]
  have hx_full : x' = x := by
    ext i ⟨k, hk⟩
    have h := congrFun (hx_eq k hk) i
    simpa only [colVec_apply] using h
  have hxTilde_full : xTilde' = xTilde := by
    rw [hx'.2.1, hx_run.2.1, hx_full]
  have hU_full : U' = U := by
    rw [hx'.2.2.1, hx_run.2.2.1, hxTilde_full]
  exact Prod.ext hx_full (Prod.ext hxTilde_full hU_full)

end CausalPolicies

/-! ### 2. Certified Error Levels, Tolerance, and the Causal Oracle -/

section ToleranceAndOracle

/-- Error level `ε ≥ 0` is *certified* for `(κ, T, π, A, B)` if every physical record at budgets
`δ_w = ε √T` and `δ_v = κ ε √T` is certifiable. -/
def IsCertifiedLevel (κ : ℝ) {n m : ℕ} (T : ℕ)
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (eps : ℝ) : Prop :=
  0 ≤ eps ∧
    ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
      (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ),
      IsPhysicalRun π A B W V x xTilde U →
      ‖W‖ ≤ eps * Real.sqrt T → ‖V‖ ≤ κ * eps * Real.sqrt T →
      IsCertifiable (compatibilitySet (eps * Real.sqrt T) (κ * eps * Real.sqrt T) xTilde U)

lemma isCertifiedLevel_def (κ : ℝ) {n m : ℕ} (T : ℕ)
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (eps : ℝ) :
    IsCertifiedLevel κ T π A B eps =
      (0 ≤ eps ∧
        ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
          (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ),
          IsPhysicalRun π A B W V x xTilde U →
          ‖W‖ ≤ eps * Real.sqrt T → ‖V‖ ≤ κ * eps * Real.sqrt T →
          IsCertifiable
            (compatibilitySet (eps * Real.sqrt T) (κ * eps * Real.sqrt T) xTilde U)) := by
  rfl

lemma isCertifiedLevel_iff {κ : ℝ} {n m : ℕ} {T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ} :
    IsCertifiedLevel κ T π A B eps ↔
      0 ≤ eps ∧
        ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
          (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ),
          IsPhysicalRun π A B W V x xTilde U →
          ‖W‖ ≤ eps * Real.sqrt T → ‖V‖ ≤ κ * eps * Real.sqrt T →
          IsCertifiable
            (compatibilitySet (eps * Real.sqrt T) (κ * eps * Real.sqrt T) xTilde U) := by
  rw [isCertifiedLevel_def]

lemma IsCertifiedLevel.mono_kappa {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) {n m : ℕ} (T : ℕ)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (hcert : IsCertifiedLevel κ₂ T π A B eps) :
    IsCertifiedLevel κ₁ T π A B eps := by
  rw [isCertifiedLevel_iff] at hcert ⊢
  refine ⟨hcert.1, fun W V x xTilde U hrun hW hV ↦ ?_⟩
  have hv_le : κ₁ * eps * Real.sqrt T ≤ κ₂ * eps * Real.sqrt T := by
    have hns : 0 ≤ eps * Real.sqrt T := mul_nonneg hcert.1 (Real.sqrt_nonneg _)
    nlinarith
  have hcompat := hcert.2 W V x xTilde U hrun hW (hV.trans hv_le)
  exact hcompat.mono_subset ⟨(A, B), hrun.mem_compatibilitySet hW hV⟩
    (compatibilitySet_mono le_rfl hv_le xTilde U)

/-- Experiment tolerance `ε_T^κ(π; A, B)`: the supremum of all `e` such that every `ε ∈ [0, e)`
is certified. -/
def tolerance (κ : ℝ) {n m : ℕ} (T : ℕ)
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sSup {e : ℝ | ∀ eps : ℝ, 0 ≤ eps → eps < e → IsCertifiedLevel κ T π A B eps}

lemma tolerance_def (κ : ℝ) {n m : ℕ} (T : ℕ)
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    tolerance κ T π A B =
      sSup {e : ℝ | ∀ eps : ℝ, 0 ≤ eps → eps < e → IsCertifiedLevel κ T π A B eps} := by rfl

lemma not_isCertifiedLevel_sqrt_mul_l2OpNorm {κ : ℝ} (hκ : 0 ≤ κ) {n m T : ℕ} [NeZero n]
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ¬ IsCertifiedLevel κ T π A B (Real.sqrt m * ‖B‖) := by
  intro hcert
  rw [isCertifiedLevel_iff] at hcert
  rw [isCausalPolicy_iff] at hπ
  let U : Matrix (Fin m) (Fin T) ℝ := π 0
  let W : Matrix (Fin n) (Fin T) ℝ := -(B * U)
  have hrun : IsPhysicalRun π A B W 0 0 0 U := by
    rw [isPhysicalRun_iff]
    refine ⟨fun _ ↦ rfl, (zero_add (0 : Matrix (Fin n) (Fin (T + 1)) ℝ)).symm, rfl, ?_⟩
    have hp0 : prevBlock (0 : Matrix (Fin n) (Fin (T + 1)) ℝ) = 0 := by
      ext i t; simp [prevBlock_apply]
    rw [hp0]
    ext i t
    simp [nextBlock_apply, W]
  have hU_norm : ‖U‖ ≤ Real.sqrt (m * T : ℝ) :=
    l2OpNorm_le_sqrt_mul_of_col_supNorm_le_one U fun t ↦ hπ.1 0 t
  have hW_norm : ‖W‖ ≤ Real.sqrt m * ‖B‖ * Real.sqrt T := by
    calc ‖W‖ = ‖B * U‖ := by simp [W]
      _ ≤ ‖B‖ * ‖U‖ := Matrix.l2_opNorm_mul B U
      _ ≤ ‖B‖ * Real.sqrt (m * T : ℝ) := mul_le_mul_of_nonneg_left hU_norm (norm_nonneg B)
      _ = Real.sqrt m * ‖B‖ * Real.sqrt T := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m)]; ring
  have hV_norm :
      ‖(0 : Matrix (Fin n) (Fin (T + 1)) ℝ)‖ ≤ κ * (Real.sqrt m * ‖B‖) * Real.sqrt T := by
    rw [norm_zero]
    positivity
  have hcompat := hcert.2 W 0 0 0 U hrun hW_norm hV_norm
  rw [isCertifiable_iff] at hcompat
  have h10 : ((1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin m) ℝ)) ∈
      compatibilitySet (Real.sqrt m * ‖B‖ * Real.sqrt T)
        (κ * (Real.sqrt m * ‖B‖) * Real.sqrt T) 0 U := by
    refine mem_compatibilitySet_iff.mpr ⟨0, 0, 0, fun _ ↦ rfl, ?_, by simp, ?_, ?_⟩
    · ext i t; simp [prevBlock_apply, nextBlock_apply]
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity
  rcases hcompat.2 with ⟨K, P, hKP⟩
  exact not_isCertifiable_of_mem_one_zero h10 K P hKP

lemma tolerance_bddAbove {κ : ℝ} (hκ : 0 ≤ κ) {n m T : ℕ} [NeZero n]
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    BddAbove {e : ℝ | ∀ eps : ℝ, 0 ≤ eps → eps < e → IsCertifiedLevel κ T π A B eps} := by
  refine ⟨Real.sqrt m * ‖B‖, fun e he ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  exact not_isCertifiedLevel_sqrt_mul_l2OpNorm hκ hπ A B
    (he (Real.sqrt m * ‖B‖) (by positivity) hgt)

lemma tolerance_nonneg (κ : ℝ) {n m T : ℕ}
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ tolerance κ T π A B := by
  by_cases hbdd :
      BddAbove {e : ℝ | ∀ eps : ℝ, 0 ≤ eps → eps < e → IsCertifiedLevel κ T π A B eps}
  · rw [tolerance_def]
    exact le_csSup hbdd fun eps h0 hlt ↦ False.elim (not_lt.mpr h0 hlt)
  · rw [tolerance_def, Real.sSup_of_not_bddAbove hbdd]

lemma tolerance_le_sqrt_mul_l2OpNorm {κ : ℝ} (hκ : 0 ≤ κ) {n m T : ℕ} [NeZero n]
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    tolerance κ T π A B ≤ Real.sqrt m * ‖B‖ := by
  rw [tolerance_def]
  refine csSup_le ⟨0, fun eps h0 hlt ↦ False.elim (not_lt.mpr h0 hlt)⟩ fun e he ↦ ?_
  by_contra hgt
  push Not at hgt
  exact not_isCertifiedLevel_sqrt_mul_l2OpNorm hκ hπ A B
    (he (Real.sqrt m * ‖B‖) (by positivity) hgt)

lemma isCertifiedLevel_of_lt_tolerance {κ : ℝ} {n m T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (heps0 : 0 ≤ eps) (heps : eps < tolerance κ T π A B) :
    IsCertifiedLevel κ T π A B eps := by
  by_contra hnot
  have hle : tolerance κ T π A B ≤ eps := by
    rw [tolerance_def]
    refine csSup_le ⟨0, fun r hr0 hrlt ↦ False.elim (not_lt.mpr hr0 hrlt)⟩ fun e he ↦ ?_
    by_contra hgt
    push Not at hgt
    exact hnot (he eps heps0 hgt)
  linarith

lemma le_tolerance_of_forall_lt {κ : ℝ} (hκ : 0 ≤ κ) {n m T : ℕ} [NeZero n]
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {e : ℝ} (he : ∀ eps : ℝ, 0 ≤ eps → eps < e → IsCertifiedLevel κ T π A B eps) :
    e ≤ tolerance κ T π A B := by
  rw [tolerance_def]
  exact le_csSup (tolerance_bddAbove hκ hπ A B) he

lemma tolerance_le_of_not_isCertifiedLevel {κ : ℝ} {n m T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (heps0 : 0 ≤ eps) (hnot : ¬ IsCertifiedLevel κ T π A B eps) :
    tolerance κ T π A B ≤ eps := by
  by_contra hgt
  push Not at hgt
  exact hnot (isCertifiedLevel_of_lt_tolerance heps0 hgt)

lemma tolerance_mono_kappa {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) {n m T : ℕ} [NeZero n]
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    tolerance κ₂ T π A B ≤ tolerance κ₁ T π A B := by
  rw [tolerance_def]
  refine csSup_le ⟨0, fun eps h0 hlt ↦ False.elim (not_lt.mpr h0 hlt)⟩ fun e he ↦ ?_
  rw [tolerance_def]
  exact le_csSup (tolerance_bddAbove hκ₁ hπ A B) fun eps h0 hlt ↦ (he eps h0 hlt).mono_kappa hκ

/-- Causal oracle tolerance `Γ(A, B) = sup_{T ≥ 1} sup_{π causal} ε_T^0(π; A, B)`. -/
def oracleTolerance {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (T : ℕ) (_ : 1 ≤ T)
    (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ),
    IsCausalPolicy π ∧ r = tolerance 0 T π A B}

lemma oracleTolerance_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    oracleTolerance A B = sSup {r : ℝ | ∃ (T : ℕ) (_ : 1 ≤ T)
      (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ),
      IsCausalPolicy π ∧ r = tolerance 0 T π A B} := by rfl

lemma oracleTolerance_bddAbove {n m : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    BddAbove {r : ℝ | ∃ (T : ℕ) (_ : 1 ≤ T)
      (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ),
      IsCausalPolicy π ∧ r = tolerance 0 T π A B} := by
  refine ⟨Real.sqrt m * ‖B‖, ?_⟩
  rintro r ⟨T, _, π, hπ, rfl⟩
  exact tolerance_le_sqrt_mul_l2OpNorm le_rfl hπ A B

lemma oracleTolerance_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ oracleTolerance A B := by
  by_cases hbdd : BddAbove {r : ℝ | ∃ (T : ℕ) (_ : 1 ≤ T)
      (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ),
      IsCausalPolicy π ∧ r = tolerance 0 T π A B}
  · let π₀ := predeterminedPolicy (n := n) (0 : Matrix (Fin m) (Fin 1) ℝ)
    have hπ₀ : IsCausalPolicy π₀ := isCausalPolicy_predeterminedPolicy fun t ↦ by
      have hc0 : colVec (0 : Matrix (Fin m) (Fin 1) ℝ) t = 0 := by ext; simp [colVec_apply]
      rw [hc0, norm_zero]
      exact zero_le_one
    have hmem : tolerance 0 1 π₀ A B ∈ {r : ℝ | ∃ (T : ℕ) (_ : 1 ≤ T)
        (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ),
        IsCausalPolicy π ∧ r = tolerance 0 T π A B} :=
      ⟨1, le_rfl, π₀, hπ₀, rfl⟩
    rw [oracleTolerance_def]
    exact (tolerance_nonneg 0 π₀ A B).trans (le_csSup hbdd hmem)
  · rw [oracleTolerance_def, Real.sSup_of_not_bddAbove hbdd]

lemma oracleTolerance_le_sqrt_mul_l2OpNorm {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    oracleTolerance A B ≤ Real.sqrt m * ‖B‖ := by
  let π₀ := predeterminedPolicy (n := n) (0 : Matrix (Fin m) (Fin 1) ℝ)
  have hπ₀ : IsCausalPolicy π₀ := isCausalPolicy_predeterminedPolicy fun t ↦ by
    have hc0 : colVec (0 : Matrix (Fin m) (Fin 1) ℝ) t = 0 := by ext; simp [colVec_apply]
    rw [hc0, norm_zero]
    exact zero_le_one
  rw [oracleTolerance_def]
  refine csSup_le ⟨tolerance 0 1 π₀ A B, ⟨1, le_rfl, π₀, hπ₀, rfl⟩⟩ ?_
  rintro r ⟨T, _, π, hπ, rfl⟩
  exact tolerance_le_sqrt_mul_l2OpNorm le_rfl hπ A B

lemma tolerance_le_oracleTolerance {κ : ℝ} (hκ : 0 ≤ κ) {n m T : ℕ} [NeZero n] (hT : 1 ≤ T)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    tolerance κ T π A B ≤ oracleTolerance A B := by
  refine (tolerance_mono_kappa (le_refl 0) hκ hπ A B).trans ?_
  rw [oracleTolerance_def]
  exact le_csSup (oracleTolerance_bddAbove A B) ⟨T, hT, π, hπ, rfl⟩

lemma le_oracleTolerance {n m T : ℕ} [NeZero n] (hT : 1 ≤ T)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    tolerance 0 T π A B ≤ oracleTolerance A B :=
  tolerance_le_oracleTolerance le_rfl hT hπ A B

end ToleranceAndOracle

/-! ### 3. Controllability Blocks and Scales -/

section ControllabilityScales

/-- The `j`-block controllability matrix `\mathcal{C}_j = [B  AB  ⋯  A^{j-1}B]` with columns
indexed by `Fin j × Fin m`. -/
def controllabilityBlock {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) : Matrix (Fin n) (Fin j × Fin m) ℝ :=
  Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B) i p.2

lemma controllabilityBlock_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    controllabilityBlock A B j = Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B) i p.2 := by rfl

@[simp] lemma controllabilityBlock_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) (i : Fin n) (p : Fin j × Fin m) :
    controllabilityBlock A B j i p = (A ^ (p.1 : ℕ) * B) i p.2 := by rfl

lemma controllabilityBlock_mul_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    controllabilityBlock A B j * (controllabilityBlock A B j)ᵀ =
      Matrix.controllabilityGramian A B j := by
  ext i₁ i₂
  rw [Matrix.controllabilityGramian_def, Matrix.sum_apply,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ((A ^ k * B) * (A ^ k * B)ᵀ) i₁ i₂) j,
    Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, controllabilityBlock_apply]

lemma controllabilityMatrix_mul_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.controllabilityMatrix A B * (Matrix.controllabilityMatrix A B)ᵀ =
      Matrix.controllabilityGramian A B n := by
  ext i₁ i₂
  rw [Matrix.controllabilityGramian_def, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 :
      (∑ k : Fin (Fintype.card (Fin n)),
        ∑ l : Fin m, Matrix.controllabilityMatrix A B i₁ (k, l) *
          (Matrix.controllabilityMatrix A B)ᵀ (k, l) i₂) =
      ∑ k : Fin (Fintype.card (Fin n)), ((A ^ (k : ℕ) * B) * (A ^ (k : ℕ) * B)ᵀ) i₁ i₂ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.controllabilityMatrix_apply]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ ((A ^ k * B) * (A ^ k * B)ᵀ) i₁ i₂),
    Fintype.card_fin]

private lemma leastSingularValue_le_of_mul_transpose_le {n m₁ m₂ : Type*} [Fintype n]
    [DecidableEq n] [Fintype m₁] [Fintype m₂] {M₁ : Matrix n m₁ ℝ} {M₂ : Matrix n m₂ ℝ}
    (hle : (M₂ * M₂ᵀ - M₁ * M₁ᵀ).PosSemidef) :
    Matrix.leastSingularValue M₁ ≤ Matrix.leastSingularValue M₂ := by
  by_cases hn : Nonempty n
  · refine Matrix.le_leastSingularValue_of_forall_mul_norm_le _ fun q ↦ ?_
    have hle1 := Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec M₁ q
    refine hle1.trans (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
    have h1 : ‖WithLp.toLp 2 (M₁ᵀ *ᵥ q)‖ ^ 2 = q ⬝ᵥ ((M₁ * M₁ᵀ) *ᵥ q) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ p, ‖(M₁ᵀ *ᵥ q) p‖ ^ 2
          = (M₁ᵀ *ᵥ q) ⬝ᵥ (M₁ᵀ *ᵥ q) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, sq]
        _ = q ⬝ᵥ ((M₁ * M₁ᵀ) *ᵥ q) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
    have h2 : ‖WithLp.toLp 2 (M₂ᵀ *ᵥ q)‖ ^ 2 = q ⬝ᵥ ((M₂ * M₂ᵀ) *ᵥ q) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ p, ‖(M₂ᵀ *ᵥ q) p‖ ^ 2
          = (M₂ᵀ *ᵥ q) ⬝ᵥ (M₂ᵀ *ᵥ q) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, sq]
        _ = q ⬝ᵥ ((M₂ * M₂ᵀ) *ᵥ q) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
    rw [h1, h2]
    have hnonneg : 0 ≤ q ⬝ᵥ ((M₂ * M₂ᵀ - M₁ * M₁ᵀ) *ᵥ q) := by
      simpa only [star_trivial] using hle.dotProduct_mulVec_nonneg q
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
    linarith
  · simp [not_nonempty_iff.mp hn, Matrix.leastSingularValue_of_isEmpty]

lemma leastSingularValue_controllabilityMatrix_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) =
      Matrix.leastSingularValue (controllabilityBlock A B n) := by
  have hmul : Matrix.controllabilityMatrix A B * (Matrix.controllabilityMatrix A B)ᵀ =
      controllabilityBlock A B n * (controllabilityBlock A B n)ᵀ := by
    rw [controllabilityMatrix_mul_transpose, controllabilityBlock_mul_transpose]
  refine le_antisymm ?_ ?_
  · refine leastSingularValue_le_of_mul_transpose_le ?_
    rw [hmul, sub_self]
    exact Matrix.PosSemidef.zero
  · refine leastSingularValue_le_of_mul_transpose_le ?_
    rw [hmul, sub_self]
    exact Matrix.PosSemidef.zero

lemma leastSingularValue_controllabilityBlock_one {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.leastSingularValue (controllabilityBlock A B 1) = Matrix.leastSingularValue B := by
  have hmul : controllabilityBlock A B 1 * (controllabilityBlock A B 1)ᵀ = B * Bᵀ := by
    rw [controllabilityBlock_mul_transpose, Matrix.controllabilityGramian_def, Finset.sum_range_one]
    simp
  refine le_antisymm ?_ ?_
  · refine leastSingularValue_le_of_mul_transpose_le ?_
    rw [hmul, sub_self]
    exact Matrix.PosSemidef.zero
  · refine leastSingularValue_le_of_mul_transpose_le ?_
    rw [hmul, sub_self]
    exact Matrix.PosSemidef.zero

lemma leastSingularValue_controllabilityBlock_mono {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    Matrix.leastSingularValue (controllabilityBlock A B j₁) ≤
      Matrix.leastSingularValue (controllabilityBlock A B j₂) := by
  refine leastSingularValue_le_of_mul_transpose_le ?_
  rw [controllabilityBlock_mul_transpose, controllabilityBlock_mul_transpose]
  exact Matrix.posSemidef_sub_controllabilityGramian_of_le A B hj

lemma minpoly_natDegree_le_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (minpoly ℝ A).natDegree ≤ n := by
  have hchar : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  have hdvd : minpoly ℝ A ∣ A.charpoly := minpoly.dvd ℝ A hchar
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  calc (minpoly ℝ A).natDegree ≤ A.charpoly.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    _ = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- For a controllable real pair `(A, B)` with `n ≥ 1` states, letting `d` be the degree of the
minimal polynomial of `A`, we have `σ_min(𝒞_d) > 0`. -/
lemma leastSingularValue_controllabilityBlock_minpoly_pos {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : A.IsControllable B) :
    0 < Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  let d := (minpoly ℝ A).natDegree
  rw [Matrix.leastSingularValue_pos_iff_posDef_mul_transpose,
    controllabilityBlock_mul_transpose, Matrix.posDef_controllabilityGramian_iff]
  refine top_le_iff.mp ?_
  have htop : Matrix.reachableSubmodule A B = ⊤ := (Matrix.isControllable_iff.mp hctrl)
  rw [← htop, Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  have hInt : IsIntegral ℝ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  let p := minpoly ℝ A
  have hp_monic : p.Monic := minpoly.monic hInt
  have hd_pos : 0 < d := minpoly.natDegree_pos hInt
  let q : Polynomial ℝ := Polynomial.X ^ k /ₘ p
  let r : Polynomial ℝ := Polynomial.X ^ k %ₘ p
  have hr_eq : Polynomial.X ^ k = p * q + r := by
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ k) p
    change r + p * q = Polynomial.X ^ k at hdiv
    rw [add_comm] at hdiv
    exact hdiv.symm
  have hAk : A ^ k = Polynomial.aeval A r := by
    have h1 := congrArg (Polynomial.aeval A) hr_eq
    have hp0 : Polynomial.aeval A p = 0 := minpoly.aeval ℝ A
    simp only [map_pow, Polynomial.aeval_X, map_add, map_mul] at h1
    rw [hp0, zero_mul, zero_add] at h1
    exact h1
  have hr_deg : r.natDegree < d := by
    by_cases hr0 : r = 0
    · simp [hr0, hd_pos]
    · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hp_monic
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp_monic.ne_zero]
        at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hr_sum : r = ∑ j ∈ Finset.range d, Polynomial.monomial j (r.coeff j) :=
    r.as_sum_range' d hr_deg
  have hAk_sum : A ^ k = ∑ j ∈ Finset.range d, r.coeff j • A ^ j := by
    conv_lhs => rw [hAk, hr_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def]
  rintro x ⟨u, rfl⟩
  change (A ^ k * B) *ᵥ u ∈ Matrix.reachableSubmoduleUpTo A B d
  rw [hAk_sum, Matrix.sum_mul, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _
    (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (Finset.mem_range.mp hj) u)

lemma leastSingularValue_controllabilityMatrix_pos {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : A.IsControllable B) :
    0 < Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) := by
  rw [leastSingularValue_controllabilityMatrix_eq]
  exact (leastSingularValue_controllabilityBlock_minpoly_pos hctrl).trans_le
    (leastSingularValue_controllabilityBlock_mono A B (minpoly_natDegree_le_card A))

end ControllabilityScales

end Papers.arxiv_2610_02187
