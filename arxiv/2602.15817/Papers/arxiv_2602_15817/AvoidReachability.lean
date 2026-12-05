module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yang Yu, Songyuan Zhang,
   Matthew Cleaveland, Mitchell Black, Chuchu Fan, "Solving Parameter-Robust Avoid Problems with
   Unknown Feasibility using Reinforcement Learning", arXiv:2602.15817 (v1),
   https://arxiv.org/abs/2602.15817. Original paper copyright (c) 2026 the author(s) and
   (c) 2025 Massachusetts Institute of Technology (see camera.tex),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Parameter-Robust Avoid Problems, Reachability Equivalence, and Adaptive Cruise Control

Formalization under standard Lean axioms of the discrete-time parameter-robust avoid problem,
reachability and sum-over-time RL equivalences, infeasibility collapse, maximum feasible
parameter set formulation, and the 2D Adaptive Cruise Control (ACC) witness (`arXiv:2602.15817v1`).

## Main declarations

- `admissiblePolicies`, `avoidSet`, `closedLoopTraj`, `closedLoopTraj_eq_stateRollout`,
  `augDynamics`, `augTraj_eq_pair`, `initialAugSet`: parameter-dependent dynamics and rollout.
- `IsParamRobustAvoidFeasible`, `trajSupCost`, `reachValue`, `IsReachMin`, `safeSet`,
  `prop_reachability_rl_equivalence`, `prop_reachability_rl_equivalence_of_gluing`,
  `exists_reachValue_zero_unattained_infeasible`, `exists_nonGluing_safeSet_infeasible`:
  reachability value function, feasibility equivalence, and sharpness counterexamples.
- `firstUnsafeTime`, `truncatedSum`, `avoidSumCost`, `avoidNegCost`, `avoidValue`,
  `avoidCostValue`, `lem_reach_avoid_equivalence_on`, `lem_reach_avoid_equivalence`: first
  hitting time in `WithTop ℕ`, indicator cost/reward, and reach-avoid equality.
- `robustReward`, `robustCost`, `maxRobustReward`, `minRobustCost`,
  `robustReward_eq_neg_one_of_infeasible`, `maxFeasibleParamSet`, `isGreatest_maxFeasibleParamSet`:
  worst-case objective collapse and greatest feasible subset.
- `accXSet`, `accUSet`, `accThetaSet`, `accPolicies`, `accDyn`, `accInit`, `accH`,
  `accBrakePolicy`, `acc_isReachMin`, `acc_theta_mem_maxFeasibleParamSet_iff`,
  `acc_maxFeasibleParamSet_ssubset`, `acc_infeasibility_collapse`, `acc_joint_theorems_witness`:
  intended-domain 2D discrete-time ACC witness satisfying all standing hypotheses jointly.
- `exists_camera_avoidValue_codomain_mismatch`,
  `exists_camera_maxCISet_literal_constraint_witness`, `acc_errata_witness`: source discrepancies
  counterexamples.

## Source correspondence

In `camera.tex` and `subtex/proofs.tex` (`arXiv:2602.15817v1`):
- `eq:dynamics` (`camera.tex:141-147`): `closedLoopTraj`, `closedLoopTraj_eq_stateRollout`,
  `admissiblePolicies`, `avoidSet`.
- `eq:avoid_problem_max` (`camera.tex:157-172`), `\label{app:reachability_rl_equivalence}`
  (`subtex/proofs.tex:3-28`): `augDynamics`, `initialAugSet`, `trajSupCost`, `reachValue`,
  `IsReachMin`, `safeSet`, `IsParamRobustAvoidFeasible`, `prop_reachability_rl_equivalence`.
- `eq:avoid_problem_sum` (`camera.tex:175-182`), `\label{lem:reach_avoid_equivalence}`
  (`subtex/proofs.tex:30-51`): `firstUnsafeTime`, `avoidSumCost`, `avoidNegCost`, `avoidValue`,
  `lem_reach_avoid_equivalence`.
- `eq:robust_rl` (`camera.tex:194-197, 214-215`): `robustReward`, `robustCost`, `maxRobustReward`,
  `minRobustCost`, `robustReward_eq_neg_one_of_infeasible`.
- `eq:max_ci_set` (`camera.tex:224-229`): `maxFeasibleParamSet`, `isGreatest_maxFeasibleParamSet`,
  `isGreatest_maxFeasibleParamSet_robustReward`, `isGreatest_maxFeasibleParamSet_robustCost`.
- `\label{fig:acc}` (`camera.tex:206-210, 232-234`, `f/acc_description_labeled_v2.pdf`):
  2D Adaptive Cruise Control `accDyn`, `accInit`, `accH`, `acc_joint_theorems_witness`.

## Formalization notes

In `camera.tex` (`arXiv:2602.15817v1`):
1. `camera.tex:175, 179` (`eq:avoid_problem_sum`) and `camera.tex:215` state value codomain
   `{0, 1}` and unsafe worst-case value `1`, whereas `eq:avoid_problem_sum` and `eq:robust_rl`
   sum `-1{h_θ(x_k) > 0}`, giving `V(x₀; θ) = -1 ∉ {0, 1}` on unsafe pairs
   (`exists_camera_avoidValue_codomain_mismatch`).
2. `camera.tex:227` (`eq:max_ci_set`) writes `max_π min_θ ∑ 1{h_θ(x_k) > 0} = 0` without the
   minus sign of `eq:robust_rl` (dually needing `min_π max_θ`); literally, any `Θ'` containing a
   feasible parameter satisfies `min_θ ∑ 1{h_θ(x_k) > 0} = 0` even with infeasible elements
   (`exists_camera_maxCISet_literal_constraint_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2602_15817

private lemma sSup_image_eq_const {α : Type*} {s : Set α} {g : α → ℝ} {c : ℝ}
    (hs : s.Nonempty) (hg : ∀ x ∈ s, g x = c) : sSup (g '' s) = c := by
  have himg : g '' s = {c} := Set.ext fun y ↦
    ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hg x hx, fun hy ↦ let ⟨x, hx⟩ := hs; ⟨x, hx, hy ▸ hg x hx⟩⟩
  rw [himg, csSup_singleton]

private lemma sInf_image_eq_const {α : Type*} {s : Set α} {g : α → ℝ} {c : ℝ}
    (hs : s.Nonempty) (hg : ∀ x ∈ s, g x = c) : sInf (g '' s) = c := by
  have himg : g '' s = {c} := Set.ext fun y ↦
    ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hg x hx, fun hy ↦ let ⟨x, hx⟩ := hs; ⟨x, hx, hy ▸ hg x hx⟩⟩
  rw [himg, csInf_singleton]

/-! ### Section 1: Parameter-Dependent Dynamics and Closed-Loop Rollout -/

section DynamicsAndTrajectories
open PaperLib
variable {X U Θ : Type*}

/-- Admissible parameter-dependent feedback policies mapping `XSet × ΘSet` into `USet`. -/
def admissiblePolicies (XSet : Set X) (USet : Set U) (ΘSet : Set Θ) : Set (X → Θ → U) :=
  {π | ∀ θ ∈ ΘSet, ∀ x ∈ XSet, π x θ ∈ USet}
theorem admissiblePolicies_def (XSet : Set X) (USet : Set U) (ΘSet : Set Θ) :
    admissiblePolicies XSet USet ΘSet =
      {π : X → Θ → U | ∀ θ ∈ ΘSet, ∀ x ∈ XSet, π x θ ∈ USet} := rfl
@[simp, grind =] lemma mem_admissiblePolicies_iff {XSet : Set X} {USet : Set U}
    {ΘSet : Set Θ} {π : X → Θ → U} :
    π ∈ admissiblePolicies XSet USet ΘSet ↔ ∀ θ ∈ ΘSet, ∀ x ∈ XSet, π x θ ∈ USet := Iff.rfl
/-- Nonemptiness of `admissiblePolicies` whenever `USet` is nonempty. -/
theorem admissiblePolicies_nonempty {XSet : Set X} {USet : Set U} {ΘSet : Set Θ}
    (hU : USet.Nonempty) : (admissiblePolicies XSet USet ΘSet).Nonempty :=
  let ⟨u, hu⟩ := hU; ⟨fun _ _ ↦ u, fun _ _ _ _ ↦ hu⟩
/-- Parameter-wise gluing closure of `admissiblePolicies`. -/
theorem admissiblePolicies_paramGluing {XSet : Set X} {USet : Set U} {ΘSet : Set Θ}
    (g : Θ → X → Θ → U) (hg : ∀ θ ∈ ΘSet, g θ ∈ admissiblePolicies XSet USet ΘSet) :
    (fun x θ ↦ g θ x θ) ∈ admissiblePolicies XSet USet ΘSet :=
  fun θ hθ x hx ↦ hg θ hθ θ hθ x hx

/-- Unsafe (avoid) set `{x | 0 < h θ x}` for parameter `θ` and safety function `h`. -/
def avoidSet (h : Θ → X → ℝ) (θ : Θ) : Set X := {x | 0 < h θ x}
theorem avoidSet_def (h : Θ → X → ℝ) (θ : Θ) : avoidSet h θ = {x | 0 < h θ x} := rfl
@[simp, grind =] lemma mem_avoidSet_iff {h : Θ → X → ℝ} {θ : Θ} {x : X} :
    x ∈ avoidSet h θ ↔ 0 < h θ x := Iff.rfl

/-- Closed-loop discrete-time trajectory `k ↦ closedLoopTraj f π x₀ θ k`. -/
def closedLoopTraj (f : Θ → X → U → X) (π : X → Θ → U) (x₀ : X) (θ : Θ) : ℕ → X
  | 0 => x₀
  | k + 1 => f θ (closedLoopTraj f π x₀ θ k) (π (closedLoopTraj f π x₀ θ k) θ)
theorem closedLoopTraj_def (f : Θ → X → U → X) (π : X → Θ → U) (x₀ : X) (θ : Θ) :
    closedLoopTraj f π x₀ θ = Nat.rec x₀ (fun _ xk ↦ f θ xk (π xk θ)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [closedLoopTraj, ih]
@[simp, grind =] lemma closedLoopTraj_zero (f : Θ → X → U → X) (π : X → Θ → U) (x₀ : X)
    (θ : Θ) : closedLoopTraj f π x₀ θ 0 = x₀ := rfl
@[simp, grind =] lemma closedLoopTraj_succ (f : Θ → X → U → X) (π : X → Θ → U) (x₀ : X)
    (θ : Θ) (k : ℕ) : closedLoopTraj f π x₀ θ (k + 1) =
      f θ (closedLoopTraj f π x₀ θ k) (π (closedLoopTraj f π x₀ θ k) θ) := rfl
/-- Bridge connecting `closedLoopTraj` to `Dynamics.stateRollout`. -/
theorem closedLoopTraj_eq_stateRollout (f : Θ → X → U → X) (π : X → Θ → U) (x₀ : X)
    (θ : Θ) (k : ℕ) : closedLoopTraj f π x₀ θ k = Dynamics.stateRollout (fun _ x u ↦ f θ x u)
      x₀ (fun j ↦ π (closedLoopTraj f π x₀ θ j) θ) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [closedLoopTraj_succ, Dynamics.stateRollout_succ, ← ih]
/-- Trajectory invariance under pointwise agreement of policies at parameter `θ`. -/
theorem closedLoopTraj_congr_param (f : Θ → X → U → X) {π₁ π₂ : X → Θ → U} (x₀ : X) (θ : Θ)
    (hπ : ∀ x, π₁ x θ = π₂ x θ) (k : ℕ) :
    closedLoopTraj f π₁ x₀ θ k = closedLoopTraj f π₂ x₀ θ k := by
  induction k with | zero => rfl | succ k ih => simp only [closedLoopTraj_succ, ih, hπ]
/-- Forward invariance of `XSet` along `closedLoopTraj` under admissible policies. -/
theorem closedLoopTraj_mem_of_mapsTo {XSet : Set X} {USet : Set U} {ΘSet : Set Θ}
    {f : Θ → X → U → X} {π : X → Θ → U} {x₀ : X} {θ : Θ} (hθ : θ ∈ ΘSet) (hx₀ : x₀ ∈ XSet)
    (hπ : π ∈ admissiblePolicies XSet USet ΘSet)
    (hf : ∀ θ' ∈ ΘSet, ∀ x ∈ XSet, ∀ u ∈ USet, f θ' x u ∈ XSet) (k : ℕ) :
    closedLoopTraj f π x₀ θ k ∈ XSet := by
  induction k with | zero => exact hx₀ | succ k ih => exact hf θ hθ _ ih _ (hπ θ hθ _ ih)

/-- Augmented dynamics on `X × Θ` holding the parameter component constant. -/
def augDynamics (f : Θ → X → U → X) (p : X × Θ) (u : U) : X × Θ := (f p.2 p.1 u, p.2)
theorem augDynamics_def (f : Θ → X → U → X) : augDynamics f = fun p u ↦ (f p.2 p.1 u, p.2) := rfl
@[simp, grind =] lemma augDynamics_apply (f : Θ → X → U → X) (p : X × Θ) (u : U) :
    augDynamics f p u = (f p.2 p.1 u, p.2) := rfl
/-- Rollout of `augDynamics` agrees with `(closedLoopTraj f π x₀ θ k, θ)`. -/
theorem augTraj_eq_pair (f : Θ → X → U → X) (π : X → Θ → U) (x₀ : X) (θ : Θ) (k : ℕ) :
    Dynamics.stateRollout (fun _ p u ↦ augDynamics f p u) (x₀, θ)
        (fun j ↦ π (closedLoopTraj f π x₀ θ j) θ) k = (closedLoopTraj f π x₀ θ k, θ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Dynamics.stateRollout_succ, ih, augDynamics_apply, closedLoopTraj_succ]

/-- Initial augmented state-parameter set `{(s₀ θ, θ) | θ ∈ ΘSet}`. -/
def initialAugSet (s₀ : Θ → X) (ΘSet : Set Θ) : Set (X × Θ) := (fun θ ↦ (s₀ θ, θ)) '' ΘSet
theorem initialAugSet_def (s₀ : Θ → X) (ΘSet : Set Θ) :
    initialAugSet s₀ ΘSet = (fun θ ↦ (s₀ θ, θ)) '' ΘSet := rfl
@[simp, grind =] lemma mem_initialAugSet_iff {s₀ : Θ → X} {ΘSet : Set Θ} {p : X × Θ} :
    p ∈ initialAugSet s₀ ΘSet ↔ p.2 ∈ ΘSet ∧ s₀ p.2 = p.1 :=
  ⟨fun ⟨_, hθ, hp⟩ ↦ hp ▸ ⟨hθ, rfl⟩, fun ⟨hθ, hp⟩ ↦ ⟨p.2, hθ, Prod.ext hp rfl⟩⟩

end DynamicsAndTrajectories

/-! ### Section 2: Parameter-Robust Avoid Problem and Reachability Equivalence -/

section ReachabilityEquivalence
variable {X U Θ : Type*}

/-- Feasibility of the parameter-robust avoid problem on `ΘSet` with policy class `M`. -/
def IsParamRobustAvoidFeasible (f : Θ → X → U → X) (s₀ : Θ → X)
    (h : Θ → X → ℝ) (M : Set (X → Θ → U)) (ΘSet : Set Θ) : Prop :=
  ∃ π ∈ M, ∀ θ ∈ ΘSet, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0
theorem isParamRobustAvoidFeasible_def (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (ΘSet : Set Θ) : IsParamRobustAvoidFeasible f s₀ h M ΘSet =
      (∃ π ∈ M, ∀ θ ∈ ΘSet, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0) := rfl
@[simp, grind =] lemma isParamRobustAvoidFeasible_iff {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} {ΘSet : Set Θ} :
    IsParamRobustAvoidFeasible f s₀ h M ΘSet ↔
      ∃ π ∈ M, ∀ θ ∈ ΘSet, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 := Iff.rfl
/-- Monotonicity of feasibility under shrinking the parameter set. -/
theorem IsParamRobustAvoidFeasible.mono {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} {Θ₁ Θ₂ : Set Θ} (hf : IsParamRobustAvoidFeasible f s₀ h M Θ₂)
    (hsub : Θ₁ ⊆ Θ₂) : IsParamRobustAvoidFeasible f s₀ h M Θ₁ :=
  let ⟨π, hπ, hsafe⟩ := hf; ⟨π, hπ, fun θ hθ k ↦ hsafe θ (hsub hθ) k⟩
/-- Monotonicity of feasibility under enlarging the policy class. -/
theorem IsParamRobustAvoidFeasible.mono_policyClass {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M₁ M₂ : Set (X → Θ → U)} {ΘSet : Set Θ}
    (hf : IsParamRobustAvoidFeasible f s₀ h M₁ ΘSet) (hM : M₁ ⊆ M₂) :
    IsParamRobustAvoidFeasible f s₀ h M₂ ΘSet :=
  let ⟨π, hπ, hsafe⟩ := hf; ⟨π, hM hπ, hsafe⟩

/-- Worst-case safety value `sup_{k ≥ 0} h θ (x_k)` in `EReal`. -/
noncomputable def trajSupCost (f : Θ → X → U → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (x₀ : X) (θ : Θ) : EReal :=
  ⨆ k : ℕ, (h θ (closedLoopTraj f π x₀ θ k) : EReal)
theorem trajSupCost_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U) (x₀ : X)
    (θ : Θ) : trajSupCost f h π x₀ θ = ⨆ k : ℕ, (h θ (closedLoopTraj f π x₀ θ k) : EReal) := rfl
/-- Characterization `trajSupCost ≤ 0` iff the closed-loop trajectory stays in `h ≤ 0`. -/
theorem trajSupCost_le_zero_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} :
    trajSupCost f h π x₀ θ ≤ 0 ↔ ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0 := by
  rw [trajSupCost_def, iSup_le_iff]; exact forall_congr' fun k ↦ EReal.coe_le_coe_iff
/-- Coercion of `trajSupCost` to real `iSup` when trajectory safety values are bounded above. -/
theorem trajSupCost_eq_coe_iSup_of_bddAbove {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {π : X → Θ → U} {x₀ : X} {θ : Θ}
    (hb : BddAbove (Set.range fun k ↦ h θ (closedLoopTraj f π x₀ θ k))) :
    trajSupCost f h π x₀ θ = (((⨆ k : ℕ, h θ (closedLoopTraj f π x₀ θ k)) : ℝ) : EReal) := by
  refine le_antisymm (by rw [trajSupCost_def]; exact iSup_le fun k ↦
    EReal.coe_le_coe_iff.mpr (le_ciSup hb k)) ?_
  cases hsup : trajSupCost f h π x₀ θ using EReal.rec with
  | bot => exfalso; have h0 := le_iSup (fun k ↦ (h θ (closedLoopTraj f π x₀ θ k) : EReal)) 0
           rw [← trajSupCost_def, hsup] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
  | coe r => refine EReal.coe_le_coe_iff.mpr (ciSup_le fun k ↦ EReal.coe_le_coe_iff.mp ?_)
             have hk := le_iSup (fun k ↦ (h θ (closedLoopTraj f π x₀ θ k) : EReal)) k
             rwa [← trajSupCost_def, hsup] at hk
  | top => exact le_top

/-- Reachability value function `V_reach(x₀; θ) = inf_{π ∈ M} sup_{k ≥ 0} h θ (x_k)` in `EReal`. -/
noncomputable def reachValue (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) : EReal := ⨅ π ∈ M, trajSupCost f h π x₀ θ
theorem reachValue_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) : reachValue f h M x₀ θ = ⨅ π ∈ M, trajSupCost f h π x₀ θ := rfl
/-- Any policy `π ∈ M` bounds `reachValue f h M x₀ θ` from above. -/
theorem reachValue_le_trajSupCost {f : Θ → X → U → X} {h : Θ → X → ℝ} {M : Set (X → Θ → U)}
    {π : X → Θ → U} (hπ : π ∈ M) (x₀ : X) (θ : Θ) :
    reachValue f h M x₀ θ ≤ trajSupCost f h π x₀ θ := iInf₂_le π hπ

/-- `IsReachMin f h M x₀ θ v` asserts `v` is the attained minimum of `trajSupCost` over `M`. -/
def IsReachMin (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U)) (x₀ : X)
    (θ : Θ) (v : EReal) : Prop := IsLeast ((fun π ↦ trajSupCost f h π x₀ θ) '' M) v
theorem isReachMin_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U)) (x₀ : X)
    (θ : Θ) (v : EReal) : IsReachMin f h M x₀ θ v =
      IsLeast ((fun π ↦ trajSupCost f h π x₀ θ) '' M) v := rfl
/-- An attained minimum `IsReachMin` equals `reachValue`. -/
theorem IsReachMin.eq_reachValue {f : Θ → X → U → X} {h : Θ → X → ℝ} {M : Set (X → Θ → U)}
    {x₀ : X} {θ : Θ} {v : EReal} (hv : IsReachMin f h M x₀ θ v) : reachValue f h M x₀ θ = v := by
  refine le_antisymm ?_ (le_iInf₂ fun π hπ ↦ hv.2 ⟨π, hπ, rfl⟩)
  obtain ⟨π, hπ, rfl⟩ := hv.1; exact reachValue_le_trajSupCost hπ x₀ θ
/-- Attainment characterization of `IsReachMin f h M x₀ θ (reachValue f h M x₀ θ)`. -/
theorem isReachMin_reachValue_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {M : Set (X → Θ → U)}
    {x₀ : X} {θ : Θ} : IsReachMin f h M x₀ θ (reachValue f h M x₀ θ) ↔
      ∃ π ∈ M, trajSupCost f h π x₀ θ = reachValue f h M x₀ θ := by
  refine ⟨fun hmin ↦ hmin.1, fun ⟨π, hπ, hEq⟩ ↦ ⟨⟨π, hπ, hEq⟩, ?_⟩⟩
  rintro _ ⟨π', hπ', rfl⟩; exact reachValue_le_trajSupCost hπ' x₀ θ

/-- Zero-sublevel safe set `{(x₀, θ) | V_reach(x₀; θ) ≤ 0}`. -/
def safeSet (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U)) : Set (X × Θ) :=
  {p | reachValue f h M p.1 p.2 ≤ 0}
theorem safeSet_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U)) :
    safeSet f h M = {p : X × Θ | reachValue f h M p.1 p.2 ≤ 0} := rfl
@[simp, grind =] lemma mem_safeSet_iff {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} {p : X × Θ} : p ∈ safeSet f h M ↔ reachValue f h M p.1 p.2 ≤ 0 := Iff.rfl
/-- Parameter-robust feasibility implies `initialAugSet s₀ ΘSet ⊆ safeSet f h M`. -/
theorem initialAugSet_subset_safeSet_of_feasible {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} {ΘSet : Set Θ}
    (hf : IsParamRobustAvoidFeasible f s₀ h M ΘSet) :
    initialAugSet s₀ ΘSet ⊆ safeSet f h M := by
  rintro ⟨x, θ⟩ hp; obtain ⟨hθ, hx⟩ := mem_initialAugSet_iff.mp hp
  dsimp only at hθ hx; subst hx; obtain ⟨π, hπ, hsafe⟩ := hf
  exact le_trans (reachValue_le_trajSupCost hπ (s₀ θ) θ)
    (trajSupCost_le_zero_iff.mpr fun k ↦ hsafe θ hθ k)

/-- General policy-gluing equivalence between `initialAugSet ⊆ safeSet` and feasibility. -/
theorem prop_reachability_rl_equivalence_of_gluing {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} {ΘSet : Set Θ} (hM : M.Nonempty)
    (hglue : ∀ g : Θ → X → Θ → U, (∀ θ ∈ ΘSet, g θ ∈ M) → (fun x θ ↦ g θ x θ) ∈ M)
    (hatt : ∀ θ ∈ ΘSet, IsReachMin f h M (s₀ θ) θ (reachValue f h M (s₀ θ) θ))
    (hsub : initialAugSet s₀ ΘSet ⊆ safeSet f h M) :
    IsParamRobustAvoidFeasible f s₀ h M ΘSet := by
  classical
  obtain ⟨π₀, hπ₀⟩ := hM
  have hex : ∀ θ ∈ ΘSet, ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 := by
    intro θ hθ; have hmem : (s₀ θ, θ) ∈ safeSet f h M := hsub (mem_initialAugSet_iff.mpr ⟨hθ, rfl⟩)
    obtain ⟨π, hπ, hEq⟩ := isReachMin_reachValue_iff.mp (hatt θ hθ)
    exact ⟨π, hπ, trajSupCost_le_zero_iff.mp (hEq ▸ hmem)⟩
  let g : Θ → X → Θ → U := fun θ ↦ if hθ : θ ∈ ΘSet then (hex θ hθ).choose else π₀
  have hg_mem : ∀ θ ∈ ΘSet, g θ ∈ M := fun θ hθ ↦ by
    dsimp only [g]; rw [dite_eq_left hθ]; exact (hex θ hθ).choose_spec.1
  let πStar : X → Θ → U := fun x θ ↦ g θ x θ
  refine ⟨πStar, hglue g hg_mem, fun θ hθ k ↦ ?_⟩
  have hcongr : ∀ x, πStar x θ = (hex θ hθ).choose x θ := fun x ↦ by
    dsimp only [πStar, g]; rw [dite_eq_left hθ]
  rw [closedLoopTraj_congr_param f (s₀ θ) θ hcongr k]; exact (hex θ hθ).choose_spec.2 k

/-- Parameter-robust avoid equivalence for `admissiblePolicies XSet USet ΘSet`. -/
theorem prop_reachability_rl_equivalence {XSet : Set X} {USet : Set U} {ΘSet : Set Θ}
    {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ} (hU : USet.Nonempty)
    (hatt : ∀ θ ∈ ΘSet, IsReachMin f h (admissiblePolicies XSet USet ΘSet) (s₀ θ) θ
      (reachValue f h (admissiblePolicies XSet USet ΘSet) (s₀ θ) θ)) :
    initialAugSet s₀ ΘSet ⊆ safeSet f h (admissiblePolicies XSet USet ΘSet) ↔
      IsParamRobustAvoidFeasible f s₀ h (admissiblePolicies XSet USet ΘSet) ΘSet :=
  ⟨prop_reachability_rl_equivalence_of_gluing
    (admissiblePolicies_nonempty hU) admissiblePolicies_paramGluing hatt,
    initialAugSet_subset_safeSet_of_feasible⟩

/-- Sharpness counterexample for attainment: `reachValue = 0` unattained yields infeasibility. -/
theorem exists_reachValue_zero_unattained_infeasible :
    ∃ (f : Unit → ℝ → ℕ → ℝ) (s₀ : Unit → ℝ) (h : Unit → ℝ → ℝ),
      let M : Set (ℝ → Unit → ℕ) := Set.univ
      initialAugSet s₀ Set.univ ⊆ safeSet f h M ∧
        ¬ IsParamRobustAvoidFeasible f s₀ h M Set.univ := by
  let f : Unit → ℝ → ℕ → ℝ := fun _ _ u ↦ 1 / ((u : ℝ) + 1)
  let s₀ : Unit → ℝ := fun _ ↦ 0; let h : Unit → ℝ → ℝ := fun _ x ↦ x
  refine ⟨f, s₀, h, ?_⟩; intro M; refine ⟨?_, ?_⟩
  · rintro ⟨x, θ⟩ hp
    obtain ⟨-, hx⟩ := mem_initialAugSet_iff.mp hp; dsimp only at hx; subst hx; rw [mem_safeSet_iff]
    cases hv : reachValue f h M (s₀ θ) θ using EReal.rec with
    | bot => exact bot_le
    | top =>
      exfalso; have hle := reachValue_le_trajSupCost (M := M) (f := f) (h := h)
        (π := fun _ _ ↦ 0) (Set.mem_univ _) (s₀ θ) θ
      have htop : trajSupCost f h (fun _ _ ↦ 0) (s₀ θ) θ ≤ (1 : EReal) := by
        rw [trajSupCost_def]; exact iSup_le fun k ↦ by
          cases k with | zero => simp [h, s₀] | succ k => simp [closedLoopTraj_succ, f, h]
      rw [hv] at hle; exact EReal.coe_ne_top 1 (top_le_iff.mp (le_trans hle htop))
    | coe r =>
      by_contra hr; have hrpos : 0 < r := not_le.mp fun hr0 ↦ hr (EReal.coe_le_coe_iff.mpr hr0)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos; let π : ℝ → Unit → ℕ := fun _ _ ↦ n
      have hsup : trajSupCost f h π (s₀ θ) θ ≤ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
        rw [trajSupCost_def]; exact iSup_le fun k ↦ by
          cases k with
          | zero =>
            simp only [closedLoopTraj_zero, h, s₀]
            exact EReal.coe_le_coe_iff.mpr (by positivity)
          | succ k => simp only [closedLoopTraj_succ, π, f, h]; exact le_rfl
      have hle := reachValue_le_trajSupCost (M := M) (f := f) (h := h) (Set.mem_univ π) (s₀ θ) θ
      rw [hv] at hle; exact lt_irrefl (r : EReal)
        (lt_of_le_of_lt (le_trans hle hsup) (EReal.coe_lt_coe_iff.mpr hn))
  · rintro ⟨π, -, hsafe⟩; have h1 := hsafe () (Set.mem_univ ()) 1
    simp only [closedLoopTraj_succ, closedLoopTraj_zero, f, s₀, h] at h1
    have hpos : (0 : ℝ) < 1 / ((π 0 () : ℝ) + 1) := by positivity
    linarith

/-- Sharpness counterexample for parameter-wise gluing on parameter-independent policies. -/
theorem exists_nonGluing_safeSet_infeasible :
    ∃ (f : Bool → ℝ → Bool → ℝ) (s₀ : Bool → ℝ) (h : Bool → ℝ → ℝ),
      let M : Set (ℝ → Bool → Bool) := {π | ∀ x θ₁ θ₂, π x θ₁ = π x θ₂}
      (∀ θ, IsReachMin f h M (s₀ θ) θ (reachValue f h M (s₀ θ) θ)) ∧
        initialAugSet s₀ Set.univ ⊆ safeSet f h M ∧
        ¬ IsParamRobustAvoidFeasible f s₀ h M Set.univ := by
  let f : Bool → ℝ → Bool → ℝ := fun θ _ u ↦ if u = θ then 0 else 1
  let s₀ : Bool → ℝ := fun _ ↦ 0; let h : Bool → ℝ → ℝ := fun _ x ↦ x
  refine ⟨f, s₀, h, ?_⟩; intro M
  have hmem : ∀ b : Bool, (fun _ _ ↦ b) ∈ M := fun _ _ _ _ ↦ rfl
  have htraj : ∀ b : Bool, ∀ k, closedLoopTraj f (fun _ _ ↦ b) 0 b k = 0 := fun b k ↦ by
    cases k with | zero => rfl | succ k => simp [closedLoopTraj_succ, f]
  have hsup : ∀ b : Bool, trajSupCost f h (fun _ _ ↦ b) 0 b = 0 := fun b ↦ by
    rw [trajSupCost_def]; refine le_antisymm (iSup_le fun k ↦ by rw [htraj b k]; exact le_rfl) ?_
    simpa [h] using le_iSup (fun k ↦ (h b (closedLoopTraj f (fun _ _ ↦ b) 0 b k) : EReal)) 0
  have hnn : ∀ (π : ℝ → Bool → Bool) (θ : Bool), 0 ≤ trajSupCost f h π 0 θ := fun π θ ↦ by
    rw [trajSupCost_def]
    simpa [h] using le_iSup (fun k ↦ (h θ (closedLoopTraj f π 0 θ k) : EReal)) 0
  refine ⟨fun θ ↦ ?_, ?_, ?_⟩
  · have hEq : reachValue f h M 0 θ = 0 := le_antisymm
      (le_trans (reachValue_le_trajSupCost (hmem θ) 0 θ) (hsup θ).le) (le_iInf₂ fun π _ ↦ hnn π θ)
    change IsReachMin f h M 0 θ (reachValue f h M 0 θ); rw [hEq]
    refine ⟨⟨fun _ _ ↦ θ, hmem θ, hsup θ⟩, ?_⟩; rintro _ ⟨π, _, rfl⟩; exact hnn π θ
  · rintro ⟨x, θ⟩ hp; obtain ⟨-, hx⟩ := mem_initialAugSet_iff.mp hp
    dsimp only at hx; subst hx; rw [mem_safeSet_iff]
    exact le_trans (reachValue_le_trajSupCost (hmem θ) 0 θ) (hsup θ).le
  · rintro ⟨π, hπM, hsafe⟩
    have hT := hsafe true (Set.mem_univ true) 1; have hF := hsafe false (Set.mem_univ false) 1
    simp only [closedLoopTraj_succ, closedLoopTraj_zero, s₀, f, h] at hT hF
    have heq : π 0 true = π 0 false := hπM 0 true false
    cases hval : π 0 false
    · simp only [heq, hval] at hT; norm_num at hT
    · simp only [hval] at hF; norm_num at hF

end ReachabilityEquivalence

/-! ### Section 3: First Hitting Time, Sum-over-Time Objective, and Reach-Avoid Equivalence -/

section SumOverTimeAndEquivalence
variable {X U Θ : Type*}

/-- Unit indicator of `{r : ℝ | 0 < r}` used in sum-over-time avoid objectives. -/
noncomputable def posInd (r : ℝ) : ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) r
theorem posInd_def (r : ℝ) :
    posInd r = Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) r := rfl
@[simp] lemma posInd_of_pos {r : ℝ} (hr : 0 < r) : posInd r = 1 := Set.indicator_of_mem hr _
@[simp] lemma posInd_of_nonpos {r : ℝ} (hr : r ≤ 0) : posInd r = 0 :=
  Set.indicator_of_notMem (not_lt.mpr hr) _

/-- First hitting time `min {k ≥ 0 | 0 < h θ (x_k)}` in `WithTop ℕ` (`⊤` when always safe). -/
noncomputable def firstUnsafeTime (f : Θ → X → U → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (x₀ : X) (θ : Θ) : WithTop ℕ := by
  classical exact if hex : ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k) then
    WithTop.some (Nat.find hex) else ⊤
theorem firstUnsafeTime_def (f : Θ → X → U → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (x₀ : X) (θ : Θ) :
    firstUnsafeTime f h π x₀ θ = by
      classical exact if hex : ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k) then
        WithTop.some (Nat.find hex) else ⊤ := rfl
/-- `firstUnsafeTime` is `⊤` iff the closed-loop trajectory stays in `h ≤ 0` for all `k`. -/
theorem firstUnsafeTime_eq_top_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} :
    firstUnsafeTime f h π x₀ θ = ⊤ ↔ ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0 := by
  dsimp only [firstUnsafeTime]; split_ifs with hex
  · exact ⟨fun hEq ↦ False.elim (WithTop.coe_ne_top hEq),
      fun hs ↦ let ⟨k, hk⟩ := hex; absurd hk (not_lt.mpr (hs k))⟩
  · push Not at hex; exact iff_of_true rfl hex
/-- `firstUnsafeTime` equals `n` iff `n` is the first time step with `0 < h θ (x_n)`. -/
theorem firstUnsafeTime_eq_some_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} {n : ℕ} : firstUnsafeTime f h π x₀ θ = WithTop.some n ↔
      (∀ k < n, h θ (closedLoopTraj f π x₀ θ k) ≤ 0) ∧ 0 < h θ (closedLoopTraj f π x₀ θ n) := by
  dsimp only [firstUnsafeTime]; split_ifs with hex
  · rw [WithTop.coe_eq_coe]
    refine ⟨fun hEq ↦ ?_, fun ⟨hlt, hn⟩ ↦ le_antisymm (Nat.find_le hn)
      (le_of_not_gt fun hlt' ↦ not_lt_of_ge (hlt _ hlt') (Nat.find_spec hex))⟩
    subst hEq; exact ⟨fun k hk ↦ not_lt.mp (Nat.find_min hex hk), Nat.find_spec hex⟩
  · exact ⟨fun hEq ↦ False.elim (WithTop.top_ne_coe hEq), fun ⟨_, hn⟩ ↦ absurd ⟨n, hn⟩ hex⟩
/-- Least-element characterization of `firstUnsafeTime` when an unsafe step exists. -/
theorem isLeast_firstUnsafeTime_of_exists {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {π : X → Θ → U} {x₀ : X} {θ : Θ}
    (hex : ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k)) :
    IsLeast {t : WithTop ℕ | ∃ k : ℕ, WithTop.some k = t ∧ 0 < h θ (closedLoopTraj f π x₀ θ k)}
      (firstUnsafeTime f h π x₀ θ) := by
  classical let n := Nat.find hex
  rw [firstUnsafeTime_eq_some_iff.mpr
    ⟨fun k hk ↦ not_lt.mp (Nat.find_min hex hk), Nat.find_spec hex⟩]
  exact ⟨⟨n, rfl, Nat.find_spec hex⟩,
    fun _ ⟨k, hkEq, hk⟩ ↦ hkEq ▸ WithTop.coe_le_coe.mpr (Nat.find_le hk)⟩

/-- Sum of `a : ℕ → ℝ` up to `T : WithTop ℕ` (`∑' k, a k` when `T = ⊤`). -/
noncomputable def truncatedSum (a : ℕ → ℝ) (T : WithTop ℕ) : ℝ :=
  WithTop.recTopCoe (∑' k : ℕ, a k) (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) T
theorem truncatedSum_def (a : ℕ → ℝ) (T : WithTop ℕ) :
    truncatedSum a T =
      WithTop.recTopCoe (∑' k : ℕ, a k) (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) T := rfl
@[simp, grind =] lemma truncatedSum_top (a : ℕ → ℝ) : truncatedSum a ⊤ = ∑' k : ℕ, a k := rfl
@[simp, grind =] lemma truncatedSum_some (a : ℕ → ℝ) (n : ℕ) :
    truncatedSum a (n : WithTop ℕ) = ∑ k ∈ Finset.range (n + 1), a k := rfl

/-- Sum-over-time indicator cost `∑_{k=0}^{T_{θ,x₀}} 1{h θ (x_k) > 0}`. -/
noncomputable def avoidSumCost (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : ℝ :=
  truncatedSum (fun k ↦ posInd (h θ (closedLoopTraj f π x₀ θ k))) (firstUnsafeTime f h π x₀ θ)
theorem avoidSumCost_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : avoidSumCost f h π x₀ θ =
      truncatedSum (fun k ↦ posInd (h θ (closedLoopTraj f π x₀ θ k)))
        (firstUnsafeTime f h π x₀ θ) := rfl
/-- Signed sum-over-time RL reward `∑_{k=0}^{T_{θ,x₀}} -1{h θ (x_k) > 0}`. -/
noncomputable def avoidNegCost (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : ℝ :=
  truncatedSum (fun k ↦ -posInd (h θ (closedLoopTraj f π x₀ θ k))) (firstUnsafeTime f h π x₀ θ)
theorem avoidNegCost_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : avoidNegCost f h π x₀ θ =
      truncatedSum (fun k ↦ -posInd (h θ (closedLoopTraj f π x₀ θ k)))
        (firstUnsafeTime f h π x₀ θ) := rfl
/-- Exact negation identity between `avoidNegCost` and `avoidSumCost`. -/
theorem avoidNegCost_eq_neg_avoidSumCost (f : Θ → X → U → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (x₀ : X) (θ : Θ) : avoidNegCost f h π x₀ θ = -avoidSumCost f h π x₀ θ := by
  dsimp only [avoidNegCost, avoidSumCost]
  cases hT : firstUnsafeTime f h π x₀ θ with
  | top => have hsafe := firstUnsafeTime_eq_top_iff.mp hT
           simp [truncatedSum_top, fun k ↦ posInd_of_nonpos (hsafe k)]
  | coe n =>
      change truncatedSum (fun k ↦ -posInd (h θ (closedLoopTraj f π x₀ θ k))) (n : WithTop ℕ) =
        -truncatedSum (fun k ↦ posInd (h θ (closedLoopTraj f π x₀ θ k))) (n : WithTop ℕ)
      simp only [truncatedSum_some, Finset.sum_neg_distrib]
/-- Safe trajectories incur zero `avoidSumCost`. -/
theorem avoidSumCost_eq_zero_of_safe {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} (hsafe : ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0) :
    avoidSumCost f h π x₀ θ = 0 := by
  dsimp only [avoidSumCost]; rw [firstUnsafeTime_eq_top_iff.mpr hsafe, truncatedSum_top]
  simp [fun k ↦ posInd_of_nonpos (hsafe k)]
/-- Unsafe trajectories incur unit `avoidSumCost`. -/
theorem avoidSumCost_eq_one_of_unsafe {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} (hunsafe : ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k)) :
    avoidSumCost f h π x₀ θ = 1 := by
  classical let n := Nat.find hunsafe
  have hlt : ∀ k < n, h θ (closedLoopTraj f π x₀ θ k) ≤ 0 :=
    fun k hk ↦ not_lt.mp (Nat.find_min hunsafe hk)
  have hn : 0 < h θ (closedLoopTraj f π x₀ θ n) := Nat.find_spec hunsafe
  dsimp only [avoidSumCost]
  rw [firstUnsafeTime_eq_some_iff.mpr ⟨hlt, hn⟩]
  change truncatedSum (fun k ↦ posInd (h θ (closedLoopTraj f π x₀ θ k))) (n : WithTop ℕ) = 1
  rw [truncatedSum_some, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ posInd_of_nonpos (hlt k (Finset.mem_range.mp hk))),
    posInd_of_pos hn, zero_add]
/-- Binary `{0, 1}` codomain of `avoidSumCost`. -/
theorem avoidSumCost_mem_zero_one (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : avoidSumCost f h π x₀ θ ∈ ({0, 1} : Set ℝ) := by
  by_cases hex : ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k)
  · exact Or.inr (avoidSumCost_eq_one_of_unsafe hex)
  · exact Or.inl (avoidSumCost_eq_zero_of_safe fun k ↦ not_lt.mp fun hk ↦ hex ⟨k, hk⟩)
/-- Characterization `avoidSumCost = 0` iff the trajectory remains safe for all `k`. -/
theorem avoidSumCost_eq_zero_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} :
    avoidSumCost f h π x₀ θ = 0 ↔ ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0 := by
  refine ⟨fun h0 k ↦ ?_, avoidSumCost_eq_zero_of_safe⟩
  by_contra hk; have h1 := avoidSumCost_eq_one_of_unsafe ⟨k, not_le.mp hk⟩; linarith
/-- Characterization `avoidSumCost = 1` iff the trajectory violates safety at some `k`. -/
theorem avoidSumCost_eq_one_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} :
    avoidSumCost f h π x₀ θ = 1 ↔ ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k) := by
  refine ⟨fun h1 ↦ ?_, avoidSumCost_eq_one_of_unsafe⟩
  by_contra hex; have h0 := avoidSumCost_eq_zero_of_safe fun k ↦ not_lt.mp fun hk ↦ hex ⟨k, hk⟩
  linarith
/-- Nonnegativity of `avoidSumCost`. -/
theorem avoidSumCost_nonneg (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : 0 ≤ avoidSumCost f h π x₀ θ := by
  rcases avoidSumCost_mem_zero_one f h π x₀ θ with h0 | h1 <;> simp_all
/-- Unit upper bound on `avoidSumCost`. -/
theorem avoidSumCost_le_one (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : avoidSumCost f h π x₀ θ ≤ 1 := by
  rcases avoidSumCost_mem_zero_one f h π x₀ θ with h0 | h1 <;> simp_all
/-- Binary `{-1, 0}` codomain of `avoidNegCost`. -/
theorem avoidNegCost_mem_neg_one_zero (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : avoidNegCost f h π x₀ θ ∈ ({-1, 0} : Set ℝ) := by
  rw [avoidNegCost_eq_neg_avoidSumCost]
  rcases avoidSumCost_mem_zero_one f h π x₀ θ with h0 | h1
  · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))
  · rw [Set.mem_singleton_iff] at h1; exact Or.inl (by linarith)
/-- Characterization `avoidNegCost = 0` iff the trajectory remains safe for all `k`. -/
theorem avoidNegCost_eq_zero_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} :
    avoidNegCost f h π x₀ θ = 0 ↔ ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0 := by
  rw [avoidNegCost_eq_neg_avoidSumCost, neg_eq_zero, avoidSumCost_eq_zero_iff]
/-- Characterization `avoidNegCost = -1` iff the trajectory violates safety at some `k`. -/
theorem avoidNegCost_eq_neg_one_iff {f : Θ → X → U → X} {h : Θ → X → ℝ} {π : X → Θ → U}
    {x₀ : X} {θ : Θ} :
    avoidNegCost f h π x₀ θ = -1 ↔ ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k) := by
  rw [avoidNegCost_eq_neg_avoidSumCost, neg_eq_iff_eq_neg, neg_neg, avoidSumCost_eq_one_iff]
/-- Nonpositivity of `avoidNegCost`. -/
theorem avoidNegCost_nonpos (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : avoidNegCost f h π x₀ θ ≤ 0 := by
  rw [avoidNegCost_eq_neg_avoidSumCost]; exact neg_nonpos.mpr (avoidSumCost_nonneg f h π x₀ θ)
/-- Lower bound `-1 ≤ avoidNegCost`. -/
theorem neg_one_le_avoidNegCost (f : Θ → X → U → X) (h : Θ → X → ℝ) (π : X → Θ → U)
    (x₀ : X) (θ : Θ) : -1 ≤ avoidNegCost f h π x₀ θ := by
  rw [avoidNegCost_eq_neg_avoidSumCost]; linarith [avoidSumCost_le_one f h π x₀ θ]

/-- RL value function `V(x₀; θ) = sup_{π ∈ M} avoidNegCost f h π x₀ θ`. -/
noncomputable def avoidValue (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) : ℝ := sSup ((fun π ↦ avoidNegCost f h π x₀ θ) '' M)
theorem avoidValue_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) : avoidValue f h M x₀ θ = sSup ((fun π ↦ avoidNegCost f h π x₀ θ) '' M) := rfl
/-- Nonnegative cost value function `inf_{π ∈ M} avoidSumCost f h π x₀ θ`. -/
noncomputable def avoidCostValue (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) : ℝ := sInf ((fun π ↦ avoidSumCost f h π x₀ θ) '' M)
theorem avoidCostValue_def (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) :
    avoidCostValue f h M x₀ θ = sInf ((fun π ↦ avoidSumCost f h π x₀ θ) '' M) := rfl
/-- Upper boundedness of `{avoidNegCost f h π x₀ θ | π ∈ M}`. -/
theorem avoidValue_bddAbove (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) : BddAbove ((fun π ↦ avoidNegCost f h π x₀ θ) '' M) :=
  ⟨0, by rintro _ ⟨π, _, rfl⟩; exact avoidNegCost_nonpos f h π x₀ θ⟩
/-- Lower boundedness of `{avoidSumCost f h π x₀ θ | π ∈ M}`. -/
theorem avoidCostValue_bddBelow (f : Θ → X → U → X) (h : Θ → X → ℝ) (M : Set (X → Θ → U))
    (x₀ : X) (θ : Θ) : BddBelow ((fun π ↦ avoidSumCost f h π x₀ θ) '' M) :=
  ⟨0, by rintro _ ⟨π, _, rfl⟩; exact avoidSumCost_nonneg f h π x₀ θ⟩

/-- Characterization `avoidValue = 0` iff some policy `π ∈ M` keeps `(x₀, θ)` safe. -/
theorem avoidValue_eq_zero_iff {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} (hM : M.Nonempty) {x₀ : X} {θ : Θ} :
    avoidValue f h M x₀ θ = 0 ↔ ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨π, hπ, hsafe⟩ ↦ le_antisymm
    (csSup_le ⟨_, ⟨π, hπ, rfl⟩⟩ fun _ ⟨π', _, hEq⟩ ↦ hEq ▸ avoidNegCost_nonpos f h π' x₀ θ)
    ((avoidNegCost_eq_zero_iff.mpr hsafe) ▸
      le_csSup (avoidValue_bddAbove f h M x₀ θ) ⟨π, hπ, rfl⟩)⟩
  by_contra hex; push Not at hex
  have hneg := sSup_image_eq_const hM fun π hπ ↦ avoidNegCost_eq_neg_one_iff.mpr (hex π hπ)
  change avoidValue f h M x₀ θ = -1 at hneg; linarith

/-- Characterization `avoidValue = -1` iff every policy `π ∈ M` fails at `(x₀, θ)`. -/
theorem avoidValue_eq_neg_one_iff {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} (hM : M.Nonempty) {x₀ : X} {θ : Θ} :
    avoidValue f h M x₀ θ = -1 ↔ ∀ π ∈ M, ∃ k : ℕ, 0 < h θ (closedLoopTraj f π x₀ θ k) := by
  refine ⟨fun hneg π hπ ↦ ?_, fun hunsafe ↦ sSup_image_eq_const hM
    fun π hπ ↦ avoidNegCost_eq_neg_one_iff.mpr (hunsafe π hπ)⟩
  by_contra hsafe; push Not at hsafe
  have h0 := (avoidValue_eq_zero_iff hM).mpr ⟨π, hπ, hsafe⟩; linarith

/-- Attainment of `avoidValue f h M x₀ θ` by some policy in nonempty `M`. -/
theorem avoidValue_attained {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} (hM : M.Nonempty) (x₀ : X) (θ : Θ) :
    ∃ π ∈ M, avoidNegCost f h π x₀ θ = avoidValue f h M x₀ θ := by
  by_cases hex : ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0
  · obtain ⟨π, hπ, hsafe⟩ := hex; exact ⟨π, hπ, (avoidNegCost_eq_zero_iff.mpr hsafe).trans
      ((avoidValue_eq_zero_iff hM).mpr ⟨π, hπ, hsafe⟩).symm⟩
  · push Not at hex; have ⟨π, hπ⟩ := hM; exact ⟨π, hπ,
      (avoidNegCost_eq_neg_one_iff.mpr (hex π hπ)).trans
        ((avoidValue_eq_neg_one_iff hM).mpr hex).symm⟩

/-- Exact negation identity between `avoidValue` and `avoidCostValue`. -/
theorem avoidValue_eq_neg_avoidCostValue (f : Θ → X → U → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (x₀ : X) (θ : Θ) :
    avoidValue f h M x₀ θ = -avoidCostValue f h M x₀ θ := by
  by_cases hM : M.Nonempty
  · by_cases hex : ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0
    · obtain ⟨π, hπ, hsafe⟩ := hex
      have hv0 := (avoidValue_eq_zero_iff hM).mpr ⟨π, hπ, hsafe⟩
      have hc0 : avoidCostValue f h M x₀ θ = 0 := le_antisymm ((avoidSumCost_eq_zero_iff.mpr hsafe)
        ▸ csInf_le (avoidCostValue_bddBelow f h M x₀ θ) ⟨π, hπ, rfl⟩)
        (le_csInf ⟨_, ⟨π, hπ, rfl⟩⟩ fun _ ⟨π', _, hEq⟩ ↦ hEq ▸ avoidSumCost_nonneg f h π' x₀ θ)
      linarith
    · push Not at hex; have hv1 := (avoidValue_eq_neg_one_iff hM).mpr hex
      have hc1 : avoidCostValue f h M x₀ θ = 1 :=
        sInf_image_eq_const hM fun π hπ ↦ avoidSumCost_eq_one_iff.mpr (hex π hπ)
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hM; simp [avoidValue, avoidCostValue, hM]

/-- Characterization `avoidCostValue = 0` iff some policy `π ∈ M` keeps `(x₀, θ)` safe. -/
theorem avoidCostValue_eq_zero_iff {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} (hM : M.Nonempty) {x₀ : X} {θ : Θ} :
    avoidCostValue f h M x₀ θ = 0 ↔ ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π x₀ θ k) ≤ 0 := by
  rw [← avoidValue_eq_zero_iff hM, avoidValue_eq_neg_avoidCostValue, neg_eq_zero]

/-- Domain-restricted reach-avoid equivalence between `safeSet` and `{p | avoidValue = 0}`. -/
theorem lem_reach_avoid_equivalence_on {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} {D : Set (X × Θ)} (hM : M.Nonempty)
    (hatt : ∀ p ∈ D, reachValue f h M p.1 p.2 ≤ 0 →
      IsReachMin f h M p.1 p.2 (reachValue f h M p.1 p.2)) :
    D ∩ safeSet f h M = D ∩ {p : X × Θ | avoidValue f h M p.1 p.2 = 0} := by
  ext p; simp only [Set.mem_inter_iff, mem_safeSet_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hpD ↦ ?_; rw [avoidValue_eq_zero_iff hM]
  refine ⟨fun hle ↦ ?_, fun ⟨π, hπ, hsafe⟩ ↦
    le_trans (reachValue_le_trajSupCost hπ p.1 p.2) (trajSupCost_le_zero_iff.mpr hsafe)⟩
  obtain ⟨π, hπ, hEq⟩ := isReachMin_reachValue_iff.mp (hatt p hpD hle)
  exact ⟨π, hπ, trajSupCost_le_zero_iff.mp (hEq ▸ hle)⟩

/-- Full-space reach-avoid equivalence between `safeSet` and `{p | avoidValue = 0}`. -/
theorem lem_reach_avoid_equivalence {f : Θ → X → U → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} (hM : M.Nonempty)
    (hatt : ∀ p : X × Θ, reachValue f h M p.1 p.2 ≤ 0 →
      IsReachMin f h M p.1 p.2 (reachValue f h M p.1 p.2)) :
    safeSet f h M = {p : X × Θ | avoidValue f h M p.1 p.2 = 0} := by
  simpa using lem_reach_avoid_equivalence_on (f := f) (h := h) (M := M) (D := Set.univ) hM
    fun p _ hp ↦ hatt p hp

/-- Erratum witness: literal negative-indicator reward gives `V = -1 ∉ {0, 1}`. -/
theorem exists_camera_avoidValue_codomain_mismatch :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ)
      (M : Set (ℝ → ℝ → ℝ)) (x₀ θ : ℝ),
      M.Nonempty ∧ avoidValue f h M x₀ θ = -1 ∧ avoidValue f h M x₀ θ ∉ ({0, 1} : Set ℝ) := by
  refine ⟨fun (_ : ℝ) (x _ : ℝ) ↦ x, fun _ _ ↦ 1, Set.univ, 0, 0,
    ⟨fun _ _ ↦ (0 : ℝ), trivial⟩, ?_⟩
  have hv : avoidValue (fun (_ : ℝ) (x _ : ℝ) ↦ x) (fun _ _ ↦ (1 : ℝ))
      (Set.univ : Set (ℝ → ℝ → ℝ)) (0 : ℝ) 0 = -1 :=
    (avoidValue_eq_neg_one_iff ⟨fun _ _ ↦ (0 : ℝ), trivial⟩).mpr fun _ _ ↦ ⟨0, zero_lt_one⟩
  exact ⟨hv, by rw [hv]; norm_num⟩

end SumOverTimeAndEquivalence

/-! ### Section 4: Infeasibility Collapse and Maximum Feasible Parameter Set -/

section InfeasibilityCollapseAndMaxSet
variable {X U Θ : Type*}

/-- Worst-case signed RL reward over `Θ'`: `inf_{θ ∈ Θ'} avoidNegCost`. -/
noncomputable def robustReward (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) : ℝ := sInf ((fun θ ↦ avoidNegCost f h π (s₀ θ) θ) '' Θ')
theorem robustReward_def (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) :
    robustReward f s₀ h π Θ' = sInf ((fun θ ↦ avoidNegCost f h π (s₀ θ) θ) '' Θ') := rfl
/-- Worst-case nonnegative indicator cost over `Θ'`: `sup_{θ ∈ Θ'} avoidSumCost`. -/
noncomputable def robustCost (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) : ℝ := sSup ((fun θ ↦ avoidSumCost f h π (s₀ θ) θ) '' Θ')
theorem robustCost_def (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) :
    robustCost f s₀ h π Θ' = sSup ((fun θ ↦ avoidSumCost f h π (s₀ θ) θ) '' Θ') := rfl
/-- Maximin robust RL objective `sup_{π ∈ M} robustReward π Θ'`. -/
noncomputable def maxRobustReward (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (Θ' : Set Θ) : ℝ := sSup ((fun π ↦ robustReward f s₀ h π Θ') '' M)
theorem maxRobustReward_def (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (Θ' : Set Θ) :
    maxRobustReward f s₀ h M Θ' = sSup ((fun π ↦ robustReward f s₀ h π Θ') '' M) := rfl
/-- Minimax robust cost objective `inf_{π ∈ M} robustCost π Θ'`. -/
noncomputable def minRobustCost (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (Θ' : Set Θ) : ℝ := sInf ((fun π ↦ robustCost f s₀ h π Θ') '' M)
theorem minRobustCost_def (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (Θ' : Set Θ) :
    minRobustCost f s₀ h M Θ' = sInf ((fun π ↦ robustCost f s₀ h π Θ') '' M) := rfl

private lemma robustReward_bddBelow (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) : BddBelow ((fun θ ↦ avoidNegCost f h π (s₀ θ) θ) '' Θ') :=
  ⟨-1, by rintro _ ⟨θ, _, rfl⟩; exact neg_one_le_avoidNegCost f h π (s₀ θ) θ⟩
private lemma robustCost_bddAbove (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) : BddAbove ((fun θ ↦ avoidSumCost f h π (s₀ θ) θ) '' Θ') :=
  ⟨1, by rintro _ ⟨θ, _, rfl⟩; exact avoidSumCost_le_one f h π (s₀ θ) θ⟩

/-- Whenever `π` fails on some `θ ∈ Θ'`, `robustReward f s₀ h π Θ' = -1`. -/
theorem robustReward_eq_neg_one_of_exists_unsafe {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {π : X → Θ → U} {Θ' : Set Θ}
    (hunsafe : ∃ θ ∈ Θ', ∃ k : ℕ, 0 < h θ (closedLoopTraj f π (s₀ θ) θ k)) :
    robustReward f s₀ h π Θ' = -1 := by
  obtain ⟨θ₀, hθ₀, k, hk⟩ := hunsafe
  exact le_antisymm ((avoidNegCost_eq_neg_one_iff.mpr ⟨k, hk⟩) ▸
    csInf_le (robustReward_bddBelow f s₀ h π Θ') ⟨θ₀, hθ₀, rfl⟩)
    (le_csInf ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ fun _ ⟨θ, _, hEq⟩ ↦ hEq ▸ neg_one_le_avoidNegCost f h π (s₀ θ) θ)
/-- Whenever `π` fails on some `θ ∈ Θ'`, `robustCost f s₀ h π Θ' = 1`. -/
theorem robustCost_eq_one_of_exists_unsafe {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {π : X → Θ → U} {Θ' : Set Θ}
    (hunsafe : ∃ θ ∈ Θ', ∃ k : ℕ, 0 < h θ (closedLoopTraj f π (s₀ θ) θ k)) :
    robustCost f s₀ h π Θ' = 1 := by
  obtain ⟨θ₀, hθ₀, k, hk⟩ := hunsafe
  exact le_antisymm
    (csSup_le ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ fun _ ⟨θ, _, hEq⟩ ↦ hEq ▸ avoidSumCost_le_one f h π (s₀ θ) θ)
    ((avoidSumCost_eq_one_iff.mpr ⟨k, hk⟩) ▸
      le_csSup (robustCost_bddAbove f s₀ h π Θ') ⟨θ₀, hθ₀, rfl⟩)
/-- Exact negation relation `robustReward f s₀ h π Θ' = -robustCost f s₀ h π Θ'`. -/
theorem robustReward_eq_neg_robustCost (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) : robustReward f s₀ h π Θ' = -robustCost f s₀ h π Θ' := by
  by_cases hΘ : Θ'.Nonempty
  · by_cases hu : ∃ θ ∈ Θ', ∃ k : ℕ, 0 < h θ (closedLoopTraj f π (s₀ θ) θ k)
    · rw [robustReward_eq_neg_one_of_exists_unsafe hu, robustCost_eq_one_of_exists_unsafe hu]
    · push Not at hu
      have h0 := sInf_image_eq_const hΘ fun θ hθ ↦ avoidNegCost_eq_zero_iff.mpr (hu θ hθ)
      have h1 := sSup_image_eq_const hΘ fun θ hθ ↦ avoidSumCost_eq_zero_iff.mpr (hu θ hθ)
      change robustReward f s₀ h π Θ' = 0 at h0; change robustCost f s₀ h π Θ' = 0 at h1
      rw [h0, h1, neg_zero]
  · rw [Set.not_nonempty_iff_eq_empty] at hΘ; simp [robustReward, robustCost, hΘ]
/-- Characterization `robustReward = 0` iff `π` keeps every `θ ∈ Θ'` safe for all time. -/
theorem robustReward_eq_zero_iff {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ}
    {π : X → Θ → U} {Θ' : Set Θ} : robustReward f s₀ h π Θ' = 0 ↔
      ∀ θ ∈ Θ', ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 := by
  refine ⟨fun h0 θ hθ k ↦ ?_, fun hsafe ↦ ?_⟩
  · by_contra hk; have hle := robustReward_eq_neg_one_of_exists_unsafe ⟨θ, hθ, k, not_le.mp hk⟩
    linarith
  · by_cases hΘ : Θ'.Nonempty
    · exact sInf_image_eq_const hΘ fun θ hθ ↦ avoidNegCost_eq_zero_iff.mpr (hsafe θ hθ)
    · rw [Set.not_nonempty_iff_eq_empty] at hΘ; simp [robustReward, hΘ]
/-- Characterization `robustCost = 0` iff `π` keeps every `θ ∈ Θ'` safe for all time. -/
theorem robustCost_eq_zero_iff {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ}
    {π : X → Θ → U} {Θ' : Set Θ} : robustCost f s₀ h π Θ' = 0 ↔
      ∀ θ ∈ Θ', ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 := by
  rw [← robustReward_eq_zero_iff, robustReward_eq_neg_robustCost, neg_eq_zero]
/-- Nonpositivity of `robustReward`. -/
theorem robustReward_nonpos (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) : robustReward f s₀ h π Θ' ≤ 0 := by
  by_cases hΘ : Θ'.Nonempty
  · obtain ⟨θ, hθ⟩ := hΘ; exact le_trans (csInf_le (robustReward_bddBelow f s₀ h π Θ')
      ⟨θ, hθ, rfl⟩) (avoidNegCost_nonpos f h π (s₀ θ) θ)
  · rw [Set.not_nonempty_iff_eq_empty] at hΘ; simp [robustReward, hΘ]
/-- Nonnegativity of `robustCost`. -/
theorem robustCost_nonneg (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (π : X → Θ → U) (Θ' : Set Θ) : 0 ≤ robustCost f s₀ h π Θ' := by
  have hr := robustReward_nonpos f s₀ h π Θ'; rw [robustReward_eq_neg_robustCost] at hr; linarith
/-- Characterization `maxRobustReward = 0` iff `IsParamRobustAvoidFeasible` holds on `Θ'`. -/
theorem maxRobustReward_eq_zero_iff {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} (hM : M.Nonempty) {Θ' : Set Θ} :
    maxRobustReward f s₀ h M Θ' = 0 ↔ IsParamRobustAvoidFeasible f s₀ h M Θ' := by
  have hb : BddAbove ((fun π ↦ robustReward f s₀ h π Θ') '' M) :=
    ⟨0, by rintro _ ⟨π', _, rfl⟩; exact robustReward_nonpos f s₀ h π' Θ'⟩
  refine ⟨fun h0 ↦ ?_, fun ⟨π, hπ, hsafe⟩ ↦ le_antisymm
    (csSup_le ⟨_, ⟨π, hπ, rfl⟩⟩ fun _ ⟨π', _, hEq⟩ ↦ hEq ▸ robustReward_nonpos f s₀ h π' Θ')
    ((robustReward_eq_zero_iff.mpr hsafe) ▸ le_csSup hb ⟨π, hπ, rfl⟩)⟩
  by_contra hinf
  have hmax : maxRobustReward f s₀ h M Θ' = -1 := sSup_image_eq_const hM fun π hπ ↦ by
    have hne : ¬ ∀ θ ∈ Θ', ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 :=
      fun hs ↦ hinf ⟨π, hπ, hs⟩
    push Not at hne; exact robustReward_eq_neg_one_of_exists_unsafe hne
  linarith
/-- Characterization `minRobustCost = 0` iff `IsParamRobustAvoidFeasible` holds on `Θ'`. -/
theorem minRobustCost_eq_zero_iff {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} (hM : M.Nonempty) {Θ' : Set Θ} :
    minRobustCost f s₀ h M Θ' = 0 ↔ IsParamRobustAvoidFeasible f s₀ h M Θ' := by
  have hb : BddBelow ((fun π ↦ robustCost f s₀ h π Θ') '' M) :=
    ⟨0, by rintro _ ⟨π', _, rfl⟩; exact robustCost_nonneg f s₀ h π' Θ'⟩
  refine ⟨fun h0 ↦ ?_, fun ⟨π, hπ, hsafe⟩ ↦ le_antisymm
    ((robustCost_eq_zero_iff.mpr hsafe) ▸ csInf_le hb ⟨π, hπ, rfl⟩)
    (le_csInf ⟨_, ⟨π, hπ, rfl⟩⟩ fun _ ⟨π', _, hEq⟩ ↦ hEq ▸ robustCost_nonneg f s₀ h π' Θ')⟩
  by_contra hinf
  have hmin : minRobustCost f s₀ h M Θ' = 1 := sInf_image_eq_const hM fun π hπ ↦ by
    have hne : ¬ ∀ θ ∈ Θ', ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 :=
      fun hs ↦ hinf ⟨π, hπ, hs⟩
    push Not at hne; exact robustCost_eq_one_of_exists_unsafe hne
  linarith

/-- Infeasibility collapse: an infeasible parameter forces every policy in `M` to share the
identical worst-case reward `-1` and cost `1`. -/
theorem robustReward_eq_neg_one_of_infeasible {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} {ΘSet : Set Θ}
    (hinf : ∃ θ ∈ ΘSet, ∀ π ∈ M, ∃ k : ℕ, 0 < h θ (closedLoopTraj f π (s₀ θ) θ k)) :
    (∀ π ∈ M, robustReward f s₀ h π ΘSet = -1) ∧
    (∀ π ∈ M, robustCost f s₀ h π ΘSet = 1) ∧
    (∀ π ∈ M, ∀ π' ∈ M, robustReward f s₀ h π ΘSet = robustReward f s₀ h π' ΘSet) := by
  obtain ⟨θ₀, hθ₀, hfail⟩ := hinf
  have hrew : ∀ π ∈ M, robustReward f s₀ h π ΘSet = -1 := fun π hπ ↦
    let ⟨k, hk⟩ := hfail π hπ; robustReward_eq_neg_one_of_exists_unsafe ⟨θ₀, hθ₀, k, hk⟩
  have hcost : ∀ π ∈ M, robustCost f s₀ h π ΘSet = 1 := fun π hπ ↦
    let ⟨k, hk⟩ := hfail π hπ; robustCost_eq_one_of_exists_unsafe ⟨θ₀, hθ₀, k, hk⟩
  exact ⟨hrew, hcost, fun π hπ π' hπ' ↦ by rw [hrew π hπ, hrew π' hπ']⟩
/-- Collapse of `maxRobustReward` to `-1` and `minRobustCost` to `1` on an infeasible set. -/
theorem maxRobustReward_eq_neg_one_of_infeasible {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} (hM : M.Nonempty) {ΘSet : Set Θ}
    (hinf : ∃ θ ∈ ΘSet, ∀ π ∈ M, ∃ k : ℕ, 0 < h θ (closedLoopTraj f π (s₀ θ) θ k)) :
    maxRobustReward f s₀ h M ΘSet = -1 ∧ minRobustCost f s₀ h M ΘSet = 1 := by
  obtain ⟨hrew, hcost, -⟩ := robustReward_eq_neg_one_of_infeasible hinf
  exact ⟨sSup_image_eq_const hM hrew, sInf_image_eq_const hM hcost⟩

/-- Maximum feasible parameter subset `Θ* ⊆ ΘSet`. -/
def maxFeasibleParamSet (f : Θ → X → U → X) (s₀ : Θ → X)
    (h : Θ → X → ℝ) (M : Set (X → Θ → U)) (ΘSet : Set Θ) : Set Θ :=
  {θ ∈ ΘSet | ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0}

theorem maxFeasibleParamSet_def (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (ΘSet : Set Θ) : maxFeasibleParamSet f s₀ h M ΘSet =
      {θ ∈ ΘSet | ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0} := rfl
@[simp, grind =] lemma mem_maxFeasibleParamSet_iff {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} {ΘSet : Set Θ} {θ : Θ} :
    θ ∈ maxFeasibleParamSet f s₀ h M ΘSet ↔
      θ ∈ ΘSet ∧ ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 := Iff.rfl
/-- `maxFeasibleParamSet` is contained in the ambient parameter set `ΘSet`. -/
theorem maxFeasibleParamSet_subset (f : Θ → X → U → X) (s₀ : Θ → X) (h : Θ → X → ℝ)
    (M : Set (X → Θ → U)) (ΘSet : Set Θ) :
    maxFeasibleParamSet f s₀ h M ΘSet ⊆ ΘSet := fun _ hθ ↦ hθ.1

/-- Greatest-feasible-subset theorem under parameter-wise gluing closure of `M`. -/
theorem isGreatest_maxFeasibleParamSet_of_gluing {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} {ΘSet : Set Θ} (hM : M.Nonempty)
    (hglue : ∀ g : Θ → X → Θ → U, (∀ θ ∈ ΘSet, g θ ∈ M) → (fun x θ ↦ g θ x θ) ∈ M) :
    IsGreatest {Θ' : Set Θ | Θ' ⊆ ΘSet ∧ IsParamRobustAvoidFeasible f s₀ h M Θ'}
      (maxFeasibleParamSet f s₀ h M ΘSet) := by
  classical
  obtain ⟨π₀, hπ₀⟩ := hM
  refine ⟨⟨maxFeasibleParamSet_subset f s₀ h M ΘSet, ?_⟩,
    fun Θ' ⟨hsub, π, hπ, hsafe⟩ θ hθ ↦ ⟨hsub hθ, π, hπ, hsafe θ hθ⟩⟩
  let g : Θ → X → Θ → U := fun θ ↦
    if hθ : ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 then hθ.choose else π₀
  have hg_mem : ∀ θ ∈ ΘSet, g θ ∈ M := by
    intro θ _; dsimp only [g]; split_ifs with hθ
    · exact hθ.choose_spec.1
    · exact hπ₀
  let πStar : X → Θ → U := fun x θ ↦ g θ x θ
  refine ⟨πStar, hglue g hg_mem, fun θ hθ k ↦ ?_⟩
  have hex : ∃ π ∈ M, ∀ k : ℕ, h θ (closedLoopTraj f π (s₀ θ) θ k) ≤ 0 := hθ.2
  have hcongr : ∀ x, πStar x θ = hex.choose x θ := fun x ↦ by
    dsimp only [πStar, g]; rw [dite_eq_left hex]
  rw [closedLoopTraj_congr_param f (s₀ θ) θ hcongr k]; exact hex.choose_spec.2 k

/-- Greatest-feasible-subset theorem for `admissiblePolicies`. -/
theorem isGreatest_maxFeasibleParamSet {XSet : Set X} {USet : Set U} {ΘSet : Set Θ}
    {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ} (hU : USet.Nonempty) :
    IsGreatest {Θ' : Set Θ | Θ' ⊆ ΘSet ∧
        IsParamRobustAvoidFeasible f s₀ h (admissiblePolicies XSet USet ΘSet) Θ'}
      (maxFeasibleParamSet f s₀ h (admissiblePolicies XSet USet ΘSet) ΘSet) :=
  isGreatest_maxFeasibleParamSet_of_gluing
    (admissiblePolicies_nonempty hU) admissiblePolicies_paramGluing

/-- Greatest-feasible-subset characterization using `maxRobustReward = 0`. -/
theorem isGreatest_maxFeasibleParamSet_robustReward {XSet : Set X} {USet : Set U}
    {ΘSet : Set Θ} {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ} (hU : USet.Nonempty) :
    IsGreatest {Θ' : Set Θ | Θ' ⊆ ΘSet ∧
        maxRobustReward f s₀ h (admissiblePolicies XSet USet ΘSet) Θ' = 0}
      (maxFeasibleParamSet f s₀ h (admissiblePolicies XSet USet ΘSet) ΘSet) := by
  have heq : {Θ' : Set Θ | Θ' ⊆ ΘSet ∧ maxRobustReward f s₀ h (admissiblePolicies XSet USet ΘSet)
      Θ' = 0} = {Θ' : Set Θ | Θ' ⊆ ΘSet ∧ IsParamRobustAvoidFeasible f s₀ h
      (admissiblePolicies XSet USet ΘSet) Θ'} := Set.ext fun _ ↦ and_congr_right fun _ ↦
    maxRobustReward_eq_zero_iff (admissiblePolicies_nonempty hU)
  rw [heq]; exact isGreatest_maxFeasibleParamSet hU

/-- Greatest-feasible-subset characterization using `minRobustCost = 0`. -/
theorem isGreatest_maxFeasibleParamSet_robustCost {XSet : Set X} {USet : Set U}
    {ΘSet : Set Θ} {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ} (hU : USet.Nonempty) :
    IsGreatest {Θ' : Set Θ | Θ' ⊆ ΘSet ∧
        minRobustCost f s₀ h (admissiblePolicies XSet USet ΘSet) Θ' = 0}
      (maxFeasibleParamSet f s₀ h (admissiblePolicies XSet USet ΘSet) ΘSet) := by
  have heq : {Θ' : Set Θ | Θ' ⊆ ΘSet ∧ minRobustCost f s₀ h (admissiblePolicies XSet USet ΘSet)
      Θ' = 0} = {Θ' : Set Θ | Θ' ⊆ ΘSet ∧ IsParamRobustAvoidFeasible f s₀ h
      (admissiblePolicies XSet USet ΘSet) Θ'} := Set.ext fun _ ↦ and_congr_right fun _ ↦
    minRobustCost_eq_zero_iff (admissiblePolicies_nonempty hU)
  rw [heq]; exact isGreatest_maxFeasibleParamSet hU

/-- Equality between `maxFeasibleParamSet` and `{θ ∈ ΘSet | (s₀ θ, θ) ∈ safeSet f h M}`. -/
theorem maxFeasibleParamSet_eq_safeSet {f : Θ → X → U → X} {s₀ : Θ → X} {h : Θ → X → ℝ}
    {M : Set (X → Θ → U)} {ΘSet : Set Θ}
    (hatt : ∀ θ ∈ ΘSet, IsReachMin f h M (s₀ θ) θ (reachValue f h M (s₀ θ) θ)) :
    maxFeasibleParamSet f s₀ h M ΘSet = {θ ∈ ΘSet | (s₀ θ, θ) ∈ safeSet f h M} := by
  ext θ; simp only [mem_maxFeasibleParamSet_iff, Set.mem_ofPred_eq, mem_safeSet_iff]
  refine and_congr_right fun hθ ↦ ⟨fun ⟨π, hπ, hsafe⟩ ↦
    le_trans (reachValue_le_trajSupCost hπ (s₀ θ) θ) (trajSupCost_le_zero_iff.mpr hsafe),
    fun hle ↦ ?_⟩
  obtain ⟨π, hπ, hEq⟩ := isReachMin_reachValue_iff.mp (hatt θ hθ)
  exact ⟨π, hπ, trajSupCost_le_zero_iff.mp (hEq ▸ hle)⟩

/-- Equality between `maxFeasibleParamSet` and `{θ ∈ ΘSet | avoidValue f h M (s₀ θ) θ = 0}`. -/
theorem maxFeasibleParamSet_eq_avoidValue {f : Θ → X → U → X} {s₀ : Θ → X}
    {h : Θ → X → ℝ} {M : Set (X → Θ → U)} (hM : M.Nonempty) (ΘSet : Set Θ) :
    maxFeasibleParamSet f s₀ h M ΘSet = {θ ∈ ΘSet | avoidValue f h M (s₀ θ) θ = 0} := by
  ext θ; simp only [mem_maxFeasibleParamSet_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ (avoidValue_eq_zero_iff hM).symm

/-- Erratum witness: literal `max_π min_θ ∑ 1{h > 0} = 0` holds on a set containing an infeasible
parameter `-1`. -/
theorem exists_camera_maxCISet_literal_constraint_witness :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (s₀ : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
      (M : Set (ℝ → ℝ → ℝ)) (Θ' : Set ℝ), M.Nonempty ∧
      (sSup ((fun π ↦ sInf ((fun θ ↦ avoidSumCost f h π (s₀ θ) θ) '' Θ')) '' M) = 0) ∧
      ¬ IsParamRobustAvoidFeasible f s₀ h M Θ' := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ x _ ↦ x
  let s₀ : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ → ℝ := fun θ _ ↦ if 0 ≤ θ then 0 else 1
  let M : Set (ℝ → ℝ → ℝ) := Set.univ
  let Θ' : Set ℝ := Set.Icc (-1 : ℝ) 1
  refine ⟨f, s₀, h, M, Θ', ⟨fun _ _ ↦ 0, trivial⟩, ?_, ?_⟩
  · have himg : ∀ π : ℝ → ℝ → ℝ,
        ((fun θ ↦ avoidSumCost f h π (s₀ θ) θ) '' Θ') = {0, 1} := fun π ↦ by
      ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨θ, _, hEq⟩ ↦ ?_, ?_⟩
      · by_cases hθ : 0 ≤ θ
        · exact Or.inl (hEq ▸ avoidSumCost_eq_zero_of_safe fun _ ↦ by simp [h, hθ])
        · exact Or.inr (hEq ▸ avoidSumCost_eq_one_of_unsafe ⟨0, by simp [h, hθ]⟩)
      · rintro (rfl | rfl)
        · exact ⟨1, ⟨by norm_num, by norm_num⟩,
            avoidSumCost_eq_zero_of_safe fun _ ↦ by simp [h]⟩
        · exact ⟨-1, ⟨by norm_num, by norm_num⟩,
            avoidSumCost_eq_one_of_unsafe ⟨0, by norm_num [h]⟩⟩
    have hsInf : ∀ π, sInf ((fun θ ↦ avoidSumCost f h π (s₀ θ) θ) '' Θ') = 0 := fun π ↦ by
      rw [himg π]; exact le_antisymm (csInf_le ⟨0, by rintro x (rfl | rfl) <;> norm_num⟩
        (Or.inl rfl)) (le_csInf ⟨0, Or.inl rfl⟩ (by rintro x (rfl | rfl) <;> norm_num))
    exact sSup_image_eq_const ⟨fun _ _ ↦ 0, trivial⟩ fun π _ ↦ hsInf π
  · rintro ⟨π, -, hsafe⟩
    have hf := hsafe (-1) ⟨by norm_num, by norm_num⟩ 0
    norm_num [h] at hf

end InfeasibilityCollapseAndMaxSet

/-! ### Section 5: Intended-Domain Witness — 2D Discrete-Time Adaptive Cruise Control -/

section AdaptiveCruiseControl

/-- State space `ℝ × ℝ` (`(Δp, Δv)`) for the 2D Adaptive Cruise Control (ACC) system. -/
def accXSet : Set (ℝ × ℝ) := Set.univ
theorem accXSet_def : accXSet = Set.univ := rfl
/-- Normalized braking/acceleration control interval `[-1, 1]` for ACC. -/
noncomputable def accUSet : Set ℝ := Set.Icc (-1 : ℝ) 1
theorem accUSet_def : accUSet = Set.Icc (-1 : ℝ) 1 := rfl
/-- Parameter box `[1/10, 1] × [-2, 2]` for `(a_bar, v₀)` in ACC. -/
noncomputable def accThetaSet : Set (ℝ × ℝ) := Set.Icc ((1 : ℝ) / 10) 1 ×ˢ Set.Icc (-2 : ℝ) 2
theorem accThetaSet_def :
    accThetaSet = Set.Icc ((1 : ℝ) / 10) 1 ×ˢ Set.Icc (-2 : ℝ) 2 := rfl
/-- Admissible feedback policy class for ACC. -/
noncomputable def accPolicies : Set ((ℝ × ℝ) → (ℝ × ℝ) → ℝ) :=
  admissiblePolicies accXSet accUSet accThetaSet
theorem accPolicies_def : accPolicies = admissiblePolicies accXSet accUSet accThetaSet := rfl
/-- Discrete-time zero-order-hold double-integrator dynamics for ACC with time step `1`. -/
noncomputable def accDyn (θ : ℝ × ℝ) (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (x.1 + x.2 + (1 / 2 : ℝ) * θ.1 * u, x.2 + θ.1 * u)
theorem accDyn_def (θ : ℝ × ℝ) (x : ℝ × ℝ) (u : ℝ) :
    accDyn θ x u = (x.1 + x.2 + (1 / 2 : ℝ) * θ.1 * u, x.2 + θ.1 * u) := rfl
/-- Initial state map `θ = (a_bar, v₀) ↦ (-1, v₀)` for ACC. -/
noncomputable def accInit (θ : ℝ × ℝ) : ℝ × ℝ := (-1, θ.2)
theorem accInit_def (θ : ℝ × ℝ) : accInit θ = (-1, θ.2) := rfl
/-- Safety function `h θ (Δp, Δv) = Δp` for ACC (unsafe when `Δp > 0`). -/
def accH (_ : ℝ × ℝ) (x : ℝ × ℝ) : ℝ := x.1
theorem accH_def (θ x : ℝ × ℝ) : accH θ x = x.1 := rfl
/-- Constant maximum-braking policy `u = -1` for ACC. -/
noncomputable def accBrakePolicy : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun _ _ ↦ -1
theorem accBrakePolicy_def : accBrakePolicy = fun _ _ ↦ (-1 : ℝ) := rfl

@[simp, grind =] lemma accDyn_apply (θ x : ℝ × ℝ) (u : ℝ) :
    accDyn θ x u = (x.1 + x.2 + (1 / 2 : ℝ) * θ.1 * u, x.2 + θ.1 * u) := rfl
@[simp, grind =] lemma accInit_apply (θ : ℝ × ℝ) : accInit θ = (-1, θ.2) := rfl
@[simp, grind =] lemma accH_apply (θ x : ℝ × ℝ) : accH θ x = x.1 := rfl
/-- Nonemptiness of the ACC control interval `[-1, 1]`. -/
theorem accUSet_nonempty : accUSet.Nonempty := ⟨-1, by norm_num [accUSet]⟩
/-- Membership of maximum braking `accBrakePolicy` in `accPolicies`. -/
theorem accBrakePolicy_mem_accPolicies : accBrakePolicy ∈ accPolicies :=
  fun _ _ _ _ ↦ by norm_num [accUSet, accBrakePolicy]
/-- Nonemptiness of the ACC policy class `accPolicies`. -/
theorem accPolicies_nonempty : accPolicies.Nonempty :=
  ⟨accBrakePolicy, accBrakePolicy_mem_accPolicies⟩

/-- Exact closed-form double-integrator trajectory under maximum braking `accBrakePolicy`. -/
theorem closedLoopTraj_accBrakePolicy (p₀ v₀ : ℝ) (θ : ℝ × ℝ) (k : ℕ) :
    closedLoopTraj accDyn accBrakePolicy (p₀, v₀) θ k =
      (p₀ + (k : ℝ) * v₀ - (1 / 2 : ℝ) * θ.1 * (k : ℝ) ^ 2, v₀ - (k : ℝ) * θ.1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [closedLoopTraj_succ, ih, accDyn_apply]; dsimp only [accBrakePolicy]
                 push_cast; ext <;> dsimp <;> ring

/-- Componentwise optimality of `accBrakePolicy` for position and velocity over `accPolicies`. -/
theorem accBrakePolicy_le_closedLoopTraj {θ : ℝ × ℝ} (hθ : θ ∈ accThetaSet)
    {π : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} (hπ : π ∈ accPolicies) (x₀ : ℝ × ℝ) (k : ℕ) :
    (closedLoopTraj accDyn accBrakePolicy x₀ θ k).1 ≤ (closedLoopTraj accDyn π x₀ θ k).1 ∧
    (closedLoopTraj accDyn accBrakePolicy x₀ θ k).2 ≤ (closedLoopTraj accDyn π x₀ θ k).2 := by
  have ha : 0 ≤ θ.1 := by linarith [hθ.1.1]
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [closedLoopTraj_succ, closedLoopTraj_succ, accDyn_apply, accDyn_apply]
    have hmul : θ.1 * (-1) ≤ θ.1 * π (closedLoopTraj accDyn π x₀ θ k) θ :=
      mul_le_mul_of_nonneg_left (hπ θ hθ _ trivial).1 ha
    dsimp only [accBrakePolicy]; constructor <;> linarith [ih.1, ih.2]

/-- Global attainment of the ACC reachability infimum by `accBrakePolicy` on `accThetaSet`. -/
theorem acc_isReachMin (x₀ : ℝ × ℝ) {θ : ℝ × ℝ} (hθ : θ ∈ accThetaSet) :
    IsReachMin accDyn accH accPolicies x₀ θ (reachValue accDyn accH accPolicies x₀ θ) := by
  have hmin : IsReachMin accDyn accH accPolicies x₀ θ
      (trajSupCost accDyn accH accBrakePolicy x₀ θ) :=
    ⟨⟨accBrakePolicy, accBrakePolicy_mem_accPolicies, rfl⟩, by
      rintro _ ⟨π, hπ, rfl⟩
      exact iSup_mono fun k ↦
        EReal.coe_le_coe_iff.mpr (accBrakePolicy_le_closedLoopTraj hθ hπ x₀ k).1⟩
  rw [hmin.eq_reachValue]; exact hmin

/-- Discrete-time quadratic characterization of ACC feasible parameters `(a_bar, v₀)`. -/
theorem acc_theta_mem_maxFeasibleParamSet_iff {θ : ℝ × ℝ} (hθ : θ ∈ accThetaSet) :
    θ ∈ maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet ↔
      ∀ k : ℕ, -1 + (k : ℝ) * θ.2 - (1 / 2 : ℝ) * θ.1 * (k : ℝ) ^ 2 ≤ 0 := by
  rw [mem_maxFeasibleParamSet_iff]
  refine ⟨fun ⟨_, π, hπ, hsafe⟩ k ↦ ?_,
    fun hle ↦ ⟨hθ, accBrakePolicy, accBrakePolicy_mem_accPolicies, fun k ↦ ?_⟩⟩
  · have hbound := (accBrakePolicy_le_closedLoopTraj hθ hπ (accInit θ) k).1
    rw [accInit_apply, closedLoopTraj_accBrakePolicy] at hbound; exact le_trans hbound (hsafe k)
  · rw [accH_apply, accInit_apply, closedLoopTraj_accBrakePolicy]; exact hle k

/-- Sufficient quadratic stopping-distance criterion `v₀ ≤ 0 ∨ v₀² ≤ 2 a_bar` for ACC safety. -/
theorem acc_mem_maxFeasibleParamSet_of_sq_le {θ : ℝ × ℝ} (hθ : θ ∈ accThetaSet)
    (hquad : θ.2 ≤ 0 ∨ θ.2 ^ 2 ≤ 2 * θ.1) :
    θ ∈ maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet := by
  refine (acc_theta_mem_maxFeasibleParamSet_iff hθ).mpr fun k ↦ ?_
  have ha : 0 < θ.1 := by linarith [hθ.1.1]
  rcases hquad with hv | hsq
  · have h1 : (k : ℝ) * θ.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hv
    have h2 : 0 ≤ (1 / 2 : ℝ) * θ.1 * (k : ℝ) ^ 2 := by positivity
    linarith
  · have hsq_nonneg : 0 ≤ (θ.1 * (k : ℝ) - θ.2) ^ 2 := sq_nonneg _; nlinarith

/-- Boundary ACC sample `(1 / 2, 1)` is feasible and grazes `(0, 0)` at `k = 2`. -/
theorem acc_purple_mem_maxFeasibleParamSet :
    ((1 / 2 : ℝ), 1) ∈ maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet ∧
    closedLoopTraj accDyn accBrakePolicy (accInit (1 / 2, 1)) (1 / 2, 1) 2 = (0, 0) := by
  have hθ : ((1 / 2 : ℝ), 1) ∈ accThetaSet := by constructor <;> constructor <;> norm_num
  refine ⟨acc_mem_maxFeasibleParamSet_of_sq_le hθ (Or.inr (by norm_num)), ?_⟩
  rw [accInit_apply, closedLoopTraj_accBrakePolicy]; norm_num

/-- Interior feasible ACC sample `(9 / 10, 1)`. -/
theorem acc_blue_mem_maxFeasibleParamSet :
    ((9 / 10 : ℝ), 1) ∈ maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet :=
  acc_mem_maxFeasibleParamSet_of_sq_le (by constructor <;> constructor <;> norm_num)
    (Or.inr (by norm_num))
/-- Membership of the infeasible sample `(1 / 5, 1)` in `accThetaSet`. -/
theorem acc_red_mem_accThetaSet : ((1 / 5 : ℝ), 1) ∈ accThetaSet := by
  constructor <;> constructor <;> norm_num
/-- Exclusion of `(1 / 5, 1)` from `maxFeasibleParamSet`. -/
theorem acc_red_not_mem_maxFeasibleParamSet :
    ((1 / 5 : ℝ), 1) ∉ maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet := by
  intro hmem; have h2 := (acc_theta_mem_maxFeasibleParamSet_iff acc_red_mem_accThetaSet).mp hmem 2
  norm_num at h2
/-- Every policy in `accPolicies` violates safety at parameter `(1 / 5, 1)`. -/
theorem acc_red_infeasible_for_all_policies :
    ∀ π ∈ accPolicies, ∃ k : ℕ,
      0 < accH (1 / 5, 1) (closedLoopTraj accDyn π (accInit (1 / 5, 1)) (1 / 5, 1) k) := by
  intro π hπ; refine ⟨2, ?_⟩
  have hle := (accBrakePolicy_le_closedLoopTraj acc_red_mem_accThetaSet hπ (accInit (1 / 5, 1)) 2).1
  rw [accInit_apply, closedLoopTraj_accBrakePolicy] at hle
  rw [accH_apply, accInit_apply]; norm_num at hle ⊢; linarith
/-- Nonemptiness of the ACC maximum feasible parameter set. -/
theorem acc_maxFeasibleParamSet_nonempty :
    (maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet).Nonempty :=
  ⟨(1 / 2, 1), acc_purple_mem_maxFeasibleParamSet.1⟩
/-- Strict inclusion of the ACC maximum feasible parameter set inside `accThetaSet`. -/
theorem acc_maxFeasibleParamSet_ssubset :
    maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet ⊂ accThetaSet :=
  ⟨maxFeasibleParamSet_subset _ _ _ _ _,
    fun hsub ↦ acc_red_not_mem_maxFeasibleParamSet (hsub acc_red_mem_accThetaSet)⟩

/-- Infeasibility collapse on the full ACC box `accThetaSet`. -/
theorem acc_infeasibility_collapse :
    (∀ π ∈ accPolicies, robustReward accDyn accInit accH π accThetaSet = -1) ∧
    (∀ π ∈ accPolicies, robustCost accDyn accInit accH π accThetaSet = 1) ∧
    maxRobustReward accDyn accInit accH accPolicies accThetaSet = -1 ∧
    minRobustCost accDyn accInit accH accPolicies accThetaSet = 1 := by
  have hinf : ∃ θ ∈ accThetaSet, ∀ π ∈ accPolicies, ∃ k : ℕ,
      0 < accH θ (closedLoopTraj accDyn π (accInit θ) θ k) :=
    ⟨(1 / 5, 1), acc_red_mem_accThetaSet, acc_red_infeasible_for_all_policies⟩
  have h1 := robustReward_eq_neg_one_of_infeasible hinf
  have h2 := maxRobustReward_eq_neg_one_of_infeasible accPolicies_nonempty hinf
  exact ⟨h1.1, h1.2.1, h2.1, h2.2⟩

/-- Joint intended-domain witness verifying all avoid-reachability, greatest-feasible-set,
reach-avoid equivalence, and infeasibility-collapse theorems simultaneously on the 2D ACC system.
-/
theorem acc_joint_theorems_witness :
    let ΘStar := maxFeasibleParamSet accDyn accInit accH accPolicies accThetaSet
    ΘStar.Nonempty ∧ ΘStar ⊂ accThetaSet ∧
    IsGreatest {Θ' : Set (ℝ × ℝ) | Θ' ⊆ accThetaSet ∧
        IsParamRobustAvoidFeasible accDyn accInit accH accPolicies Θ'} ΘStar ∧
    (initialAugSet accInit ΘStar ⊆ safeSet accDyn accH accPolicies ∧
      IsParamRobustAvoidFeasible accDyn accInit accH accPolicies ΘStar) ∧
    ((Set.univ ×ˢ accThetaSet) ∩ safeSet accDyn accH accPolicies =
      (Set.univ ×ˢ accThetaSet) ∩ {p | avoidValue accDyn accH accPolicies p.1 p.2 = 0}) ∧
    (∀ π ∈ accPolicies, robustReward accDyn accInit accH π accThetaSet = -1) := by
  intro ΘStar
  have hgreat := isGreatest_maxFeasibleParamSet (XSet := accXSet) (USet := accUSet)
    (ΘSet := accThetaSet) (f := accDyn) (s₀ := accInit) (h := accH) accUSet_nonempty
  have hfeas : IsParamRobustAvoidFeasible accDyn accInit accH accPolicies ΘStar := hgreat.1.2
  exact ⟨acc_maxFeasibleParamSet_nonempty, acc_maxFeasibleParamSet_ssubset, hgreat,
    ⟨initialAugSet_subset_safeSet_of_feasible hfeas, hfeas⟩,
    lem_reach_avoid_equivalence_on accPolicies_nonempty fun p hp _ ↦ acc_isReachMin p.1 hp.2,
    acc_infeasibility_collapse.1⟩

/-- Erratum witness directly on the 2D ACC system: `avoidValue` evaluates to `-1 ∉ {0, 1}` at
the infeasible parameter `(1 / 5, 1)`, while the inner `min_θ avoidSumCost` vanishes at
`accBrakePolicy` over the infeasible box `accThetaSet`. -/
theorem acc_errata_witness :
    avoidValue accDyn accH accPolicies (accInit ((1 / 5 : ℝ), 1)) ((1 / 5 : ℝ), 1) = -1 ∧
    avoidValue accDyn accH accPolicies (accInit ((1 / 5 : ℝ), 1)) ((1 / 5 : ℝ), 1) ∉
      ({0, 1} : Set ℝ) ∧
    sInf ((fun θ ↦ avoidSumCost accDyn accH accBrakePolicy (accInit θ) θ) '' accThetaSet) = 0 ∧
    ¬ IsParamRobustAvoidFeasible accDyn accInit accH accPolicies accThetaSet := by
  have hv :
      avoidValue accDyn accH accPolicies (accInit ((1 / 5 : ℝ), 1)) ((1 / 5 : ℝ), 1) = -1 :=
    (avoidValue_eq_neg_one_iff accPolicies_nonempty).mpr acc_red_infeasible_for_all_policies
  have hmem : ((1 / 2 : ℝ), 1) ∈ accThetaSet := by constructor <;> constructor <;> norm_num
  have hzero : avoidSumCost accDyn accH accBrakePolicy (accInit ((1 / 2 : ℝ), 1))
      ((1 / 2 : ℝ), 1) = 0 := by
    rw [avoidSumCost_eq_zero_iff]
    intro k
    have hs := (acc_theta_mem_maxFeasibleParamSet_iff hmem).mp
      acc_purple_mem_maxFeasibleParamSet.1 k
    rw [accH_apply, accInit_apply, closedLoopTraj_accBrakePolicy]
    exact hs
  have hbdd :
      BddBelow ((fun θ ↦ avoidSumCost accDyn accH accBrakePolicy (accInit θ) θ) '' accThetaSet) :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact avoidSumCost_nonneg _ _ _ _ _⟩
  have hsInf :
      sInf ((fun θ ↦ avoidSumCost accDyn accH accBrakePolicy (accInit θ) θ) '' accThetaSet) =
        0 := by
    refine le_antisymm ?_ (le_csInf ⟨0, ⟨((1 / 2 : ℝ), 1), hmem, hzero⟩⟩ ?_)
    · exact csInf_le hbdd ⟨((1 / 2 : ℝ), 1), hmem, hzero⟩
    · rintro _ ⟨θ, _, rfl⟩
      exact avoidSumCost_nonneg _ _ _ _ _
  exact ⟨hv, by rw [hv]; norm_num, hsInf, fun hfeas ↦
    let ⟨π, hπ, hsafe⟩ := hfeas
    let ⟨k, hk⟩ := acc_red_infeasible_for_all_policies π hπ
    lt_irrefl (0 : ℝ) (lt_of_lt_of_le hk (hsafe ((1 / 5 : ℝ), 1) acc_red_mem_accThetaSet k))⟩

end AdaptiveCruiseControl

end Papers.arxiv_2602_15817
