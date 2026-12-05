module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Decentralized
   Contingency MPC based on Safe Sets for Nonlinear Multi-agent Collision Avoidance",
   arXiv:2605.10738, https://arxiv.org/abs/2605.10738. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10738.FoS
public import Papers.arxiv_2605_10738.ShiftedTail

/-!
# Closed-Loop Feasibility, Safety, and Plug-and-Play Preservation Theorems

Closed-loop system-theoretic guarantees for decentralized contingency MPC with Freeze-or-Shift
(`FoS`) local safe sets under standard Lean axioms (see `Papers/arxiv_2605_10738/Convergence.lean`
for Lyapunov-type decrease and fixed-equilibrium convergence):

1. **Constructive nominal completion**: `nomCompletionOfCont` extends any contingency plan to a
   full `MpcPlan` by copying the contingency trajectory up to `contHorizon` and holding the
   terminal equilibrium pair $(\bar x^{\mathrm{c}}, \bar u^{\mathrm{c}})$ thereafter, proving
   `HasNominalCompletion` unconditionally (`hasNominalCompletion_universal`).
2. **Closed-loop execution model**: `IsClosedLoopExec` and `IsOptimalClosedLoopExec` formalize
   parallel receding-horizon FHOCP evaluation, shared first-input application, exact discrete-time
   dynamics, `FoS` safe-set updates, and shifted-tail Lyapunov bound updates, together with
   non-vacuity witness `exists_isClosedLoopExec` and safe-set correspondence
   `IsClosedLoopExec.safeSet_eq_fosRolloutSafeSets`.
3. **Recursive feasibility and erratum counterexample**: `recursive_feasibility` (and
   `recursive_feasibility_of_reg`, `recursive_feasibility_exactDynamics`) prove all-time local
   feasibility, pairwise disjointness of active safe sets, and state/input admissibility along any
   closed-loop execution whenever $\ell_i^{\mathrm{c}}(0, 0) \le 0$ (or regularity/coercivity
   holds). Conversely, `thm1_without_contStageCost_zero_zero_counterexample` shows that without
   $\ell_i^{\mathrm{c}}(0, 0) \le 0$, all standing assumptions prior to regularity and coercivity
   can hold while local feasibility fails at `t = 1`.
4. **Closed-loop collision and obstacle avoidance**: `closed_loop_collision_avoidance` (and
   `closed_loop_collision_avoidance_of_reg`, `closed_loop_obstacle_avoidance`) derive pairwise
   disjointness of agent body balls and static obstacle avoidance for all discrete times.
5. **Plug-and-play (`PnP`) preservation**: `pnp_join_preservation` (and
   `pnp_join_preservation_of_radius_bound`, `pnp_join_preservation_from`) and
   `pnp_leave_preservation` (`pnp_leave_preservation_from`, `pnp_leave_preservation_at`) prove
   preservation of recursive feasibility and collision avoidance across join and leave events.

## Main declarations

- `Papers.arxiv_2605_10738.nomCompletionOfCont`,
  `Papers.arxiv_2605_10738.hasNominalCompletion_universal`.
- `Papers.arxiv_2605_10738.IsClosedLoopExec`,
  `Papers.arxiv_2605_10738.IsOptimalClosedLoopExec`,
  `Papers.arxiv_2605_10738.exists_isClosedLoopExec`.
- `Papers.arxiv_2605_10738.recursive_feasibility`,
  `Papers.arxiv_2605_10738.recursive_feasibility_of_reg`,
  `Papers.arxiv_2605_10738.thm1_without_contStageCost_zero_zero_counterexample`.
- `Papers.arxiv_2605_10738.closed_loop_collision_avoidance`,
  `Papers.arxiv_2605_10738.closed_loop_obstacle_avoidance`.
- `Papers.arxiv_2605_10738.pnp_join_preservation`,
  `Papers.arxiv_2605_10738.pnp_leave_preservation`.

## Source correspondence

`autosam.tex`:
- Section 5 (`\label{alg:dcmpc_freeze_shift}`, lines 778--798): `IsClosedLoopExec`,
  `IsOptimalClosedLoopExec`, `exists_isClosedLoopExec`.
- Section 6 (`\label{ass:nominal_completion}`, remark on line 960): `nomCompletionOfCont`,
  `hasNominalCompletion_universal`.
- Section 6 and Appendix C (`\label{thm:rec_feas}`, lines 972--977 and 1886--1905):
  `recursive_feasibility`, `recursive_feasibility_of_reg`, `recursive_feasibility_exactDynamics`,
  `thm1_without_contStageCost_zero_zero_counterexample`.
- Section 6 and Appendix D (`\label{thm:safety}`, lines 979--987 and 1907--1931):
  `closed_loop_collision_avoidance`, `closed_loop_collision_avoidance_of_reg`,
  `closed_loop_obstacle_avoidance`.
- Section 6 and Appendix G (`\label{cor:pnp_preservation}`, lines 989--1004 and 2039--2079):
  `pnp_join_preservation`, `pnp_join_preservation_of_radius_bound`, `pnp_join_preservation_from`,
  `pnp_leave_preservation`, `pnp_leave_preservation_from`, `pnp_leave_preservation_at`.

## Formalization Notes

In Section 6 (`\label{thm:rec_feas}`, `autosam.tex` lines 972--977) and Appendix C (lines
1886--1905), recursive feasibility is stated under Assumptions 1--8 alone, while Appendix C invokes
the shifted contingency-cost identity $\tilde J_i^{\mathrm{c}}(t^+) = \hat J_i^{\mathrm{c}}(t^+)$
requiring $\ell_i^{\mathrm{c}}(0, 0) = 0$ (which only follows later from Assumption 9). Without
$\ell_i^{\mathrm{c}}(0, 0) \le 0$, Assumptions 1--8 do not rule out infeasibility at $t = 1$, as
witnessed by `thm1_without_contStageCost_zero_zero_counterexample`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2605_10738

/-! ## 1. Constructive Nominal Completion -/

section NominalCompletion

/-- Constructive nominal completion of a contingency plan `c : ContPlan A`: copies `c.xCont` and
`c.uCont` up to `A.contHorizon` and repeats the terminal equilibrium `(c.xBar, c.uBar)` at all
later nominal prediction stages. -/
def nomCompletionOfCont {np : ℕ} (A : AgentCfg np) (c : ContPlan A) : MpcPlan A where
  xNom := fun k ↦
    if hk : k.val ≤ A.contHorizon then c.xCont ⟨k.val, Nat.lt_succ_of_le hk⟩ else c.xBar
  uNom := fun k ↦
    if hk : k.val < A.contHorizon then c.uCont ⟨k.val, hk⟩ else c.uBar
  cont := c

/-- Definitional characterization of `nomCompletionOfCont`. -/
theorem nomCompletionOfCont_def {np : ℕ} (A : AgentCfg np) (c : ContPlan A) :
    nomCompletionOfCont A c = {
      xNom := fun k ↦
        if hk : k.val ≤ A.contHorizon then c.xCont ⟨k.val, Nat.lt_succ_of_le hk⟩ else c.xBar
      uNom := fun k ↦
        if hk : k.val < A.contHorizon then c.uCont ⟨k.val, hk⟩ else c.uBar
      cont := c } := rfl

/-- The contingency part of `nomCompletionOfCont A c` equals `c`. -/
@[simp, grind =]
theorem nomCompletionOfCont_cont {np : ℕ} (A : AgentCfg np) (c : ContPlan A) :
    (nomCompletionOfCont A c).cont = c := rfl

/-- Nominal state evaluation of `nomCompletionOfCont` for `k.val ≤ A.contHorizon`. -/
@[simp]
theorem nomCompletionOfCont_xNom_le {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    {k : Fin (A.nomHorizon + 1)} (hk : k.val ≤ A.contHorizon) :
    (nomCompletionOfCont A c).xNom k = c.xCont ⟨k.val, Nat.lt_succ_of_le hk⟩ := by
  change (if h : k.val ≤ A.contHorizon then c.xCont ⟨k.val, Nat.lt_succ_of_le h⟩ else c.xBar) = _
  rw [dite_eq_left hk]

/-- Nominal state evaluation of `nomCompletionOfCont` past `A.contHorizon`. -/
theorem nomCompletionOfCont_xNom_gt {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    {k : Fin (A.nomHorizon + 1)} (hk : A.contHorizon < k.val) :
    (nomCompletionOfCont A c).xNom k = c.xBar := by
  change (if h : k.val ≤ A.contHorizon then c.xCont ⟨k.val, Nat.lt_succ_of_le h⟩ else c.xBar) = _
  rw [dite_eq_right (not_le.mpr hk)]

/-- Nominal input evaluation of `nomCompletionOfCont` for `k.val < A.contHorizon`. -/
@[simp]
theorem nomCompletionOfCont_uNom_lt {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    {k : Fin A.nomHorizon} (hk : k.val < A.contHorizon) :
    (nomCompletionOfCont A c).uNom k = c.uCont ⟨k.val, hk⟩ := by
  change (if h : k.val < A.contHorizon then c.uCont ⟨k.val, h⟩ else c.uBar) = _
  rw [dite_eq_left hk]

/-- Nominal input evaluation of `nomCompletionOfCont` at or past `A.contHorizon`. -/
theorem nomCompletionOfCont_uNom_ge {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    {k : Fin A.nomHorizon} (hk : A.contHorizon ≤ k.val) :
    (nomCompletionOfCont A c).uNom k = c.uBar := by
  change (if h : k.val < A.contHorizon then c.uCont ⟨k.val, h⟩ else c.uBar) = _
  rw [dite_eq_right (not_lt.mpr hk)]

/-- Whenever `c` is a feasible contingency plan and `0 < A.contHorizon`, the nominal trajectory
of `nomCompletionOfCont A c` satisfies `IsFeasibleNomPart` with shared first input
`c.uCont ⟨0, hNc⟩`. -/
theorem nomCompletionOfCont_isFeasibleNomPart {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c) :
    IsFeasibleNomPart A X U x (c.uCont ⟨0, hNc⟩)
      (nomCompletionOfCont A c).xNom (nomCompletionOfCont A c).uNom := by
  rw [isFeasibleNomPart_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nomCompletionOfCont_xNom_le A c (Nat.zero_le _)]
    exact hc.1
  · intro hNn
    exact nomCompletionOfCont_uNom_lt A c (k := ⟨0, hNn⟩) hNc
  · intro k
    by_cases hk : k.val < A.contHorizon
    · have hk1 : (k.succ : Fin (A.nomHorizon + 1)).val ≤ A.contHorizon := by
        simpa only [Fin.val_succ] using Nat.succ_le_of_lt hk
      have hk0 : (k.castSucc : Fin (A.nomHorizon + 1)).val ≤ A.contHorizon := by
        simpa only [Fin.val_castSucc] using hk.le
      rw [nomCompletionOfCont_xNom_le A c hk1, nomCompletionOfCont_xNom_le A c hk0,
        nomCompletionOfCont_uNom_lt A c hk]
      exact hc.2.1 ⟨k.val, hk⟩
    · have hge : A.contHorizon ≤ k.val := not_lt.mp hk
      have hgt : A.contHorizon < (k.succ : Fin (A.nomHorizon + 1)).val := by
        simp only [Fin.val_succ]; omega
      rw [nomCompletionOfCont_xNom_gt A c hgt, nomCompletionOfCont_uNom_ge A c hge]
      by_cases hkeq : k.val = A.contHorizon
      · have hk0 : (k.castSucc : Fin (A.nomHorizon + 1)).val ≤ A.contHorizon := by
          simp only [Fin.val_castSucc, hkeq, le_rfl]
        rw [nomCompletionOfCont_xNom_le A c hk0]
        have hlast : (⟨(k.castSucc : Fin (A.nomHorizon + 1)).val, Nat.lt_succ_of_le hk0⟩ :
            Fin (A.contHorizon + 1)) = Fin.last A.contHorizon := by
          ext; simp only [Fin.val_castSucc, Fin.val_last, hkeq]
        rw [hlast, hc.2.2.2.2.1]
        exact hc.2.2.2.2.2.1.2.2
      · have hgt0 : A.contHorizon < (k.castSucc : Fin (A.nomHorizon + 1)).val := by
          simp only [Fin.val_castSucc]; omega
        rw [nomCompletionOfCont_xNom_gt A c hgt0]
        exact hc.2.2.2.2.2.1.2.2
  · intro k
    by_cases hk : k.val < A.contHorizon
    · have hk1 : (k.succ : Fin (A.nomHorizon + 1)).val ≤ A.contHorizon := by
        simpa only [Fin.val_succ] using Nat.succ_le_of_lt hk
      rw [nomCompletionOfCont_xNom_le A c hk1, nomCompletionOfCont_uNom_lt A c hk]
      exact hc.2.2.1 ⟨k.val, hk⟩
    · have hge : A.contHorizon ≤ k.val := not_lt.mp hk
      have hgt : A.contHorizon < (k.succ : Fin (A.nomHorizon + 1)).val := by
        simp only [Fin.val_succ]; omega
      rw [nomCompletionOfCont_xNom_gt A c hgt, nomCompletionOfCont_uNom_ge A c hge]
      exact ⟨hc.2.2.2.2.2.1.1, hc.2.2.2.2.2.1.2.1⟩

/-- Full feasibility of `nomCompletionOfCont A c` under feasibility of `c`, `0 < A.contHorizon`,
and the Lyapunov bound `c.cost A ≤ Jhat`. -/
theorem nomCompletionOfCont_isFeasiblePlan {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {Jhat : ℝ} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c) (hcost : c.cost A ≤ Jhat) :
    IsFeasiblePlan A X U x S Jhat (nomCompletionOfCont A c) := by
  rw [isFeasiblePlan_def]
  exact ⟨hNc, fun _ ↦ nomCompletionOfCont_isFeasibleNomPart hNc hc, hc, hcost⟩

/-- Universal nominal completion: `HasNominalCompletion A X U` holds for every agent
configuration `A` and every pair of admissible sets `X, U`. -/
theorem hasNominalCompletion_universal {np : ℕ} (A : AgentCfg np)
    (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
    (U : Set (EuclideanSpace ℝ (Fin A.inputDim))) :
    HasNominalCompletion A X U := by
  rw [hasNominalCompletion_def]
  intro hNc x S Jhat c hc hcost
  exact ⟨nomCompletionOfCont A c, rfl, nomCompletionOfCont_isFeasiblePlan hNc hc hcost⟩

end NominalCompletion

/-! ## 2. Closed-Loop Decentralized Contingency MPC Execution -/

section ClosedLoopExec

variable {ι : Type*} {np : ℕ} {I : Finset ι} {agents : ι → AgentCfg np}
  {X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim))}
  {U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim))}
  {x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {S0 : ι → SafeBall np} {Jhat0 : ι → ℝ}
  {x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim)}
  {S : ℕ → ι → SafeBall np} {Jhat : ℕ → ι → ℝ}
  {plans : ℕ → ∀ i, MpcPlan (agents i)}

/-- Closed-loop decentralized contingency MPC execution predicate on active agent set `I`:
initializes `(x 0, S 0, Jhat 0)` at `(x0, S0, Jhat0)` on `I`, and at every discrete time step
`t` returns a feasible local FHOCP plan whenever locally feasible, applies the shared first input,
advances the exact discrete-time dynamics, updates active safe sets via `fosUpdateSafeSet`, and
updates the Lyapunov bound via `lyapBoundUpdate`. -/
def IsClosedLoopExec (I : Finset ι) (agents : ι → AgentCfg np)
    (X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim)))
    (U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim)))
    (x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
    (S0 : ι → SafeBall np) (Jhat0 : ι → ℝ)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
    (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim))
    (S : ℕ → ι → SafeBall np) (Jhat : ℕ → ι → ℝ)
    (plans : ℕ → ∀ i, MpcPlan (agents i)) : Prop :=
  (∀ i ∈ I, x 0 i = x0 i ∧ S 0 i = S0 i ∧ Jhat 0 i = Jhat0 i) ∧
  (∀ t : ℕ, ∀ i ∈ I,
    (IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) →
      IsFeasiblePlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i)) ∧
    u t i = (if hNc : 0 < (agents i).contHorizon then (plans t i).cont.uCont ⟨0, hNc⟩ else 0) ∧
    x (t + 1) i = (agents i).dynamics (x t i) (u t i) ∧
    S (t + 1) i = fosUpdateSafeSet I (fun j ↦ (agents j).safeGen (x (t + 1) j)) (S t) i ∧
    Jhat (t + 1) i = lyapBoundUpdate (agents i) (x t i) (plans t i).cont (u t i))

/-- Definitional characterization of `IsClosedLoopExec`. -/
theorem isClosedLoopExec_def :
    IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans = (
      (∀ i ∈ I, x 0 i = x0 i ∧ S 0 i = S0 i ∧ Jhat 0 i = Jhat0 i) ∧
      (∀ t : ℕ, ∀ i ∈ I,
        (IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) →
          IsFeasiblePlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i)) ∧
        u t i = (if h : 0 < (agents i).contHorizon then (plans t i).cont.uCont ⟨0, h⟩ else 0) ∧
        x (t + 1) i = (agents i).dynamics (x t i) (u t i) ∧
        S (t + 1) i = fosUpdateSafeSet I (fun j ↦ (agents j).safeGen (x (t + 1) j)) (S t) i ∧
        Jhat (t + 1) i = lyapBoundUpdate (agents i) (x t i) (plans t i).cont (u t i))) := rfl

/-- Optimal closed-loop decentralized contingency MPC execution predicate on `I`: strengthens
`IsClosedLoopExec` by requiring an optimal local FHOCP plan (`IsOptimalPlan`) whenever the local
FHOCP is feasible. -/
def IsOptimalClosedLoopExec (I : Finset ι) (agents : ι → AgentCfg np)
    (X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim)))
    (U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim)))
    (x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
    (S0 : ι → SafeBall np) (Jhat0 : ι → ℝ)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
    (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim))
    (S : ℕ → ι → SafeBall np) (Jhat : ℕ → ι → ℝ)
    (plans : ℕ → ∀ i, MpcPlan (agents i)) : Prop :=
  (∀ i ∈ I, x 0 i = x0 i ∧ S 0 i = S0 i ∧ Jhat 0 i = Jhat0 i) ∧
  (∀ t : ℕ, ∀ i ∈ I,
    (IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) →
      IsOptimalPlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i)) ∧
    u t i = (if hNc : 0 < (agents i).contHorizon then (plans t i).cont.uCont ⟨0, hNc⟩ else 0) ∧
    x (t + 1) i = (agents i).dynamics (x t i) (u t i) ∧
    S (t + 1) i = fosUpdateSafeSet I (fun j ↦ (agents j).safeGen (x (t + 1) j)) (S t) i ∧
    Jhat (t + 1) i = lyapBoundUpdate (agents i) (x t i) (plans t i).cont (u t i))

/-- Definitional characterization of `IsOptimalClosedLoopExec`. -/
theorem isOptimalClosedLoopExec_def :
    IsOptimalClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans = (
      (∀ i ∈ I, x 0 i = x0 i ∧ S 0 i = S0 i ∧ Jhat 0 i = Jhat0 i) ∧
      (∀ t : ℕ, ∀ i ∈ I,
        (IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) →
          IsOptimalPlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i)) ∧
        u t i = (if h : 0 < (agents i).contHorizon then (plans t i).cont.uCont ⟨0, h⟩ else 0) ∧
        x (t + 1) i = (agents i).dynamics (x t i) (u t i) ∧
        S (t + 1) i = fosUpdateSafeSet I (fun j ↦ (agents j).safeGen (x (t + 1) j)) (S t) i ∧
        Jhat (t + 1) i = lyapBoundUpdate (agents i) (x t i) (plans t i).cont (u t i))) := rfl

/-- Every `IsOptimalClosedLoopExec` is in particular an `IsClosedLoopExec`. -/
theorem IsOptimalClosedLoopExec.isClosedLoopExec
    (hopt : IsOptimalClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans) :
    IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans := by
  refine ⟨hopt.1, fun t i hi ↦ ?_⟩
  have ht := hopt.2 t i hi
  exact ⟨fun hloc ↦ (ht.1 hloc).1, ht.2⟩

/-- Congruence of `fosUpdateSafeSet`: for any active agent `i ∈ I`, `fosUpdateSafeSet I` depends
only on the values of `S_tilde` and `S_cur` on `I`. -/
theorem fosUpdateSafeSet_congr {S_tilde₁ S_tilde₂ S_cur₁ S_cur₂ : ι → SafeBall np} {i : ι}
    (hi : i ∈ I) (htilde : ∀ j ∈ I, S_tilde₁ j = S_tilde₂ j)
    (hcur : ∀ j ∈ I, S_cur₁ j = S_cur₂ j) :
    fosUpdateSafeSet I S_tilde₁ S_cur₁ i = fosUpdateSafeSet I S_tilde₂ S_cur₂ i := by
  have hchi : freezeIndicator I S_tilde₁ S_cur₁ i = freezeIndicator I S_tilde₂ S_cur₂ i := by
    rcases freezeIndicator_zero_or_one I S_tilde₁ S_cur₁ i with h0 | h1
    · rw [h0]
      symm
      rw [freezeIndicator_eq_zero_iff]
      rw [freezeIndicator_eq_zero_iff] at h0
      intro j hj hne
      simpa only [htilde i hi, htilde j hj, hcur j hj] using h0 j hj hne
    · rw [h1]
      symm
      rw [freezeIndicator_eq_one_iff]
      rw [freezeIndicator_eq_one_iff] at h1
      rcases h1 with ⟨j, hj, hne, hor⟩
      refine ⟨j, hj, hne, ?_⟩
      simpa only [htilde i hi, htilde j hj, hcur j hj] using hor
  rw [fosUpdateSafeSet_def, fosUpdateSafeSet_def, hchi, hcur i hi, htilde i hi]

/-- Along any `IsClosedLoopExec`, the active safe sets on `I` agree at every step `t : ℕ` with
`fosRolloutSafeSets`. -/
theorem IsClosedLoopExec.safeSet_eq_fosRolloutSafeSets
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans) :
    ∀ t : ℕ, ∀ i ∈ I,
      S t i = fosRolloutSafeSets I S0 (fun s j ↦ (agents j).safeGen (x s j)) t i := by
  intro t
  induction t with
  | zero =>
    intro i hi
    rw [fosRolloutSafeSets_zero]
    exact (hexec.1 i hi).2.1
  | succ t ih =>
    intro i hi
    rw [fosRolloutSafeSets_succ_apply, (hexec.2 t i hi).2.2.2.1]
    exact fosUpdateSafeSet_congr hi (fun _ _ ↦ rfl) ih

/-- Existence of a closed-loop execution satisfying `IsClosedLoopExec` (and `S t =
fosRolloutSafeSets`) under initial feasibility, nonnegative body radii, nominal completion, and
`contStageCost 0 0 ≤ 0`, establishing joint non-vacuity of `IsClosedLoopExec`. -/
theorem exists_isClosedLoopExec (I : Finset ι) (agents : ι → AgentCfg np)
    (X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim)))
    (U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim)))
    (x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
    (S0 : ι → SafeBall np) (Jhat0 : ι → ℝ)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I, (agents i).contStageCost 0 0 ≤ 0) :
    ∃ (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim))
      (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim))
      (S : ℕ → ι → SafeBall np) (Jhat : ℕ → ι → ℝ)
      (plans : ℕ → ∀ i, MpcPlan (agents i)),
      IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans ∧
      (∀ t : ℕ, S t = fosRolloutSafeSets I S0 (fun s j ↦ (agents j).safeGen (x s j)) t) := by
  classical
  let zeroPlan : ∀ i, MpcPlan (agents i) := fun i ↦
    { xNom := fun _ ↦ 0
      uNom := fun _ ↦ 0
      cont := { xCont := fun _ ↦ 0, uCont := fun _ ↦ 0, xBar := 0, uBar := 0 } }
  let plans0 : ∀ i, MpcPlan (agents i) := fun i ↦
    if hi : i ∈ I then (hinit.1 i hi).choose else zeroPlan i
  let StepState :=
    (∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)) ×
      (ι → SafeBall np) × (ι → ℝ) × (∀ i, MpcPlan (agents i))
  let Valid : StepState → Prop := fun st ↦
    ∀ i ∈ I, IsFeasiblePlan (agents i) (X i) (U i) (st.1 i) (st.2.1 i) (st.2.2.1 i) (st.2.2.2 i)
  let st0 : { st : StepState // Valid st } :=
    ⟨(x0, S0, Jhat0, plans0), fun i hi ↦ by
      dsimp only [plans0]
      rw [dite_eq_left hi]
      exact (hinit.1 i hi).choose_spec⟩
  let nextFn : { st : StepState // Valid st } → { st : StepState // Valid st } := fun cur ↦
    let xt := cur.1.1
    let St := cur.1.2.1
    let plant := cur.1.2.2.2
    let ut : ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim) := fun i ↦
      if hNc : 0 < (agents i).contHorizon then (plant i).cont.uCont ⟨0, hNc⟩ else 0
    let xnext : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim) := fun i ↦
      (agents i).dynamics (xt i) (ut i)
    let Snext : ι → SafeBall np :=
      fosUpdateSafeSet I (fun j ↦ (agents j).safeGen (xnext j)) St
    let Jhatnext : ι → ℝ := fun i ↦
      lyapBoundUpdate (agents i) (xt i) (plant i).cont (ut i)
    have hNextEx : ∀ i, (hi : i ∈ I) →
        ∃ q : MpcPlan (agents i),
          IsFeasiblePlan (agents i) (X i) (U i) (xnext i) (Snext i) (Jhatnext i) q := by
      intro i hi
      have hp := cur.2 i hi
      have hu_eq : ut i = (plant i).cont.uCont ⟨0, hp.1⟩ := dite_eq_left hp.1
      have hx_eq : xnext i = (agents i).dynamics (xt i) ((plant i).cont.uCont ⟨0, hp.1⟩) := by
        dsimp only [xnext]
        rw [hu_eq]
      have hS_branch : Snext i = St i ∨ Snext i = (agents i).safeGen (xnext i) := by
        rcases freezeIndicator_zero_or_one I (fun j ↦ (agents j).safeGen (xnext j)) St i with
          h0 | h1
        · exact Or.inr (fosUpdateSafeSet_of_zero h0)
        · exact Or.inl (fosUpdateSafeSet_of_one h1)
      obtain ⟨q, _, hq⟩ := shiftedContPlan_exists_feasiblePlan_next hp (hr i hi) (hNom i hi)
        (hl0 i hi) hx_eq hS_branch
      dsimp only [Jhatnext]
      rw [hu_eq]
      exact ⟨q, hq⟩
    let plannext : ∀ i, MpcPlan (agents i) := fun i ↦
      if hi : i ∈ I then (hNextEx i hi).choose else zeroPlan i
    ⟨(xnext, Snext, Jhatnext, plannext), fun i hi ↦ by
      dsimp only [plannext]
      rw [dite_eq_left hi]
      exact (hNextEx i hi).choose_spec⟩
  let traj : ℕ → { st : StepState // Valid st } := Nat.rec st0 (fun _ prev ↦ nextFn prev)
  let x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim) := fun t ↦ (traj t).1.1
  let S : ℕ → ι → SafeBall np := fun t ↦ (traj t).1.2.1
  let Jhat : ℕ → ι → ℝ := fun t ↦ (traj t).1.2.2.1
  let plans : ℕ → ∀ i, MpcPlan (agents i) := fun t ↦ (traj t).1.2.2.2
  let u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim) := fun t i ↦
    if hNc : 0 < (agents i).contHorizon then (plans t i).cont.uCont ⟨0, hNc⟩ else 0
  refine ⟨x, u, S, Jhat, plans, ⟨fun i _ ↦ ⟨rfl, rfl, rfl⟩, fun t i hi ↦ ?_⟩, fun t ↦ ?_⟩
  · refine ⟨fun _ ↦ (traj t).2 i hi, rfl, rfl, rfl, rfl⟩
  · induction t with
    | zero => rfl
    | succ t ih => rw [fosRolloutSafeSets_succ, ← ih]

end ClosedLoopExec

/-! ## 3. Recursive Feasibility and Theorem 1 Erratum Counterexample -/

section RecursiveFeasibility

variable {ι : Type*} {np : ℕ} {I : Finset ι} {agents : ι → AgentCfg np}
  {X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim))}
  {U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim))}
  {x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {S0 : ι → SafeBall np} {Jhat0 : ι → ℝ}
  {x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim)}
  {S : ℕ → ι → SafeBall np} {Jhat : ℕ → ι → ℝ}
  {plans : ℕ → ∀ i, MpcPlan (agents i)}

private theorem isClosedLoopExec_isLocallyFeasible
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I, (agents i).contStageCost 0 0 ≤ 0) :
    ∀ t : ℕ, ∀ i ∈ I,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) := by
  intro t
  induction t with
  | zero =>
    intro i hi
    rcases hexec.1 i hi with ⟨hx0, hS0, hJ0⟩
    rw [hx0, hS0, hJ0]
    exact hinit.1 i hi
  | succ t ih =>
    intro i hi
    have hstep := hexec.2 t i hi
    have hp := hstep.1 (ih i hi)
    have hu_eq : u t i = (plans t i).cont.uCont ⟨0, hp.1⟩ := by
      rw [hstep.2.1, dite_eq_left hp.1]
    have hx_eq : x (t + 1) i = (agents i).dynamics (x t i) ((plans t i).cont.uCont ⟨0, hp.1⟩) :=
      hu_eq ▸ hstep.2.2.1
    have hJ_eq : Jhat (t + 1) i =
        lyapBoundUpdate (agents i) (x t i) (plans t i).cont ((plans t i).cont.uCont ⟨0, hp.1⟩) :=
      hu_eq ▸ hstep.2.2.2.2
    have hS_branch : S (t + 1) i = S t i ∨ S (t + 1) i = (agents i).safeGen (x (t + 1) i) := by
      rw [hstep.2.2.2.1]
      rcases freezeIndicator_zero_or_one I (fun j ↦ (agents j).safeGen (x (t + 1) j)) (S t) i
        with h0 | h1
      · exact Or.inr (fosUpdateSafeSet_of_zero h0)
      · exact Or.inl (fosUpdateSafeSet_of_one h1)
    rw [hJ_eq]
    exact shiftedContPlan_isLocallyFeasible_next hp (hr i hi) (hNom i hi) (hl0 i hi)
      hx_eq hS_branch

/-- Recursive feasibility along any closed-loop execution: under initial feasibility, nonnegative
body radii, nominal completion, and `(agents i).contStageCost 0 0 ≤ 0`, the active safe sets
remain pairwise disjoint and every active agent's local FHOCP remains feasible at all times
`t : ℕ`, with admissible inputs and successor states and exact discrete dynamics. -/
theorem recursive_feasibility
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t : ℕ, IsPairwiseDisjointSafeSets I (S t)) ∧
    (∀ t : ℕ, ∀ i ∈ I,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) ∧
      IsFeasiblePlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i) ∧
      (0 < t → x t i ∈ X i) ∧ u t i ∈ U i ∧
      x (t + 1) i = (agents i).dynamics (x t i) (u t i)) := by
  have hLoc := isClosedLoopExec_isLocallyFeasible hexec hinit hr hNom hl0
  have hRoll := hexec.safeSet_eq_fosRolloutSafeSets
  have hDisj : ∀ t : ℕ, IsPairwiseDisjointSafeSets I (S t) := by
    intro t i hi j hj hne
    rw [hRoll t i hi, hRoll t j hj]
    exact disjoint_invariance_of_isInitiallyFeasible
      (fun s k ↦ (agents k).safeGen (x s k)) hinit t i hi j hj hne
  refine ⟨hDisj, fun t i hi ↦ ?_⟩
  have hstep := hexec.2 t i hi
  have hp := hstep.1 (hLoc t i hi)
  have hu_eq : u t i = (plans t i).cont.uCont ⟨0, hp.1⟩ := by
    rw [hstep.2.1, dite_eq_left hp.1]
  have hu_mem : u t i ∈ U i := by
    rw [hu_eq]
    exact (hp.2.2.1.2.2.1 ⟨0, hp.1⟩).2
  have hx_pos : 0 < t → x t i ∈ X i := by
    intro htpos
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have hstep_s := hexec.2 s i hi
    have hps := hstep_s.1 (hLoc s i hi)
    have hNc := hps.1
    have hus_eq : u s i = (plans s i).cont.uCont ⟨0, hNc⟩ := by
      rw [hstep_s.2.1, dite_eq_left hNc]
    have hx0 : (plans s i).cont.xCont (⟨0, hNc⟩ : Fin (agents i).contHorizon).castSucc = x s i :=
      hps.2.2.1.1
    have hdyn := hps.2.2.1.2.1 ⟨0, hNc⟩
    have hmem := (hps.2.2.1.2.2.1 ⟨0, hNc⟩).1
    rw [hstep_s.2.2.1, hus_eq, ← hx0, ← hdyn]
    exact hmem
  exact ⟨hLoc t i hi, hp, hx_pos, hu_mem, hstep.2.2.1⟩

/-- Recursive feasibility derived from `HasRegularityAndCoercivity` (which implies
`contStageCost 0 0 = 0 ≤ 0` via initial local feasibility of `X i` and `U i`). -/
theorem recursive_feasibility_of_reg
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hReg : ∀ i ∈ I, HasRegularityAndCoercivity (agents i) (X i) (U i)) :
    (∀ t : ℕ, IsPairwiseDisjointSafeSets I (S t)) ∧
    (∀ t : ℕ, ∀ i ∈ I,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) ∧
      IsFeasiblePlan (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i) (plans t i) ∧
      (0 < t → x t i ∈ X i) ∧ u t i ∈ U i ∧
      x (t + 1) i = (agents i).dynamics (x t i) (u t i)) :=
  recursive_feasibility hexec hinit hr hNom (fun i hi ↦ by
    obtain ⟨p₀, hp₀⟩ := hinit.1 i hi
    exact (contStageCost_zero_zero_of_hasRegularityAndCoercivity (hReg i hi)
      ⟨p₀.cont.xBar, hp₀.2.2.1.2.2.2.2.2.1.1⟩
      ⟨p₀.cont.uBar, hp₀.2.2.1.2.2.2.2.2.1.2.1⟩).le)

/-- Recursive feasibility together with full `IsExactDynamics` at all `t : ℕ` (including `t = 0`
when `x0 i ∈ X i`). -/
theorem recursive_feasibility_exactDynamics
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hx0 : ∀ i ∈ I, x0 i ∈ X i)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I, (agents i).contStageCost 0 0 ≤ 0) :
    ∀ i ∈ I, IsExactDynamics (agents i) (X i) (U i) (fun t ↦ x t i) (fun t ↦ u t i) := by
  have hrec := recursive_feasibility hexec hinit hr hNom hl0
  intro i hi t
  have ht := hrec.2 t i hi
  refine ⟨ht.2.2.2.2, ?_, ht.2.2.2.1⟩
  cases t with
  | zero => dsimp only; rw [(hexec.1 i hi).1]; exact hx0 i hi
  | succ s => exact ht.2.2.1 (Nat.succ_pos s)

private noncomputable def ceAgentCfg : AgentCfg 1 where
  stateDim := 1; inputDim := 1; dynamics x u := x + u; posMatrix := 1
  bodyRadius := 1 / 5; nomHorizon := 1; contHorizon := 1; safeGen x := ⟨x, 1⟩
  obstacleFun _ := 1; nomStageCost x u := ‖x‖ ^ 2 + ‖u‖ ^ 2
  nomTermCost x xr := ‖x - xr‖ ^ 2; contStageCost e δu := 1 + ‖e‖ ^ 2 + ‖δu‖ ^ 2
  offsetCost x xr := ‖x - xr‖ ^ 2; gamma := 1; refState := 0

private lemma ceAgentCfg_pos (x : EuclideanSpace ℝ (Fin ceAgentCfg.stateDim)) :
    ceAgentCfg.pos x = x := by
  rw [AgentCfg.pos_def]
  change WithLp.toLp 2 (Matrix.mulVec 1 x.ofLp) = x
  rw [Matrix.one_mulVec]

private noncomputable def ceX : Set (EuclideanSpace ℝ (Fin ceAgentCfg.stateDim)) :=
  Metric.closedBall 0 2

private noncomputable def ceU : Set (EuclideanSpace ℝ (Fin ceAgentCfg.inputDim)) :=
  Metric.closedBall 0 1

private def ceZeroPlan : MpcPlan ceAgentCfg where
  xNom := fun _ ↦ 0
  uNom := fun _ ↦ 0
  cont := { xCont := fun _ ↦ 0, uCont := fun _ ↦ 0, xBar := 0, uBar := 0 }

private lemma ceZeroPlan_feasible :
    IsFeasiblePlan ceAgentCfg ceX ceU 0 ⟨0, 1⟩ 1 ceZeroPlan := by
  rw [isFeasiblePlan_def]
  refine ⟨Nat.one_pos, fun _ ↦ ?_, ?_, ?_⟩
  · rw [isFeasibleNomPart_def]
    refine ⟨rfl, fun _ ↦ rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change (0 : EuclideanSpace ℝ (Fin 1)) = 0 + 0; simp
    · exact ⟨Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self (by norm_num)⟩
  · rw [isFeasibleContPlan_def]
    refine ⟨rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, rfl, ?_, ?_, fun _ ↦ ?_, fun _ _ _ ↦ ?_⟩
    · change (0 : EuclideanSpace ℝ (Fin 1)) = 0 + 0; simp
    · exact ⟨Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self (by norm_num)⟩
    · change (0 : ℝ) ≤ 1; norm_num
    · rw [isAdmissibleEquilibrium_iff, isEquilibrium_iff]
      exact ⟨Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self (by norm_num),
        by change (0 : EuclideanSpace ℝ (Fin 1)) = 0 + 0; simp⟩
    · rw [mem_safeBall_set_iff, ceAgentCfg_pos]
      change dist (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1; rw [dist_self]; norm_num
    · rw [ceAgentCfg_pos]
      change dist (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 - 1 / 5; rw [dist_self]; norm_num
    · rw [ceAgentCfg_pos, AgentCfg.genCenter_eq, AgentCfg.genRadius_eq]
      change dist (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 - 1 / 5; rw [dist_self]; norm_num
  · rw [ContPlan.cost_def]
    change (∑ k : Fin 1, ceAgentCfg.contStageCost (ceZeroPlan.cont.xCont k.castSucc -
      ceZeroPlan.cont.xBar) (ceZeroPlan.cont.uCont k - ceZeroPlan.cont.uBar)) +
      ceAgentCfg.offsetCost ceZeroPlan.cont.xBar ceAgentCfg.refState ≤ 1
    rw [Fin.sum_univ_one]
    change (1 + ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 +
      ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2) + ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 ≤ 1
    simp

private lemma ceContPlan_cost_formula (c : ContPlan ceAgentCfg) :
    c.cost ceAgentCfg = 1 + ‖c.xCont 0 - c.xBar‖ ^ 2 +
      ‖c.uCont ⟨0, Nat.one_pos⟩ - c.uBar‖ ^ 2 + ‖c.xBar‖ ^ 2 := by
  rw [ContPlan.cost_def]
  change (∑ k : Fin 1, ceAgentCfg.contStageCost (c.xCont k.castSucc - c.xBar)
    (c.uCont k - c.uBar)) + ceAgentCfg.offsetCost c.xBar ceAgentCfg.refState = _
  rw [Fin.sum_univ_one]
  change (1 + ‖c.xCont 0 - c.xBar‖ ^ 2 + ‖c.uCont ⟨0, Nat.one_pos⟩ - c.uBar‖ ^ 2) +
    ‖c.xBar - 0‖ ^ 2 = _
  rw [sub_zero]

private lemma ceContPlan_cost_ge_one (c : ContPlan ceAgentCfg) : 1 ≤ c.cost ceAgentCfg := by
  rw [ceContPlan_cost_formula]
  linarith [sq_nonneg ‖c.xCont 0 - c.xBar‖, sq_nonneg ‖c.uCont ⟨0, Nat.one_pos⟩ - c.uBar‖,
    sq_nonneg ‖c.xBar‖]

/-- Concrete counterexample showing that without `contStageCost 0 0 ≤ 0`, all standing structural,
translation-invariance, recoverability, initial-feasibility, nominal-completion, continuity, and
cost-nonnegativity hypotheses prior to regularity and coercivity hold, yet every closed-loop
execution starting from `(x0, S0, Jhat0)` loses local FHOCP feasibility at `t = 1`. -/
theorem thm1_without_contStageCost_zero_zero_counterexample :
    ∃ (A : AgentCfg 1)
      (X : Set (EuclideanSpace ℝ (Fin A.stateDim)))
      (U : Set (EuclideanSpace ℝ (Fin A.inputDim)))
      (x0 : Fin 1 → EuclideanSpace ℝ (Fin A.stateDim))
      (S0 : Fin 1 → SafeBall 1)
      (Jhat0 : Fin 1 → ℝ)
      (x : ℕ → Fin 1 → EuclideanSpace ℝ (Fin A.stateDim))
      (u : ℕ → Fin 1 → EuclideanSpace ℝ (Fin A.inputDim))
      (S : ℕ → Fin 1 → SafeBall 1)
      (Jhat : ℕ → Fin 1 → ℝ)
      (plans : ℕ → Fin 1 → MpcPlan A),
      0 < A.bodyRadius ∧
      0 < A.gamma ∧
      0 < A.contHorizon ∧
      x0 0 ∈ X ∧
      A.refState ∈ X ∧
      (0 : EuclideanSpace ℝ (Fin A.inputDim)) ∈ U ∧
      IsEquilibrium A A.refState 0 ∧
      IsPositionInvariant A X U ∧
      (∀ z ∈ X, IsContingencyRecoverableAt A X U Set.univ z (A.safeGen z)) ∧
      HasNominalCompletion A X U ∧
      IsInitiallyFeasible (Finset.univ : Finset (Fin 1)) (fun _ ↦ A) (fun _ ↦ X) (fun _ ↦ U)
        x0 S0 Jhat0 ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin A.stateDim) ×
        EuclideanSpace ℝ (Fin A.inputDim) ↦ A.dynamics p.1 p.2) ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin A.stateDim) ×
        EuclideanSpace ℝ (Fin A.inputDim) ↦ A.contStageCost p.1 p.2) ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin A.stateDim) ×
        EuclideanSpace ℝ (Fin A.stateDim) ↦ A.offsetCost p.1 p.2) ∧
      (∀ e δu, 0 ≤ A.contStageCost e δu) ∧
      (∀ x' xr, 0 ≤ A.offsetCost x' xr) ∧
      IsClosedLoopExec (Finset.univ : Finset (Fin 1)) (fun _ ↦ A) (fun _ ↦ X) (fun _ ↦ U)
        x0 S0 Jhat0 x u S Jhat plans ∧
      IsOptimalPlan A X U (x 0 0) (S 0 0) (Jhat 0 0) (plans 0 0) ∧
      IsExactDynamics A X U (fun t ↦ x t 0) (fun t ↦ u t 0) ∧
      (∀ x' u' S' Jhat' plans',
        IsClosedLoopExec (Finset.univ : Finset (Fin 1)) (fun _ ↦ A) (fun _ ↦ X) (fun _ ↦ U)
          x0 S0 Jhat0 x' u' S' Jhat' plans' →
        ¬ IsLocallyFeasible A X U (x' 1 0) (S' 1 0) (Jhat' 1 0)) := by
  let x0 : Fin 1 → EuclideanSpace ℝ (Fin ceAgentCfg.stateDim) := fun _ ↦ 0
  let S0 : Fin 1 → SafeBall 1 := fun _ ↦ ⟨0, 1⟩
  let Jhat0 : Fin 1 → ℝ := fun _ ↦ 1
  let x : ℕ → Fin 1 → EuclideanSpace ℝ (Fin ceAgentCfg.stateDim) := fun _ _ ↦ 0
  let u : ℕ → Fin 1 → EuclideanSpace ℝ (Fin ceAgentCfg.inputDim) := fun _ _ ↦ 0
  let S : ℕ → Fin 1 → SafeBall 1 := fun _ _ ↦ ⟨0, 1⟩
  let Jhat : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
  let plans : ℕ → Fin 1 → MpcPlan ceAgentCfg := fun _ _ ↦ ceZeroPlan
  have hAnyInfeas : ∀ x' u' S' Jhat' plans',
      IsClosedLoopExec (Finset.univ : Finset (Fin 1)) (fun _ ↦ ceAgentCfg)
        (fun _ ↦ ceX) (fun _ ↦ ceU) x0 S0 Jhat0 x' u' S' Jhat' plans' →
      ¬ IsLocallyFeasible ceAgentCfg ceX ceU (x' 1 0) (S' 1 0) (Jhat' 1 0) := by
    intro x' u' S' Jhat' plans' hexec hloc1
    have hi0 : (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) := Finset.mem_univ 0
    obtain ⟨hx0', hS0', hJ0'⟩ := hexec.1 0 hi0
    have hloc0 : IsLocallyFeasible ceAgentCfg ceX ceU (x' 0 0) (S' 0 0) (Jhat' 0 0) := by
      rw [hx0', hS0', hJ0', isLocallyFeasible_def]
      exact ⟨ceZeroPlan, ceZeroPlan_feasible⟩
    have hstep0 := hexec.2 0 0 hi0
    have hp0 := hstep0.1 hloc0
    have hu0' : u' 0 0 = (plans' 0 0).cont.uCont ⟨0, Nat.one_pos⟩ := by
      have hNc : 0 < ceAgentCfg.contHorizon := Nat.one_pos
      have h2 := hstep0.2.1
      change u' 0 0 = if h : 0 < ceAgentCfg.contHorizon then
        (plans' 0 0).cont.uCont ⟨0, h⟩ else 0 at h2
      rw [h2, dite_eq_left hNc]
    have hJ1_eq : Jhat' 1 0 = ‖(plans' 0 0).cont.xBar‖ ^ 2 := by
      rw [hstep0.2.2.2.2, lyapBoundUpdate_def, ceContPlan_cost_formula, hp0.2.2.1.1, hu0']
      change 1 + ‖x' 0 0 - (plans' 0 0).cont.xBar‖ ^ 2 +
        ‖(plans' 0 0).cont.uCont ⟨0, Nat.one_pos⟩ - (plans' 0 0).cont.uBar‖ ^ 2 +
        ‖(plans' 0 0).cont.xBar‖ ^ 2 -
        (1 + ‖x' 0 0 - (plans' 0 0).cont.xBar‖ ^ 2 +
        ‖(plans' 0 0).cont.uCont ⟨0, Nat.one_pos⟩ - (plans' 0 0).cont.uBar‖ ^ 2) = _
      ring
    have hcost0 := hp0.2.2.2
    rw [hJ0', ceContPlan_cost_formula] at hcost0
    have hbar0 : ‖(plans' 0 0).cont.xBar‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ‖(plans' 0 0).cont.xCont 0 - (plans' 0 0).cont.xBar‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖(plans' 0 0).cont.uCont ⟨0, Nat.one_pos⟩ - (plans' 0 0).cont.uBar‖ ^ 2 :=
        sq_nonneg _
      have h3 : 0 ≤ ‖(plans' 0 0).cont.xBar‖ ^ 2 := sq_nonneg _
      linarith
    have hJ1_zero : Jhat' 1 0 = 0 := by rw [hJ1_eq, hbar0]
    obtain ⟨q, hq⟩ := hloc1
    have hq_cost := hq.2.2.2
    rw [hJ1_zero] at hq_cost
    linarith [ceContPlan_cost_ge_one q.cont]
  refine ⟨ceAgentCfg, ceX, ceU, x0, S0, Jhat0, x, u, S, Jhat, plans,
    by norm_num [ceAgentCfg], by norm_num [ceAgentCfg], by decide,
    Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self (by norm_num),
    Metric.mem_closedBall_self (by norm_num), ?_, ?_, ?_,
    hasNominalCompletion_universal ceAgentCfg ceX ceU, ⟨?_, ?_⟩,
    continuous_fst.add continuous_snd,
    (continuous_const.add (continuous_fst.norm.pow 2)).add (continuous_snd.norm.pow 2),
    (continuous_fst.sub continuous_snd).norm.pow 2,
    fun e δu ↦ by change (0 : ℝ) ≤ 1 + ‖e‖ ^ 2 + ‖δu‖ ^ 2; positivity,
    fun x' xr ↦ by change (0 : ℝ) ≤ ‖x' - xr‖ ^ 2; positivity,
    ⟨?_, ?_⟩, ?_, ?_, hAnyInfeas⟩
  · rw [isEquilibrium_iff]; change (0 : EuclideanSpace ℝ (Fin 1)) = 0 + 0; simp
  · rw [isPositionInvariant_def]
    let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin ceAgentCfg.stateDim) := id
    refine ⟨φ, fun δ ↦ ceAgentCfg_pos δ, fun z _ v _ δ ↦ ?_⟩
    dsimp only [ceAgentCfg, φ, id] at z v ⊢; change z + δ + v = z + v + δ; abel
  · intro z hz
    let cz : ContPlan ceAgentCfg :=
      { xCont := fun _ ↦ z, uCont := fun _ ↦ 0, xBar := z, uBar := 0 }
    refine ⟨cz, ?_, ?_⟩
    · rw [isFeasibleContPlan_def]
      refine ⟨rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, rfl, ?_, ?_, fun _ ↦ ?_, fun _ _ _ ↦ ?_⟩
      · change z = z + 0; simp
      · exact ⟨hz, Metric.mem_closedBall_self (by norm_num)⟩
      · change (0 : ℝ) ≤ 1; norm_num
      · rw [isAdmissibleEquilibrium_iff, isEquilibrium_iff]
        exact ⟨hz, Metric.mem_closedBall_self (by norm_num), by change z = z + 0; simp⟩
      · rw [mem_safeBall_set_iff, ceAgentCfg_pos]
        change dist z z ≤ 1; rw [dist_self]; norm_num
      · rw [ceAgentCfg_pos]; change dist z z ≤ 1 - 1 / 5; rw [dist_self]; norm_num
      · rw [ceAgentCfg_pos, AgentCfg.genCenter_eq, AgentCfg.genRadius_eq]
        change dist z z ≤ 1 - 1 / 5; rw [dist_self]; norm_num
    · rw [isAdmissibleSafeEquilibrium_def, isAdmissibleEquilibrium_iff, isEquilibrium_iff]
      refine ⟨⟨hz, Metric.mem_closedBall_self (by norm_num),
        by change z = z + 0; simp⟩, ?_, fun p hp ↦ ?_⟩
      · rw [mem_safeBall_set_iff, ceAgentCfg_pos]
        change dist z z ≤ 1; rw [dist_self]; norm_num
      · rw [bodyBall_set, ceAgentCfg_pos] at hp
        refine ⟨?_, fun _ _ ↦ Set.mem_univ _⟩
        change p ∈ Metric.closedBall z 1
        exact Metric.closedBall_subset_closedBall (by norm_num [ceAgentCfg]) hp
  · intro i _; exact ⟨ceZeroPlan, ceZeroPlan_feasible⟩
  · intro i _ j _ hij; exact absurd (Subsingleton.elim i j) hij
  · intro i _; exact ⟨rfl, rfl, rfl⟩
  · intro t i hi
    refine ⟨fun hloc ↦ ?_, ?_, ?_, ?_, ?_⟩
    · cases t with
      | zero => exact ceZeroPlan_feasible
      | succ s =>
        exfalso; obtain ⟨q, hq⟩ := hloc; have hcost := hq.2.2.2
        change q.cont.cost ceAgentCfg ≤ (if s + 1 = 0 then (1 : ℝ) else 0) at hcost
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcost
        linarith [ceContPlan_cost_ge_one q.cont]
    · have hNc : 0 < ceAgentCfg.contHorizon := Nat.one_pos
      change (0 : EuclideanSpace ℝ (Fin ceAgentCfg.inputDim)) =
        if h : 0 < ceAgentCfg.contHorizon then (plans t i).cont.uCont ⟨0, h⟩ else 0
      rw [dite_eq_left hNc]; rfl
    · change (0 : EuclideanSpace ℝ (Fin 1)) = 0 + 0; simp
    · have h0 : freezeIndicator (Finset.univ : Finset (Fin 1))
          (fun j ↦ ceAgentCfg.safeGen (x (t + 1) j)) (S t) i = 0 := by
        rw [freezeIndicator_eq_zero_iff]; intro j _ hne; exact absurd (Subsingleton.elim j i) hne
      rw [fosUpdateSafeSet_of_zero h0]; rfl
    · change (if t + 1 = 0 then (1 : ℝ) else 0) = lyapBoundUpdate ceAgentCfg 0 ceZeroPlan.cont 0
      rw [lyapBoundUpdate_def, ceContPlan_cost_formula]
      change (0 : ℝ) = (1 + ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 +
        ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) -
        (1 + ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2)
      simp
  · rw [isOptimalPlan_def]
    refine ⟨ceZeroPlan_feasible, fun q _ ↦ ?_⟩
    rw [MpcPlan.totalObjective_def, MpcPlan.totalObjective_def]
    have hLHS : (∑ k : Fin ceAgentCfg.nomHorizon,
        ceAgentCfg.nomStageCost ((plans 0 0).xNom k.castSucc) ((plans 0 0).uNom k)) +
        ceAgentCfg.nomTermCost ((plans 0 0).xNom (Fin.last ceAgentCfg.nomHorizon))
          ceAgentCfg.refState +
        ceAgentCfg.gamma * ceAgentCfg.offsetCost (plans 0 0).cont.xBar ceAgentCfg.refState = 0 := by
      have h0 : ∀ k : Fin ceAgentCfg.nomHorizon,
          ceAgentCfg.nomStageCost ((plans 0 0).xNom k.castSucc) ((plans 0 0).uNom k) = 0 :=
        fun _ ↦ by
          change ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 0
          simp
      have h1 : ceAgentCfg.nomTermCost ((plans 0 0).xNom (Fin.last ceAgentCfg.nomHorizon))
          ceAgentCfg.refState = 0 := by change ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 = 0; simp
      have h2 : ceAgentCfg.offsetCost (plans 0 0).cont.xBar ceAgentCfg.refState = 0 := by
        change ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 = 0; simp
      simp [h0, h1, h2]
    rw [hLHS]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_) (sq_nonneg _)) ?_
    · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact mul_nonneg (by norm_num [ceAgentCfg]) (sq_nonneg _)
  · rw [isExactDynamics_def]; intro t
    refine ⟨by change (0 : EuclideanSpace ℝ (Fin 1)) = 0 + 0; simp,
      Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self (by norm_num)⟩

end RecursiveFeasibility

/-! ## 4. Closed-Loop Collision Avoidance and Static Obstacle Avoidance -/

section CollisionAvoidance

variable {ι : Type*} {np : ℕ} {I : Finset ι} {agents : ι → AgentCfg np}
  {X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim))}
  {U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim))}
  {x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {S0 : ι → SafeBall np} {Jhat0 : ι → ℝ}
  {x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim)}
  {S : ℕ → ι → SafeBall np} {Jhat : ℕ → ι → ℝ}
  {plans : ℕ → ∀ i, MpcPlan (agents i)}

/-- Closed-loop collision avoidance along any `IsClosedLoopExec`: at every discrete time `t : ℕ`
and for any distinct active agents `i ≠ j` in `I`, their body balls are contained in their
respective active safe sets and are disjoint. -/
theorem closed_loop_collision_avoidance
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t : ℕ, ∀ i ∈ I,
      (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set ⊆ (S t i).set) ∧
    (∀ t : ℕ, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents j).bodyRadius ((agents j).pos (x t j))).set) := by
  have hrec := recursive_feasibility hexec hinit hr hNom hl0
  have hsub : ∀ t : ℕ, ∀ i ∈ I,
      (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set ⊆ (S t i).set := by
    intro t i hi
    have hc := (hrec.2 t i hi).2.1.2.2.1
    have hdist : (agents i).bodyRadius + dist ((agents i).pos (x t i)) (S t i).center ≤
        (S t i).radius := by
      have h0 := hc.2.2.2.2.2.2.2.1 0
      rw [hc.1] at h0
      linarith
    rw [bodyBall_set]
    exact Metric.closedBall_subset_closedBall' hdist
  refine ⟨hsub, fun t i hi j hj hij ↦ ?_⟩
  exact (hrec.1 t i hi j hj hij).mono (hsub t i hi) (hsub t j hj)

/-- Closed-loop collision avoidance under `HasRegularityAndCoercivity`. -/
theorem closed_loop_collision_avoidance_of_reg
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hReg : ∀ i ∈ I, HasRegularityAndCoercivity (agents i) (X i) (U i)) :
    (∀ t : ℕ, ∀ i ∈ I,
      (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set ⊆ (S t i).set) ∧
    (∀ t : ℕ, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents j).bodyRadius ((agents j).pos (x t j))).set) := by
  exact closed_loop_collision_avoidance hexec hinit hr hNom (fun i hi ↦ by
    obtain ⟨p₀, hp₀⟩ := hinit.1 i hi
    exact (contStageCost_zero_zero_of_hasRegularityAndCoercivity (hReg i hi)
      ⟨p₀.cont.xBar, hp₀.2.2.1.2.2.2.2.2.1.1⟩
      ⟨p₀.cont.uBar, hp₀.2.2.1.2.2.2.2.2.1.2.1⟩).le)

/-- Static obstacle avoidance along any closed-loop execution: `0 ≤ (agents i).obstacleFun
((agents i).pos (x t i))` for every `t : ℕ` and every `i ∈ I`. -/
theorem closed_loop_obstacle_avoidance
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I, (agents i).contStageCost 0 0 ≤ 0) :
    ∀ t : ℕ, ∀ i ∈ I, 0 ≤ (agents i).obstacleFun ((agents i).pos (x t i)) := by
  have hrec := recursive_feasibility hexec hinit hr hNom hl0
  intro t i hi
  have hc := (hrec.2 t i hi).2.1.2.2.1
  have hobs := hc.2.2.2.1 0
  rwa [hc.1] at hobs

/-- Static obstacle avoidance along any closed-loop execution under
`HasRegularityAndCoercivity`. -/
theorem closed_loop_obstacle_avoidance_of_reg
    (hexec : IsClosedLoopExec I agents X U x0 S0 Jhat0 x u S Jhat plans)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hReg : ∀ i ∈ I, HasRegularityAndCoercivity (agents i) (X i) (U i)) :
    ∀ t : ℕ, ∀ i ∈ I, 0 ≤ (agents i).obstacleFun ((agents i).pos (x t i)) :=
  closed_loop_obstacle_avoidance hexec hinit hr hNom (fun i hi ↦ by
    obtain ⟨p₀, hp₀⟩ := hinit.1 i hi
    exact (contStageCost_zero_zero_of_hasRegularityAndCoercivity (hReg i hi)
      ⟨p₀.cont.xBar, hp₀.2.2.1.2.2.2.2.2.1.1⟩
      ⟨p₀.cont.uBar, hp₀.2.2.1.2.2.2.2.2.1.2.1⟩).le)

end CollisionAvoidance

/-! ## 5. Plug-and-Play (PnP) Join and Leave Preservation -/

section PnpPreservation

variable {ι : Type*} [DecidableEq ι] {np : ℕ} {I : Finset ι} {agents : ι → AgentCfg np}
  {X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim))}
  {U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim))}
  {x_cur : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {S_cur : ι → SafeBall np} {Jhat_cur : ι → ℝ}
  {x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
  {u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim)}
  {S : ℕ → ι → SafeBall np} {Jhat : ℕ → ι → ℝ}
  {plans : ℕ → ∀ i, MpcPlan (agents i)}

private theorem join_isInitiallyFeasible {i_new : ι} (hnot : i_new ∉ I)
    {x_new : EuclideanSpace ℝ (Fin (agents i_new).stateDim)}
    {S_new : SafeBall np} {Jhat_new : ℝ}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (hcur_feas : ∀ j ∈ I,
      IsLocallyFeasible (agents j) (X j) (U j) (x_cur j) (S_cur j) (Jhat_cur j))
    (hcur_disj : IsPairwiseDisjointSafeSets I S_cur)
    (hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax)
    (hnew_feas : IsLocallyFeasible (agents i_new) (X i_new) (U i_new) x_new S_new Jhat_new) :
    IsInitiallyFeasible (insert i_new I) agents X U
      (Function.update x_cur i_new x_new)
      (Function.update S_cur i_new S_new)
      (Function.update Jhat_cur i_new Jhat_new) := by
  refine ⟨fun k hk ↦ ?_, join_pairwise_disjoint hnot hcur_disj hfrozen hjoin⟩
  rw [Finset.mem_insert] at hk
  rcases hk with rfl | hkI
  · simpa only [Function.update_self] using hnew_feas
  · have hne : k ≠ i_new := fun h ↦ hnot (h ▸ hkI)
    rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
    exact hcur_feas k hkI

/-- Plug-and-play join preservation: if a new agent `i_new ∉ I` joins with locally feasible
initial data `(x_new, S_new, Jhat_new)` satisfying `IsFeasibleJoinInit` against frozen outer
approximations on `I`, then any `IsClosedLoopExec` on `insert i_new I` starting from the updated
joint state preserves pairwise disjointness of active safe sets, local FHOCP feasibility, and
pairwise body-ball collision avoidance for all subsequent discrete times `t : ℕ`. -/
theorem pnp_join_preservation {i_new : ι} (hnot : i_new ∉ I)
    {x_new : EuclideanSpace ℝ (Fin (agents i_new).stateDim)}
    {S_new : SafeBall np} {Jhat_new : ℝ}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (hcur_feas : ∀ j ∈ I,
      IsLocallyFeasible (agents j) (X j) (U j) (x_cur j) (S_cur j) (Jhat_cur j))
    (hcur_disj : IsPairwiseDisjointSafeSets I S_cur)
    (hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax)
    (hnew_feas : IsLocallyFeasible (agents i_new) (X i_new) (U i_new) x_new S_new Jhat_new)
    (hexec : IsClosedLoopExec (insert i_new I) agents X U
      (Function.update x_cur i_new x_new)
      (Function.update S_cur i_new S_new)
      (Function.update Jhat_cur i_new Jhat_new)
      x u S Jhat plans)
    (hr : ∀ i ∈ insert i_new I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ insert i_new I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ insert i_new I, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t : ℕ, IsPairwiseDisjointSafeSets (insert i_new I) (S t)) ∧
    (∀ t : ℕ, ∀ i ∈ insert i_new I,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i)) ∧
    (∀ t : ℕ, ∀ i ∈ insert i_new I, ∀ j ∈ insert i_new I, i ≠ j →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents j).bodyRadius ((agents j).pos (x t j))).set) := by
  have hinit := join_isInitiallyFeasible hnot hcur_feas hcur_disj hfrozen hjoin hnew_feas
  have hrec := recursive_feasibility hexec hinit hr hNom hl0
  have hcol := closed_loop_collision_avoidance hexec hinit hr hNom hl0
  exact ⟨hrec.1, fun t i hi ↦ (hrec.2 t i hi).1, hcol.2⟩

/-- Plug-and-play join preservation deriving the frozen-set outer approximation directly from
local feasibility of the active agents in `I` and the safe-set radius upper bounds
`(S_cur j).radius ≤ Rmax j`. -/
theorem pnp_join_preservation_of_radius_bound {i_new : ι} (hnot : i_new ∉ I)
    {x_new : EuclideanSpace ℝ (Fin (agents i_new).stateDim)}
    {S_new : SafeBall np} {Jhat_new : ℝ} {chi : ι → ℕ} {Rmax : ι → ℝ}
    (hcur_feas : ∀ j ∈ I,
      IsLocallyFeasible (agents j) (X j) (U j) (x_cur j) (S_cur j) (Jhat_cur j))
    (hcur_disj : IsPairwiseDisjointSafeSets I S_cur)
    (hRmax : ∀ j ∈ I, (S_cur j).radius ≤ Rmax j)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur
      (fun j ↦ (agents j).pos (x_cur j)) (fun j ↦ (agents j).bodyRadius) Rmax)
    (hnew_feas : IsLocallyFeasible (agents i_new) (X i_new) (U i_new) x_new S_new Jhat_new)
    (hexec : IsClosedLoopExec (insert i_new I) agents X U
      (Function.update x_cur i_new x_new)
      (Function.update S_cur i_new S_new)
      (Function.update Jhat_cur i_new Jhat_new)
      x u S Jhat plans)
    (hr : ∀ i ∈ insert i_new I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ insert i_new I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ insert i_new I, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t : ℕ, IsPairwiseDisjointSafeSets (insert i_new I) (S t)) ∧
    (∀ t : ℕ, ∀ i ∈ insert i_new I,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i)) ∧
    (∀ t : ℕ, ∀ i ∈ insert i_new I, ∀ j ∈ insert i_new I, i ≠ j →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents j).bodyRadius ((agents j).pos (x t j))).set) := by
  have hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆
        (recBall ((agents j).pos (x_cur j)) (agents j).bodyRadius (Rmax j)).set := by
    intro j hj _
    obtain ⟨p, hp⟩ := hcur_feas j hj
    exact outer_approx_frozen_of_feasibleContPlan hp.2.2.1 (hRmax j hj)
  exact pnp_join_preservation hnot hcur_feas hcur_disj hfrozen hjoin hnew_feas hexec hr hNom hl0

/-- Time-indexed form of plug-and-play join preservation for all `t ≥ t_join` along a trajectory
whose tail `s ↦ x (t_join + s)` executes `IsClosedLoopExec` on `insert i_new I`. -/
theorem pnp_join_preservation_from (t_join : ℕ) {i_new : ι} (hnot : i_new ∉ I)
    {x_new : EuclideanSpace ℝ (Fin (agents i_new).stateDim)}
    {S_new : SafeBall np} {Jhat_new : ℝ}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (hcur_feas : ∀ j ∈ I,
      IsLocallyFeasible (agents j) (X j) (U j) (x_cur j) (S_cur j) (Jhat_cur j))
    (hcur_disj : IsPairwiseDisjointSafeSets I S_cur)
    (hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax)
    (hnew_feas : IsLocallyFeasible (agents i_new) (X i_new) (U i_new) x_new S_new Jhat_new)
    (hexec : IsClosedLoopExec (insert i_new I) agents X U
      (Function.update x_cur i_new x_new)
      (Function.update S_cur i_new S_new)
      (Function.update Jhat_cur i_new Jhat_new)
      (fun s ↦ x (t_join + s)) (fun s ↦ u (t_join + s))
      (fun s ↦ S (t_join + s)) (fun s ↦ Jhat (t_join + s)) (fun s ↦ plans (t_join + s)))
    (hr : ∀ i ∈ insert i_new I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ insert i_new I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ insert i_new I, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t ≥ t_join, IsPairwiseDisjointSafeSets (insert i_new I) (S t)) ∧
    (∀ t ≥ t_join, ∀ i ∈ insert i_new I,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i)) ∧
    (∀ t ≥ t_join, ∀ i ∈ insert i_new I, ∀ j ∈ insert i_new I, i ≠ j →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents j).bodyRadius ((agents j).pos (x t j))).set) := by
  have hpnp := pnp_join_preservation hnot hcur_feas hcur_disj hfrozen hjoin hnew_feas
    hexec hr hNom hl0
  refine ⟨fun t ht ↦ ?_, fun t ht i hi ↦ ?_, fun t ht i hi k hk hik ↦ ?_⟩
  · simpa only [Nat.add_sub_of_le ht] using hpnp.1 (t - t_join)
  · simpa only [Nat.add_sub_of_le ht] using hpnp.2.1 (t - t_join) i hi
  · simpa only [Nat.add_sub_of_le ht] using hpnp.2.2 (t - t_join) i hi k hk hik

/-- Plug-and-play leave preservation: removing agent `j` from a locally feasible, pairwise
disjoint configuration on `I` yields an initially feasible configuration on `I.erase j`, so any
subsequent `IsClosedLoopExec` on `I.erase j` preserves pairwise disjointness, recursive
feasibility, and collision avoidance for all `t : ℕ`. -/
theorem pnp_leave_preservation (j : ι)
    (hinit : IsInitiallyFeasible I agents X U x_cur S_cur Jhat_cur)
    (hexec : IsClosedLoopExec (I.erase j) agents X U x_cur S_cur Jhat_cur x u S Jhat plans)
    (hr : ∀ i ∈ I.erase j, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I.erase j, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I.erase j, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t : ℕ, IsPairwiseDisjointSafeSets (I.erase j) (S t)) ∧
    (∀ t : ℕ, ∀ i ∈ I.erase j,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i)) ∧
    (∀ t : ℕ, ∀ i ∈ I.erase j, ∀ k ∈ I.erase j, i ≠ k →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents k).bodyRadius ((agents k).pos (x t k))).set) := by
  have hinit' : IsInitiallyFeasible (I.erase j) agents X U x_cur S_cur Jhat_cur :=
    ⟨fun i hi ↦ hinit.1 i (Finset.erase_subset j I hi), leave_pairwise_disjoint hinit.2 j⟩
  have hrec := recursive_feasibility hexec hinit' hr hNom hl0
  have hcol := closed_loop_collision_avoidance hexec hinit' hr hNom hl0
  exact ⟨hrec.1, fun t i hi ↦ (hrec.2 t i hi).1, hcol.2⟩

/-- Time-indexed form of plug-and-play leave preservation for all `t ≥ t_leave`. -/
theorem pnp_leave_preservation_from (t_leave : ℕ) (j : ι)
    (hinit : IsInitiallyFeasible I agents X U x_cur S_cur Jhat_cur)
    (hexec : IsClosedLoopExec (I.erase j) agents X U x_cur S_cur Jhat_cur
      (fun s ↦ x (t_leave + s)) (fun s ↦ u (t_leave + s))
      (fun s ↦ S (t_leave + s)) (fun s ↦ Jhat (t_leave + s)) (fun s ↦ plans (t_leave + s)))
    (hr : ∀ i ∈ I.erase j, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I.erase j, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I.erase j, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t ≥ t_leave, IsPairwiseDisjointSafeSets (I.erase j) (S t)) ∧
    (∀ t ≥ t_leave, ∀ i ∈ I.erase j,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i)) ∧
    (∀ t ≥ t_leave, ∀ i ∈ I.erase j, ∀ k ∈ I.erase j, i ≠ k →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents k).bodyRadius ((agents k).pos (x t k))).set) := by
  have hpnp := pnp_leave_preservation j hinit hexec hr hNom hl0
  refine ⟨fun t ht ↦ ?_, fun t ht i hi ↦ ?_, fun t ht i hi k hk hik ↦ ?_⟩
  · simpa only [Nat.add_sub_of_le ht] using hpnp.1 (t - t_leave)
  · simpa only [Nat.add_sub_of_le ht] using hpnp.2.1 (t - t_leave) i hi
  · simpa only [Nat.add_sub_of_le ht] using hpnp.2.2 (t - t_leave) i hi k hk hik

/-- End-to-end leave transition: if the active fleet `I` executes closed-loop up to `t_leave` and
from `t_leave` onward the reduced fleet `I.erase j` continues closed-loop from
`(x_pre t_leave, S_pre t_leave, Jhat_pre t_leave)`, then recursive feasibility and collision
avoidance hold on `I.erase j` for all `t ≥ t_leave`. -/
theorem pnp_leave_preservation_at (t_leave : ℕ) (j : ι)
    {x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
    {S0 : ι → SafeBall np} {Jhat0 : ι → ℝ}
    {x_pre : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
    {u_pre : ℕ → ∀ i, EuclideanSpace ℝ (Fin (agents i).inputDim)}
    {S_pre : ℕ → ι → SafeBall np} {Jhat_pre : ℕ → ι → ℝ}
    {plans_pre : ℕ → ∀ i, MpcPlan (agents i)}
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0)
    (hexec_pre : IsClosedLoopExec I agents X U x0 S0 Jhat0
      x_pre u_pre S_pre Jhat_pre plans_pre)
    (hexec_post : IsClosedLoopExec (I.erase j) agents X U
      (x_pre t_leave) (S_pre t_leave) (Jhat_pre t_leave)
      (fun s ↦ x (t_leave + s)) (fun s ↦ u (t_leave + s))
      (fun s ↦ S (t_leave + s)) (fun s ↦ Jhat (t_leave + s)) (fun s ↦ plans (t_leave + s)))
    (hr : ∀ i ∈ I, 0 ≤ (agents i).bodyRadius)
    (hNom : ∀ i ∈ I, HasNominalCompletion (agents i) (X i) (U i))
    (hl0 : ∀ i ∈ I, (agents i).contStageCost 0 0 ≤ 0) :
    (∀ t ≥ t_leave, IsPairwiseDisjointSafeSets (I.erase j) (S t)) ∧
    (∀ t ≥ t_leave, ∀ i ∈ I.erase j,
      IsLocallyFeasible (agents i) (X i) (U i) (x t i) (S t i) (Jhat t i)) ∧
    (∀ t ≥ t_leave, ∀ i ∈ I.erase j, ∀ k ∈ I.erase j, i ≠ k →
      Disjoint (bodyBall (agents i).bodyRadius ((agents i).pos (x t i))).set
        (bodyBall (agents k).bodyRadius ((agents k).pos (x t k))).set) := by
  have hrec := recursive_feasibility hexec_pre hinit hr hNom hl0
  have hinit_leave : IsInitiallyFeasible I agents X U
      (x_pre t_leave) (S_pre t_leave) (Jhat_pre t_leave) :=
    ⟨fun i hi ↦ (hrec.2 t_leave i hi).1, hrec.1 t_leave⟩
  exact pnp_leave_preservation_from t_leave j hinit_leave hexec_post
    (fun i hi ↦ hr i (Finset.erase_subset j I hi))
    (fun i hi ↦ hNom i (Finset.erase_subset j I hi))
    (fun i hi ↦ hl0 i (Finset.erase_subset j I hi))

end PnpPreservation

end Papers.arxiv_2605_10738
