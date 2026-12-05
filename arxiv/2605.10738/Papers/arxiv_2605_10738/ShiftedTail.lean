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

public import Papers.arxiv_2605_10738.Defs

/-!
# Shifted-Tail Contingency Candidate, Feasibility, and Cost Identity

Formalization of the shifted-tail contingency construction and its feasibility and cost properties
for decentralized contingency MPC with Freeze-or-Shift (FoS) safe-set updates:

1. **Shifted contingency plan (`shiftedContPlan`)**: one-step shift of a contingency trajectory
   with terminal repetition of $(\bar x^{\mathrm{c}}, \bar u^{\mathrm{c}})$ and terminal dynamics
   step $f_i(x^{\mathrm{c}}_{(N_{\mathrm{c}}|t)}, \bar u^{\mathrm{c}})$, matching
   `Dynamics.stateRollout` shifted by one time step.
2. **Shifted-candidate feasibility**: preservation of all nine `IsFeasibleContPlan` constraints
   at the successor state $x_i(t^+) = f_i(x_i(t), u^{\mathrm{c}}_{(0|t)})$ under both the freeze
   ($S^+ = S$) and shift ($S^+ = \Gamma_i(x_i(t^+))$) safe-set update branches, together with
   preservation of `IsAdmissibleSafeEquilibrium`, reachable-equilibrium membership, and body-ball
   containment.
3. **Shifted contingency-cost identity**: exact identity
   `(shiftedContPlan A c).cost A = lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) + A.contStageCost 0 0`
   without assuming $\ell_i^{\mathrm{c}}(0, 0) = 0$, specialization to `lyapBoundUpdate` when
   $\ell_i^{\mathrm{c}}(0, 0) = 0$ (and under `HasRegularityAndCoercivity`), and characterization
   `(shiftedContPlan A c).cost A ≤ lyapBoundUpdate ... ↔ A.contStageCost 0 0 ≤ 0`.
4. **One-step FHOCP feasibility transfer**: under `HasNominalCompletion` and
   `A.contStageCost 0 0 ≤ 0` (or `HasRegularityAndCoercivity`), local FHOCP feasibility transfers
   from `(x, S, Jhat)` to `(x_next, S_next, lyapBoundUpdate A x c u0)`.

## Main declarations

- `Papers.arxiv_2605_10738.shiftedContPlan`,
  `Papers.arxiv_2605_10738.shiftedContPlan_xCont_lt`,
  `Papers.arxiv_2605_10738.shiftedContPlan_xCont_last`,
  `Papers.arxiv_2605_10738.shiftedContPlan_uCont_lt`,
  `Papers.arxiv_2605_10738.shiftedContPlan_uCont_last`,
  `Papers.arxiv_2605_10738.shiftedContPlan_xBar`,
  `Papers.arxiv_2605_10738.shiftedContPlan_uBar`,
  `Papers.arxiv_2605_10738.shiftedContPlan_xCont_eq_stateRollout`.
- `Papers.arxiv_2605_10738.shiftedContPlan_isFeasibleContPlan_freeze`,
  `Papers.arxiv_2605_10738.shiftedContPlan_isFeasibleContPlan_shift`,
  `Papers.arxiv_2605_10738.shiftedContPlan_isFeasibleContPlan`,
  `Papers.arxiv_2605_10738.IsFeasiblePlan.shiftedContPlan_isFeasibleContPlan`,
  `Papers.arxiv_2605_10738.shiftedContPlan_isAdmissibleSafeEquilibrium`.
- `Papers.arxiv_2605_10738.shiftedContPlan_cost_eq`,
  `Papers.arxiv_2605_10738.shiftedContPlan_cost_eq_lyapBoundUpdate`,
  `Papers.arxiv_2605_10738.shiftedContPlan_cost_le_lyapBoundUpdate_iff`,
  `Papers.arxiv_2605_10738.shiftedContPlan_cost_eq_lyapBoundUpdate_of_hasRegularityAndCoercivity`.
- `Papers.arxiv_2605_10738.shiftedContPlan_exists_feasiblePlan_next`,
  `Papers.arxiv_2605_10738.shiftedContPlan_isLocallyFeasible_next`,
  `Papers.arxiv_2605_10738.shiftedContPlan_isLocallyFeasible_next_of_reg`.

## Source correspondence

`autosam.tex`:
- Appendix A, Equations (`\label{eq:app_shift_x}`--`\label{eq:app_shift_bar}`,
  `\label{eq:app_shift_terminal_state}`--`\label{eq:app_terminal_state_equals_bar}`):
  `shiftedContPlan` and its state, input, equilibrium, and rollout identities.
- Appendix A, `\label{lem:appendix_shifted_candidate_feasible}`:
  `shiftedContPlan_isFeasibleContPlan_freeze`, `shiftedContPlan_isFeasibleContPlan_shift`,
  `shiftedContPlan_isFeasibleContPlan`, `IsFeasiblePlan.shiftedContPlan_isFeasibleContPlan`.
- Appendix A, `\label{lem:appendix_shifted_cost_identity}`:
  `shiftedContPlan_cost_eq`, `shiftedContPlan_cost_eq_lyapBoundUpdate`,
  `shiftedContPlan_cost_eq_lyapBoundUpdate_of_hasRegularityAndCoercivity`.
-/

@[expose] public section

open Metric Set PaperLib

namespace Papers.arxiv_2605_10738

/-! ## 1. Shifted Contingency Plan and Rollout API -/

section ShiftedPlan

/-- Shifted-tail contingency candidate plan constructed from `c : ContPlan A`: states shift
forward by one step for indices `k < A.contHorizon` and finish with
`A.dynamics (c.xCont (Fin.last A.contHorizon)) c.uBar`; inputs shift forward for
`k + 1 < A.contHorizon` and finish with `c.uBar`; the terminal equilibrium pair is preserved. -/
def shiftedContPlan {np : ℕ} (A : AgentCfg np) (c : ContPlan A) : ContPlan A where
  xCont := fun k ↦
    if hk : k.val < A.contHorizon then c.xCont ⟨k.val + 1, Nat.succ_lt_succ hk⟩
    else A.dynamics (c.xCont (Fin.last A.contHorizon)) c.uBar
  uCont := fun k ↦
    if hk : k.val + 1 < A.contHorizon then c.uCont ⟨k.val + 1, hk⟩
    else c.uBar
  xBar := c.xBar
  uBar := c.uBar

/-- Definitional characterization of `shiftedContPlan`. -/
theorem shiftedContPlan_def {np : ℕ} (A : AgentCfg np) (c : ContPlan A) :
    shiftedContPlan A c = {
      xCont := fun k ↦
        if hk : k.val < A.contHorizon then c.xCont ⟨k.val + 1, Nat.succ_lt_succ hk⟩
        else A.dynamics (c.xCont (Fin.last A.contHorizon)) c.uBar
      uCont := fun k ↦
        if hk : k.val + 1 < A.contHorizon then c.uCont ⟨k.val + 1, hk⟩
        else c.uBar
      xBar := c.xBar
      uBar := c.uBar } := rfl

/-- The terminal equilibrium state of `shiftedContPlan A c` equals `c.xBar`. -/
@[simp, grind =]
theorem shiftedContPlan_xBar {np : ℕ} (A : AgentCfg np) (c : ContPlan A) :
    (shiftedContPlan A c).xBar = c.xBar := rfl

/-- The terminal equilibrium input of `shiftedContPlan A c` equals `c.uBar`. -/
@[simp, grind =]
theorem shiftedContPlan_uBar {np : ℕ} (A : AgentCfg np) (c : ContPlan A) :
    (shiftedContPlan A c).uBar = c.uBar := rfl

/-- For `k.val < A.contHorizon`, the shifted state at `k` equals `c.xCont ⟨k.val + 1, _⟩`. -/
@[simp]
theorem shiftedContPlan_xCont_lt {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    {k : Fin (A.contHorizon + 1)} (hk : k.val < A.contHorizon) :
    (shiftedContPlan A c).xCont k = c.xCont ⟨k.val + 1, Nat.succ_lt_succ hk⟩ := by
  change (if h : k.val < A.contHorizon then c.xCont ⟨k.val + 1, Nat.succ_lt_succ h⟩
    else A.dynamics (c.xCont (Fin.last A.contHorizon)) c.uBar) = _
  split_ifs
  rfl

/-- For `k : Fin A.contHorizon`, the shifted state at `k.castSucc` equals `c.xCont k.succ`. -/
theorem shiftedContPlan_xCont_castSucc {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    (k : Fin A.contHorizon) :
    (shiftedContPlan A c).xCont k.castSucc = c.xCont k.succ := by
  rw [shiftedContPlan_xCont_lt A c (Fin.val_castSucc k ▸ k.isLt)]
  rfl

/-- At `Fin.last A.contHorizon`, the shifted state applies `A.dynamics` to
`c.xCont (Fin.last A.contHorizon)` and `c.uBar`. -/
@[simp, grind =]
theorem shiftedContPlan_xCont_last {np : ℕ} (A : AgentCfg np) (c : ContPlan A) :
    (shiftedContPlan A c).xCont (Fin.last A.contHorizon) =
      A.dynamics (c.xCont (Fin.last A.contHorizon)) c.uBar := by
  change (if h : (Fin.last A.contHorizon).val < A.contHorizon then
    c.xCont ⟨(Fin.last A.contHorizon).val + 1, Nat.succ_lt_succ h⟩
    else A.dynamics (c.xCont (Fin.last A.contHorizon)) c.uBar) = _
  split_ifs with h
  · simp only [Fin.val_last, lt_self_iff_false] at h
  · rfl

/-- When `c` ends at an equilibrium `(c.xBar, c.uBar)`, the terminal shifted state equals
`c.xBar`. -/
theorem shiftedContPlan_xCont_last_eq_xBar {np : ℕ} {A : AgentCfg np} {c : ContPlan A}
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hEq : IsEquilibrium A c.xBar c.uBar) :
    (shiftedContPlan A c).xCont (Fin.last A.contHorizon) = c.xBar := by
  rw [shiftedContPlan_xCont_last, hTerm]
  exact ((isEquilibrium_iff).mp hEq).symm

/-- When `0 < A.contHorizon`, the initial shifted state equals `c.xCont ⟨1, _⟩`. -/
theorem shiftedContPlan_xCont_zero {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    (hNc : 0 < A.contHorizon) :
    (shiftedContPlan A c).xCont 0 = c.xCont ⟨1, Nat.succ_lt_succ hNc⟩ :=
  shiftedContPlan_xCont_lt A c hNc

/-- For `k.val + 1 < A.contHorizon`, the shifted input at `k` equals `c.uCont ⟨k.val + 1, hk⟩`. -/
@[simp]
theorem shiftedContPlan_uCont_lt {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    {k : Fin A.contHorizon} (hk : k.val + 1 < A.contHorizon) :
    (shiftedContPlan A c).uCont k = c.uCont ⟨k.val + 1, hk⟩ := by
  change (if h : k.val + 1 < A.contHorizon then c.uCont ⟨k.val + 1, h⟩ else c.uBar) = _
  split_ifs
  rfl

/-- When `A.contHorizon ≤ k.val + 1`, the shifted input at `k` equals `c.uBar`. -/
theorem shiftedContPlan_uCont_of_le {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    {k : Fin A.contHorizon} (hk : A.contHorizon ≤ k.val + 1) :
    (shiftedContPlan A c).uCont k = c.uBar := by
  change (if h : k.val + 1 < A.contHorizon then c.uCont ⟨k.val + 1, h⟩ else c.uBar) = c.uBar
  split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

/-- At the final control index `A.contHorizon - 1` (for `0 < A.contHorizon`), the shifted input
equals `c.uBar`. -/
@[simp]
theorem shiftedContPlan_uCont_last {np : ℕ} (A : AgentCfg np) (c : ContPlan A)
    (hNc : 0 < A.contHorizon) :
    (shiftedContPlan A c).uCont ⟨A.contHorizon - 1, Nat.sub_lt hNc Nat.zero_lt_one⟩ = c.uBar :=
  shiftedContPlan_uCont_of_le A c (le_of_eq (Nat.sub_add_cancel hNc).symm)

private def shiftIdx (N : ℕ) (k : Fin (N + 1)) : Fin (N + 1) :=
  if hk : k.val < N then ⟨k.val + 1, Nat.succ_lt_succ hk⟩ else Fin.last N

private theorem shiftIdx_lt {N : ℕ} {k : Fin (N + 1)} (hk : k.val < N) :
    shiftIdx N k = ⟨k.val + 1, Nat.succ_lt_succ hk⟩ := by
  dsimp only [shiftIdx]; split_ifs; rfl

private theorem shiftIdx_last (N : ℕ) : shiftIdx N (Fin.last N) = Fin.last N := by
  dsimp only [shiftIdx]
  split_ifs with h
  · simp only [Fin.val_last, lt_self_iff_false] at h
  · rfl

private theorem shiftIdx_mono {N : ℕ} {k l : Fin (N + 1)} (hkl : k ≤ l) :
    shiftIdx N k ≤ shiftIdx N l := by
  dsimp only [shiftIdx]
  have hkl' : k.val ≤ l.val := hkl
  split_ifs <;> simp only [Fin.le_def, Fin.val_last] <;> omega

private theorem one_le_shiftIdx {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    (⟨1, Nat.succ_lt_succ hN⟩ : Fin (N + 1)) ≤ shiftIdx N k := by
  dsimp only [shiftIdx]
  split_ifs <;> simp only [Fin.le_def, Fin.val_last] <;> omega

private theorem shiftedContPlan_xCont_eq_shiftIdx {np : ℕ} {A : AgentCfg np} {c : ContPlan A}
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hEq : IsEquilibrium A c.xBar c.uBar) (k : Fin (A.contHorizon + 1)) :
    (shiftedContPlan A c).xCont k = c.xCont (shiftIdx A.contHorizon k) := by
  by_cases hk : k.val < A.contHorizon
  · rw [shiftedContPlan_xCont_lt A c hk, shiftIdx_lt hk]
  · have hkl : k = Fin.last A.contHorizon :=
      Fin.ext (le_antisymm (Nat.le_of_lt_succ k.isLt) (not_lt.mp hk))
    subst hkl
    rw [shiftIdx_last, hTerm, shiftedContPlan_xCont_last_eq_xBar hTerm hEq]

/-- Extension of `c.uCont` by the constant terminal equilibrium input `c.uBar` for all times
`j ≥ A.contHorizon`. -/
def contExtInput {np : ℕ} {A : AgentCfg np} (c : ContPlan A) (j : ℕ) :
    EuclideanSpace ℝ (Fin A.inputDim) :=
  if hj : j < A.contHorizon then c.uCont ⟨j, hj⟩ else c.uBar

/-- Definitional formula for `contExtInput`. -/
theorem contExtInput_def {np : ℕ} {A : AgentCfg np} (c : ContPlan A) (j : ℕ) :
    contExtInput c j = if hj : j < A.contHorizon then c.uCont ⟨j, hj⟩ else c.uBar := rfl

/-- For `j < A.contHorizon`, `contExtInput c j` evaluates to `c.uCont ⟨j, hj⟩`. -/
@[simp]
theorem contExtInput_lt {np : ℕ} {A : AgentCfg np} (c : ContPlan A) {j : ℕ}
    (hj : j < A.contHorizon) : contExtInput c j = c.uCont ⟨j, hj⟩ := by
  rw [contExtInput_def]; split_ifs; rfl

/-- For `j ≥ A.contHorizon`, `contExtInput c j` equals the terminal equilibrium input `c.uBar`. -/
@[simp]
theorem contExtInput_ge {np : ℕ} {A : AgentCfg np} (c : ContPlan A) {j : ℕ}
    (hj : A.contHorizon ≤ j) : contExtInput c j = c.uBar := by
  rw [contExtInput_def]; split_ifs with h
  · exact absurd h (not_lt.mpr hj)
  · rfl

/-- The one-step shifted extension of `c.uCont` coincides with `contExtInput (shiftedContPlan A c)`
at every discrete time index `j : ℕ`. -/
theorem contExtInput_shiftedContPlan {np : ℕ} (A : AgentCfg np) (c : ContPlan A) (j : ℕ) :
    contExtInput (shiftedContPlan A c) j = contExtInput c (j + 1) := by
  by_cases hj : j < A.contHorizon
  · rw [contExtInput_lt _ hj]
    by_cases hj1 : j + 1 < A.contHorizon
    · rw [shiftedContPlan_uCont_lt A c hj1, contExtInput_lt c hj1]
    · rw [shiftedContPlan_uCont_of_le A c (not_lt.mp hj1), contExtInput_ge c (not_lt.mp hj1)]
  · have hjge : A.contHorizon ≤ j := not_lt.mp hj
    rw [contExtInput_ge _ hjge, shiftedContPlan_uBar, contExtInput_ge c (Nat.le_succ_of_le hjge)]

/-- For any feasible contingency plan `c`, `(shiftedContPlan A c).xCont k` equals
`Dynamics.stateRollout` started from `x` under `contExtInput c` evaluated at `k.val + 1`. -/
theorem shiftedContPlan_xCont_eq_stateRollout {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hc : IsFeasibleContPlan A X U x S c) (k : Fin (A.contHorizon + 1)) :
    (shiftedContPlan A c).xCont k =
      Dynamics.stateRollout (fun _ ↦ A.dynamics) x (contExtInput c) (k.val + 1) := by
  by_cases hk : k.val < A.contHorizon
  · rw [shiftedContPlan_xCont_lt A c hk]
    exact ContPlan.xCont_eq_stateRollout hc (contExtInput c)
      (fun j ↦ contExtInput_lt c j.isLt) (Nat.succ_le_of_lt hk)
  · have hkl : k = Fin.last A.contHorizon :=
      Fin.ext (le_antisymm (Nat.le_of_lt_succ k.isLt) (not_lt.mp hk))
    subst hkl
    rw [Fin.val_last, shiftedContPlan_xCont_last, Dynamics.stateRollout_succ]
    have hroll :
        Dynamics.stateRollout (fun _ ↦ A.dynamics) x (contExtInput c) A.contHorizon =
          c.xCont (Fin.last A.contHorizon) := by
      simpa only [Fin.last] using (ContPlan.xCont_eq_stateRollout hc (contExtInput c)
        (fun j ↦ contExtInput_lt c j.isLt) (le_refl A.contHorizon)).symm
    rw [hroll, contExtInput_ge c le_rfl]

end ShiftedPlan

/-! ## 2. Feasibility of the Shifted Contingency Candidate -/

section ShiftedFeasibility

/-- Under `IsFeasibleContPlan`, the successor state `c.xCont ⟨1, _⟩` equals `A.dynamics x u0`. -/
theorem IsFeasibleContPlan.xCont_one_eq {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c) :
    c.xCont ⟨1, Nat.succ_lt_succ hNc⟩ = A.dynamics x (c.uCont ⟨0, hNc⟩) := by
  have hdyn := hc.2.1 ⟨0, hNc⟩
  rw [Fin.succ_mk] at hdyn
  change c.xCont ⟨1, Nat.succ_lt_succ hNc⟩ = A.dynamics (c.xCont 0) (c.uCont ⟨0, hNc⟩) at hdyn
  rw [hc.1] at hdyn
  exact hdyn

/-- Initialization constraint for the shifted contingency plan at the successor state `x_next`. -/
theorem shiftedContPlan_init {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩)) :
    (shiftedContPlan A c).xCont 0 = x_next := by
  rw [shiftedContPlan_xCont_zero A c hNc, hc.xCont_one_eq hNc, ← hx_next]

/-- Stagewise discrete-time dynamics are satisfied by `shiftedContPlan A c` whenever `c` satisfies
the contingency dynamics. -/
theorem shiftedContPlan_dynamics {np : ℕ} {A : AgentCfg np} {c : ContPlan A}
    (hDyn : ∀ k : Fin A.contHorizon,
      c.xCont k.succ = A.dynamics (c.xCont k.castSucc) (c.uCont k)) :
    ∀ k : Fin A.contHorizon,
      (shiftedContPlan A c).xCont k.succ =
        A.dynamics ((shiftedContPlan A c).xCont k.castSucc) ((shiftedContPlan A c).uCont k) := by
  intro k
  rw [shiftedContPlan_xCont_castSucc]
  by_cases hk : k.val + 1 < A.contHorizon
  · have hks : (k.succ : Fin (A.contHorizon + 1)).val < A.contHorizon := by
      simpa only [Fin.val_succ] using hk
    rw [shiftedContPlan_xCont_lt A c hks, shiftedContPlan_uCont_lt A c hk]
    have hstep := hDyn ⟨k.val + 1, hk⟩
    have h1 : (⟨(k.succ : Fin (A.contHorizon + 1)).val + 1, Nat.succ_lt_succ hks⟩ :
        Fin (A.contHorizon + 1)) = (⟨k.val + 1, hk⟩ : Fin A.contHorizon).succ :=
      Fin.ext (by simp only [Fin.val_succ])
    have h2 : k.succ = (⟨k.val + 1, hk⟩ : Fin A.contHorizon).castSucc :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc])
    rwa [h1, h2]
  · have hkl : k.succ = Fin.last A.contHorizon :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; exact le_antisymm k.isLt (not_lt.mp hk))
    rw [hkl, shiftedContPlan_xCont_last, shiftedContPlan_uCont_of_le A c (not_lt.mp hk)]

/-- Stagewise admissible state and input membership constraints are preserved by
`shiftedContPlan A c`. -/
theorem shiftedContPlan_bounds {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))} {c : ContPlan A}
    (hBnd : ∀ k : Fin A.contHorizon, c.xCont k.succ ∈ X ∧ c.uCont k ∈ U)
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hEq : IsAdmissibleEquilibrium A X U c.xBar c.uBar) :
    ∀ k : Fin A.contHorizon,
      (shiftedContPlan A c).xCont k.succ ∈ X ∧ (shiftedContPlan A c).uCont k ∈ U := by
  intro k
  by_cases hk : k.val + 1 < A.contHorizon
  · have hks : (k.succ : Fin (A.contHorizon + 1)).val < A.contHorizon := by
      simpa only [Fin.val_succ] using hk
    rw [shiftedContPlan_xCont_lt A c hks, shiftedContPlan_uCont_lt A c hk]
    have h1 : (⟨(k.succ : Fin (A.contHorizon + 1)).val + 1, Nat.succ_lt_succ hks⟩ :
        Fin (A.contHorizon + 1)) = (⟨k.val + 1, hk⟩ : Fin A.contHorizon).succ :=
      Fin.ext (by simp only [Fin.val_succ])
    rw [h1]
    exact hBnd ⟨k.val + 1, hk⟩
  · have hkl : k.succ = Fin.last A.contHorizon :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; exact le_antisymm k.isLt (not_lt.mp hk))
    rw [hkl, shiftedContPlan_xCont_last_eq_xBar hTerm hEq.2.2,
      shiftedContPlan_uCont_of_le A c (not_lt.mp hk)]
    exact ⟨hEq.1, hEq.2.1⟩

/-- Static obstacle avoidance holds at every stage of `shiftedContPlan A c`. -/
theorem shiftedContPlan_obstacle {np : ℕ} {A : AgentCfg np} {c : ContPlan A}
    (hObs : ∀ k : Fin (A.contHorizon + 1), 0 ≤ A.obstacleFun (A.pos (c.xCont k)))
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hEq : IsEquilibrium A c.xBar c.uBar) :
    ∀ k : Fin (A.contHorizon + 1),
      0 ≤ A.obstacleFun (A.pos ((shiftedContPlan A c).xCont k)) := by
  intro k
  rw [shiftedContPlan_xCont_eq_shiftIdx hTerm hEq k]
  exact hObs (shiftIdx A.contHorizon k)

/-- Terminal state equality `x_{(N_c)} = xBar` for `shiftedContPlan A c`. -/
theorem shiftedContPlan_terminal_state {np : ℕ} {A : AgentCfg np} {c : ContPlan A}
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hEq : IsEquilibrium A c.xBar c.uBar) :
    (shiftedContPlan A c).xCont (Fin.last A.contHorizon) = (shiftedContPlan A c).xBar :=
  shiftedContPlan_xCont_last_eq_xBar hTerm hEq

/-- Terminal equilibrium position membership in the shifted active safe set `A.safeGen x_next`
(using `0 ≤ A.bodyRadius` and tail containment from `c.xCont 1 = x_next`). -/
theorem shiftedContPlan_terminal_pos_shift {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hr : 0 ≤ A.bodyRadius)
    (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩)) :
    A.pos (shiftedContPlan A c).xBar ∈ (A.safeGen x_next).set := by
  have h1 : c.xCont ⟨1, Nat.succ_lt_succ hNc⟩ = x_next := by
    rw [hc.xCont_one_eq hNc, ← hx_next]
  have hle : (⟨1, Nat.succ_lt_succ hNc⟩ : Fin (A.contHorizon + 1)) ≤ Fin.last A.contHorizon :=
    Nat.succ_le_of_lt hNc
  have htail := hc.2.2.2.2.2.2.2.2 ⟨1, Nat.succ_lt_succ hNc⟩ (Fin.last A.contHorizon) hle
  rw [h1, hc.2.2.2.2.1, AgentCfg.genCenter_eq, AgentCfg.genRadius_eq] at htail
  rw [shiftedContPlan_xBar, mem_safeBall_set_iff]
  linarith

/-- Active safe-set containment with body-radius margin in the freeze branch (`S_next = S`). -/
theorem shiftedContPlan_containment_freeze {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hc : IsFeasibleContPlan A X U x S c) :
    ∀ k : Fin (A.contHorizon + 1),
      dist (A.pos ((shiftedContPlan A c).xCont k)) S.center ≤ S.radius - A.bodyRadius := by
  intro k
  rw [shiftedContPlan_xCont_eq_shiftIdx hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2 k]
  exact hc.2.2.2.2.2.2.2.1 (shiftIdx A.contHorizon k)

/-- Active safe-set containment with body-radius margin in the shift branch
(`S_next = A.safeGen x_next`). -/
theorem shiftedContPlan_containment_shift {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩)) :
    ∀ k : Fin (A.contHorizon + 1),
      dist (A.pos ((shiftedContPlan A c).xCont k)) (A.safeGen x_next).center ≤
        (A.safeGen x_next).radius - A.bodyRadius := by
  intro k
  have h1 : c.xCont ⟨1, Nat.succ_lt_succ hNc⟩ = x_next := by
    rw [hc.xCont_one_eq hNc, ← hx_next]
  rw [shiftedContPlan_xCont_eq_shiftIdx hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2 k]
  have htail := hc.2.2.2.2.2.2.2.2 ⟨1, Nat.succ_lt_succ hNc⟩
    (shiftIdx A.contHorizon k) (one_le_shiftIdx hNc k)
  simpa only [h1, AgentCfg.genCenter_eq, AgentCfg.genRadius_eq] using htail

/-- Tail-containment constraint in generated safe sets `A.safeGen ((shiftedContPlan A c).xCont k)`
for all `k ≤ l`. -/
theorem shiftedContPlan_tail_containment {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hc : IsFeasibleContPlan A X U x S c) :
    ∀ k l : Fin (A.contHorizon + 1), k ≤ l →
      dist (A.pos ((shiftedContPlan A c).xCont l)) (A.genCenter ((shiftedContPlan A c).xCont k)) ≤
        A.genRadius ((shiftedContPlan A c).xCont k) - A.bodyRadius := by
  intro k l hkl
  rw [shiftedContPlan_xCont_eq_shiftIdx hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2 k,
    shiftedContPlan_xCont_eq_shiftIdx hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2 l]
  exact hc.2.2.2.2.2.2.2.2 (shiftIdx A.contHorizon k) (shiftIdx A.contHorizon l) (shiftIdx_mono hkl)

/-- Feasibility of the shifted contingency candidate in the freeze branch (`S_next = S`), without
requiring `0 ≤ A.bodyRadius`. -/
theorem shiftedContPlan_isFeasibleContPlan_freeze {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩)) :
    IsFeasibleContPlan A X U x_next S (shiftedContPlan A c) := by
  rw [isFeasibleContPlan_def]
  exact ⟨shiftedContPlan_init hNc hc hx_next,
    shiftedContPlan_dynamics hc.2.1,
    shiftedContPlan_bounds hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1,
    shiftedContPlan_obstacle hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2,
    shiftedContPlan_terminal_state hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2,
    hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1,
    shiftedContPlan_containment_freeze hc,
    shiftedContPlan_tail_containment hc⟩

/-- Feasibility of the shifted contingency candidate in the shift branch
(`S_next = A.safeGen x_next`), assuming `0 ≤ A.bodyRadius`. -/
theorem shiftedContPlan_isFeasibleContPlan_shift {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hr : 0 ≤ A.bodyRadius)
    (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩)) :
    IsFeasibleContPlan A X U x_next (A.safeGen x_next) (shiftedContPlan A c) := by
  rw [isFeasibleContPlan_def]
  exact ⟨shiftedContPlan_init hNc hc hx_next,
    shiftedContPlan_dynamics hc.2.1,
    shiftedContPlan_bounds hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1,
    shiftedContPlan_obstacle hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2,
    shiftedContPlan_terminal_state hc.2.2.2.2.1 hc.2.2.2.2.2.1.2.2,
    hc.2.2.2.2.2.1,
    shiftedContPlan_terminal_pos_shift hNc hr hc hx_next,
    shiftedContPlan_containment_shift hNc hc hx_next,
    shiftedContPlan_tail_containment hc⟩

/-- Feasibility of the shifted contingency candidate under either branch of the active safe-set
update (`S_next = S` or `S_next = A.safeGen x_next`). -/
theorem shiftedContPlan_isFeasibleContPlan {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hr : 0 ≤ A.bodyRadius)
    (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) :
    IsFeasibleContPlan A X U x_next S_next (shiftedContPlan A c) := by
  rcases hS with rfl | rfl
  · exact shiftedContPlan_isFeasibleContPlan_freeze hNc hc hx_next
  · exact shiftedContPlan_isFeasibleContPlan_shift hNc hr hc hx_next

/-- Feasibility of the shifted contingency candidate extracted directly from a feasible full
`MpcPlan`. -/
theorem IsFeasiblePlan.shiftedContPlan_isFeasibleContPlan {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {Jhat : ℝ}
    {p : MpcPlan A} (hp : IsFeasiblePlan A X U x S Jhat p) (hr : 0 ≤ A.bodyRadius)
    (hx_next : x_next = A.dynamics x (p.cont.uCont ⟨0, hp.1⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) :
    IsFeasibleContPlan A X U x_next S_next (shiftedContPlan A p.cont) :=
  Papers.arxiv_2605_10738.shiftedContPlan_isFeasibleContPlan
    hp.1 hr hp.2.2.1 hx_next hS

/-- Under a feasible contingency plan whose terminal equilibrium is safe in `(W, S)`, the
shifted candidate's terminal pair remains an admissible safe equilibrium in `(W, S_next)` under
either the freeze or shift safe-set update. -/
theorem shiftedContPlan_isAdmissibleSafeEquilibrium {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {W : Set (EuclideanSpace ℝ (Fin np))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hr : 0 ≤ A.bodyRadius)
    (hc : IsFeasibleContPlan A X U x S c)
    (heqSafe : IsAdmissibleSafeEquilibrium A X U W S c.xBar c.uBar)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) :
    IsAdmissibleSafeEquilibrium A X U W S_next
      (shiftedContPlan A c).xBar (shiftedContPlan A c).uBar := by
  have hcNext := shiftedContPlan_isFeasibleContPlan hNc hr hc hx_next hS
  rw [isAdmissibleSafeEquilibrium_def]
  refine ⟨hcNext.2.2.2.2.2.1, hcNext.2.2.2.2.2.2.1, ?_⟩
  intro p hp
  have hpS : p ∈ S_next.set := by
    have hdist : A.bodyRadius + dist (A.pos (shiftedContPlan A c).xBar) S_next.center ≤
        S_next.radius := by
      have hterm := hcNext.2.2.2.2.2.2.2.1 (Fin.last A.contHorizon)
      rw [hcNext.2.2.2.2.1] at hterm
      linarith
    rw [bodyBall_set] at hp
    exact Metric.closedBall_subset_closedBall' hdist hp
  have hpW : p ∈ workspaceBodyFeasible A.bodyRadius W := by
    rw [isAdmissibleSafeEquilibrium_def] at heqSafe
    exact (heqSafe.2.2 hp).2
  exact ⟨hpS, hpW⟩

/-- If `c` is feasible at `(x, S)`, its terminal equilibrium pair `(c.xBar, c.uBar)` remains a
reachable admissible contingency equilibrium in `admissibleContEquilibria A X U x_next S_next`. -/
theorem mem_admissibleContEquilibria_shifted {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hr : 0 ≤ A.bodyRadius)
    (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) :
    (c.xBar, c.uBar) ∈ admissibleContEquilibria A X U x_next S_next :=
  ⟨shiftedContPlan A c, shiftedContPlan_isFeasibleContPlan hNc hr hc hx_next hS, rfl, rfl⟩

/-- Every predicted position along the shifted contingency candidate keeps its agent body ball
contained in the next active safe set `S_next`. -/
theorem shiftedContPlan_bodyBall_subset_safeBall {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hr : 0 ≤ A.bodyRadius)
    (hc : IsFeasibleContPlan A X U x S c)
    (hx_next : x_next = A.dynamics x (c.uCont ⟨0, hNc⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) (k : Fin (A.contHorizon + 1)) :
    (bodyBall A.bodyRadius (A.pos ((shiftedContPlan A c).xCont k))).set ⊆ S_next.set := by
  have hcNext := shiftedContPlan_isFeasibleContPlan hNc hr hc hx_next hS
  have hdist : A.bodyRadius + dist (A.pos ((shiftedContPlan A c).xCont k)) S_next.center ≤
      S_next.radius := by
    have hk := hcNext.2.2.2.2.2.2.2.1 k
    linarith
  rw [bodyBall_set]
  exact Metric.closedBall_subset_closedBall' hdist

end ShiftedFeasibility

/-! ## 3. Shifted Contingency-Cost Identity -/

section ShiftedCost

/-- Stage-cost sum relation between `shiftedContPlan A c` and `c`: shifting the stage indices by
one drops the initial stage `k = 0` and introduces the terminal zero-deviation stage
`A.contStageCost 0 0`. -/
theorem shiftedContPlan_stageCost_sum_eq {np : ℕ} {A : AgentCfg np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar) :
    (∑ k : Fin A.contHorizon,
        A.contStageCost ((shiftedContPlan A c).xCont k.castSucc - (shiftedContPlan A c).xBar)
          ((shiftedContPlan A c).uCont k - (shiftedContPlan A c).uBar)) +
      A.contStageCost (c.xCont 0 - c.xBar) (c.uCont ⟨0, hNc⟩ - c.uBar) =
      (∑ k : Fin A.contHorizon,
        A.contStageCost (c.xCont k.castSucc - c.xBar) (c.uCont k - c.uBar)) +
        A.contStageCost 0 0 := by
  let kLast : Fin A.contHorizon := ⟨A.contHorizon - 1, Nat.sub_lt hNc Nat.zero_lt_one⟩
  let kZero : Fin A.contHorizon := ⟨0, hNc⟩
  let F : Fin A.contHorizon → ℝ := fun k ↦
    A.contStageCost ((shiftedContPlan A c).xCont k.castSucc - (shiftedContPlan A c).xBar)
      ((shiftedContPlan A c).uCont k - (shiftedContPlan A c).uBar)
  let G : Fin A.contHorizon → ℝ := fun k ↦
    A.contStageCost (c.xCont k.castSucc - c.xBar) (c.uCont k - c.uBar)
  have hF_last : F kLast = A.contStageCost 0 0 := by
    dsimp only [F, kLast]
    have hsucc : (⟨A.contHorizon - 1, Nat.sub_lt hNc Nat.zero_lt_one⟩ : Fin A.contHorizon).succ =
        Fin.last A.contHorizon := by
      ext
      simp only [Fin.val_succ, Fin.val_last, Nat.sub_add_cancel hNc]
    rw [shiftedContPlan_xCont_castSucc, hsucc, hTerm, shiftedContPlan_xBar,
      shiftedContPlan_uCont_last A c hNc, shiftedContPlan_uBar, sub_self, sub_self]
  have hsplitF : (∑ k : Fin A.contHorizon, F k) =
      F kLast + ∑ k ∈ Finset.univ.erase kLast, F k :=
    (Finset.add_sum_erase Finset.univ F (Finset.mem_univ kLast)).symm
  have hsplitG : (∑ k : Fin A.contHorizon, G k) =
      G kZero + ∑ k ∈ Finset.univ.erase kZero, G k :=
    (Finset.add_sum_erase Finset.univ G (Finset.mem_univ kZero)).symm
  have hsum_erase :
      ∑ k ∈ Finset.univ.erase kLast, F k = ∑ k ∈ Finset.univ.erase kZero, G k := by
    refine Finset.sum_bij (fun k hk ↦ ⟨k.val + 1, ?_⟩) ?_ ?_ ?_ ?_
    · have hkne : k ≠ kLast := (Finset.mem_erase.mp hk).1
      have hkval : k.val ≠ A.contHorizon - 1 := fun h ↦ hkne (Fin.ext h)
      omega
    · intro k _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval := congrArg Fin.val heq
      change k.val + 1 = 0 at hval
      omega
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
    · intro j hj
      have hjne : j ≠ kZero := (Finset.mem_erase.mp hj).1
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hjne (Fin.ext h))
      refine ⟨⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, ?_, Fin.ext ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hval := congrArg Fin.val heq
        change j.val - 1 = A.contHorizon - 1 at hval
        omega
      · exact Nat.sub_add_cancel hjpos
    · intro k hk
      have hkne : k ≠ kLast := (Finset.mem_erase.mp hk).1
      have hkval : k.val ≠ A.contHorizon - 1 := fun h ↦ hkne (Fin.ext h)
      have hk1 : k.val + 1 < A.contHorizon := by omega
      dsimp only [F, G]
      rw [shiftedContPlan_xCont_castSucc, shiftedContPlan_xBar, shiftedContPlan_uCont_lt A c hk1,
        shiftedContPlan_uBar]
      rfl
  change (∑ k : Fin A.contHorizon, F k) + G kZero =
    (∑ k : Fin A.contHorizon, G k) + A.contStageCost 0 0
  rw [hsplitF, hsplitG, hF_last, hsum_erase]
  ring

/-- Exact shifted contingency-cost identity holding for any stage cost `A.contStageCost`, without
assuming `A.contStageCost 0 0 = 0`:
`(shiftedContPlan A c).cost A = lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) + A.contStageCost 0 0`.
-/
theorem shiftedContPlan_cost_eq {np : ℕ} {A : AgentCfg np}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hx0 : c.xCont 0 = x)
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar) :
    (shiftedContPlan A c).cost A =
      lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) + A.contStageCost 0 0 := by
  have hsum := shiftedContPlan_stageCost_sum_eq hNc hTerm
  rw [shiftedContPlan_xBar, shiftedContPlan_uBar] at hsum
  rw [ContPlan.cost_def, lyapBoundUpdate_def, ContPlan.cost_def,
    shiftedContPlan_xBar, shiftedContPlan_uBar, ← hx0]
  linarith

/-- Shifted contingency-cost identity when `A.contStageCost 0 0 = 0`: the contingency cost of
`shiftedContPlan A c` equals `lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩)`. -/
theorem shiftedContPlan_cost_eq_lyapBoundUpdate {np : ℕ} {A : AgentCfg np}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hx0 : c.xCont 0 = x)
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hl0 : A.contStageCost 0 0 = 0) :
    (shiftedContPlan A c).cost A = lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) := by
  rw [shiftedContPlan_cost_eq hNc hx0 hTerm, hl0, add_zero]

/-- Necessary and sufficient condition for the shifted contingency candidate to satisfy the
Lyapunov upper bound `lyapBoundUpdate`: `A.contStageCost 0 0 ≤ 0`. -/
theorem shiftedContPlan_cost_le_lyapBoundUpdate_iff {np : ℕ} {A : AgentCfg np}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hx0 : c.xCont 0 = x)
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar) :
    (shiftedContPlan A c).cost A ≤ lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) ↔
      A.contStageCost 0 0 ≤ 0 := by
  rw [shiftedContPlan_cost_eq hNc hx0 hTerm]
  exact add_le_iff_nonpos_right _

/-- The shifted contingency candidate satisfies the Lyapunov bound update whenever
`A.contStageCost 0 0 ≤ 0`. -/
theorem shiftedContPlan_cost_le_lyapBoundUpdate {np : ℕ} {A : AgentCfg np}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hx0 : c.xCont 0 = x)
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hl0 : A.contStageCost 0 0 ≤ 0) :
    (shiftedContPlan A c).cost A ≤ lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) :=
  (shiftedContPlan_cost_le_lyapBoundUpdate_iff hNc hx0 hTerm).mpr hl0

/-- Shifted contingency-cost identity under `HasRegularityAndCoercivity` when `X` and `U` are
nonempty (which forces `A.contStageCost 0 0 = 0`). -/
theorem shiftedContPlan_cost_eq_lyapBoundUpdate_of_hasRegularityAndCoercivity {np : ℕ}
    {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hx0 : c.xCont 0 = x)
    (hTerm : c.xCont (Fin.last A.contHorizon) = c.xBar)
    (hReg : HasRegularityAndCoercivity A X U) (hX : X.Nonempty) (hU : U.Nonempty) :
    (shiftedContPlan A c).cost A = lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) :=
  shiftedContPlan_cost_eq_lyapBoundUpdate hNc hx0 hTerm
    (contStageCost_zero_zero_of_hasRegularityAndCoercivity hReg hX hU)

/-- Shifted contingency-cost identity specialized to a feasible contingency plan when
`A.contStageCost 0 0 = 0`. -/
theorem IsFeasibleContPlan.shiftedContPlan_cost_eq_lyapBoundUpdate {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c)
    (hl0 : A.contStageCost 0 0 = 0) :
    (shiftedContPlan A c).cost A = lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) :=
  Papers.arxiv_2605_10738.shiftedContPlan_cost_eq_lyapBoundUpdate
    hNc hc.1 hc.2.2.2.2.1 hl0

/-- Shifted contingency-cost identity specialized to a feasible contingency plan under
`HasRegularityAndCoercivity` (deriving nonemptiness of `X` and `U` from `c.xBar ∈ X` and
`c.uBar ∈ U`). -/
theorem IsFeasibleContPlan.shiftedContPlan_cost_eq_lyapBoundUpdate_of_reg {np : ℕ}
    {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A}
    (hNc : 0 < A.contHorizon) (hc : IsFeasibleContPlan A X U x S c)
    (hReg : HasRegularityAndCoercivity A X U) :
    (shiftedContPlan A c).cost A = lyapBoundUpdate A x c (c.uCont ⟨0, hNc⟩) :=
  shiftedContPlan_cost_eq_lyapBoundUpdate_of_hasRegularityAndCoercivity hNc hc.1 hc.2.2.2.2.1
    hReg ⟨c.xBar, hc.2.2.2.2.2.1.1⟩ ⟨c.uBar, hc.2.2.2.2.2.1.2.1⟩

/-- Shifted contingency-cost identity specialized to a feasible full `MpcPlan` when
`A.contStageCost 0 0 = 0`. -/
theorem IsFeasiblePlan.shiftedContPlan_cost_eq_lyapBoundUpdate {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {Jhat : ℝ}
    {p : MpcPlan A} (hp : IsFeasiblePlan A X U x S Jhat p)
    (hl0 : A.contStageCost 0 0 = 0) :
    (shiftedContPlan A p.cont).cost A = lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩) :=
  hp.2.2.1.shiftedContPlan_cost_eq_lyapBoundUpdate hp.1 hl0

/-- Shifted contingency-cost identity specialized to a feasible full `MpcPlan` under
`HasRegularityAndCoercivity`. -/
theorem IsFeasiblePlan.shiftedContPlan_cost_eq_lyapBoundUpdate_of_reg {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {Jhat : ℝ}
    {p : MpcPlan A} (hp : IsFeasiblePlan A X U x S Jhat p)
    (hReg : HasRegularityAndCoercivity A X U) :
    (shiftedContPlan A p.cont).cost A = lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩) :=
  hp.2.2.1.shiftedContPlan_cost_eq_lyapBoundUpdate_of_reg hp.1 hReg

end ShiftedCost

/-! ## 4. One-Step FHOCP Feasibility and Bound Transfer -/

section OneStepTransfer

/-- One-step existence of a feasible `MpcPlan` at `(x_next, S_next, lyapBoundUpdate ...)` whose
contingency part is `shiftedContPlan A p.cont`, assuming `HasNominalCompletion A X U`,
`0 ≤ A.bodyRadius`, and `A.contStageCost 0 0 ≤ 0`. -/
theorem shiftedContPlan_exists_feasiblePlan_next {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {Jhat : ℝ}
    {p : MpcPlan A} (hp : IsFeasiblePlan A X U x S Jhat p)
    (hr : 0 ≤ A.bodyRadius) (hNom : HasNominalCompletion A X U)
    (hl0 : A.contStageCost 0 0 ≤ 0)
    (hx_next : x_next = A.dynamics x (p.cont.uCont ⟨0, hp.1⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) :
    ∃ q : MpcPlan A, q.cont = shiftedContPlan A p.cont ∧
      IsFeasiblePlan A X U x_next S_next
        (lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩)) q := by
  have hcNext := hp.shiftedContPlan_isFeasibleContPlan hr hx_next hS
  have hCost : (shiftedContPlan A p.cont).cost A ≤
      lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩) :=
    shiftedContPlan_cost_le_lyapBoundUpdate hp.1 hp.2.2.1.1 hp.2.2.1.2.2.2.2.1 hl0
  rw [hasNominalCompletion_def] at hNom
  exact hNom hp.1 x_next S_next (lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩))
    (shiftedContPlan A p.cont) hcNext hCost

/-- One-step propagation of `IsLocallyFeasible` from `(x, S, Jhat)` to
`(x_next, S_next, lyapBoundUpdate A x p.cont u0)` under `HasNominalCompletion`,
`0 ≤ A.bodyRadius`, and `A.contStageCost 0 0 ≤ 0`. -/
theorem shiftedContPlan_isLocallyFeasible_next {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {Jhat : ℝ}
    {p : MpcPlan A} (hp : IsFeasiblePlan A X U x S Jhat p)
    (hr : 0 ≤ A.bodyRadius) (hNom : HasNominalCompletion A X U)
    (hl0 : A.contStageCost 0 0 ≤ 0)
    (hx_next : x_next = A.dynamics x (p.cont.uCont ⟨0, hp.1⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) :
    IsLocallyFeasible A X U x_next S_next
      (lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩)) := by
  obtain ⟨q, _, hq⟩ := shiftedContPlan_exists_feasiblePlan_next hp hr hNom hl0 hx_next hS
  rw [isLocallyFeasible_def]
  exact ⟨q, hq⟩

/-- One-step propagation of `IsLocallyFeasible` under `HasRegularityAndCoercivity A X U`. -/
theorem shiftedContPlan_isLocallyFeasible_next_of_reg {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {Jhat : ℝ}
    {p : MpcPlan A} (hp : IsFeasiblePlan A X U x S Jhat p)
    (hr : 0 ≤ A.bodyRadius) (hNom : HasNominalCompletion A X U)
    (hReg : HasRegularityAndCoercivity A X U)
    (hx_next : x_next = A.dynamics x (p.cont.uCont ⟨0, hp.1⟩))
    (hS : S_next = S ∨ S_next = A.safeGen x_next) :
    IsLocallyFeasible A X U x_next S_next
      (lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩)) := by
  have hl0 : A.contStageCost 0 0 = 0 :=
    contStageCost_zero_zero_of_hasRegularityAndCoercivity hReg
      ⟨p.cont.xBar, hp.2.2.1.2.2.2.2.2.1.1⟩ ⟨p.cont.uBar, hp.2.2.1.2.2.2.2.2.1.2.1⟩
  exact shiftedContPlan_isLocallyFeasible_next hp hr hNom hl0.le hx_next hS

/-- Any feasible successor `MpcPlan` respecting the shifted-tail Lyapunov bound update satisfies
the one-step contingency-cost decrease inequality. -/
theorem IsFeasiblePlan.cost_le_sub_stageCost_of_next {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x x_next : EuclideanSpace ℝ (Fin A.stateDim)} {S S_next : SafeBall np} {Jhat : ℝ}
    {p q : MpcPlan A} (hp : IsFeasiblePlan A X U x S Jhat p)
    (hq : IsFeasiblePlan A X U x_next S_next
      (lyapBoundUpdate A x p.cont (p.cont.uCont ⟨0, hp.1⟩)) q) :
    q.cont.cost A ≤ p.cont.cost A -
      A.contStageCost (x - p.cont.xBar) (p.cont.uCont ⟨0, hp.1⟩ - p.cont.uBar) := by
  have hle := hq.2.2.2
  rwa [lyapBoundUpdate_def] at hle

end OneStepTransfer

end Papers.arxiv_2605_10738
