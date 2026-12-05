module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_19250.ConstraintTightening

/-!
# CoRE-MPC: Predictive Control with Coupled Error Certificates

Formalizes Section IV (`\label{sec:core_mpc}`,
`\eqref{eq:core_mpc_ocp}`--`\eqref{eq:fom_constraint_guarantee}`, Algorithm 1, Assumption 4, and
Theorem 5) of Luis Pabon, Johannes Köhler, Revant Kasichainula, and Marco Pavone, *Full-Order
Safety for Nonlinear Reduced-Order MPC* (`arXiv:2610.19250v1`):

1. **CoRE-MPC Optimal Control Problem** (`\eqref{eq:core_mpc_ocp}`): `augmentedRHS`,
   `IsFeasibleCoREPlan`, `initial_tube_of_recentered`, `initial_tube_of_shifted`, `coreMPCCost`,
   `coreMPCValue`, `coreMPCCost_nonneg`, `coreMPCValue_nonneg`, `coreMPCValue_le_cost`,
   `IsOptimalCoREPlan`, `IsOptimalCoREPlan.coreMPCValue_eq`.
2. **Assumption 4 and Hurwitz Terminal Box**:
   `SatisfiesTerminalIngredients`, `SatisfiesTerminalIngredients.exists_trajectory_on_Icc`,
   `terminalRadiusBox_invariant_of_hurwitz`, and `satisfiesTerminalIngredients_prod_of_hurwitz`.
3. **Algorithm 1 and Theorem 5 Closed-Loop Guarantees**: `core_mpc_step_guarantee`,
`shiftAndAppendState`, `shiftAndAppendInput`,
   `core_mpc_shift_and_append_feasible`, `closedLoopInput`, `core_mpc_closed_loop_guarantees`.

## Main declarations

* `Papers.arxiv_2610_19250.augmentedRHS`, `Papers.arxiv_2610_19250.IsFeasibleCoREPlan`,
  `Papers.arxiv_2610_19250.coreMPCCost`, `Papers.arxiv_2610_19250.coreMPCValue`,
  `Papers.arxiv_2610_19250.IsOptimalCoREPlan`,
  `Papers.arxiv_2610_19250.SatisfiesTerminalIngredients`,
  `Papers.arxiv_2610_19250.SatisfiesTerminalIngredients.exists_trajectory_on_Icc`,
  `Papers.arxiv_2610_19250.terminalRadiusBox_invariant_of_hurwitz`,
  `Papers.arxiv_2610_19250.satisfiesTerminalIngredients_prod_of_hurwitz`.
* `Papers.arxiv_2610_19250.core_mpc_step_guarantee`,
  `Papers.arxiv_2610_19250.shiftAndAppendState`,
  `Papers.arxiv_2610_19250.shiftAndAppendInput`,
  `Papers.arxiv_2610_19250.core_mpc_shift_and_append_feasible`,
  `Papers.arxiv_2610_19250.closedLoopInput`,
  `Papers.arxiv_2610_19250.core_mpc_closed_loop_guarantees`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section IV
  `\label{sec:core_mpc}` (`\eqref{eq:core_mpc_ocp}`, Assumption 4
  `\label{ass:core_terminal}`, Theorem 5 `\label{thm:core_mpc}`,
  `\eqref{eq:fom_constraint_guarantee}`).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set MeasureTheory
open scoped InnerProductSpace

/-! ### 2. CoRE-MPC Optimal Control Problem `\eqref{eq:core_mpc_ocp}` and Algorithm 1 -/
section CoREMPCOptimalControl
/-- Augmented prediction vector field $f_{\mathrm{C}}(\chi, u) := (R(z, u), M(z, u)\rho + b(z, u))$
for $\chi = (z, \rho)$. -/
def augmentedRHS {Z U : Type*} (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (χ : Z × (Fin 2 → ℝ)) (u : U) : Z × (Fin 2 → ℝ) :=
  (R χ.1 u, comparisonRHS M b χ.1 u χ.2)
/-- Definitional unfolding of `augmentedRHS`. -/
theorem augmentedRHS_def {Z U : Type*} (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (χ : Z × (Fin 2 → ℝ)) (u : U) :
    augmentedRHS R M b χ u = (R χ.1 u, comparisonRHS M b χ.1 u χ.2) := rfl
@[simp, grind =] theorem augmentedRHS_fst {Z U : Type*} (R : Z → U → Z)
    (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (χ : Z × (Fin 2 → ℝ)) (u : U) : (augmentedRHS R M b χ u).1 = R χ.1 u := rfl
@[simp, grind =] theorem augmentedRHS_snd {Z U : Type*} (R : Z → U → Z)
    (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (χ : Z × (Fin 2 → ℝ)) (u : U) : (augmentedRHS R M b χ u).2 = comparisonRHS M b χ.1 u χ.2 := rfl
/-- Feasibility of a candidate prediction plan $(z, \rho, u)$ on $[0, T]$ at measured reduced state
`zMeas` and transverse bound `σ`. -/
def IsFeasibleCoREPlan {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (Xf : Set (Z × (Fin 2 → ℝ))) (T : ℝ) (zMeas : Z) (σ : ℝ) (z : ℝ → Z)
    (ρ : ℝ → (Fin 2 → ℝ)) (u : ℝ → U) : Prop :=
  IsROMTrajectory R u 0 T z ∧ IsComparisonTrajectory M b z u 0 T ρ ∧
    (‖zMeas - z 0‖ ≤ ρ 0 0 ∧ ρ 0 1 = σ) ∧
    (∀ τ ∈ Icc 0 T, ∀ j, tightenedConstraint Φ h cPar cPerp j (z τ) (ρ τ) ≤ 0) ∧
    (∀ τ ∈ Icc 0 T, z τ ∈ ZSet ∧ u τ ∈ USet ∧ ∀ i, 0 ≤ ρ τ i ∧ ρ τ i < ρBar i) ∧ (z T, ρ T) ∈ Xf
/-- Definitional unfolding of `IsFeasibleCoREPlan`. -/
theorem isFeasibleCoREPlan_def {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (Xf : Set (Z × (Fin 2 → ℝ))) (T : ℝ) (zMeas : Z) (σ : ℝ) (z : ℝ → Z)
    (ρ : ℝ → (Fin 2 → ℝ)) (u : ℝ → U) :
    IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u =
      (IsROMTrajectory R u 0 T z ∧ IsComparisonTrajectory M b z u 0 T ρ ∧
        (‖zMeas - z 0‖ ≤ ρ 0 0 ∧ ρ 0 1 = σ) ∧
        (∀ τ ∈ Icc 0 T, ∀ j, tightenedConstraint Φ h cPar cPerp j (z τ) (ρ τ) ≤ 0) ∧
        (∀ τ ∈ Icc 0 T, z τ ∈ ZSet ∧ u τ ∈ USet ∧ ∀ i, 0 ≤ ρ τ i ∧ ρ τ i < ρBar i) ∧
        (z T, ρ T) ∈ Xf) := rfl
@[simp, grind =] theorem isFeasibleCoREPlan_iff {X Z U J : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ}
    {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ} {Xf : Set (Z × (Fin 2 → ℝ))}
    {T : ℝ} {zMeas : Z} {σ : ℝ} {z : ℝ → Z} {ρ : ℝ → (Fin 2 → ℝ)} {u : ℝ → U} :
    IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u ↔
      IsROMTrajectory R u 0 T z ∧ IsComparisonTrajectory M b z u 0 T ρ ∧
        (‖zMeas - z 0‖ ≤ ρ 0 0 ∧ ρ 0 1 = σ) ∧
        (∀ τ ∈ Icc 0 T, ∀ j, tightenedConstraint Φ h cPar cPerp j (z τ) (ρ τ) ≤ 0) ∧
        (∀ τ ∈ Icc 0 T, z τ ∈ ZSet ∧ u τ ∈ USet ∧ ∀ i, 0 ≤ ρ τ i ∧ ρ τ i < ρBar i) ∧
        (z T, ρ T) ∈ Xf := Iff.rfl
/-- Free nominal initialization at the measurement (`z 0 = zMeas`, `ρ 0 0 = 0`) satisfies
`‖zMeas - z 0‖ ≤ ρ 0 0`. -/
theorem initial_tube_of_recentered {Z : Type*} [SeminormedAddCommGroup Z]
    {zMeas : Z} {z : ℝ → Z} {ρ : ℝ → (Fin 2 → ℝ)} (hz : z 0 = zMeas) (hρ : ρ 0 0 = 0) :
    ‖zMeas - z 0‖ ≤ ρ 0 0 := by simp [hz, hρ]
/-- Free nominal initialization at the shifted previous plan (`z 0 = zPrev δ`, `ρ 0 0 = ρPrev δ 0`)
satisfies `‖zMeas - z 0‖ ≤ ρ 0 0`. -/
theorem initial_tube_of_shifted {X Z : Type*} [SeminormedAddCommGroup Z]
    (P : X → Z) {x : X} {zMeas : Z} {zPrev z : ℝ → Z} {ρPrev ρ : ℝ → (Fin 2 → ℝ)} {δ : ℝ}
    (hzMeas : zMeas = P x) (hz : z 0 = zPrev δ) (hρ : ρ 0 0 = ρPrev δ 0)
    (herr : ‖tangentialError P x (zPrev δ)‖ ≤ ρPrev δ 0) :
    ‖zMeas - z 0‖ ≤ ρ 0 0 := by simpa [hzMeas, hz, hρ, tangentialError_def] using herr
/-- Finite-horizon CoRE-MPC cost functional $\int_0^T \ell(z(\tau), u(\tau))\, \mathrm{d}\tau +
V_f(z(T))$. -/
noncomputable def coreMPCCost {Z U : Type*} (ℓ : Z → U → ℝ) (Vf : Z → ℝ) (T : ℝ)
    (z : ℝ → Z) (u : ℝ → U) : ℝ := (∫ τ in (0 : ℝ)..T, ℓ (z τ) (u τ)) + Vf (z T)
/-- Definitional unfolding of `coreMPCCost`. -/
theorem coreMPCCost_def {Z U : Type*} (ℓ : Z → U → ℝ) (Vf : Z → ℝ) (T : ℝ)
    (z : ℝ → Z) (u : ℝ → U) :
    coreMPCCost ℓ Vf T z u = (∫ τ in (0 : ℝ)..T, ℓ (z τ) (u τ)) + Vf (z T) := rfl
/-- Optimal value function $V_T(z_{\mathrm{meas}}, \sigma)$ defined as the infimum of
`coreMPCCost` over all feasible CoRE-MPC plans with interval-integrable stage cost. -/
noncomputable def coreMPCValue {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (Xf : Set (Z × (Fin 2 → ℝ))) (ℓ : Z → U → ℝ) (Vf : Z → ℝ) (T : ℝ) (zMeas : Z) (σ : ℝ) : ℝ :=
  sInf {c | ∃ z ρ u, IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u ∧
    IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T ∧ c = coreMPCCost ℓ Vf T z u}
/-- Definitional unfolding of `coreMPCValue`. -/
theorem coreMPCValue_def {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (Xf : Set (Z × (Fin 2 → ℝ))) (ℓ : Z → U → ℝ) (Vf : Z → ℝ) (T : ℝ) (zMeas : Z) (σ : ℝ) :
    coreMPCValue Φ R M b ZSet USet ρBar h cPar cPerp Xf ℓ Vf T zMeas σ =
      sInf {c | ∃ z ρ u,
        IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u ∧
        IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T ∧
        c = coreMPCCost ℓ Vf T z u} := rfl
/-- Nonnegativity of `coreMPCCost` along any feasible plan under nonnegative stage and terminal
costs. -/
theorem coreMPCCost_nonneg {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {ℓ : Z → U → ℝ} {Vf : Z → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hℓ : ∀ z ∈ ZSet, ∀ u ∈ USet, 0 ≤ ℓ z u) (hVf : ∀ χ ∈ Xf, 0 ≤ Vf χ.1)
    {zMeas : Z} {σ : ℝ} {z : ℝ → Z} {ρ : ℝ → (Fin 2 → ℝ)} {u : ℝ → U}
    (hFeas : IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u) :
    0 ≤ coreMPCCost ℓ Vf T z u :=
  add_nonneg (intervalIntegral.integral_nonneg hT fun τ hτ ↦
    hℓ _ (hFeas.2.2.2.2.1 τ hτ).1 _ (hFeas.2.2.2.2.1 τ hτ).2.1) (hVf _ hFeas.2.2.2.2.2)
/-- Nonnegativity of the optimal value function $V_T(z_{\mathrm{meas}}, \sigma)$ under nonnegative
stage and terminal costs. -/
theorem coreMPCValue_nonneg {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {ℓ : Z → U → ℝ} {Vf : Z → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hℓ : ∀ z ∈ ZSet, ∀ u ∈ USet, 0 ≤ ℓ z u) (hVf : ∀ χ ∈ Xf, 0 ≤ Vf χ.1) (zMeas : Z) (σ : ℝ) :
    0 ≤ coreMPCValue Φ R M b ZSet USet ρBar h cPar cPerp Xf ℓ Vf T zMeas σ := by
  rw [coreMPCValue_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, hF, _, hc⟩ ↦ hc ▸ coreMPCCost_nonneg hT hℓ hVf hF
/-- Under nonnegative stage and terminal costs, the feasible cost set is bounded below by $0$ and
$V_T(z_{\mathrm{meas}}, \sigma) \le J_T(z, u)$ for every feasible integrable plan $(z, \rho, u)$. -/
theorem coreMPCValue_le_cost {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {ℓ : Z → U → ℝ} {Vf : Z → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hℓ : ∀ z ∈ ZSet, ∀ u ∈ USet, 0 ≤ ℓ z u) (hVf : ∀ χ ∈ Xf, 0 ≤ Vf χ.1)
    {zMeas : Z} {σ : ℝ} {z : ℝ → Z} {ρ : ℝ → (Fin 2 → ℝ)} {u : ℝ → U}
    (hFeas : IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u)
    (hInt : IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T) :
    coreMPCValue Φ R M b ZSet USet ρBar h cPar cPerp Xf ℓ Vf T zMeas σ ≤
      coreMPCCost ℓ Vf T z u :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hF, _, hc⟩ ↦ hc ▸ coreMPCCost_nonneg hT hℓ hVf hF⟩
    ⟨z, ρ, u, hFeas, hInt, rfl⟩
/-- A plan $(z^\star, \rho^\star, u^\star)$ is an **optimal CoRE-MPC plan** at
$(z_{\mathrm{meas}}, \sigma)$ if it is feasible with interval-integrable stage cost and achieves
minimal cost among all feasible plans with interval-integrable stage cost. -/
def IsOptimalCoREPlan {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (Xf : Set (Z × (Fin 2 → ℝ))) (ℓ : Z → U → ℝ) (Vf : Z → ℝ) (T : ℝ) (zMeas : Z) (σ : ℝ)
    (z : ℝ → Z) (ρ : ℝ → (Fin 2 → ℝ)) (u : ℝ → U) : Prop :=
  IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u ∧
    IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T ∧
    ∀ z' ρ' u', IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z' ρ' u' →
      IntervalIntegrable (fun τ ↦ ℓ (z' τ) (u' τ)) volume 0 T →
      coreMPCCost ℓ Vf T z u ≤ coreMPCCost ℓ Vf T z' u'
/-- Definitional unfolding of `IsOptimalCoREPlan`. -/
theorem isOptimalCoREPlan_def {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ) (b : Z → U → (Fin 2 → ℝ))
    (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (Xf : Set (Z × (Fin 2 → ℝ))) (ℓ : Z → U → ℝ) (Vf : Z → ℝ) (T : ℝ) (zMeas : Z) (σ : ℝ)
    (z : ℝ → Z) (ρ : ℝ → (Fin 2 → ℝ)) (u : ℝ → U) :
    IsOptimalCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf ℓ Vf T zMeas σ z ρ u =
      (IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u ∧
        IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T ∧
        ∀ z' ρ' u', IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z' ρ' u' →
          IntervalIntegrable (fun τ ↦ ℓ (z' τ) (u' τ)) volume 0 T →
          coreMPCCost ℓ Vf T z u ≤ coreMPCCost ℓ Vf T z' u') := rfl
@[simp, grind =] theorem isOptimalCoREPlan_iff {X Z U J : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ}
    {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ} {Xf : Set (Z × (Fin 2 → ℝ))}
    {ℓ : Z → U → ℝ} {Vf : Z → ℝ} {T : ℝ} {zMeas : Z} {σ : ℝ}
    {z : ℝ → Z} {ρ : ℝ → (Fin 2 → ℝ)} {u : ℝ → U} :
    IsOptimalCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf ℓ Vf T zMeas σ z ρ u ↔
      IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u ∧
        IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T ∧
        ∀ z' ρ' u', IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z' ρ' u' →
          IntervalIntegrable (fun τ ↦ ℓ (z' τ) (u' τ)) volume 0 T →
          coreMPCCost ℓ Vf T z u ≤ coreMPCCost ℓ Vf T z' u' := Iff.rfl
/-- Any optimal plan $(z^\star, \rho^\star, u^\star)$ attains the optimal value function
$V_T(z_{\mathrm{meas}}, \sigma) = J_T(z^\star, u^\star)$. -/
theorem IsOptimalCoREPlan.coreMPCValue_eq {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {ℓ : Z → U → ℝ} {Vf : Z → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hℓ : ∀ z ∈ ZSet, ∀ u ∈ USet, 0 ≤ ℓ z u) (hVf : ∀ χ ∈ Xf, 0 ≤ Vf χ.1)
    {zMeas : Z} {σ : ℝ} {z : ℝ → Z} {ρ : ℝ → (Fin 2 → ℝ)} {u : ℝ → U}
    (hOpt : IsOptimalCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf ℓ Vf T zMeas σ z ρ u) :
    coreMPCValue Φ R M b ZSet USet ρBar h cPar cPerp Xf ℓ Vf T zMeas σ =
      coreMPCCost ℓ Vf T z u :=
  le_antisymm (coreMPCValue_le_cost hT hℓ hVf hOpt.1 hOpt.2.1)
    (le_csInf ⟨_, z, ρ, u, hOpt.1, hOpt.2.1, rfl⟩
      fun _ ⟨z', ρ', u', hF, hInt', hc⟩ ↦ hc ▸ hOpt.2.2 z' ρ' u' hF hInt')
end CoREMPCOptimalControl

/-! ### 3. Assumption 4 and Hurwitz Terminal Radius Box -/
section TerminalIngredients
/-- **Terminal ingredients** (Assumption 4 `\label{ass:core_terminal}`): closed terminal set
$\mathcal{X}_f \subseteq \mathcal{Z} \times [0, \bar{\rho})$ and continuous terminal control law
$\kappa_f : \mathcal{X}_f \to \mathcal{U}$ satisfying tightened state constraints and `[0, ∞)`
positive invariance under the augmented dynamics $\dot{\chi} = f_{\mathrm{C}}(\chi,
\kappa_f(\chi))$. -/
def SatisfiesTerminalIngredients {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace U] (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ)
    (cPar cPerp : J → Z → ℝ) (Xf : Set (Z × (Fin 2 → ℝ)))
    (κf : Z × (Fin 2 → ℝ) → U) : Prop :=
  IsClosed Xf ∧ (∀ χ ∈ Xf, χ.1 ∈ ZSet ∧ ∀ i, 0 ≤ χ.2 i ∧ χ.2 i < ρBar i) ∧
    (ContinuousOn κf Xf ∧ ∀ χ ∈ Xf, κf χ ∈ USet) ∧
    (∀ χ ∈ Xf, ∀ j, tightenedConstraint Φ h cPar cPerp j χ.1 χ.2 ≤ 0) ∧
    (∀ χ₀ ∈ Xf, ∃ zTerm ρTerm, (zTerm 0, ρTerm 0) = χ₀ ∧
      (∀ t₁ ≥ 0,
        IsROMTrajectory R (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ zTerm ∧
        IsComparisonTrajectory M b zTerm (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ ρTerm) ∧
      ∀ τ ≥ 0, (zTerm τ, ρTerm τ) ∈ Xf)
/-- Definitional unfolding of `SatisfiesTerminalIngredients`. -/
theorem satisfiesTerminalIngredients_def {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace U] (Φ : Z → X) (R : Z → U → Z) (M : Z → U → Matrix (Fin 2) (Fin 2) ℝ)
    (b : Z → U → (Fin 2 → ℝ)) (ZSet : Set Z) (USet : Set U) (ρBar : Fin 2 → ℝ) (h : J → X → ℝ)
    (cPar cPerp : J → Z → ℝ) (Xf : Set (Z × (Fin 2 → ℝ)))
    (κf : Z × (Fin 2 → ℝ) → U) :
    SatisfiesTerminalIngredients Φ R M b ZSet USet ρBar h cPar cPerp Xf κf =
      (IsClosed Xf ∧ (∀ χ ∈ Xf, χ.1 ∈ ZSet ∧ ∀ i, 0 ≤ χ.2 i ∧ χ.2 i < ρBar i) ∧
        (ContinuousOn κf Xf ∧ ∀ χ ∈ Xf, κf χ ∈ USet) ∧
        (∀ χ ∈ Xf, ∀ j, tightenedConstraint Φ h cPar cPerp j χ.1 χ.2 ≤ 0) ∧
        (∀ χ₀ ∈ Xf, ∃ zTerm ρTerm, (zTerm 0, ρTerm 0) = χ₀ ∧
          (∀ t₁ ≥ 0,
            IsROMTrajectory R (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ zTerm ∧
            IsComparisonTrajectory M b zTerm (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ ρTerm) ∧
          ∀ τ ≥ 0, (zTerm τ, ρTerm τ) ∈ Xf)) := rfl
@[simp, grind =] theorem satisfiesTerminalIngredients_iff {X Z U J : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace U] {Φ : Z → X} {R : Z → U → Z}
    {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)} {ZSet : Set Z} {USet : Set U}
    {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {κf : Z × (Fin 2 → ℝ) → U} :
    SatisfiesTerminalIngredients Φ R M b ZSet USet ρBar h cPar cPerp Xf κf ↔
      IsClosed Xf ∧ (∀ χ ∈ Xf, χ.1 ∈ ZSet ∧ ∀ i, 0 ≤ χ.2 i ∧ χ.2 i < ρBar i) ∧
        (ContinuousOn κf Xf ∧ ∀ χ ∈ Xf, κf χ ∈ USet) ∧
        (∀ χ ∈ Xf, ∀ j, tightenedConstraint Φ h cPar cPerp j χ.1 χ.2 ≤ 0) ∧
        (∀ χ₀ ∈ Xf, ∃ zTerm ρTerm, (zTerm 0, ρTerm 0) = χ₀ ∧
          (∀ t₁ ≥ 0,
            IsROMTrajectory R (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ zTerm ∧
            IsComparisonTrajectory M b zTerm (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ ρTerm) ∧
          ∀ τ ≥ 0, (zTerm τ, ρTerm τ) ∈ Xf) := Iff.rfl

/-- Extraction of a finite-horizon `[0, δ]` terminal trajectory from
`SatisfiesTerminalIngredients`. -/
theorem SatisfiesTerminalIngredients.exists_trajectory_on_Icc {X Z U J : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace U] {Φ : Z → X} {R : Z → U → Z}
    {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)} {ZSet : Set Z} {USet : Set U}
    {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {κf : Z × (Fin 2 → ℝ) → U}
    (hTerm : SatisfiesTerminalIngredients Φ R M b ZSet USet ρBar h cPar cPerp Xf κf)
    {χ₀ : Z × (Fin 2 → ℝ)} (hχ₀ : χ₀ ∈ Xf) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ zTerm ρTerm, (zTerm 0, ρTerm 0) = χ₀ ∧
      IsROMTrajectory R (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 δ zTerm ∧
      IsComparisonTrajectory M b zTerm (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 δ ρTerm ∧
      ∀ τ ∈ Icc 0 δ, (zTerm τ, ρTerm τ) ∈ Xf := by
  obtain ⟨zTerm, ρTerm, h0, hTraj, hInv⟩ := hTerm.2.2.2.2 χ₀ hχ₀
  exact ⟨zTerm, ρTerm, h0, (hTraj δ hδ).1, (hTraj δ hδ).2, fun τ hτ ↦ hInv τ hτ.1⟩

/-- **Positive invariance of the terminal radius box $[0, \rho_{\mathrm{f}}]$ under a constant
Hurwitz bound**: if $M(z, u) \le \bar{M}$ and $0 \le b(z, u) \le \bar{b}$ where
$\bar{M}\rho_{\mathrm{f}} + \bar{b} \le 0$ and $\rho_{\mathrm{f}} < \bar{\rho}$, then
$[0, \rho_{\mathrm{f}}]$ is positively invariant on $[0, \delta]$ and maintains $0 \le \rho(\tau) <
\bar{\rho}$. -/
theorem terminalRadiusBox_invariant_of_hurwitz {Z U : Type*}
    {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar ρf ρBar : Fin 2 → ℝ}
    {z : ℝ → Z} {u : ℝ → U} {δ K : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hK : 0 ≤ K) (hρ : IsComparisonTrajectory M b z u 0 δ ρ)
    (hM_metz : ∀ τ ∈ Ico 0 δ, (M (z τ) (u τ)).IsMetzler)
    (hM_bdd : ∀ τ ∈ Ico 0 δ, ∀ i j, |M (z τ) (u τ) i j| ≤ K)
    (hM_le : ∀ τ ∈ Ico 0 δ, ∀ i j, M (z τ) (u τ) i j ≤ MBar i j)
    (hb_nonneg : ∀ τ ∈ Ico 0 δ, 0 ≤ b (z τ) (u τ)) (hb_le : ∀ τ ∈ Ico 0 δ, b (z τ) (u τ) ≤ bBar)
    (hinv : MBar *ᵥ ρf + bBar ≤ 0) (hbar : ∀ i, ρf i < ρBar i)
    (hinit_nonneg : 0 ≤ ρ 0) (hinit_le : ρ 0 ≤ ρf) :
    ∀ τ ∈ Icc 0 δ, (0 ≤ ρ τ ∧ ρ τ ≤ ρf) ∧ ∀ i, 0 ≤ ρ τ i ∧ ρ τ i < ρBar i := by
  have hbox := ODE.metzler_box_invariant_of_le
    (M := fun τ ↦ M (z τ) (u τ)) (bVec := fun τ ↦ b (z τ) (u τ))
    (ρ' := fun τ ↦ comparisonRHS M b (z τ) (u τ) (ρ τ)) hK hρ.continuousOn
    (fun _ hτ i ↦ hρ.hasDerivWithinAt hτ i) hM_metz hM_bdd hM_le hb_nonneg hb_le
    (fun _ _ ↦ rfl) hinv hinit_nonneg hinit_le
  exact fun τ hτ ↦ ⟨hbox τ hτ, fun i ↦ ⟨(hbox τ hτ).1 i, ((hbox τ hτ).2 i).trans_lt (hbar i)⟩⟩

/-- **Hurwitz product terminal set construction** (lines 393--398): pairing a closed
forward-invariant reduced terminal set $\mathcal{Z}_f \subseteq \mathcal{Z}$ with the radius box
$[0, \rho_{\mathrm{f}}]$ under a constant Hurwitz bound $\bar{M}\rho_{\mathrm{f}} + \bar{b} \le
0$, $\rho_{\mathrm{f}} < \bar{\rho}$ satisfies `SatisfiesTerminalIngredients` on
$\mathcal{X}_f := \mathcal{Z}_f \times [0, \rho_{\mathrm{f}}]$. -/
theorem satisfiesTerminalIngredients_prod_of_hurwitz {X Z U J : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace U]
    {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ}
    {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Zf : Set Z} {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar ρf : Fin 2 → ℝ}
    {κf : Z × (Fin 2 → ℝ) → U} {K : ℝ} (hK : 0 ≤ K)
    (hZf_closed : IsClosed Zf) (hZf_sub : Zf ⊆ ZSet) (hρf_bar : ∀ i, ρf i < ρBar i)
    (hκ_cont : ContinuousOn κf (Zf ×ˢ {ρ : Fin 2 → ℝ | 0 ≤ ρ ∧ ρ ≤ ρf}))
    (hκ_mem : ∀ z ∈ Zf, ∀ ρ, κf (z, ρ) ∈ USet)
    (hTight : ∀ χ ∈ Zf ×ˢ {ρ : Fin 2 → ℝ | 0 ≤ ρ ∧ ρ ≤ ρf},
      ∀ j, tightenedConstraint Φ h cPar cPerp j χ.1 χ.2 ≤ 0)
    (hM_metz : ∀ z ∈ Zf, ∀ u ∈ USet, (M z u).IsMetzler)
    (hM_bdd : ∀ z ∈ Zf, ∀ u ∈ USet, ∀ i j, |M z u i j| ≤ K)
    (hM_le : ∀ z ∈ Zf, ∀ u ∈ USet, ∀ i j, M z u i j ≤ MBar i j)
    (hb_nn : ∀ z ∈ Zf, ∀ u ∈ USet, 0 ≤ b z u)
    (hb_le : ∀ z ∈ Zf, ∀ u ∈ USet, b z u ≤ bBar)
    (hinv : MBar *ᵥ ρf + bBar ≤ 0)
    (hTraj : ∀ χ₀ ∈ Zf ×ˢ {ρ : Fin 2 → ℝ | 0 ≤ ρ ∧ ρ ≤ ρf},
      ∃ zTerm ρTerm, (zTerm 0, ρTerm 0) = χ₀ ∧
        (∀ t₁ ≥ 0,
          IsROMTrajectory R (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ zTerm ∧
          IsComparisonTrajectory M b zTerm (fun τ ↦ κf (zTerm τ, ρTerm τ)) 0 t₁ ρTerm) ∧
        ∀ τ ≥ 0, zTerm τ ∈ Zf) :
    SatisfiesTerminalIngredients Φ R M b ZSet USet ρBar h cPar cPerp
      (Zf ×ˢ {ρ : Fin 2 → ℝ | 0 ≤ ρ ∧ ρ ≤ ρf}) κf := by
  let Rf : Set (Fin 2 → ℝ) := {ρ : Fin 2 → ℝ | 0 ≤ ρ ∧ ρ ≤ ρf}
  have hRf_closed : IsClosed Rf := by
    rw [show Rf = (⋂ i : Fin 2, {ρ : Fin 2 → ℝ | (0 : ℝ) ≤ ρ i}) ∩
        ⋂ i : Fin 2, {ρ : Fin 2 → ℝ | ρ i ≤ ρf i} by
      ext ρ; simp [Rf, Pi.le_def]]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const)
  refine ⟨hZf_closed.prod hRf_closed,
    fun χ hχ ↦ ⟨hZf_sub hχ.1, fun i ↦ ⟨hχ.2.1 i, (hχ.2.2 i).trans_lt (hρf_bar i)⟩⟩,
    ⟨hκ_cont, fun χ hχ ↦ hκ_mem χ.1 hχ.1 χ.2⟩, hTight, fun χ₀ hχ₀ ↦ ?_⟩
  obtain ⟨zTerm, ρTerm, h0, hSol, hzInv⟩ := hTraj χ₀ hχ₀
  refine ⟨zTerm, ρTerm, h0, hSol, fun τ hτ ↦ ⟨hzInv τ hτ, ?_⟩⟩
  have hρ₀ : ρTerm 0 = χ₀.2 := Prod.ext_iff.mp h0 |>.2
  have hBox := terminalRadiusBox_invariant_of_hurwitz hK (hSol τ hτ).2
    (fun s hs ↦ hM_metz _ (hzInv s hs.1) _ (hκ_mem _ (hzInv s hs.1) _))
    (fun s hs ↦ hM_bdd _ (hzInv s hs.1) _ (hκ_mem _ (hzInv s hs.1) _))
    (fun s hs ↦ hM_le _ (hzInv s hs.1) _ (hκ_mem _ (hzInv s hs.1) _))
    (fun s hs ↦ hb_nn _ (hzInv s hs.1) _ (hκ_mem _ (hzInv s hs.1) _))
    (fun s hs ↦ hb_le _ (hzInv s hs.1) _ (hκ_mem _ (hzInv s hs.1) _))
    hinv hρf_bar (hρ₀ ▸ hχ₀.2.1) (hρ₀ ▸ hχ₀.2.2) τ ⟨hτ, le_rfl⟩
  exact hBox.1
end TerminalIngredients

/-! ### 4. Theorem 5 — Single-Step Safety, Shifted Plan, Closed Loop -/
section ClosedLoopGuarantees
variable {X Z U J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
private lemma isFOMTrajectory_timeShift {F : X → U → X} {u : ℝ → U} {d : ℝ → X} {dBar tk δ : ℝ}
    {x : ℝ → X} (hx : IsFOMTrajectory F (fun t ↦ u (t - tk)) d dBar tk (tk + δ) x) :
    IsFOMTrajectory F u (fun τ ↦ d (tk + τ)) dBar 0 δ (fun τ ↦ x (tk + τ)) := by
  have hmap : MapsTo (fun τ ↦ tk + τ) (Icc 0 δ) (Icc tk (tk + δ)) :=
    fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmap,
    fun τ hτ ↦ ?_, fun τ hτ ↦ hx.norm_disturbance_le (hmap hτ)⟩
  have hderiv := hx.hasDerivWithinAt (t := tk + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [add_sub_cancel_left] at hderiv
  have hshift : HasDerivWithinAt (fun s ↦ tk + s) 1 (Ici τ) τ := by
    simpa using (hasDerivWithinAt_id τ (Ici τ)).const_add tk
  exact (hderiv.scomp τ hshift (fun _ (hs : τ ≤ _) ↦ add_le_add_right hs tk)).congr_deriv
    (one_smul ℝ _)
/-- **Single-step CoRE-MPC guarantee**: if $(z, \rho, u)$ is a feasible CoRE-MPC plan at step $k$
and $x$ solves the FOM on $[t_k, t_k + \delta]$ under $t \mapsto u(t - t_k)$ and $\|d(t)\| \le
\bar{d}$, then on $[0, \delta]$ the errors remain inside $\mathcal{E}_{\rho(\tau)}$, the FOM
constraints hold, and at $\tau = \delta$ the next initial-tube bounds hold with $\sigma_{k+1} =
\rho_1(\delta)$. -/
theorem core_mpc_step_guarantee {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z}
    (hPΦ : IsLeftInverseLifting P Φ) {ZSet : Set Z} {USet : Set U} {dBar T δ tk σk : ℝ}
    {ρBar : Fin 2 → ℝ} {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ} {Xf : Set (Z × (Fin 2 → ℝ))}
    (hBounds : SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
      μPar γParPerp γPerpPar μPerp bPar bPerp)
    (hTight : SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp)
    {x : ℝ → X} {z : ℝ → Z} {ρ : ℝ → (Fin 2 → ℝ)} {u : ℝ → U} {d : ℝ → X}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T)
    (hFeas : IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf T (P (x tk)) σk z ρ u)
    (hσ : ‖transverseError P Φ (x tk)‖ ≤ σk)
    (hx : IsFOMTrajectory F (fun t ↦ u (t - tk)) d dBar tk (tk + δ) x)
    (hΦ_diff : ∀ τ ∈ Icc 0 δ, DifferentiableAt ℝ Φ (P (x (tk + τ))))
    (hM_bdd : ∃ K ≥ 0, ∀ τ ∈ Ico 0 δ, ∀ i j,
      rateMatrix μPar γParPerp γPerpPar μPerp (z τ) (u τ) i j ≤ K) :
    (∀ τ ∈ Icc 0 δ, errorNormVec P Φ (x (tk + τ)) (z τ) ≤ ρ τ ∧
      (tangentialError P (x (tk + τ)) (z τ), transverseError P Φ (x (tk + τ))) ∈ errorSet P (ρ τ) ∧
      SatisfiesFOMConstraints USet h (x (tk + τ)) (u τ)) ∧
    ‖P (x (tk + δ)) - z δ‖ ≤ ρ δ 0 ∧ ‖transverseError P Φ (x (tk + δ))‖ ≤ ρ δ 1 := by
  obtain ⟨hz, hρ, ⟨hinit0, hinit1⟩, htight_plan, hdom, _⟩ := hFeas
  have hinit : errorNormVec P Φ (x (tk + 0)) (z 0) ≤ ρ 0 := fun i ↦ by
    fin_cases i
    · simpa [tangentialError_def] using hinit0
    · simpa [hinit1] using hσ
  have hsub : Icc 0 δ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hδT
  have herr : ∀ τ ∈ Icc 0 δ, errorNormVec P Φ (x (tk + τ)) (z τ) ≤ ρ τ :=
    core_certificate hPΦ hBounds (hz.mono le_rfl hδT) (isFOMTrajectory_timeShift hx) hΦ_diff
      (fun τ hτ ↦ ⟨(hdom τ (hsub (Ico_subset_Icc_self hτ))).1,
        (hdom τ (hsub (Ico_subset_Icc_self hτ))).2.1⟩)
      hM_bdd (hρ.mono le_rfl hδT) hinit (fun τ hτ i ↦ ((hdom τ (hsub hτ)).2.2 i).2)
  have hmain : ∀ τ ∈ Icc 0 δ, errorNormVec P Φ (x (tk + τ)) (z τ) ≤ ρ τ ∧
      (tangentialError P (x (tk + τ)) (z τ), transverseError P Φ (x (tk + τ))) ∈ errorSet P (ρ τ) ∧
      SatisfiesFOMConstraints USet h (x (tk + τ)) (u τ) := fun τ hτ ↦
    have hle := herr τ hτ; have hmem := errors_mem_errorSet_of_le hPΦ hle; have hτT := hsub hτ
    ⟨hle, hmem, (hdom τ hτT).2.1,
      satisfiesStateConstraints_of_tightenedConstraint_nonpos hTight (hdom τ hτT).1
        (fun i ↦ ((hdom τ hτT).2.2 i).2.le) hmem (htight_plan τ hτT)⟩
  exact ⟨hmain, (hmain δ ⟨hδ0, le_rfl⟩).1 0, (hmain δ ⟨hδ0, le_rfl⟩).1 1⟩
/-- Shifted-and-appended state/radius trajectory on $[0, T]$ connecting $f(\tau + \delta)$ on
$[0, T - \delta]$ with $f_{\mathrm{term}}(\tau - (T - \delta))$ on $(T - \delta, T]$. -/
noncomputable def shiftAndAppendState {α : Type*} (T δ : ℝ) (f fTerm : ℝ → α) (τ : ℝ) : α :=
  if τ ≤ T - δ then f (τ + δ) else fTerm (τ - (T - δ))
/-- Definitional unfolding of `shiftAndAppendState`. -/
theorem shiftAndAppendState_def {α : Type*} (T δ : ℝ) (f fTerm : ℝ → α) (τ : ℝ) :
    shiftAndAppendState T δ f fTerm τ =
      if τ ≤ T - δ then f (τ + δ) else fTerm (τ - (T - δ)) := rfl
theorem shiftAndAppendState_of_le {α : Type*} {T δ : ℝ} (f fTerm : ℝ → α) {τ : ℝ}
    (hτ : τ ≤ T - δ) : shiftAndAppendState T δ f fTerm τ = f (τ + δ) := by
  simp [shiftAndAppendState, hτ]
theorem shiftAndAppendState_of_gt {α : Type*} {T δ : ℝ} (f fTerm : ℝ → α) {τ : ℝ}
    (hτ : T - δ < τ) : shiftAndAppendState T δ f fTerm τ = fTerm (τ - (T - δ)) := by
  simp [shiftAndAppendState, hτ.not_ge]
theorem shiftAndAppendState_of_ge {α : Type*} {T δ : ℝ} {f fTerm : ℝ → α}
    (hjoin : fTerm 0 = f T) {τ : ℝ} (hτ : T - δ ≤ τ) :
    shiftAndAppendState T δ f fTerm τ = fTerm (τ - (T - δ)) := by
  by_cases hle : τ ≤ T - δ
  · obtain rfl := le_antisymm hle hτ; simp [shiftAndAppendState, hjoin]
  · simp [shiftAndAppendState, hle]
/-- Shifted-and-appended control input on $[0, T]$ applying $u(\tau + \delta)$ on $[0, T - \delta)$
and $u_{\mathrm{term}}(\tau - (T - \delta))$ on $[T - \delta, T]$. -/
noncomputable def shiftAndAppendInput {U : Type*} (T δ : ℝ) (u uTerm : ℝ → U) (τ : ℝ) : U :=
  if τ < T - δ then u (τ + δ) else uTerm (τ - (T - δ))
/-- Definitional unfolding of `shiftAndAppendInput`. -/
theorem shiftAndAppendInput_def {U : Type*} (T δ : ℝ) (u uTerm : ℝ → U) (τ : ℝ) :
    shiftAndAppendInput T δ u uTerm τ =
      if τ < T - δ then u (τ + δ) else uTerm (τ - (T - δ)) := rfl
theorem shiftAndAppendInput_of_lt {U : Type*} {T δ : ℝ} (u uTerm : ℝ → U) {τ : ℝ}
    (hτ : τ < T - δ) : shiftAndAppendInput T δ u uTerm τ = u (τ + δ) := by
  simp [shiftAndAppendInput, hτ]
theorem shiftAndAppendInput_of_ge {U : Type*} {T δ : ℝ} (u uTerm : ℝ → U) {τ : ℝ}
    (hτ : T - δ ≤ τ) : shiftAndAppendInput T δ u uTerm τ = uTerm (τ - (T - δ)) := by
  simp [shiftAndAppendInput, hτ.not_gt]
private lemma continuousOn_shiftAndAppendState {E : Type*} [TopologicalSpace E] {T δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) {f fTerm : ℝ → E} (hf : ContinuousOn f (Icc 0 T))
    (hfTerm : ContinuousOn fTerm (Icc 0 δ)) (hjoin : fTerm 0 = f T) :
    ContinuousOn (shiftAndAppendState T δ f fTerm) (Icc 0 T) := by
  have h1 : ContinuousOn (shiftAndAppendState T δ f fTerm) (Icc 0 (T - δ)) :=
    (hf.comp (continuous_id.add (continuous_const (y := δ))).continuousOn
      (fun _ hτ ↦ ⟨by dsimp; linarith [hτ.1], by dsimp; linarith [hτ.2]⟩)).congr
      (fun _ hτ ↦ shiftAndAppendState_of_le f fTerm hτ.2)
  have h2 : ContinuousOn (shiftAndAppendState T δ f fTerm) (Icc (T - δ) T) :=
    (hfTerm.comp (continuous_id.sub (continuous_const (y := T - δ))).continuousOn
      (fun _ hτ ↦ ⟨by dsimp; linarith [hτ.1], by dsimp; linarith [hτ.2]⟩)).congr
      (fun _ hτ ↦ shiftAndAppendState_of_ge hjoin hτ.1)
  rw [← Icc_union_Icc_eq_Icc (by linarith : (0 : ℝ) ≤ T - δ) (by linarith : T - δ ≤ T)]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
private lemma hasDerivWithinAt_shiftAndAppendState {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T δ : ℝ} (hδ0 : 0 ≤ δ) {f fTerm f' fTerm' : ℝ → E}
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici t) t)
    (hfTerm : ∀ s ∈ Ico 0 δ, HasDerivWithinAt fTerm (fTerm' s) (Ici s) s)
    (hjoin : fTerm 0 = f T) {τ : ℝ} (hτ : τ ∈ Ico 0 T) :
    HasDerivWithinAt (shiftAndAppendState T δ f fTerm)
      (if τ < T - δ then f' (τ + δ) else fTerm' (τ - (T - δ))) (Ici τ) τ := by
  by_cases hlt : τ < T - δ
  · simp only [hlt, ↓reduceIte]
    have hshift : HasDerivWithinAt (fun s ↦ s + δ) 1 (Ici τ) τ := by
      simpa using (hasDerivWithinAt_id τ (Ici τ)).add_const δ
    have hcomp : HasDerivWithinAt (fun s ↦ f (s + δ)) (f' (τ + δ)) (Ici τ) τ :=
      ((hf (τ + δ) ⟨by linarith [hτ.1], by linarith⟩).scomp τ hshift
        (fun _ (hs : τ ≤ _) ↦ add_le_add_left hs δ)).congr_deriv (one_smul ℝ _)
    refine hcomp.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
    exact shiftAndAppendState_of_le f fTerm (le_of_lt hs)
  · simp only [hlt, ↓reduceIte]; have hge : T - δ ≤ τ := not_lt.mp hlt
    have hshift : HasDerivWithinAt (fun s ↦ s - (T - δ)) 1 (Ici τ) τ := by
      simpa using (hasDerivWithinAt_id τ (Ici τ)).sub_const (T - δ)
    have hcomp : HasDerivWithinAt (fun s ↦ fTerm (s - (T - δ)))
        (fTerm' (τ - (T - δ))) (Ici τ) τ :=
      ((hfTerm (τ - (T - δ)) ⟨by linarith, by linarith [hτ.2]⟩).scomp τ hshift
        (fun _ (hs : τ ≤ _) ↦ sub_le_sub_right hs (T - δ))).congr_deriv (one_smul ℝ _)
    exact hcomp.congr (fun _ (hs : τ ≤ _) ↦ shiftAndAppendState_of_ge hjoin (hge.trans hs))
      (shiftAndAppendState_of_ge hjoin hge)
omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [InnerProductSpace ℝ Z] in
/-- **Recursive feasibility of the shifted-and-appended candidate plan**: under
`SatisfiesTerminalIngredients`, appending a terminal trajectory $(z_{\mathrm{term}},
\rho_{\mathrm{term}})$ under $\kappa_f$ on $[T - \delta, T]$ produces a feasible CoRE-MPC plan at
$(z_{\mathrm{meas}}', \sigma')$. -/
theorem core_mpc_shift_and_append_feasible [NormedSpace ℝ Z] [TopologicalSpace U]
    {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {κf : Z × (Fin 2 → ℝ) → U} {T δ : ℝ} (hδ0 : 0 < δ) (hδT : δ ≤ T)
    (hTerm : SatisfiesTerminalIngredients Φ R M b ZSet USet ρBar h cPar cPerp Xf κf)
    {zMeas zMeas' : Z} {σ σ' : ℝ} {z zTerm : ℝ → Z} {ρ ρTerm : ℝ → (Fin 2 → ℝ)} {u : ℝ → U}
    (hFeas : IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas σ z ρ u)
    (hzTerm0 : (zTerm 0, ρTerm 0) = (z T, ρ T))
    (hzTerm : IsROMTrajectory R (fun s ↦ κf (zTerm s, ρTerm s)) 0 δ zTerm)
    (hρTerm : IsComparisonTrajectory M b zTerm (fun s ↦ κf (zTerm s, ρTerm s)) 0 δ ρTerm)
    (hXfTerm : ∀ s ∈ Icc 0 δ, (zTerm s, ρTerm s) ∈ Xf)
    (hzMeas' : ‖zMeas' - z δ‖ ≤ ρ δ 0) (hσ' : σ' = ρ δ 1) :
    IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T zMeas' σ'
      (shiftAndAppendState T δ z zTerm) (shiftAndAppendState T δ ρ ρTerm)
      (shiftAndAppendInput T δ u (fun s ↦ κf (zTerm s, ρTerm s))) := by
  obtain ⟨hz, hρ, _, htight, hdom, _⟩ := hFeas
  have hz0 : zTerm 0 = z T := Prod.ext_iff.mp hzTerm0 |>.1
  have hρ0 : ρTerm 0 = ρ T := Prod.ext_iff.mp hzTerm0 |>.2
  let uTerm : ℝ → U := fun s ↦ κf (zTerm s, ρTerm s)
  let zCand := shiftAndAppendState T δ z zTerm; let ρCand := shiftAndAppendState T δ ρ ρTerm
  have hρ_join : ∀ i, (fun s ↦ ρTerm s i) 0 = (fun t ↦ ρ t i) T := fun i ↦ congrFun hρ0 i
  have hρCand_eq : ∀ i τ, ρCand τ i =
      shiftAndAppendState T δ (fun t ↦ ρ t i) (fun s ↦ ρTerm s i) τ := by
    intro i τ; simp only [ρCand, shiftAndAppendState]; split_ifs <;> rfl
  refine ⟨⟨continuousOn_shiftAndAppendState hδ0.le hδT hz.continuousOn hzTerm.continuousOn hz0,
      fun τ hτ ↦ ?_⟩,
    ⟨fun i ↦ (continuousOn_shiftAndAppendState hδ0.le hδT (hρ.continuousOn i)
        (hρTerm.continuousOn i) (hρ_join i)).congr (fun τ _ ↦ hρCand_eq i τ), fun τ hτ i ↦ ?_⟩,
    ⟨by simpa [zCand, ρCand, shiftAndAppendState_of_le _ _ (sub_nonneg.mpr hδT)] using hzMeas',
      by simpa [ρCand, shiftAndAppendState_of_le _ _ (sub_nonneg.mpr hδT)] using hσ'.symm⟩,
    ?_, ?_, ?_⟩
  · refine (hasDerivWithinAt_shiftAndAppendState hδ0.le (fun t ht ↦ hz.hasDerivWithinAt ht)
      (fun s hs ↦ hzTerm.hasDerivWithinAt hs) hz0 hτ).congr_deriv ?_
    by_cases hlt : τ < T - δ
    · simp [shiftAndAppendState_of_le _ _ hlt.le, shiftAndAppendInput_of_lt _ _ hlt, hlt]
    · simp [shiftAndAppendState_of_ge hz0 (not_lt.mp hlt),
        shiftAndAppendInput_of_ge _ _ (not_lt.mp hlt), hlt]
  · have hd := hasDerivWithinAt_shiftAndAppendState hδ0.le
      (fun t ht ↦ hρ.hasDerivWithinAt ht i) (fun s hs ↦ hρTerm.hasDerivWithinAt hs i)
      (hρ_join i) hτ
    refine (hd.congr (fun s _ ↦ hρCand_eq i s) (hρCand_eq i τ)).congr_deriv ?_
    by_cases hlt : τ < T - δ
    · simp [shiftAndAppendState_of_le _ _ hlt.le, shiftAndAppendInput_of_lt _ _ hlt, hlt]
    · simp [shiftAndAppendState_of_ge hz0 (not_lt.mp hlt),
        shiftAndAppendState_of_ge hρ0 (not_lt.mp hlt),
        shiftAndAppendInput_of_ge _ _ (not_lt.mp hlt), hlt]
  · intro τ hτ j; by_cases hle : τ ≤ T - δ
    · rw [shiftAndAppendState_of_le z zTerm hle, shiftAndAppendState_of_le ρ ρTerm hle]
      exact htight (τ + δ) ⟨by linarith [hτ.1], by linarith⟩ j
    · rw [shiftAndAppendState_of_ge hz0 (le_of_not_ge hle),
        shiftAndAppendState_of_ge hρ0 (le_of_not_ge hle)]
      exact hTerm.2.2.2.1 _ (hXfTerm (τ - (T - δ))
        ⟨by linarith [le_of_not_ge hle], by linarith [hτ.2]⟩) j
  · intro τ hτ; refine ⟨?_, ?_, fun i ↦ ?_⟩
    · by_cases hle : τ ≤ T - δ
      · rw [shiftAndAppendState_of_le z zTerm hle]
        exact (hdom (τ + δ) ⟨by linarith [hτ.1], by linarith⟩).1
      · rw [shiftAndAppendState_of_ge hz0 (le_of_not_ge hle)]
        exact (hTerm.2.1 _ (hXfTerm _ ⟨by linarith [le_of_not_ge hle], by linarith [hτ.2]⟩)).1
    · by_cases hlt : τ < T - δ
      · rw [shiftAndAppendInput_of_lt u uTerm hlt]
        exact (hdom (τ + δ) ⟨by linarith [hτ.1], by linarith⟩).2.1
      · rw [shiftAndAppendInput_of_ge u uTerm (not_lt.mp hlt)]
        exact hTerm.2.2.1.2 _ (hXfTerm _ ⟨by linarith [not_lt.mp hlt], by linarith [hτ.2]⟩)
    · by_cases hle : τ ≤ T - δ
      · rw [shiftAndAppendState_of_le ρ ρTerm hle]
        exact (hdom (τ + δ) ⟨by linarith [hτ.1], by linarith⟩).2.2 i
      · rw [shiftAndAppendState_of_ge hρ0 (le_of_not_ge hle)]
        exact (hTerm.2.1 _ (hXfTerm _ ⟨by linarith [le_of_not_ge hle], by linarith [hτ.2]⟩)).2 i
  · have hgt : T - δ < T := sub_lt_self T hδ0
    rw [shiftAndAppendState_of_gt z zTerm hgt, shiftAndAppendState_of_gt ρ ρTerm hgt,
      sub_sub_cancel]
    exact hXfTerm δ ⟨hδ0.le, le_rfl⟩
/-- Sample-and-hold closed-loop control input $u(t) := u_k^\star(t - t_k)$ on $[t_k, t_{k+1})$
with sampling instants $t_k = k\delta$. -/
noncomputable def closedLoopInput {U : Type*} (δ : ℝ) (uPlan : ℕ → ℝ → U) (t : ℝ) : U :=
  uPlan ⌊t / δ⌋₊ (t - ⌊t / δ⌋₊ * δ)
/-- Definitional unfolding of `closedLoopInput`. -/
theorem closedLoopInput_def {U : Type*} (δ : ℝ) (uPlan : ℕ → ℝ → U) (t : ℝ) :
    closedLoopInput δ uPlan t = uPlan ⌊t / δ⌋₊ (t - ⌊t / δ⌋₊ * δ) := rfl
theorem closedLoopInput_apply_of_mem_Ico {U : Type*} {δ : ℝ} (hδ : 0 < δ)
    (uPlan : ℕ → ℝ → U) {k : ℕ} {t : ℝ} (ht : t ∈ Ico (k * δ) ((k + 1 : ℕ) * δ)) :
    closedLoopInput δ uPlan t = uPlan k (t - k * δ) := by
  have hfloor : ⌊t / δ⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hδ.le)]
    exact ⟨(le_div_iff₀ hδ).mpr ht.1, (div_lt_iff₀ hδ).mpr (by push_cast at ht ⊢; exact ht.2)⟩
  simp [closedLoopInput, hfloor]
/-- **CoRE-MPC closed-loop recursive feasibility and full-order safety guarantees**: under
compact $\mathcal{Z}, \mathcal{U}$ with continuous rate bounds, `SatisfiesErrorBoundsOn`,
`SatisfiesTighteningConstants`, `SatisfiesTerminalIngredients`, initial transverse bound
$\|e_\perp(0)\| \le \sigma_0$, and initial feasibility at $t_0 = 0$, the receding horizon update
$\sigma_{k+1} = \rho_{k, 1}(\delta)$ ensures recursive feasibility and $\|e_\perp(t_k)\| \le
\sigma_k$ at every sampling instant $t_k = k\delta$, and closed-loop full-order constraint
satisfaction $u(t) \in \mathcal{U}$ and $h_j(x(t)) \le 0$ for all $t \ge 0$ along any global
closed-loop FOM solution under `closedLoopInput δ uPlan`. -/
theorem core_mpc_closed_loop_guarantees [TopologicalSpace U]
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {ZSet : Set Z} {USet : Set U} {dBar T δ : ℝ} (hδ0 : 0 < δ) (hδT : δ ≤ T) {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {κf : Z × (Fin 2 → ℝ) → U}
    (hZ_compact : IsCompact ZSet) (hU_compact : IsCompact USet)
    (hμPar_cont : ContinuousOn (Function.uncurry μPar) (ZSet ×ˢ USet))
    (hγParPerp_cont : ContinuousOn (Function.uncurry γParPerp) (ZSet ×ˢ USet))
    (hγPerpPar_cont : ContinuousOn (Function.uncurry γPerpPar) (ZSet ×ˢ USet))
    (hμPerp_cont : ContinuousOn (Function.uncurry μPerp) (ZSet ×ˢ USet))
    (hBounds : SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
      μPar γParPerp γPerpPar μPerp bPar bPerp)
    (hTight : SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp)
    (hTerm : SatisfiesTerminalIngredients Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf κf)
    {x : ℝ → X} {d : ℝ → X} {σ : ℕ → ℝ}
    {zPlan : ℕ → ℝ → Z} {ρPlan : ℕ → ℝ → (Fin 2 → ℝ)} {uPlan : ℕ → ℝ → U}
    (hInit_σ : ‖transverseError P Φ (x 0)‖ ≤ σ 0)
    (hInit_feas : ∃ z ρ u,
      IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
        ZSet USet ρBar h cPar cPerp Xf T (P (x 0)) (σ 0) z ρ u)
    (hAlg_plan : ∀ k : ℕ, (∃ z ρ u,
        IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
          ZSet USet ρBar h cPar cPerp Xf T (P (x (k * δ))) (σ k) z ρ u) →
      IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
        ZSet USet ρBar h cPar cPerp Xf T (P (x (k * δ))) (σ k) (zPlan k) (ρPlan k) (uPlan k))
    (hAlg_σ : ∀ k : ℕ, σ (k + 1) = ρPlan k δ 1)
    (hx : ∀ t₁ ≥ 0, IsFOMTrajectory F (closedLoopInput δ uPlan) d dBar 0 t₁ x)
    (hΦ_diff : ∀ t ≥ 0, DifferentiableAt ℝ Φ (P (x t))) :
    (∀ k : ℕ, (∃ z ρ u,
        IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
          ZSet USet ρBar h cPar cPerp Xf T (P (x (k * δ))) (σ k) z ρ u) ∧
      ‖transverseError P Φ (x (k * δ))‖ ≤ σ k) ∧
    ∀ t ≥ 0, SatisfiesFOMConstraints USet h (x t) (closedLoopInput δ uPlan t) := by
  obtain ⟨K, hK, hKbdd⟩ := exists_rateMatrix_bound_of_isCompact hZ_compact hU_compact
    hμPar_cont hγParPerp_cont hγPerpPar_cont hμPerp_cont
  have htk_eq (k : ℕ) : (k : ℝ) * δ + δ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  have hx_step (k : ℕ) : IsFOMTrajectory F (fun t ↦ uPlan k (t - k * δ)) d dBar
      (k * δ) ((k + 1 : ℕ) * δ) x := by
    have hkx := hx (((k + 1 : ℕ) : ℝ) * δ) (by positivity)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
    refine ⟨hkx.continuousOn.mono (Icc_subset_Icc hk_nn le_rfl), fun t ht ↦ ?_,
      fun t ht ↦ hkx.norm_disturbance_le ⟨hk_nn.trans ht.1, ht.2⟩⟩
    have hderiv := hkx.hasDerivWithinAt ⟨hk_nn.trans ht.1, ht.2⟩
    rwa [closedLoopInput_apply_of_mem_Ico hδ0 uPlan ht] at hderiv
  have hstep (k : ℕ)
      (hFeas_k : IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
        (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf T (P (x (k * δ))) (σ k)
        (zPlan k) (ρPlan k) (uPlan k))
      (hσ_k : ‖transverseError P Φ (x (k * δ))‖ ≤ σ k) :=
    core_mpc_step_guarantee hPΦ hBounds hTight hδ0.le hδT hFeas_k hσ_k
      (by rw [htk_eq k]; exact hx_step k)
      (fun τ hτ ↦ hΦ_diff _ (by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg k) hδ0.le]))
      ⟨K, hK, fun τ hτ ↦ hKbdd _
        (hFeas_k.2.2.2.2.1 τ (Icc_subset_Icc le_rfl hδT (Ico_subset_Icc_self hτ))).1 _
        (hFeas_k.2.2.2.2.1 τ (Icc_subset_Icc le_rfl hδT (Ico_subset_Icc_self hτ))).2.1⟩
  have hrec : ∀ k : ℕ, (∃ z ρ u,
        IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
          ZSet USet ρBar h cPar cPerp Xf T (P (x (k * δ))) (σ k) z ρ u) ∧
      ‖transverseError P Φ (x (k * δ))‖ ≤ σ k := by
    intro k; induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact ⟨hInit_feas, hInit_σ⟩
    | succ k ih =>
      have hFeas_k := hAlg_plan k ih.1; have hs := hstep k hFeas_k ih.2; rw [htk_eq k] at hs
      obtain ⟨zTerm, ρTerm, hzTerm0, hzTerm, hρTerm, hXfTerm⟩ :=
        hTerm.exists_trajectory_on_Icc hFeas_k.2.2.2.2.2 hδ0.le
      have hCand := core_mpc_shift_and_append_feasible hδ0 hδT hTerm hFeas_k
        hzTerm0 hzTerm hρTerm hXfTerm hs.2.1 (hAlg_σ k)
      rw [← hAlg_σ k] at hs; exact ⟨⟨_, _, _, hCand⟩, hs.2.2⟩
  refine ⟨hrec, fun t ht ↦ ?_⟩
  let k : ℕ := ⌊t / δ⌋₊
  have hk_le : (k : ℝ) * δ ≤ t := (le_div_iff₀ hδ0).mp (Nat.floor_le (div_nonneg ht hδ0.le))
  have ht_lt : t < ((k + 1 : ℕ) : ℝ) * δ := by
    have hlt := Nat.lt_floor_add_one (t / δ); push_cast; exact (div_lt_iff₀ hδ0).mp hlt
  have hcon := ((hstep k (hAlg_plan k (hrec k).1) (hrec k).2).1 (t - k * δ)
    ⟨by linarith, by linarith [htk_eq k]⟩).2.2
  rw [add_sub_cancel] at hcon; rwa [closedLoopInput_apply_of_mem_Ico hδ0 uPlan ⟨hk_le, ht_lt⟩]
end ClosedLoopGuarantees

end Papers.arxiv_2610_19250
