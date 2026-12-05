module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartolomeo Fanizza, Florent Renac,
   "Invariant domain preserving limiting of time explicit and time implicit discretizations for
   systems of conservation laws", arXiv:2605.08038, https://arxiv.org/abs/2605.08038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08038.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# High-Order Explicit and Implicit Time Integration Schemes with IDP Limiting

Formalization of Section 3 (`Time integration schemes`) and the canonical explicit and DIRK
Butcher tableaus used in Section 5 (`Numerical experiments`) of Fanizza and Renac
(`arXiv:2605.08038`), reusing canonical upstream `ButcherTableau`, `LinearMultistep`, and
`Quadrature.gaussLobattoNodes` / `Quadrature.gaussLobattoWeights` carriers.

## Main declarations

* **Section 3.1 (Runge–Kutta schemes)**:
  - `rkCInfty`, `rkGlobalLO`, `rkStageHO`, `rkOutHO`, `rkStageLO`, `rkOutLO`,
    `rkStageAntidiffusiveFlux`, `rkOutAntidiffusiveFlux`.
  - `rkStageLO_eq_convex_comb`, `rkStageLO_mem_domain`, `rkOutLO_eq_convex_comb`,
    `rkOutLO_mem_domain`: single-step LO convex-combination reuse and invariant domain
    preservation.
  - `rkStage_isAntidiffusiveDecomp`, `rkOut_isAntidiffusiveDecomp`,
    `rkStage_limitedUpdate_mem_domain`, `rkOut_limitedUpdate_mem_domain`,
    `rkStage_sum_mass_smul_limitedUpdate_eq_prev`, `rkOut_sum_mass_smul_limitedUpdate_eq_prev`:
    stage and readout antidiffusive flux decompositions, IDP, and global conservation.
  - Canonical Section 5 tableaus: `rkCInfty_forwardEulerTableau`, `rkCInfty_backwardEulerTableau`,
    `rkCInfty_shuOsherRK3Tableau`, `rkCInfty_dirk3Tableau`, together with node nonnegativity
    (`forwardEulerTableau_nodes_nonneg`, `backwardEulerTableau_nodes_nonneg`,
    `shuOsherRK3Tableau_nodes_nonneg`, `dirk3Tableau_nodes_nonneg`).
* **Section 3.2 (Multistep methods)**:
  - `IsAdamsMethod`, `adamsMethod`, `multistepHO`, `multistepAntidiffusiveFlux`.
  - `IsAdamsMethod.isConsistent_iff`, `multistepHO_explicit_sum`, `loEulerStep_multistep_rewrite`,
    `multistep_isAntidiffusiveDecomp`, `multistep_limitedUpdate_mem_domain`,
    `multistep_sum_mass_smul_limitedUpdate_eq_prev`.
  - Concrete instances `ab2Multistep` (explicit Adams–Bashforth 2) and `am2Multistep` (implicit
    Adams–Moulton 2 / Crank–Nicolson) with normalization, order-2 consistency, and explicitness.
* **Section 3.3 (Discontinuous Galerkin method in time)**:
  - `timeDGWeakForm`, `timeDGAntidiffusiveFlux`, `timeDG_const_test_eq`,
    `loEulerStep_timeDG_rewrite`, `timeDG_isAntidiffusiveDecomp`,
    `timeDG_limitedUpdate_mem_domain`, `timeDG_sum_mass_smul_limitedUpdate_eq_prev`.
  - Normalized Gauss–Lobatto–Legendre quadrature on `[0, 1]`: `timeGLLNode`, `timeGLLWeight`,
    `timeGLLWeight_pos`, `sum_timeGLLWeight_eq_one`, and `timeDG_gll_isAntidiffusiveDecomp`.

## Source correspondence

* `article_FCT_limiter_for_systems.tex` (`arXiv:2605.08038`):
  - Section 3.1 (`sec:RK_schemes`, `\label{eq:RK_scheme}`, `\label{eq:def-ck-coeff-in-RKM}`,
    `\label{eq:RK_stage_HO_scheme}`, `\label{eq:def-global-uLO-RKM}`,
    `\label{eq:RK_stage_LO_scheme}`): `rkCInfty`, `rkGlobalLO`, `rkStageHO`, `rkOutHO`,
    `rkStageLO`, `rkOutLO`, `rkStageLO_eq_convex_comb`, `rkStageLO_mem_domain`,
    `rkOutLO_eq_convex_comb`, `rkOutLO_mem_domain`, `rkStage_isAntidiffusiveDecomp`,
    `rkOut_isAntidiffusiveDecomp`.
  - Section 5 (`sec:num-xp_FV_RK`, `sec:num-xp_DG_RK`): `forwardEulerTableau` (ERK1),
    `backwardEulerTableau` (BE), `shuOsherRK3Tableau` (ERK3), and `dirk3Tableau` (Alexander
    DIRK33).
  - Section 3.2 (`sec:multistep_schemes`, `\label{eq:multistep_scheme}`): `IsAdamsMethod`,
    `adamsMethod`, `multistepHO`, `multistep_isAntidiffusiveDecomp`, `ab2Multistep`,
    `am2Multistep`.
  - Section 3.3 (`sec:time_DG_discretization`): `timeDGWeakForm`, `timeDG_const_test_eq`,
    `timeDG_isAntidiffusiveDecomp`, `timeGLLNode`, `timeGLLWeight`, `sum_timeGLLWeight_eq_one`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2605_08038

/-! ### Section 3.1: Runge–Kutta Schemes -/

section RungeKuttaSchemes

/-- Maximum abscissa factor `c_∞ = max (max_k c_k, 1)` of an `s`-stage Butcher tableau. -/
def rkCInfty {s : ℕ} (T : ButcherTableau s) : ℝ :=
  Finset.univ.fold max (1 : ℝ) T.nodes

/-- Definitional unfolding of `rkCInfty`. -/
lemma rkCInfty_def {s : ℕ} (T : ButcherTableau s) :
    rkCInfty T = Finset.univ.fold max (1 : ℝ) T.nodes := rfl

/-- Characterization of upper bounds on `rkCInfty T`. -/
@[simp, grind =]
lemma rkCInfty_le_iff {s : ℕ} {T : ButcherTableau s} {c : ℝ} :
    rkCInfty T ≤ c ↔ 1 ≤ c ∧ ∀ k : Fin s, T.nodes k ≤ c := by
  rw [rkCInfty_def, Finset.fold_max_le]
  simp

/-- `1 ≤ rkCInfty T` for every Butcher tableau `T`. -/
theorem one_le_rkCInfty {s : ℕ} (T : ButcherTableau s) : 1 ≤ rkCInfty T :=
  (rkCInfty_le_iff.mp le_rfl).1

/-- Strict positivity `0 < rkCInfty T` for every Butcher tableau `T`. -/
theorem rkCInfty_pos {s : ℕ} (T : ButcherTableau s) : 0 < rkCInfty T :=
  zero_lt_one.trans_le (one_le_rkCInfty T)

/-- Every tableau node `c_k` is bounded above by `rkCInfty T`. -/
theorem nodes_le_rkCInfty {s : ℕ} (T : ButcherTableau s) (k : Fin s) :
    T.nodes k ≤ rkCInfty T :=
  (rkCInfty_le_iff.mp le_rfl).2 k

/-- Whenever every tableau node satisfies `c_k ≤ 1`, the scaling factor equals `1`. -/
theorem rkCInfty_eq_one_of_nodes_le_one {s : ℕ} {T : ButcherTableau s}
    (h : ∀ k : Fin s, T.nodes k ≤ 1) : rkCInfty T = 1 :=
  le_antisymm (rkCInfty_le_iff.mpr ⟨le_rfl, h⟩) (one_le_rkCInfty T)

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single-step global low-order scheme `u_LO^{n+1}` with scaled time step `c_∞ * dt`:
`(mass i / (rkCInfty T * dt)) • (uLO i - uPrev i) + resLO i = 0`. -/
def rkGlobalLO {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uLO resLO : ι → E) : Prop :=
  loEulerStep mass (rkCInfty T * dt) uPrev uLO resLO

/-- Definitional unfolding of `rkGlobalLO`. -/
lemma rkGlobalLO_def {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uLO resLO : ι → E) :
    rkGlobalLO T mass dt uPrev uLO resLO =
      loEulerStep mass (rkCInfty T * dt) uPrev uLO resLO := rfl

/-- Pointwise characterization of `rkGlobalLO`. -/
@[simp, grind =]
lemma rkGlobalLO_iff {s : ℕ} {T : ButcherTableau s} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uLO resLO : ι → E} :
    rkGlobalLO T mass dt uPrev uLO resLO ↔
      ∀ i : ι, (mass i / (rkCInfty T * dt)) • (uLO i - uPrev i) + resLO i = 0 :=
  loEulerStep_iff

/-- Stage-`k` high-order Runge–Kutta equation:
`(mass i / dt) • (uHOStage i - uPrev i) + ∑ l, T.matrix k l • resHO l i = 0`. -/
def rkStageHO {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHOStage : ι → E) (resHO : Fin s → ι → E) (k : Fin s) : Prop :=
  hoEulerStep mass dt uPrev uHOStage (fun i ↦ ∑ l : Fin s, T.matrix k l • resHO l i)

/-- Definitional unfolding of `rkStageHO`. -/
lemma rkStageHO_def {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHOStage : ι → E) (resHO : Fin s → ι → E) (k : Fin s) :
    rkStageHO T mass dt uPrev uHOStage resHO k =
      hoEulerStep mass dt uPrev uHOStage (fun i ↦ ∑ l : Fin s, T.matrix k l • resHO l i) := rfl

/-- Pointwise characterization of `rkStageHO`. -/
@[simp, grind =]
lemma rkStageHO_iff {s : ℕ} {T : ButcherTableau s} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uHOStage : ι → E} {resHO : Fin s → ι → E} {k : Fin s} :
    rkStageHO T mass dt uPrev uHOStage resHO k ↔
      ∀ i : ι, (mass i / dt) • (uHOStage i - uPrev i) +
        ∑ l : Fin s, T.matrix k l • resHO l i = 0 :=
  hoEulerStep_iff

/-- For an explicit Runge–Kutta tableau (`T.IsExplicit`), the first stage coincides with `uPrev`.
-/
theorem rkStageHO_zero_eq_prev_of_isExplicit {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {uPrev uHOStage : ι → E} {resHO : Fin s → ι → E}
    (hs : 0 < s) (hexp : T.IsExplicit)
    (hHO : rkStageHO T mass dt uPrev uHOStage resHO ⟨0, hs⟩)
    {i : ι} (hm : mass i ≠ 0) (hdt : dt ≠ 0) :
    uHOStage i = uPrev i := by
  have hrow : ∑ l : Fin s, T.matrix ⟨0, hs⟩ l • resHO l i = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hle : (⟨0, hs⟩ : Fin s) ≤ l := Nat.zero_le l.val
    rw [ButcherTableau.isExplicit_iff.mp hexp _ _ hle, zero_smul]
  have heq := rkStageHO_iff.mp hHO i
  rw [hrow, add_zero] at heq
  have hcoef : mass i / dt ≠ 0 := div_ne_zero hm hdt
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left hcoef)

/-- Final readout high-order Runge–Kutta equation:
`(mass i / dt) • (uHOOut i - uPrev i) + ∑ l, T.weights l • resHO l i = 0`. -/
def rkOutHO {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHOOut : ι → E) (resHO : Fin s → ι → E) : Prop :=
  hoEulerStep mass dt uPrev uHOOut (fun i ↦ ∑ l : Fin s, T.weights l • resHO l i)

/-- Definitional unfolding of `rkOutHO`. -/
lemma rkOutHO_def {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHOOut : ι → E) (resHO : Fin s → ι → E) :
    rkOutHO T mass dt uPrev uHOOut resHO =
      hoEulerStep mass dt uPrev uHOOut (fun i ↦ ∑ l : Fin s, T.weights l • resHO l i) := rfl

/-- Pointwise characterization of `rkOutHO`. -/
@[simp, grind =]
lemma rkOutHO_iff {s : ℕ} {T : ButcherTableau s} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uHOOut : ι → E} {resHO : Fin s → ι → E} :
    rkOutHO T mass dt uPrev uHOOut resHO ↔
      ∀ i : ι, (mass i / dt) • (uHOOut i - uPrev i) +
        ∑ l : Fin s, T.weights l • resHO l i = 0 :=
  hoEulerStep_iff

/-- Stage-`k` low-order state constructed from the single-step LO residual `resLO`:
`u_LO^{(n,k)} = uPrev - (dt * c_k / mass) • resLO`. -/
noncomputable def rkStageLO {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev resLO : ι → E) (k : Fin s) (i : ι) : E :=
  uPrev i - (dt * T.nodes k / mass i) • resLO i

/-- Definitional unfolding of `rkStageLO`. -/
lemma rkStageLO_def {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev resLO : ι → E) (k : Fin s) :
    rkStageLO T mass dt uPrev resLO k =
      fun i ↦ uPrev i - (dt * T.nodes k / mass i) • resLO i := rfl

/-- Evaluation formula for `rkStageLO`. -/
@[simp, grind =]
lemma rkStageLO_apply {s : ℕ} (T : ButcherTableau s) (mass : ι → ℝ) (dt : ℝ)
    (uPrev resLO : ι → E) (k : Fin s) (i : ι) :
    rkStageLO T mass dt uPrev resLO k i =
      uPrev i - (dt * T.nodes k / mass i) • resLO i := rfl

/-- Under node consistency `c_k = ∑ l, a_{kl}`, `rkStageLO` equals
`uPrev i - (dt / mass i) • ∑ l, a_{kl} • resLO i`. -/
theorem rkStageLO_eq_sum_matrix {s : ℕ} {T : ButcherTableau s}
    (hcons : T.IsNodeConsistent) (mass : ι → ℝ) (dt : ℝ)
    (uPrev resLO : ι → E) (k : Fin s) (i : ι) :
    rkStageLO T mass dt uPrev resLO k i =
      uPrev i - (dt / mass i) • ∑ l : Fin s, T.matrix k l • resLO i := by
  rw [rkStageLO_apply, ← Finset.sum_smul, ← ButcherTableau.isNodeConsistent_iff.mp hcons k,
    smul_smul, div_mul_eq_mul_div]

/-- Under node consistency, `rkStageLO` satisfies the residual-form low-order step with
matrix-weighted residual `∑ l, T.matrix k l • resLO i`. -/
theorem loEulerStep_rkStageLO {s : ℕ} {T : ButcherTableau s}
    (hcons : T.IsNodeConsistent) {mass : ι → ℝ} {dt : ℝ}
    (uPrev resLO : ι → E) (k : Fin s)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) :
    loEulerStep mass dt uPrev (rkStageLO T mass dt uPrev resLO k)
      (fun i ↦ ∑ l : Fin s, T.matrix k l • resLO i) := by
  rw [loEulerStep_iff]
  intro i
  rw [rkStageLO_apply, sub_sub_cancel_left, smul_neg, smul_smul, ← Finset.sum_smul,
    ← ButcherTableau.isNodeConsistent_iff.mp hcons k]
  have hcoef : (mass i / dt) * (dt * T.nodes k / mass i) = T.nodes k := by
    field_simp [hm i, hdt]
  rw [hcoef, neg_add_cancel]

/-- **Exact convex-combination identity for stage-`k` LO states**:
`rkStageLO T mass dt uPrev resLO k i = (1 - c_k / c_∞) • uPrev i + (c_k / c_∞) • uLO i`. -/
theorem rkStageLO_eq_convex_comb {s : ℕ} {T : ButcherTableau s} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uLO resLO : ι → E} (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    (k : Fin s) {i : ι} (hm : mass i ≠ 0) (hdt : dt ≠ 0) :
    rkStageLO T mass dt uPrev resLO k i =
      (1 - T.nodes k / rkCInfty T) • uPrev i + (T.nodes k / rkCInfty T) • uLO i := by
  have hcinf : rkCInfty T ≠ 0 := (rkCInfty_pos T).ne'
  have hres : resLO i = -((mass i / (rkCInfty T * dt)) • (uLO i - uPrev i)) :=
    eq_neg_of_add_eq_zero_right (rkGlobalLO_iff.mp hLO i)
  have hcoef : (dt * T.nodes k / mass i) * (mass i / (rkCInfty T * dt)) =
      T.nodes k / rkCInfty T := by
    field_simp [hm, hdt, hcinf]
  rw [rkStageLO_apply, hres, smul_neg, sub_neg_eq_add, smul_smul, hcoef, smul_sub, sub_smul,
    one_smul]
  abel

/-- **Stage-`k` LO Invariant Domain Preservation**:
if `D` is convex, `0 ≤ T.nodes k`, `uPrev i ∈ D`, and the single-step global LO state `uLO i ∈ D`,
then `rkStageLO T mass dt uPrev resLO k i ∈ D`. -/
theorem rkStageLO_mem_domain {s : ℕ} {T : ButcherTableau s} {D : Set E} (hD : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E}
    (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    {k : Fin s} (hc : 0 ≤ T.nodes k) {i : ι} (hm : mass i ≠ 0) (hdt : dt ≠ 0)
    (huPrev : uPrev i ∈ D) (huLO : uLO i ∈ D) :
    rkStageLO T mass dt uPrev resLO k i ∈ D := by
  rw [rkStageLO_eq_convex_comb hLO k hm hdt]
  have hcinf_pos : 0 < rkCInfty T := rkCInfty_pos T
  have hfrac_nonneg : 0 ≤ T.nodes k / rkCInfty T := div_nonneg hc hcinf_pos.le
  have hfrac_le_one : T.nodes k / rkCInfty T ≤ 1 :=
    (div_le_one hcinf_pos).mpr (nodes_le_rkCInfty T k)
  exact hD huPrev huLO (sub_nonneg.mpr hfrac_le_one) hfrac_nonneg (sub_add_cancel 1 _)

/-- Global conservation of the stage-`k` LO state whenever the single-step global LO scheme
conserves total mass. -/
theorem sum_mass_smul_rkStageLO_eq_prev [Fintype ι] {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E}
    (hLO : rkGlobalLO T mass dt uPrev uLO resLO) (k : Fin s)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hconsLO : ∑ i : ι, mass i • uLO i = ∑ i : ι, mass i • uPrev i) :
    ∑ i : ι, mass i • rkStageLO T mass dt uPrev resLO k i =
      ∑ i : ι, mass i • uPrev i := by
  have hterm : ∀ i : ι,
      mass i • rkStageLO T mass dt uPrev resLO k i =
        (1 - T.nodes k / rkCInfty T) • (mass i • uPrev i) +
          (T.nodes k / rkCInfty T) • (mass i • uLO i) := fun i ↦ by
    rw [rkStageLO_eq_convex_comb hLO k (hm i) hdt, smul_add, smul_comm, smul_comm (mass i)]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hconsLO, ← add_smul, sub_add_cancel,
    one_smul]

/-- Final readout low-order state `ũ_LO^{n+1} = uPrev - (dt / mass) • resLO`. -/
noncomputable def rkOutLO (mass : ι → ℝ) (dt : ℝ) (uPrev resLO : ι → E) (i : ι) : E :=
  uPrev i - (dt / mass i) • resLO i

/-- Definitional unfolding of `rkOutLO`. -/
lemma rkOutLO_def (mass : ι → ℝ) (dt : ℝ) (uPrev resLO : ι → E) :
    rkOutLO mass dt uPrev resLO = fun i ↦ uPrev i - (dt / mass i) • resLO i := rfl

/-- Evaluation formula for `rkOutLO`. -/
@[simp, grind =]
lemma rkOutLO_apply (mass : ι → ℝ) (dt : ℝ) (uPrev resLO : ι → E) (i : ι) :
    rkOutLO mass dt uPrev resLO i = uPrev i - (dt / mass i) • resLO i := rfl

/-- Under first-order consistency `∑ l, b_l = 1`, `rkOutLO` satisfies the residual-form low-order
step with weight-averaged residual `∑ l, T.weights l • resLO i`. -/
theorem loEulerStep_rkOutLO {s : ℕ} {T : ButcherTableau s} (hord : T.IsOrderOne)
    {mass : ι → ℝ} {dt : ℝ} (uPrev resLO : ι → E)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0) :
    loEulerStep mass dt uPrev (rkOutLO mass dt uPrev resLO)
      (fun i ↦ ∑ l : Fin s, T.weights l • resLO i) := by
  rw [loEulerStep_iff]
  intro i
  rw [rkOutLO_apply, sub_sub_cancel_left, smul_neg, smul_smul, ← Finset.sum_smul,
    ButcherTableau.isOrderOne_iff.mp hord, one_smul]
  have hcoef : (mass i / dt) * (dt / mass i) = 1 := by field_simp [hm i, hdt]
  rw [hcoef, one_smul, neg_add_cancel]

/-- **Exact convex-combination identity for the final readout LO state**:
`rkOutLO mass dt uPrev resLO i = (1 - 1 / c_∞) • uPrev i + (1 / c_∞) • uLO i`. -/
theorem rkOutLO_eq_convex_comb {s : ℕ} {T : ButcherTableau s} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uLO resLO : ι → E} (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    {i : ι} (hm : mass i ≠ 0) (hdt : dt ≠ 0) :
    rkOutLO mass dt uPrev resLO i =
      (1 - 1 / rkCInfty T) • uPrev i + (1 / rkCInfty T) • uLO i := by
  have hcinf : rkCInfty T ≠ 0 := (rkCInfty_pos T).ne'
  have hres : resLO i = -((mass i / (rkCInfty T * dt)) • (uLO i - uPrev i)) :=
    eq_neg_of_add_eq_zero_right (rkGlobalLO_iff.mp hLO i)
  have hcoef : (dt / mass i) * (mass i / (rkCInfty T * dt)) = 1 / rkCInfty T := by
    field_simp [hm, hdt, hcinf]
  rw [rkOutLO_apply, hres, smul_neg, sub_neg_eq_add, smul_smul, hcoef, smul_sub, sub_smul,
    one_smul]
  abel

/-- When `c_∞ = 1`, the final readout LO state coincides with the global LO state `uLO`. -/
theorem rkOutLO_eq_globalLO_of_rkCInfty_eq_one {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E}
    (hcinf : rkCInfty T = 1) (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    {i : ι} (hm : mass i ≠ 0) (hdt : dt ≠ 0) :
    rkOutLO mass dt uPrev resLO i = uLO i := by
  rw [rkOutLO_eq_convex_comb hLO hm hdt, hcinf]
  simp

/-- **Final Readout LO Invariant Domain Preservation**:
if `D` is convex, `uPrev i ∈ D`, and `uLO i ∈ D`, then `rkOutLO mass dt uPrev resLO i ∈ D`. -/
theorem rkOutLO_mem_domain {s : ℕ} {T : ButcherTableau s} {D : Set E} (hD : Convex ℝ D)
    {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E}
    (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    {i : ι} (hm : mass i ≠ 0) (hdt : dt ≠ 0)
    (huPrev : uPrev i ∈ D) (huLO : uLO i ∈ D) :
    rkOutLO mass dt uPrev resLO i ∈ D := by
  rw [rkOutLO_eq_convex_comb hLO hm hdt]
  have hcinf_pos : 0 < rkCInfty T := rkCInfty_pos T
  have hfrac_nonneg : 0 ≤ 1 / rkCInfty T := div_nonneg zero_le_one hcinf_pos.le
  have hfrac_le_one : 1 / rkCInfty T ≤ 1 := (div_le_one hcinf_pos).mpr (one_le_rkCInfty T)
  exact hD huPrev huLO (sub_nonneg.mpr hfrac_le_one) hfrac_nonneg (sub_add_cancel 1 _)

/-- Global conservation of the readout LO state whenever the global LO scheme conserves mass. -/
theorem sum_mass_smul_rkOutLO_eq_prev [Fintype ι] {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E}
    (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hconsLO : ∑ i : ι, mass i • uLO i = ∑ i : ι, mass i • uPrev i) :
    ∑ i : ι, mass i • rkOutLO mass dt uPrev resLO i = ∑ i : ι, mass i • uPrev i := by
  have hterm : ∀ i : ι,
      mass i • rkOutLO mass dt uPrev resLO i =
        (1 - 1 / rkCInfty T) • (mass i • uPrev i) + (1 / rkCInfty T) • (mass i • uLO i) :=
    fun i ↦ by
      rw [rkOutLO_eq_convex_comb hLO (hm i) hdt, smul_add, smul_comm, smul_comm (mass i)]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hconsLO, ← add_smul, sub_add_cancel,
    one_smul]

/-- Stage-`k` Runge–Kutta antidiffusive flux `A^{(n,k)}_{i,j} = ∑ l, a_{kl} • A_l(i, j)`. -/
def rkStageAntidiffusiveFlux {s : ℕ} (T : ButcherTableau s) (AStage : Fin s → ι → ι → E)
    (k : Fin s) (i j : ι) : E :=
  ∑ l : Fin s, T.matrix k l • AStage l i j

/-- Definitional unfolding of `rkStageAntidiffusiveFlux`. -/
lemma rkStageAntidiffusiveFlux_def {s : ℕ} (T : ButcherTableau s) (AStage : Fin s → ι → ι → E)
    (k : Fin s) :
    rkStageAntidiffusiveFlux T AStage k =
      fun i j ↦ ∑ l : Fin s, T.matrix k l • AStage l i j := rfl

/-- Evaluation formula for `rkStageAntidiffusiveFlux`. -/
@[simp, grind =]
lemma rkStageAntidiffusiveFlux_apply {s : ℕ} (T : ButcherTableau s) (AStage : Fin s → ι → ι → E)
    (k : Fin s) (i j : ι) :
    rkStageAntidiffusiveFlux T AStage k i j = ∑ l : Fin s, T.matrix k l • AStage l i j := rfl

/-- Skew-symmetry of `rkStageAntidiffusiveFlux` inherited from per-stage skew-symmetry. -/
theorem rkStageAntidiffusiveFlux_skew {s : ℕ} (T : ButcherTableau s)
    {AStage : Fin s → ι → ι → E} (hsymm : ∀ l : Fin s, ∀ i j : ι, AStage l i j = -AStage l j i)
    (k : Fin s) (i j : ι) :
    rkStageAntidiffusiveFlux T AStage k i j = -rkStageAntidiffusiveFlux T AStage k j i := by
  rw [rkStageAntidiffusiveFlux_apply, rkStageAntidiffusiveFlux_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hsymm l i j, smul_neg]

/-- **Stage-`k` Runge–Kutta antidiffusive flux decomposition**:
subtracting `rkStageLO` from `rkStageHO` yields an `IsAntidiffusiveDecomp` with flux
`rkStageAntidiffusiveFlux T AStage k`. -/
theorem rkStage_isAntidiffusiveDecomp {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uHOStage resLO : ι → E} {resHO : Fin s → ι → E} {AStage : Fin s → ι → ι → E}
    {k : Fin s} (hcons : T.IsNodeConsistent)
    (hHO : rkStageHO T mass dt uPrev uHOStage resHO k)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hflux : ∀ l : Fin s, ∀ i : ι, resLO i - resHO l i = ∑ j ∈ stencil i, AStage l i j)
    (hsymm : ∀ l : Fin s, ∀ i j : ι, AStage l i j = -AStage l j i) :
    IsAntidiffusiveDecomp mass dt stencil (rkStageLO T mass dt uPrev resLO k) uHOStage
      (rkStageAntidiffusiveFlux T AStage k) := by
  refine isAntidiffusiveDecomp_of_residuals hHO
    (loEulerStep_rkStageLO hcons uPrev resLO k hm hdt) ?_
    (rkStageAntidiffusiveFlux_skew T hsymm k)
  intro i
  calc
    (∑ l : Fin s, T.matrix k l • resLO i) - ∑ l : Fin s, T.matrix k l • resHO l i
        = ∑ l : Fin s, T.matrix k l • (resLO i - resHO l i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ (smul_sub _ _ _).symm
    _ = ∑ l : Fin s, ∑ j ∈ stencil i, T.matrix k l • AStage l i j := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hflux l i, Finset.smul_sum]
    _ = ∑ j ∈ stencil i, rkStageAntidiffusiveFlux T AStage k i j := by
          rw [Finset.sum_comm]
          rfl

/-- **Stage-`k` Runge–Kutta IDP theorem** under `safeSymmetricCoeff`. -/
theorem rkStage_limitedUpdate_mem_domain {s : ℕ} {T : ButcherTableau s} {D : Set E}
    (hD : Convex ℝ D) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO resLO : ι → E} {AStage : Fin s → ι → ι → E} {limitK : ι → ι → ℝ}
    {k : Fin s} {i : ι}
    (hLO : rkGlobalLO T mass dt uPrev uLO resLO) (hc : 0 ≤ T.nodes k)
    (hm : mass i ≠ 0) (hdt : dt ≠ 0) (hne : (stencil i).Nonempty)
    (huPrev : uPrev i ∈ D) (huLO : uLO i ∈ D)
    (htent : ∀ j ∈ stencil i,
      tentativeContribution mass dt (rkStageLO T mass dt uPrev resLO k)
        (rkStageAntidiffusiveFlux T AStage k) limitK i j ∈ D) :
    limitedUpdate mass dt stencil (rkStageLO T mass dt uPrev resLO k)
      (rkStageAntidiffusiveFlux T AStage k) (safeSymmetricCoeff stencil limitK) i ∈ D :=
  limitedUpdate_safeSymmetricCoeff_mem_domain hD hne
    (rkStageLO_mem_domain hD hLO hc hm hdt huPrev huLO) htent

/-- **Stage-`k` Runge–Kutta global conservation** under symmetric limiting coefficients. -/
theorem rkStage_sum_mass_smul_limitedUpdate_eq_prev [Fintype ι] {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO resLO : ι → E} {AStage : Fin s → ι → ι → E} {l : ι → ι → ℝ}
    (k : Fin s) (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hsymm : ∀ m : Fin s, ∀ i j : ι, AStage m i j = -AStage m j i)
    (hl : ∀ i j : ι, l i j = l j i)
    (hconsLO : ∑ i : ι, mass i • uLO i = ∑ i : ι, mass i • uPrev i) :
    ∑ i : ι, mass i • limitedUpdate mass dt stencil (rkStageLO T mass dt uPrev resLO k)
        (rkStageAntidiffusiveFlux T AStage k) l i =
      ∑ i : ι, mass i • uPrev i :=
  sum_mass_smul_limitedUpdate_eq_prev hm hstencil
    (rkStageAntidiffusiveFlux_skew T hsymm k) hl
    (sum_mass_smul_rkStageLO_eq_prev hLO k hm hdt hconsLO)

/-- Final readout Runge–Kutta antidiffusive flux `A^{n+1}_{i,j} = ∑ l, b_l • A_l(i, j)`. -/
def rkOutAntidiffusiveFlux {s : ℕ} (T : ButcherTableau s) (AStage : Fin s → ι → ι → E)
    (i j : ι) : E :=
  ∑ l : Fin s, T.weights l • AStage l i j

/-- Definitional unfolding of `rkOutAntidiffusiveFlux`. -/
lemma rkOutAntidiffusiveFlux_def {s : ℕ} (T : ButcherTableau s) (AStage : Fin s → ι → ι → E) :
    rkOutAntidiffusiveFlux T AStage = fun i j ↦ ∑ l : Fin s, T.weights l • AStage l i j := rfl

/-- Evaluation formula for `rkOutAntidiffusiveFlux`. -/
@[simp, grind =]
lemma rkOutAntidiffusiveFlux_apply {s : ℕ} (T : ButcherTableau s) (AStage : Fin s → ι → ι → E)
    (i j : ι) :
    rkOutAntidiffusiveFlux T AStage i j = ∑ l : Fin s, T.weights l • AStage l i j := rfl

/-- Skew-symmetry of `rkOutAntidiffusiveFlux`. -/
theorem rkOutAntidiffusiveFlux_skew {s : ℕ} (T : ButcherTableau s)
    {AStage : Fin s → ι → ι → E} (hsymm : ∀ l : Fin s, ∀ i j : ι, AStage l i j = -AStage l j i)
    (i j : ι) :
    rkOutAntidiffusiveFlux T AStage i j = -rkOutAntidiffusiveFlux T AStage j i := by
  rw [rkOutAntidiffusiveFlux_apply, rkOutAntidiffusiveFlux_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hsymm l i j, smul_neg]

/-- **Final readout Runge–Kutta antidiffusive flux decomposition**. -/
theorem rkOut_isAntidiffusiveDecomp {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uHOOut resLO : ι → E} {resHO : Fin s → ι → E} {AStage : Fin s → ι → ι → E}
    (hord : T.IsOrderOne) (hHO : rkOutHO T mass dt uPrev uHOOut resHO)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hflux : ∀ l : Fin s, ∀ i : ι, resLO i - resHO l i = ∑ j ∈ stencil i, AStage l i j)
    (hsymm : ∀ l : Fin s, ∀ i j : ι, AStage l i j = -AStage l j i) :
    IsAntidiffusiveDecomp mass dt stencil (rkOutLO mass dt uPrev resLO) uHOOut
      (rkOutAntidiffusiveFlux T AStage) := by
  refine isAntidiffusiveDecomp_of_residuals hHO
    (loEulerStep_rkOutLO hord uPrev resLO hm hdt) ?_
    (rkOutAntidiffusiveFlux_skew T hsymm)
  intro i
  calc
    (∑ l : Fin s, T.weights l • resLO i) - ∑ l : Fin s, T.weights l • resHO l i
        = ∑ l : Fin s, T.weights l • (resLO i - resHO l i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ (smul_sub _ _ _).symm
    _ = ∑ l : Fin s, ∑ j ∈ stencil i, T.weights l • AStage l i j := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hflux l i, Finset.smul_sum]
    _ = ∑ j ∈ stencil i, rkOutAntidiffusiveFlux T AStage i j := by
          rw [Finset.sum_comm]
          rfl

/-- **Final readout Runge–Kutta IDP theorem** under `safeSymmetricCoeff`. -/
theorem rkOut_limitedUpdate_mem_domain {s : ℕ} {T : ButcherTableau s} {D : Set E}
    (hD : Convex ℝ D) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO resLO : ι → E} {AStage : Fin s → ι → ι → E} {limitK : ι → ι → ℝ} {i : ι}
    (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    (hm : mass i ≠ 0) (hdt : dt ≠ 0) (hne : (stencil i).Nonempty)
    (huPrev : uPrev i ∈ D) (huLO : uLO i ∈ D)
    (htent : ∀ j ∈ stencil i,
      tentativeContribution mass dt (rkOutLO mass dt uPrev resLO)
        (rkOutAntidiffusiveFlux T AStage) limitK i j ∈ D) :
    limitedUpdate mass dt stencil (rkOutLO mass dt uPrev resLO)
      (rkOutAntidiffusiveFlux T AStage) (safeSymmetricCoeff stencil limitK) i ∈ D :=
  limitedUpdate_safeSymmetricCoeff_mem_domain hD hne
    (rkOutLO_mem_domain hD hLO hm hdt huPrev huLO) htent

/-- **Final readout Runge–Kutta global conservation** under symmetric limiting coefficients. -/
theorem rkOut_sum_mass_smul_limitedUpdate_eq_prev [Fintype ι] {s : ℕ} {T : ButcherTableau s}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO resLO : ι → E} {AStage : Fin s → ι → ι → E} {l : ι → ι → ℝ}
    (hLO : rkGlobalLO T mass dt uPrev uLO resLO)
    (hm : ∀ i : ι, mass i ≠ 0) (hdt : dt ≠ 0)
    (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hsymm : ∀ m : Fin s, ∀ i j : ι, AStage m i j = -AStage m j i)
    (hl : ∀ i j : ι, l i j = l j i)
    (hconsLO : ∑ i : ι, mass i • uLO i = ∑ i : ι, mass i • uPrev i) :
    ∑ i : ι, mass i • limitedUpdate mass dt stencil (rkOutLO mass dt uPrev resLO)
        (rkOutAntidiffusiveFlux T AStage) l i =
      ∑ i : ι, mass i • uPrev i :=
  sum_mass_smul_limitedUpdate_eq_prev hm hstencil
    (rkOutAntidiffusiveFlux_skew T hsymm) hl
    (sum_mass_smul_rkOutLO_eq_prev hLO hm hdt hconsLO)

end RungeKuttaSchemes

/-! ### Canonical Section 5 Explicit and DIRK Tableaus -/

section CanonicalRKTableaus

/-- Nonnegativity of all nodes of the forward Euler tableau (ERK1). -/
theorem forwardEulerTableau_nodes_nonneg (k : Fin 1) : 0 ≤ forwardEulerTableau.nodes k := by
  rw [forwardEulerTableau_nodes_apply]

/-- `c_∞ = 1` for the forward Euler tableau (ERK1). -/
theorem rkCInfty_forwardEulerTableau : rkCInfty forwardEulerTableau = 1 :=
  rkCInfty_eq_one_of_nodes_le_one fun k ↦ by
    rw [forwardEulerTableau_nodes_apply]
    norm_num

/-- Nonnegativity of all nodes of the backward Euler tableau (BE). -/
theorem backwardEulerTableau_nodes_nonneg (k : Fin 1) : 0 ≤ backwardEulerTableau.nodes k := by
  rw [backwardEulerTableau_nodes_apply]
  norm_num

/-- `c_∞ = 1` for the backward Euler tableau (BE). -/
theorem rkCInfty_backwardEulerTableau : rkCInfty backwardEulerTableau = 1 :=
  rkCInfty_eq_one_of_nodes_le_one fun k ↦ by
    rw [backwardEulerTableau_nodes_apply]

/-- Nonnegativity of all nodes of the 3-stage SSP Shu–Osher RK3 tableau (ERK3). -/
theorem shuOsherRK3Tableau_nodes_nonneg (k : Fin 3) : 0 ≤ shuOsherRK3Tableau.nodes k := by
  fin_cases k
  · simp [shuOsherRK3Tableau_nodes_zero]
  · simp [shuOsherRK3Tableau_nodes_one]
  · simp [shuOsherRK3Tableau_nodes_two]

/-- `c_∞ = 1` for the 3-stage SSP Shu–Osher RK3 tableau (ERK3). -/
theorem rkCInfty_shuOsherRK3Tableau : rkCInfty shuOsherRK3Tableau = 1 :=
  rkCInfty_eq_one_of_nodes_le_one fun k ↦ by
    fin_cases k
    · simp [shuOsherRK3Tableau_nodes_zero]
    · simp [shuOsherRK3Tableau_nodes_one]
    · simp [shuOsherRK3Tableau_nodes_two]; norm_num

/-- Nonnegativity of all nodes of Alexander's 3-stage strongly S-stable DIRK33 tableau
(`dirk3Tableau`). -/
theorem dirk3Tableau_nodes_nonneg (k : Fin 3) : 0 ≤ dirk3Tableau.nodes k := by
  have hnu : (1 / 3 : ℝ) ≤ dirk3Nu := dirk3Nu_mem_Icc.1
  fin_cases k
  · change 0 ≤ dirk3Tableau.nodes 0; rw [dirk3Tableau_nodes_zero]; linarith
  · change 0 ≤ dirk3Tableau.nodes 1; rw [dirk3Tableau_nodes_one]; linarith
  · simp [dirk3Tableau_nodes_two]

/-- `c_∞ = 1` for Alexander's 3-stage strongly S-stable DIRK33 tableau (`dirk3Tableau`). -/
theorem rkCInfty_dirk3Tableau : rkCInfty dirk3Tableau = 1 :=
  rkCInfty_eq_one_of_nodes_le_one fun k ↦ by
    have hnu : dirk3Nu ≤ 1 / 2 := dirk3Nu_mem_Icc.2
    fin_cases k
    · change dirk3Tableau.nodes 0 ≤ 1; rw [dirk3Tableau_nodes_zero]; linarith
    · change dirk3Tableau.nodes 1 ≤ 1; rw [dirk3Tableau_nodes_one]; linarith
    · simp [dirk3Tableau_nodes_two]

end CanonicalRKTableaus

/-! ### Section 3.2: Multistep Methods -/

section MultistepSchemes

/-- Predicate asserting that an `S`-step `LinearMultistep` method is of Adams–Bashforth /
Adams–Moulton form (`S ≥ 1`, `α_S = 1`, `α_{S - 1} = -1`, and all earlier `α_j = 0`). -/
def IsAdamsMethod {S : ℕ} (M : LinearMultistep S) : Prop :=
  1 ≤ S ∧ ∀ j : Fin (S + 1),
    M.alpha j = if j.val = S then 1 else if j.val + 1 = S then -1 else 0

/-- Definitional unfolding of `IsAdamsMethod`. -/
lemma isAdamsMethod_def {S : ℕ} (M : LinearMultistep S) :
    IsAdamsMethod M = (1 ≤ S ∧ ∀ j : Fin (S + 1),
      M.alpha j = if j.val = S then 1 else if j.val + 1 = S then -1 else 0) := rfl

/-- Characterization of `IsAdamsMethod`. -/
@[simp, grind =]
lemma isAdamsMethod_iff {S : ℕ} {M : LinearMultistep S} :
    IsAdamsMethod M ↔ 1 ≤ S ∧ ∀ j : Fin (S + 1),
      M.alpha j = if j.val = S then 1 else if j.val + 1 = S then -1 else 0 := Iff.rfl

/-- Constructor building a canonical `LinearMultistep S` of Adams form from paper weights
`b : Fin (S + 1) → ℝ` indexed backward in time (`b 0` multiplies `R(u^{n+1})`, `b l` multiplies
`R(u^{n+1-l})`), so `beta j = b j.rev`. -/
def adamsMethod {S : ℕ} (b : Fin (S + 1) → ℝ) : LinearMultistep S where
  alpha j := if j.val = S then 1 else if j.val + 1 = S then -1 else 0
  beta j := b j.rev

/-- Definitional unfolding of `adamsMethod`. -/
lemma adamsMethod_def {S : ℕ} (b : Fin (S + 1) → ℝ) :
    adamsMethod b =
      ⟨fun j ↦ if j.val = S then 1 else if j.val + 1 = S then -1 else 0,
        fun j ↦ b j.rev⟩ := rfl

/-- Evaluation of `alpha` for `adamsMethod`. -/
@[simp, grind =]
lemma adamsMethod_alpha {S : ℕ} (b : Fin (S + 1) → ℝ) (j : Fin (S + 1)) :
    (adamsMethod b).alpha j = if j.val = S then 1 else if j.val + 1 = S then -1 else 0 := rfl

/-- Evaluation of `beta` for `adamsMethod`. -/
@[simp, grind =]
lemma adamsMethod_beta {S : ℕ} (b : Fin (S + 1) → ℝ) (j : Fin (S + 1)) :
    (adamsMethod b).beta j = b j.rev := rfl

/-- For `1 ≤ S`, `adamsMethod b` satisfies `IsAdamsMethod`. -/
theorem isAdamsMethod_adamsMethod {S : ℕ} (hS : 1 ≤ S) (b : Fin (S + 1) → ℝ) :
    IsAdamsMethod (adamsMethod b) :=
  ⟨hS, fun _ ↦ rfl⟩

/-- Every Adams method is normalized (`α_S = 1`). -/
theorem IsAdamsMethod.isNormalized {S : ℕ} {M : LinearMultistep S} (hA : IsAdamsMethod M) :
    M.IsNormalized := by
  rw [LinearMultistep.isNormalized_iff, hA.2 (Fin.last S)]
  simp

/-- The zeroth error constant `C_0 = ∑ α_j` vanishes for every Adams method. -/
theorem IsAdamsMethod.errorConstant_zero {S : ℕ} {M : LinearMultistep S} (hA : IsAdamsMethod M) :
    M.errorConstant 0 = 0 := by
  have hS : 1 ≤ S := hA.1
  rw [LinearMultistep.errorConstant_zero, Fin.sum_univ_castSucc, hA.2 (Fin.last S)]
  simp only [Fin.val_last, ↓reduceIte]
  have hcast : ∑ i : Fin S, M.alpha i.castSucc = -1 := by
    rw [Finset.sum_eq_single (⟨S - 1, by omega⟩ : Fin S)]
    · rw [hA.2]
      have hne : S - 1 ≠ S := by omega
      have hadd : S - 1 + 1 = S := by omega
      simp [hne, hadd]
    · intro j _ hj
      rw [hA.2]
      have hne1 : j.val ≠ S := by omega
      have hne2 : j.val + 1 ≠ S := fun h ↦ hj (Fin.ext (by dsimp only; omega))
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcast]
  ring

/-- The first error constant of an Adams method equals `1 - ∑ β_j`. -/
theorem IsAdamsMethod.errorConstant_one {S : ℕ} {M : LinearMultistep S} (hA : IsAdamsMethod M) :
    M.errorConstant 1 = 1 - ∑ j : Fin (S + 1), M.beta j := by
  have hS : 1 ≤ S := hA.1
  rw [LinearMultistep.errorConstant_succ]
  simp only [Nat.zero_add, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, pow_one, pow_zero,
    div_one, one_mul, Finset.sum_sub_distrib]
  have hα : ∑ j : Fin (S + 1), (j.val : ℝ) * M.alpha j = 1 := by
    rw [Fin.sum_univ_castSucc, hA.2 (Fin.last S)]
    simp only [Fin.val_last, Fin.val_castSucc, ↓reduceIte, mul_one]
    have hcast : ∑ i : Fin S, (i.val : ℝ) * M.alpha i.castSucc = -((S - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single (⟨S - 1, by omega⟩ : Fin S)]
      · rw [hA.2]
        have hne : S - 1 ≠ S := by omega
        have hadd : S - 1 + 1 = S := by omega
        simp [hne, hadd]
      · intro j _ hj
        rw [hA.2]
        have hne1 : j.val ≠ S := by omega
        have hne2 : j.val + 1 ≠ S := fun h ↦ hj (Fin.ext (by dsimp only; omega))
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcast]
    have hcastS : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
      rw [Nat.cast_sub hS, Nat.cast_one]
    linarith
  rw [hα]

/-- An Adams method is consistent if and only if its residual weights sum to `1`. -/
theorem IsAdamsMethod.isConsistent_iff {S : ℕ} {M : LinearMultistep S} (hA : IsAdamsMethod M) :
    M.IsConsistent ↔ ∑ j : Fin (S + 1), M.beta j = 1 := by
  rw [LinearMultistep.isConsistent_def, hA.errorConstant_zero, hA.errorConstant_one]
  constructor
  · rintro ⟨_, h1⟩; linarith
  · intro h; exact ⟨rfl, by linarith⟩

/-- For `adamsMethod b` (`1 ≤ S`), `IsExplicit` is equivalent to `b 0 = 0`. -/
theorem isExplicit_adamsMethod_iff {S : ℕ} (b : Fin (S + 1) → ℝ) :
    (adamsMethod b).IsExplicit ↔ b 0 = 0 := by
  rw [LinearMultistep.isExplicit_iff, adamsMethod_beta]
  have hrev : (Fin.last S).rev = (0 : Fin (S + 1)) := by
    ext
    simp
  rw [hrev]

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- High-order multistep equation associated to `M : LinearMultistep S`:
`(mass i / dt) • (uHO i - uPrev i) + ∑ j, M.beta j • resHO j i = 0`. -/
def multistepHO {S : ℕ} (M : LinearMultistep S) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHO : ι → E) (resHO : Fin (S + 1) → ι → E) : Prop :=
  hoEulerStep mass dt uPrev uHO (fun i ↦ ∑ j : Fin (S + 1), M.beta j • resHO j i)

/-- Definitional unfolding of `multistepHO`. -/
lemma multistepHO_def {S : ℕ} (M : LinearMultistep S) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHO : ι → E) (resHO : Fin (S + 1) → ι → E) :
    multistepHO M mass dt uPrev uHO resHO =
      hoEulerStep mass dt uPrev uHO (fun i ↦ ∑ j : Fin (S + 1), M.beta j • resHO j i) := rfl

/-- Pointwise characterization of `multistepHO`. -/
@[simp, grind =]
lemma multistepHO_iff {S : ℕ} {M : LinearMultistep S} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uHO : ι → E} {resHO : Fin (S + 1) → ι → E} :
    multistepHO M mass dt uPrev uHO resHO ↔
      ∀ i : ι, (mass i / dt) • (uHO i - uPrev i) +
        ∑ j : Fin (S + 1), M.beta j • resHO j i = 0 :=
  hoEulerStep_iff

/-- For an explicit multistep scheme (`M.IsExplicit`, i.e., `b_0 = 0`), the implicit residual term
at `Fin.last S` drops out of the HO residual sum. -/
theorem multistepHO_explicit_sum {S : ℕ} {M : LinearMultistep S} (hexp : M.IsExplicit)
    (resHO : Fin (S + 1) → ι → E) (i : ι) :
    ∑ j : Fin (S + 1), M.beta j • resHO j i =
      ∑ j : Fin S, M.beta j.castSucc • resHO j.castSucc i := by
  rw [Fin.sum_univ_castSucc, LinearMultistep.isExplicit_iff.mp hexp, zero_smul, add_zero]

/-- Rewriting the single-step FE/BE low-order scheme using `∑ j, M.beta j = 1`. -/
theorem loEulerStep_multistep_rewrite {S : ℕ} {M : LinearMultistep S}
    {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E}
    (hsum : ∑ j : Fin (S + 1), M.beta j = 1)
    (hLO : loEulerStep mass dt uPrev uLO resLO) :
    loEulerStep mass dt uPrev uLO (fun i ↦ ∑ j : Fin (S + 1), M.beta j • resLO i) := by
  rw [loEulerStep_iff] at hLO ⊢
  intro i
  rw [← Finset.sum_smul, hsum, one_smul]
  exact hLO i

/-- Multistep antidiffusive flux `A_{i,j} = ∑ l, β_l • A_l(i, j)`. -/
def multistepAntidiffusiveFlux {S : ℕ} (M : LinearMultistep S)
    (AStage : Fin (S + 1) → ι → ι → E) (i j : ι) : E :=
  ∑ l : Fin (S + 1), M.beta l • AStage l i j

/-- Definitional unfolding of `multistepAntidiffusiveFlux`. -/
lemma multistepAntidiffusiveFlux_def {S : ℕ} (M : LinearMultistep S)
    (AStage : Fin (S + 1) → ι → ι → E) :
    multistepAntidiffusiveFlux M AStage =
      fun i j ↦ ∑ l : Fin (S + 1), M.beta l • AStage l i j := rfl

/-- Evaluation formula for `multistepAntidiffusiveFlux`. -/
@[simp, grind =]
lemma multistepAntidiffusiveFlux_apply {S : ℕ} (M : LinearMultistep S)
    (AStage : Fin (S + 1) → ι → ι → E) (i j : ι) :
    multistepAntidiffusiveFlux M AStage i j =
      ∑ l : Fin (S + 1), M.beta l • AStage l i j := rfl

/-- Skew-symmetry of `multistepAntidiffusiveFlux`. -/
theorem multistepAntidiffusiveFlux_skew {S : ℕ} (M : LinearMultistep S)
    {AStage : Fin (S + 1) → ι → ι → E}
    (hsymm : ∀ l : Fin (S + 1), ∀ i j : ι, AStage l i j = -AStage l j i) (i j : ι) :
    multistepAntidiffusiveFlux M AStage i j = -multistepAntidiffusiveFlux M AStage j i := by
  rw [multistepAntidiffusiveFlux_apply, multistepAntidiffusiveFlux_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hsymm l i j, smul_neg]

/-- **Multistep antidiffusive flux decomposition**:
for any consistent Adams method, combining `multistepHO` with a single-step FE/BE `loEulerStep`
produces an `IsAntidiffusiveDecomp` with flux `multistepAntidiffusiveFlux M AStage`. -/
theorem multistep_isAntidiffusiveDecomp {S : ℕ} {M : LinearMultistep S}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO uHO resLO : ι → E} {resHO : Fin (S + 1) → ι → E}
    {AStage : Fin (S + 1) → ι → ι → E}
    (hA : IsAdamsMethod M) (hcons : M.IsConsistent)
    (hHO : multistepHO M mass dt uPrev uHO resHO)
    (hLO : loEulerStep mass dt uPrev uLO resLO)
    (hflux : ∀ l : Fin (S + 1), ∀ i : ι, resLO i - resHO l i = ∑ j ∈ stencil i, AStage l i j)
    (hsymm : ∀ l : Fin (S + 1), ∀ i j : ι, AStage l i j = -AStage l j i) :
    IsAntidiffusiveDecomp mass dt stencil uLO uHO (multistepAntidiffusiveFlux M AStage) := by
  have hsum : ∑ j : Fin (S + 1), M.beta j = 1 := hA.isConsistent_iff.mp hcons
  refine isAntidiffusiveDecomp_of_residuals hHO (loEulerStep_multistep_rewrite hsum hLO) ?_
    (multistepAntidiffusiveFlux_skew M hsymm)
  intro i
  calc
    (∑ l : Fin (S + 1), M.beta l • resLO i) - ∑ l : Fin (S + 1), M.beta l • resHO l i
        = ∑ l : Fin (S + 1), M.beta l • (resLO i - resHO l i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ (smul_sub _ _ _).symm
    _ = ∑ l : Fin (S + 1), ∑ j ∈ stencil i, M.beta l • AStage l i j := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hflux l i, Finset.smul_sum]
    _ = ∑ j ∈ stencil i, multistepAntidiffusiveFlux M AStage i j := by
          rw [Finset.sum_comm]
          rfl

/-- **Multistep IDP theorem** under `safeSymmetricCoeff`. -/
theorem multistep_limitedUpdate_mem_domain {S : ℕ} {M : LinearMultistep S} {D : Set E}
    (hD : Convex ℝ D) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {AStage : Fin (S + 1) → ι → ι → E} {limitK : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (huLO : uLO i ∈ D)
    (htent : ∀ j ∈ stencil i,
      tentativeContribution mass dt uLO (multistepAntidiffusiveFlux M AStage) limitK i j ∈ D) :
    limitedUpdate mass dt stencil uLO (multistepAntidiffusiveFlux M AStage)
      (safeSymmetricCoeff stencil limitK) i ∈ D :=
  limitedUpdate_safeSymmetricCoeff_mem_domain hD hne huLO htent

/-- **Multistep global conservation** under symmetric limiting coefficients. -/
theorem multistep_sum_mass_smul_limitedUpdate_eq_prev [Fintype ι] {S : ℕ} {M : LinearMultistep S}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO : ι → E} {AStage : Fin (S + 1) → ι → ι → E} {l : ι → ι → ℝ}
    (hm : ∀ i : ι, mass i ≠ 0)
    (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hsymm : ∀ m : Fin (S + 1), ∀ i j : ι, AStage m i j = -AStage m j i)
    (hl : ∀ i j : ι, l i j = l j i)
    (hconsLO : ∑ i : ι, mass i • uLO i = ∑ i : ι, mass i • uPrev i) :
    ∑ i : ι, mass i • limitedUpdate mass dt stencil uLO
        (multistepAntidiffusiveFlux M AStage) l i =
      ∑ i : ι, mass i • uPrev i :=
  sum_mass_smul_limitedUpdate_eq_prev hm hstencil
    (multistepAntidiffusiveFlux_skew M hsymm) hl hconsLO

/-- Explicit two-step Adams–Bashforth method (AB2): `b = (0, 3/2, -1/2)`. -/
noncomputable def ab2Multistep : LinearMultistep 2 :=
  adamsMethod ![0, (3 / 2 : ℝ), -(1 / 2 : ℝ)]

/-- Definitional unfolding of `ab2Multistep`. -/
lemma ab2Multistep_def :
    ab2Multistep = adamsMethod ![0, (3 / 2 : ℝ), -(1 / 2 : ℝ)] := rfl

/-- `ab2Multistep` is an Adams method. -/
theorem ab2Multistep_isAdamsMethod : IsAdamsMethod ab2Multistep :=
  isAdamsMethod_adamsMethod (by omega) _

/-- `ab2Multistep` is normalized. -/
theorem ab2Multistep_isNormalized : ab2Multistep.IsNormalized :=
  ab2Multistep_isAdamsMethod.isNormalized

/-- `ab2Multistep` is explicit (`b_0 = 0`). -/
theorem ab2Multistep_isExplicit : ab2Multistep.IsExplicit :=
  (isExplicit_adamsMethod_iff _).mpr rfl

/-- `ab2Multistep` is consistent. -/
theorem ab2Multistep_isConsistent : ab2Multistep.IsConsistent := by
  rw [ab2Multistep_isAdamsMethod.isConsistent_iff]
  simp [ab2Multistep_def, Fin.sum_univ_three]
  norm_num

/-- `ab2Multistep` is consistent of order 2. -/
theorem ab2Multistep_isConsistentOfOrder_two : ab2Multistep.IsConsistentOfOrder 2 := by
  rw [LinearMultistep.isConsistentOfOrder_iff]
  intro q hq
  interval_cases q
  · exact ab2Multistep_isAdamsMethod.errorConstant_zero
  · exact (LinearMultistep.isConsistent_def _ ▸ ab2Multistep_isConsistent).2
  · rw [LinearMultistep.errorConstant_succ]
    simp [ab2Multistep_def, Fin.sum_univ_three]
    norm_num

/-- Implicit one-step Adams–Moulton method (AM2 / Crank–Nicolson): `b = (1/2, 1/2)`. -/
noncomputable def am2Multistep : LinearMultistep 1 :=
  adamsMethod ![(1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- Definitional unfolding of `am2Multistep`. -/
lemma am2Multistep_def :
    am2Multistep = adamsMethod ![(1 / 2 : ℝ), (1 / 2 : ℝ)] := rfl

/-- `am2Multistep` is an Adams method. -/
theorem am2Multistep_isAdamsMethod : IsAdamsMethod am2Multistep :=
  isAdamsMethod_adamsMethod le_rfl _

/-- `am2Multistep` is normalized. -/
theorem am2Multistep_isNormalized : am2Multistep.IsNormalized :=
  am2Multistep_isAdamsMethod.isNormalized

/-- `am2Multistep` is implicit (`b_0 = 1/2 ≠ 0`). -/
theorem not_am2Multistep_isExplicit : ¬ am2Multistep.IsExplicit := by
  rw [am2Multistep_def, isExplicit_adamsMethod_iff]
  norm_num

/-- `am2Multistep` is consistent. -/
theorem am2Multistep_isConsistent : am2Multistep.IsConsistent := by
  rw [am2Multistep_isAdamsMethod.isConsistent_iff]
  simp [am2Multistep_def, Fin.sum_univ_two]
  norm_num

/-- `am2Multistep` is consistent of order 2. -/
theorem am2Multistep_isConsistentOfOrder_two : am2Multistep.IsConsistentOfOrder 2 := by
  rw [LinearMultistep.isConsistentOfOrder_iff]
  intro q hq
  interval_cases q
  · exact am2Multistep_isAdamsMethod.errorConstant_zero
  · exact (LinearMultistep.isConsistent_def _ ▸ am2Multistep_isConsistent).2
  · rw [LinearMultistep.errorConstant_succ]
    simp [am2Multistep_def, Fin.sum_univ_two]

end MultistepSchemes

/-! ### Section 3.3: Discontinuous Galerkin Method in Time -/

section TimeDGSchemes

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Discrete time-DG variational equation on the reference interval `[0, 1]` with `q + 1`
quadrature nodes `τ` and weights `ω`, tested against a polynomial `φ : ℝ[X]`:
`(mass i / dt) • (φ(1) • uHOEnd i - φ(0) • uPrev i - ∑ r, (ω_r * φ'(τ_r)) • uHONode r i)
  + ∑ r, (ω_r * φ(τ_r)) • resHO r i = 0`. -/
def timeDGWeakForm {q : ℕ} (τ ω : Fin (q + 1) → ℝ) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHOEnd : ι → E) (uHONode resHO : Fin (q + 1) → ι → E) (φ : ℝ[X]) : Prop :=
  ∀ i : ι,
    (mass i / dt) • (φ.eval 1 • uHOEnd i - φ.eval 0 • uPrev i -
        ∑ r : Fin (q + 1), (ω r * φ.derivative.eval (τ r)) • uHONode r i) +
      ∑ r : Fin (q + 1), (ω r * φ.eval (τ r)) • resHO r i = 0

/-- Definitional unfolding of `timeDGWeakForm`. -/
lemma timeDGWeakForm_def {q : ℕ} (τ ω : Fin (q + 1) → ℝ) (mass : ι → ℝ) (dt : ℝ)
    (uPrev uHOEnd : ι → E) (uHONode resHO : Fin (q + 1) → ι → E) (φ : ℝ[X]) :
    timeDGWeakForm τ ω mass dt uPrev uHOEnd uHONode resHO φ =
      (∀ i : ι,
        (mass i / dt) • (φ.eval 1 • uHOEnd i - φ.eval 0 • uPrev i -
            ∑ r : Fin (q + 1), (ω r * φ.derivative.eval (τ r)) • uHONode r i) +
          ∑ r : Fin (q + 1), (ω r * φ.eval (τ r)) • resHO r i = 0) := rfl

/-- Pointwise characterization of `timeDGWeakForm`. -/
@[simp, grind =]
lemma timeDGWeakForm_iff {q : ℕ} {τ ω : Fin (q + 1) → ℝ} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uHOEnd : ι → E} {uHONode resHO : Fin (q + 1) → ι → E} {φ : ℝ[X]} :
    timeDGWeakForm τ ω mass dt uPrev uHOEnd uHONode resHO φ ↔
      ∀ i : ι,
        (mass i / dt) • (φ.eval 1 • uHOEnd i - φ.eval 0 • uPrev i -
            ∑ r : Fin (q + 1), (ω r * φ.derivative.eval (τ r)) • uHONode r i) +
          ∑ r : Fin (q + 1), (ω r * φ.eval (τ r)) • resHO r i = 0 := Iff.rfl

/-- **Constant-test reduction for time-DG**:
testing `timeDGWeakForm` with `φ = 1` eliminates the volume derivative term and yields
`hoEulerStep mass dt uPrev uHOEnd (fun i ↦ ∑ r, ω r • resHO r i)`. -/
theorem timeDG_const_test_eq {q : ℕ} {τ ω : Fin (q + 1) → ℝ} {mass : ι → ℝ} {dt : ℝ}
    {uPrev uHOEnd : ι → E} {uHONode resHO : Fin (q + 1) → ι → E}
    (hDG : timeDGWeakForm τ ω mass dt uPrev uHOEnd uHONode resHO (1 : ℝ[X])) :
    hoEulerStep mass dt uPrev uHOEnd (fun i ↦ ∑ r : Fin (q + 1), ω r • resHO r i) := by
  rw [hoEulerStep_iff]
  intro i
  have hi := timeDGWeakForm_iff.mp hDG i
  simpa [Polynomial.derivative_one] using hi

/-- Constant-test reduction extracted from testing against all polynomials of degree `≤ q`. -/
theorem timeDG_const_test_eq_of_forall_poly {q : ℕ} {τ ω : Fin (q + 1) → ℝ}
    {mass : ι → ℝ} {dt : ℝ} {uPrev uHOEnd : ι → E} {uHONode resHO : Fin (q + 1) → ι → E}
    (hDG : ∀ φ : ℝ[X], φ.natDegree ≤ q →
      timeDGWeakForm τ ω mass dt uPrev uHOEnd uHONode resHO φ) :
    hoEulerStep mass dt uPrev uHOEnd (fun i ↦ ∑ r : Fin (q + 1), ω r • resHO r i) :=
  timeDG_const_test_eq (hDG 1 (by simp))

/-- Rewriting the backward-Euler low-order scheme using `∑ r, ω r = 1`. -/
theorem loEulerStep_timeDG_rewrite {q : ℕ} {ω : Fin (q + 1) → ℝ}
    {mass : ι → ℝ} {dt : ℝ} {uPrev uLO resLO : ι → E}
    (hω : ∑ r : Fin (q + 1), ω r = 1)
    (hLO : loEulerStep mass dt uPrev uLO resLO) :
    loEulerStep mass dt uPrev uLO (fun i ↦ ∑ r : Fin (q + 1), ω r • resLO i) := by
  rw [loEulerStep_iff] at hLO ⊢
  intro i
  rw [← Finset.sum_smul, hω, one_smul]
  exact hLO i

/-- Time-DG antidiffusive flux `A^{n+1}_{i,j} = ∑ r, ω_r • A_r(i, j)`. -/
def timeDGAntidiffusiveFlux {q : ℕ} (ω : Fin (q + 1) → ℝ)
    (ANode : Fin (q + 1) → ι → ι → E) (i j : ι) : E :=
  ∑ r : Fin (q + 1), ω r • ANode r i j

/-- Definitional unfolding of `timeDGAntidiffusiveFlux`. -/
lemma timeDGAntidiffusiveFlux_def {q : ℕ} (ω : Fin (q + 1) → ℝ)
    (ANode : Fin (q + 1) → ι → ι → E) :
    timeDGAntidiffusiveFlux ω ANode = fun i j ↦ ∑ r : Fin (q + 1), ω r • ANode r i j := rfl

/-- Evaluation formula for `timeDGAntidiffusiveFlux`. -/
@[simp, grind =]
lemma timeDGAntidiffusiveFlux_apply {q : ℕ} (ω : Fin (q + 1) → ℝ)
    (ANode : Fin (q + 1) → ι → ι → E) (i j : ι) :
    timeDGAntidiffusiveFlux ω ANode i j = ∑ r : Fin (q + 1), ω r • ANode r i j := rfl

/-- Skew-symmetry of `timeDGAntidiffusiveFlux`. -/
theorem timeDGAntidiffusiveFlux_skew {q : ℕ} (ω : Fin (q + 1) → ℝ)
    {ANode : Fin (q + 1) → ι → ι → E}
    (hsymm : ∀ r : Fin (q + 1), ∀ i j : ι, ANode r i j = -ANode r j i) (i j : ι) :
    timeDGAntidiffusiveFlux ω ANode i j = -timeDGAntidiffusiveFlux ω ANode j i := by
  rw [timeDGAntidiffusiveFlux_apply, timeDGAntidiffusiveFlux_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hsymm r i j, smul_neg]

/-- **Time-DG antidiffusive flux decomposition**:
testing with `φ = 1` and subtracting the backward-Euler LO scheme produces an
`IsAntidiffusiveDecomp` with flux `timeDGAntidiffusiveFlux ω ANode`. -/
theorem timeDG_isAntidiffusiveDecomp {q : ℕ} {τ ω : Fin (q + 1) → ℝ}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO uHOEnd resLO : ι → E} {uHONode resHO : Fin (q + 1) → ι → E}
    {ANode : Fin (q + 1) → ι → ι → E}
    (hω : ∑ r : Fin (q + 1), ω r = 1)
    (hDG : timeDGWeakForm τ ω mass dt uPrev uHOEnd uHONode resHO (1 : ℝ[X]))
    (hLO : loEulerStep mass dt uPrev uLO resLO)
    (hflux : ∀ r : Fin (q + 1), ∀ i : ι, resLO i - resHO r i = ∑ j ∈ stencil i, ANode r i j)
    (hsymm : ∀ r : Fin (q + 1), ∀ i j : ι, ANode r i j = -ANode r j i) :
    IsAntidiffusiveDecomp mass dt stencil uLO uHOEnd (timeDGAntidiffusiveFlux ω ANode) := by
  refine isAntidiffusiveDecomp_of_residuals (timeDG_const_test_eq hDG)
    (loEulerStep_timeDG_rewrite hω hLO) ?_ (timeDGAntidiffusiveFlux_skew ω hsymm)
  intro i
  calc
    (∑ r : Fin (q + 1), ω r • resLO i) - ∑ r : Fin (q + 1), ω r • resHO r i
        = ∑ r : Fin (q + 1), ω r • (resLO i - resHO r i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
    _ = ∑ r : Fin (q + 1), ∑ j ∈ stencil i, ω r • ANode r i j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hflux r i, Finset.smul_sum]
    _ = ∑ j ∈ stencil i, timeDGAntidiffusiveFlux ω ANode i j := by
          rw [Finset.sum_comm]
          rfl

/-- **Time-DG IDP theorem** under `safeSymmetricCoeff`. -/
theorem timeDG_limitedUpdate_mem_domain {q : ℕ} {ω : Fin (q + 1) → ℝ} {D : Set E}
    (hD : Convex ℝ D) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → E} {ANode : Fin (q + 1) → ι → ι → E} {limitK : ι → ι → ℝ} {i : ι}
    (hne : (stencil i).Nonempty) (huLO : uLO i ∈ D)
    (htent : ∀ j ∈ stencil i,
      tentativeContribution mass dt uLO (timeDGAntidiffusiveFlux ω ANode) limitK i j ∈ D) :
    limitedUpdate mass dt stencil uLO (timeDGAntidiffusiveFlux ω ANode)
      (safeSymmetricCoeff stencil limitK) i ∈ D :=
  limitedUpdate_safeSymmetricCoeff_mem_domain hD hne huLO htent

/-- **Time-DG global conservation** under symmetric limiting coefficients. -/
theorem timeDG_sum_mass_smul_limitedUpdate_eq_prev [Fintype ι] {q : ℕ} {ω : Fin (q + 1) → ℝ}
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO : ι → E} {ANode : Fin (q + 1) → ι → ι → E} {l : ι → ι → ℝ}
    (hm : ∀ i : ι, mass i ≠ 0)
    (hstencil : ∀ i j : ι, j ∈ stencil i ↔ i ∈ stencil j)
    (hsymm : ∀ r : Fin (q + 1), ∀ i j : ι, ANode r i j = -ANode r j i)
    (hl : ∀ i j : ι, l i j = l j i)
    (hconsLO : ∑ i : ι, mass i • uLO i = ∑ i : ι, mass i • uPrev i) :
    ∑ i : ι, mass i • limitedUpdate mass dt stencil uLO
        (timeDGAntidiffusiveFlux ω ANode) l i =
      ∑ i : ι, mass i • uPrev i :=
  sum_mass_smul_limitedUpdate_eq_prev hm hstencil
    (timeDGAntidiffusiveFlux_skew ω hsymm) hl hconsLO

/-- Gauss–Lobatto–Legendre (GLL) quadrature nodes mapped affinely from `[-1, 1]` to `[0, 1]`. -/
noncomputable def timeGLLNode (q : ℕ) (r : Fin (q + 1)) : ℝ :=
  (Quadrature.gaussLobattoNodes q r + 1) / 2

/-- Definitional unfolding of `timeGLLNode`. -/
lemma timeGLLNode_def (q : ℕ) :
    timeGLLNode q = fun r ↦ (Quadrature.gaussLobattoNodes q r + 1) / 2 := rfl

/-- Evaluation formula for `timeGLLNode`. -/
@[simp, grind =]
lemma timeGLLNode_apply (q : ℕ) (r : Fin (q + 1)) :
    timeGLLNode q r = (Quadrature.gaussLobattoNodes q r + 1) / 2 := rfl

/-- Every mapped GLL time node lies in `[0, 1]`. -/
theorem timeGLLNode_mem_Icc (q : ℕ) (r : Fin (q + 1)) :
    timeGLLNode q r ∈ Set.Icc (0 : ℝ) 1 := by
  have h := Quadrature.gaussLobattoNodes_mem_Icc q r
  rw [timeGLLNode_apply, Set.mem_Icc]
  constructor <;> linarith [h.1, h.2]

/-- The first GLL time node is `0`. -/
theorem timeGLLNode_zero (q : ℕ) : timeGLLNode q 0 = 0 := by
  rw [timeGLLNode_apply, Quadrature.gaussLobattoNodes_zero]
  norm_num

/-- For `1 ≤ q`, the last GLL time node is `1`. -/
theorem timeGLLNode_last {q : ℕ} (hq : 1 ≤ q) : timeGLLNode q (Fin.last q) = 1 := by
  rw [timeGLLNode_apply, Quadrature.gaussLobattoNodes_last hq]
  norm_num

/-- For `1 ≤ q`, the mapped GLL time nodes are strictly increasing. -/
theorem strictMono_timeGLLNode {q : ℕ} (hq : 1 ≤ q) : StrictMono (timeGLLNode q) := by
  intro a b hab
  have hlt := Quadrature.strictMono_gaussLobattoNodes hq hab
  rw [timeGLLNode_apply, timeGLLNode_apply]
  linarith

/-- Normalized Gauss–Lobatto–Legendre quadrature weights on `[0, 1]`:
`timeGLLWeight q r = (1 / 2) * Quadrature.gaussLobattoWeights q r`. -/
noncomputable def timeGLLWeight (q : ℕ) (r : Fin (q + 1)) : ℝ :=
  (1 / 2 : ℝ) * Quadrature.gaussLobattoWeights q r

/-- Definitional unfolding of `timeGLLWeight`. -/
lemma timeGLLWeight_def (q : ℕ) :
    timeGLLWeight q = fun r ↦ (1 / 2 : ℝ) * Quadrature.gaussLobattoWeights q r := rfl

/-- Evaluation formula for `timeGLLWeight`. -/
@[simp, grind =]
lemma timeGLLWeight_apply (q : ℕ) (r : Fin (q + 1)) :
    timeGLLWeight q r = (1 / 2 : ℝ) * Quadrature.gaussLobattoWeights q r := rfl

/-- For `1 ≤ q`, every normalized GLL time weight is strictly positive. -/
theorem timeGLLWeight_pos {q : ℕ} (hq : 1 ≤ q) (r : Fin (q + 1)) :
    0 < timeGLLWeight q r := by
  rw [timeGLLWeight_apply]
  have hpos := Quadrature.gaussLobattoWeights_pos hq r
  positivity

/-- For `1 ≤ q`, the normalized GLL time weights on `[0, 1]` sum to `1`. -/
theorem sum_timeGLLWeight_eq_one {q : ℕ} (hq : 1 ≤ q) :
    ∑ r : Fin (q + 1), timeGLLWeight q r = 1 := by
  have hquad := Quadrature.sum_gaussLobattoWeights_mul_eval hq (q := (1 : ℝ[X])) (by simp)
  have hsum2 : ∑ r : Fin (q + 1), Quadrature.gaussLobattoWeights q r = 2 := by
    simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const,
      smul_eq_mul] at hquad
    linarith
  simp_rw [timeGLLWeight_apply]
  rw [← Finset.mul_sum, hsum2]
  norm_num

/-- **Instantiation of the time-DG antidiffusive flux decomposition on GLL quadrature** (`1 ≤ q`).
-/
theorem timeDG_gll_isAntidiffusiveDecomp {q : ℕ} (hq : 1 ≤ q)
    {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uPrev uLO uHOEnd resLO : ι → E} {uHONode resHO : Fin (q + 1) → ι → E}
    {ANode : Fin (q + 1) → ι → ι → E}
    (hDG : timeDGWeakForm (timeGLLNode q) (timeGLLWeight q) mass dt uPrev uHOEnd uHONode
      resHO (1 : ℝ[X]))
    (hLO : loEulerStep mass dt uPrev uLO resLO)
    (hflux : ∀ r : Fin (q + 1), ∀ i : ι, resLO i - resHO r i = ∑ j ∈ stencil i, ANode r i j)
    (hsymm : ∀ r : Fin (q + 1), ∀ i j : ι, ANode r i j = -ANode r j i) :
    IsAntidiffusiveDecomp mass dt stencil uLO uHOEnd
      (timeDGAntidiffusiveFlux (timeGLLWeight q) ANode) :=
  timeDG_isAntidiffusiveDecomp (sum_timeGLLWeight_eq_one hq) hDG hLO hflux hsymm

end TimeDGSchemes

end Papers.arxiv_2605_08038
