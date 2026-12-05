module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koya Sakakibara, "A stabilized dual-SAV
   parametric finite element framework for constrained planar geometric flows with mesh
   regularization", arXiv:2605.11721, https://arxiv.org/abs/2605.11721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2605_11721.MetricStabilization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Implicit Temporal Discretization and Modified-Energy Dissipation

Semi-implicit frozen-metric temporal discretization of constrained dual-SAV planar curve flows and
unconditional modified-energy dissipation (`arXiv:2605.11721v1`, Section 5):

* Explicit Euler curve update $\bm{\gamma}^{n+1} = \bm{\gamma}^n + \Delta t\,(V_\nu^{n+1}\bm{\nu}^n
  + V_\tau^{n+1}\bm{\tau}^n)$ along a frozen Frenet frame (`timeDiscreteCurveUpdate`,
  `intrinsicCurveUpdate`), periodicity preservation, and normal-tangential velocity recovery.
* Zero-order-in-time stabilized semi-implicit dual-SAV scheme (`IsTimeDiscreteDualSAVStep`) and its
  unconstrained linear velocity-SAV subsystem (`IsUnconstrainedLinearSAVPart`).
* Exact discrete modified-energy balance identities (`time_discrete_geometric_energy_balance`,
  `time_discrete_mesh_energy_balance`), unconditional modified-energy dissipation
  (`time_discrete_modified_energy_dissipation`), constraint-independence of the algebraic SAV
  cancellation (`unconstrained_modified_energy_dissipation`), strict decay for nonzero velocities,
  and multi-step cumulative dissipation (`time_discrete_multiStep_dissipation`).
* Concrete intended-domain joint satisfiability on `closedCircleCurve 1` over `C(ℝ, ℝ)` with
  Helfrich driving force, positive stabilization, and exact perimeter preservation
  (`exists_concrete_timeDiscreteDualSAVStep`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11721.timeDiscreteCurveUpdate`,
  `Papers.arxiv_2605_11721.periodic_timeDiscreteCurveUpdate`,
  `Papers.arxiv_2605_11721.intrinsicCurveUpdate`,
  `Papers.arxiv_2605_11721.intrinsicCurveUpdate_velocity_recovery`.
* `Papers.arxiv_2605_11721.IsUnconstrainedLinearSAVPart`,
  `Papers.arxiv_2605_11721.IsTimeDiscreteDualSAVStep`,
  `Papers.arxiv_2605_11721.two_mul_sub_eq_sq_sub_sq_add_sq`.
* `Papers.arxiv_2605_11721.time_discrete_rg_scaled_eq`,
  `Papers.arxiv_2605_11721.time_discrete_rm_scaled_eq`,
  `Papers.arxiv_2605_11721.time_discrete_geometric_energy_balance`,
  `Papers.arxiv_2605_11721.time_discrete_mesh_energy_balance`.
* `Papers.arxiv_2605_11721.unconstrained_modified_energy_dissipation`,
  `Papers.arxiv_2605_11721.time_discrete_modified_energy_dissipation`,
  `Papers.arxiv_2605_11721.time_discrete_geometric_strict_dissipation`,
  `Papers.arxiv_2605_11721.time_discrete_mesh_strict_dissipation`,
  `Papers.arxiv_2605_11721.time_discrete_multiStep_dissipation`,
  `Papers.arxiv_2605_11721.exists_concrete_timeDiscreteDualSAVStep`.

## Source correspondence

* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`):
  - Section 5.1 (`\label{subsec:frozen_metric_discrete_notation}`, lines 1106--1153):
    `timeDiscreteCurveUpdate`, `periodic_timeDiscreteCurveUpdate`, `intrinsicCurveUpdate`,
    `periodic_intrinsicCurveUpdate`, `intrinsicCurveUpdate_velocity_recovery`.
  - Section 5.2 (`\label{subsec:zero_order_stabilized_dual_sav_scheme}`, lines 1156--1253):
    `IsUnconstrainedLinearSAVPart`, `IsTimeDiscreteDualSAVStep`.
  - Section 5.3, Theorem 5.2 (`\label{thm:time_discrete_modified_energy_dissipation}`,
    lines 1264--1436): `two_mul_sub_eq_sq_sub_sq_add_sq`, `time_discrete_rg_scaled_eq`,
    `time_discrete_rm_scaled_eq`, `time_discrete_geometric_energy_balance`,
    `time_discrete_mesh_energy_balance`, `time_discrete_modified_energy_dissipation`,
    `time_discrete_geometric_strict_dissipation`, `time_discrete_mesh_strict_dissipation`,
    `time_discrete_multiStep_dissipation`.
  - Section 5.3, Remark 5.4 (lines 1449--1458): `unconstrained_modified_energy_dissipation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11721

open scoped Real InnerProductSpace

/-! ### 1. Frozen-Metric Time-Step Curve Update -/

section FrozenCurveUpdate

/-- Explicit time-step curve update
$\bm{\gamma}^{n+1}(\rho) = \bm{\gamma}^n(\rho) + \Delta t\,(V_\nu(\rho)\bm{\nu}^n(\rho) +
V_\tau(\rho)\bm{\tau}^n(\rho))$ along a frozen normal-tangent frame. -/
def timeDiscreteCurveUpdate (γn νn τn : ℝ → EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (Vν Vτ : ℝ → ℝ) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γn ρ + dt • (Vν ρ • νn ρ + Vτ ρ • τn ρ)

/-- Definitional expansion of `timeDiscreteCurveUpdate`. -/
theorem timeDiscreteCurveUpdate_def (γn νn τn : ℝ → EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (Vν Vτ : ℝ → ℝ) (ρ : ℝ) :
    timeDiscreteCurveUpdate γn νn τn dt Vν Vτ ρ =
      γn ρ + dt • (Vν ρ • νn ρ + Vτ ρ • τn ρ) := by rfl

/-- Pointwise evaluation of `timeDiscreteCurveUpdate`. -/
@[simp]
theorem timeDiscreteCurveUpdate_apply (γn νn τn : ℝ → EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (Vν Vτ : ℝ → ℝ) (ρ : ℝ) :
    timeDiscreteCurveUpdate γn νn τn dt Vν Vτ ρ =
      γn ρ + dt • (Vν ρ • νn ρ + Vτ ρ • τn ρ) := by rfl

/-- Zero time step $\Delta t = 0$ leaves the frozen curve $\bm{\gamma}^n$ unchanged. -/
theorem timeDiscreteCurveUpdate_zero_dt (γn νn τn : ℝ → EuclideanSpace ℝ (Fin 2))
    (Vν Vτ : ℝ → ℝ) :
    timeDiscreteCurveUpdate γn νn τn 0 Vν Vτ = γn := by ext ρ i; simp

/-- Zero normal and tangential velocities leave the frozen curve $\bm{\gamma}^n$ unchanged. -/
theorem timeDiscreteCurveUpdate_zero_vel (γn νn τn : ℝ → EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    timeDiscreteCurveUpdate γn νn τn dt 0 0 = γn := by ext ρ i; simp

/-- Periodicity preservation of `timeDiscreteCurveUpdate` for `1`-periodic curve, frame, and scalar
velocity fields. -/
theorem periodic_timeDiscreteCurveUpdate {γn νn τn : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Vν Vτ : ℝ → ℝ} (hγ : Function.Periodic γn 1) (hν : Function.Periodic νn 1)
    (hτ : Function.Periodic τn 1) (hVν : Function.Periodic Vν 1)
    (hVτ : Function.Periodic Vτ 1) (dt : ℝ) :
    Function.Periodic (timeDiscreteCurveUpdate γn νn τn dt Vν Vτ) 1 := fun ρ ↦ by
  simp [hγ ρ, hν ρ, hτ ρ, hVν ρ, hVτ ρ]

private lemma periodic_planarUnitTangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Function.Periodic γ 1) :
    Function.Periodic (EuclideanGeometry.planarUnitTangent γ) 1 := fun ρ ↦ by
  simp only [EuclideanGeometry.planarUnitTangent_def, periodic_deriv_of_periodic hγ ρ]

private lemma periodic_planarUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Function.Periodic γ 1) :
    Function.Periodic (EuclideanGeometry.planarUnitNormal γ) 1 := fun ρ ↦ by
  simp only [EuclideanGeometry.planarUnitNormal_def, periodic_planarUnitTangent hγ ρ]

/-- Time-step curve update along the intrinsic Frenet frame
$(\bm{\nu}(\bm{\gamma}^n), \bm{\tau}(\bm{\gamma}^n))$ of the frozen curve $\bm{\gamma}^n$. -/
noncomputable def intrinsicCurveUpdate (γn : ℝ → EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (Vν Vτ : ℝ → ℝ) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  timeDiscreteCurveUpdate γn (EuclideanGeometry.planarUnitNormal γn)
    (EuclideanGeometry.planarUnitTangent γn) dt Vν Vτ ρ

/-- Definitional expansion of `intrinsicCurveUpdate`. -/
theorem intrinsicCurveUpdate_def (γn : ℝ → EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (Vν Vτ : ℝ → ℝ) (ρ : ℝ) :
    intrinsicCurveUpdate γn dt Vν Vτ ρ =
      timeDiscreteCurveUpdate γn (EuclideanGeometry.planarUnitNormal γn)
        (EuclideanGeometry.planarUnitTangent γn) dt Vν Vτ ρ := by rfl

/-- Pointwise evaluation of `intrinsicCurveUpdate`. -/
@[simp]
theorem intrinsicCurveUpdate_apply (γn : ℝ → EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (Vν Vτ : ℝ → ℝ) (ρ : ℝ) :
    intrinsicCurveUpdate γn dt Vν Vτ ρ =
      γn ρ + dt • (Vν ρ • EuclideanGeometry.planarUnitNormal γn ρ +
        Vτ ρ • EuclideanGeometry.planarUnitTangent γn ρ) := by rfl

/-- Periodicity of `intrinsicCurveUpdate` when $\bm{\gamma}^n$, $V_\nu$, and $V_\tau$ are
`1`-periodic. -/
theorem periodic_intrinsicCurveUpdate {γn : ℝ → EuclideanSpace ℝ (Fin 2)} {Vν Vτ : ℝ → ℝ}
    (hγ : Function.Periodic γn 1) (hVν : Function.Periodic Vν 1)
    (hVτ : Function.Periodic Vτ 1) (dt : ℝ) :
    Function.Periodic (intrinsicCurveUpdate γn dt Vν Vτ) 1 :=
  periodic_timeDiscreteCurveUpdate hγ (periodic_planarUnitNormal hγ)
    (periodic_planarUnitTangent hγ) hVν hVτ dt

/-- At any regular point $\partial_\rho \bm{\gamma}^n(\rho) \neq 0$ and $\Delta t \neq 0$, the
discrete velocity $(\bm{\gamma}^{n+1}(\rho) - \bm{\gamma}^n(\rho)) / \Delta t$ recovers
$V_\nu(\rho)$ and $V_\tau(\rho)$ as its normal and tangential components. -/
theorem intrinsicCurveUpdate_velocity_recovery {γn : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ dt : ℝ}
    (hreg : deriv γn ρ ≠ 0) (hdt : dt ≠ 0) (Vν Vτ : ℝ → ℝ) :
    Vν ρ = ⟪dt⁻¹ • (intrinsicCurveUpdate γn dt Vν Vτ ρ - γn ρ),
        EuclideanGeometry.planarUnitNormal γn ρ⟫_ℝ ∧
      Vτ ρ = ⟪dt⁻¹ • (intrinsicCurveUpdate γn dt Vν Vτ ρ - γn ρ),
        EuclideanGeometry.planarUnitTangent γn ρ⟫_ℝ := by
  apply velocity_decomp_unique hreg
  rw [intrinsicCurveUpdate_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hdt, one_smul]

end FrozenCurveUpdate

/-! ### 2. Zero-Order Stabilized Semi-Implicit Dual-SAV Scheme -/

section SchemePredicates

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}

/-- Unconstrained linear velocity-SAV subsystem of one frozen-metric semi-implicit dual-SAV step:
$V_\nu \in W_\nu$ and $V_\tau \in W_\tau$ satisfy the zero-order stabilized normal and tangential
weak velocity equations coupled with the geometric and mesh SAV scalar updates. -/
def IsUnconstrainedLinearSAVPart
    (Wν Wτ : Submodule ℝ V) (Gν Gτ Dν Dτ L2n : LinearMap.BilinForm ℝ V)
    (wg wm : V) (g : Fin K → V) (Sg Sm dt rgn rmn : ℝ)
    (Vν Vτ : V) (rg rm : ℝ) (lam : Fin K → ℝ) : Prop :=
  Vν ∈ Wν ∧ Vτ ∈ Wτ ∧
    (∀ φν ∈ Wν, Gν Vν φν + dt * Dν Vν φν =
      -(rg / Sg) * L2n wg φν - ∑ i : Fin K, lam i * L2n (g i) φν) ∧
    (rg - rgn) / dt =
      (1 / (2 * Sg)) * L2n wg Vν + ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν ∧
    (∀ φτ ∈ Wτ, Gτ Vτ φτ + dt * Dτ Vτ φτ = -(rm / Sm) * L2n wm φτ) ∧
    (rm - rmn) / dt = (1 / (2 * Sm)) * L2n wm Vτ

/-- Definitional equivalence for `IsUnconstrainedLinearSAVPart`. -/
@[simp]
theorem isUnconstrainedLinearSAVPart_iff
    {Wν Wτ : Submodule ℝ V} {Gν Gτ Dν Dτ L2n : LinearMap.BilinForm ℝ V}
    {wg wm : V} {g : Fin K → V} {Sg Sm dt rgn rmn : ℝ}
    {Vν Vτ : V} {rg rm : ℝ} {lam : Fin K → ℝ} :
    IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn Vν Vτ rg rm lam ↔
      Vν ∈ Wν ∧ Vτ ∈ Wτ ∧
        (∀ φν ∈ Wν, Gν Vν φν + dt * Dν Vν φν =
          -(rg / Sg) * L2n wg φν - ∑ i : Fin K, lam i * L2n (g i) φν) ∧
        (rg - rgn) / dt =
          (1 / (2 * Sg)) * L2n wg Vν + ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν ∧
        (∀ φτ ∈ Wτ, Gτ Vτ φτ + dt * Dτ Vτ φτ = -(rm / Sm) * L2n wm φτ) ∧
        (rm - rmn) / dt = (1 / (2 * Sm)) * L2n wm Vτ := by rfl

/-- Full zero-order stabilized semi-implicit time-discrete dual-SAV step:
$(V_\nu^{n+1}, V_\tau^{n+1}, r_{\mathrm{g}}^{n+1}, r_{\mathrm{m}}^{n+1}, \bm{\lambda}^{n+1})$
satisfies the frozen-metric stabilized velocity equations, both SAV scalar evolution equations, and
all $K$ nonlinear global constraints $C_i(\bm{\gamma}^{n+1}) = 0$ on the updated curve. -/
def IsTimeDiscreteDualSAVStep {Curve : Type*}
    (Wν Wτ : Submodule ℝ V) (Gν Gτ Dν Dτ L2n : LinearMap.BilinForm ℝ V)
    (wg wm : V) (g : Fin K → V) (Sg Sm dt rgn rmn : ℝ)
    (updateCurve : V → V → Curve) (C : Fin K → Curve → ℝ)
    (Vν Vτ : V) (rg rm : ℝ) (lam : Fin K → ℝ) : Prop :=
  Vν ∈ Wν ∧ Vτ ∈ Wτ ∧
    (∀ φν ∈ Wν, Gν Vν φν + dt * Dν Vν φν =
      -(rg / Sg) * L2n wg φν - ∑ i : Fin K, lam i * L2n (g i) φν) ∧
    (rg - rgn) / dt =
      (1 / (2 * Sg)) * L2n wg Vν + ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν ∧
    (∀ φτ ∈ Wτ, Gτ Vτ φτ + dt * Dτ Vτ φτ = -(rm / Sm) * L2n wm φτ) ∧
    (rm - rmn) / dt = (1 / (2 * Sm)) * L2n wm Vτ ∧
    (∀ i : Fin K, C i (updateCurve Vν Vτ) = 0)

section StepProjections

variable {Curve : Type*} {Wν Wτ : Submodule ℝ V} {Gν Gτ Dν Dτ L2n : LinearMap.BilinForm ℝ V}
  {wg wm : V} {g : Fin K → V} {Sg Sm dt rgn rmn : ℝ}
  {updateCurve : V → V → Curve} {C : Fin K → Curve → ℝ}
  {Vν Vτ : V} {rg rm : ℝ} {lam : Fin K → ℝ}

/-- Definitional equivalence for `IsTimeDiscreteDualSAVStep`. -/
@[simp]
theorem isTimeDiscreteDualSAVStep_iff :
    IsTimeDiscreteDualSAVStep Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
        updateCurve C Vν Vτ rg rm lam ↔
      Vν ∈ Wν ∧ Vτ ∈ Wτ ∧
        (∀ φν ∈ Wν, Gν Vν φν + dt * Dν Vν φν =
          -(rg / Sg) * L2n wg φν - ∑ i : Fin K, lam i * L2n (g i) φν) ∧
        (rg - rgn) / dt =
          (1 / (2 * Sg)) * L2n wg Vν + ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν ∧
        (∀ φτ ∈ Wτ, Gτ Vτ φτ + dt * Dτ Vτ φτ = -(rm / Sm) * L2n wm φτ) ∧
        (rm - rmn) / dt = (1 / (2 * Sm)) * L2n wm Vτ ∧
        (∀ i : Fin K, C i (updateCurve Vν Vτ) = 0) := by rfl

/-- Decomposition of `IsTimeDiscreteDualSAVStep` into `IsUnconstrainedLinearSAVPart` and the $K$
nonlinear global constraints $C_i(\bm{\gamma}^{n+1}) = 0$. -/
theorem isTimeDiscreteDualSAVStep_iff_unconstrained :
    IsTimeDiscreteDualSAVStep Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
        updateCurve C Vν Vτ rg rm lam ↔
      IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
        Vν Vτ rg rm lam ∧ (∀ i : Fin K, C i (updateCurve Vν Vτ) = 0) := by
  rw [isTimeDiscreteDualSAVStep_iff, isUnconstrainedLinearSAVPart_iff]; tauto

/-- Projection from a full constrained dual-SAV step to its unconstrained linear velocity-SAV
subsystem. -/
theorem IsTimeDiscreteDualSAVStep.toUnconstrainedLinearSAVPart
    (h : IsTimeDiscreteDualSAVStep Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      updateCurve C Vν Vτ rg rm lam) :
    IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam := (isTimeDiscreteDualSAVStep_iff_unconstrained.mp h).1

/-- Satisfaction of the nonlinear global constraints $C_i(\bm{\gamma}^{n+1}) = 0$ on the updated
curve. -/
theorem IsTimeDiscreteDualSAVStep.constraints_eq
    (h : IsTimeDiscreteDualSAVStep Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      updateCurve C Vν Vτ rg rm lam) :
    ∀ i : Fin K, C i (updateCurve Vν Vτ) = 0 :=
  (isTimeDiscreteDualSAVStep_iff_unconstrained.mp h).2

end StepProjections

end SchemePredicates

/-! ### 3. Discrete Energy-Balance Identities and Modified-Energy Dissipation -/

/-- Elementary algebraic polarization identity $2a(a - b) = a^2 - b^2 + (a - b)^2$ underlying the
backward-Euler SAV energy balance. -/
theorem two_mul_sub_eq_sq_sub_sq_add_sq (a b : ℝ) :
    2 * a * (a - b) = a ^ 2 - b ^ 2 + (a - b) ^ 2 := by ring

private lemma two_mul_one_div_two_mul (a S x : ℝ) :
    2 * a * ((1 / (2 * S)) * x) = (a / S) * x := by
  rw [show 2 * a * ((1 / (2 * S)) * x) = ((2 * a) / (2 * S)) * x by ring,
    mul_div_mul_left a S (by norm_num : (2 : ℝ) ≠ 0)]

section UnconstrainedDissipation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : ℕ}
  {Wν Wτ : Submodule ℝ V} {Gν Gτ Dν Dτ L2n : LinearMap.BilinForm ℝ V}
  {wg wm : V} {g : Fin K → V} {Sg Sm dt rgn rmn : ℝ}
  {Vν Vτ : V} {rg rm : ℝ} {lam : Fin K → ℝ}

private lemma rg_quadratic_quotient_eq (hdt : dt ≠ 0) (hrg : rg ≠ 0)
    (hstep : IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam) :
    (rg ^ 2 - rgn ^ 2 + (rg - rgn) ^ 2) / dt =
      (rg / Sg) * L2n wg Vν + ∑ i : Fin K, lam i * L2n (g i) Vν := by
  rcases (isUnconstrainedLinearSAVPart_iff.mp hstep) with ⟨_, _, _, hrg_eq, _, _⟩
  have hmul : (rg - rgn) / dt * dt =
      ((1 / (2 * Sg)) * L2n wg Vν + ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν) * dt := by
    rw [hrg_eq]
  rw [div_mul_cancel₀ _ hdt] at hmul
  have hsum : 2 * rg * ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν =
      ∑ i : Fin K, lam i * L2n (g i) Vν := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hrg]
  rw [← two_mul_sub_eq_sq_sub_sq_add_sq, hmul,
    show 2 * rg * (((1 / (2 * Sg)) * L2n wg Vν +
        ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν) * dt) =
      dt * (2 * rg * ((1 / (2 * Sg)) * L2n wg Vν) +
        2 * rg * ∑ i : Fin K, (lam i / (2 * rg)) * L2n (g i) Vν) by ring,
    two_mul_one_div_two_mul, hsum, mul_div_cancel_left₀ _ hdt]

private lemma rm_quadratic_quotient_eq (hdt : dt ≠ 0)
    (hstep : IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam) :
    (rm ^ 2 - rmn ^ 2 + (rm - rmn) ^ 2) / dt = (rm / Sm) * L2n wm Vτ := by
  rcases (isUnconstrainedLinearSAVPart_iff.mp hstep) with ⟨_, _, _, _, _, hrm_eq⟩
  have hmul : (rm - rmn) / dt * dt = ((1 / (2 * Sm)) * L2n wm Vτ) * dt := by rw [hrm_eq]
  rw [div_mul_cancel₀ _ hdt] at hmul
  rw [← two_mul_sub_eq_sq_sub_sq_add_sq, hmul,
    show 2 * rm * (((1 / (2 * Sm)) * L2n wm Vτ) * dt) =
      dt * (2 * rm * ((1 / (2 * Sm)) * L2n wm Vτ)) by ring,
    two_mul_one_div_two_mul, mul_div_cancel_left₀ _ hdt]

/-- Multiplying the geometric SAV update equation by $2 r_{\mathrm{g}}^{n+1}$ yields the discrete
quadratic difference identity matching the normal force and Lagrange multiplier pairings. -/
theorem time_discrete_rg_scaled_eq (hdt : dt ≠ 0) (hSg : Sg ≠ 0) (hrg : rg ≠ 0)
    (hstep : IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam) :
    (rg ^ 2 - rgn ^ 2 + (rg - rgn) ^ 2) / dt =
      (rg / Sg) * L2n wg Vν + ∑ i : Fin K, lam i * L2n (g i) Vν := by
  have hwg : 2 * rg * ((1 / (2 * Sg)) * L2n wg Vν) = (rg / Sg) * L2n wg Vν := by field_simp [hSg]
  rw [rg_quadratic_quotient_eq hdt hrg hstep, ← hwg, two_mul_one_div_two_mul]

/-- Multiplying the virtual mesh SAV update equation by $2 r_{\mathrm{m}}^{n+1}$ yields the
discrete quadratic difference identity matching the tangential mesh force pairing. -/
theorem time_discrete_rm_scaled_eq (hdt : dt ≠ 0) (hSm : Sm ≠ 0)
    (hstep : IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam) :
    (rm ^ 2 - rmn ^ 2 + (rm - rmn) ^ 2) / dt = (rm / Sm) * L2n wm Vτ := by
  have hwm : 2 * rm * ((1 / (2 * Sm)) * L2n wm Vτ) = (rm / Sm) * L2n wm Vτ := by field_simp [hSm]
  rw [rm_quadratic_quotient_eq hdt hstep, ← hwm, two_mul_one_div_two_mul]

/-- Exact discrete modified-energy balance for the constrained normal geometric subsystem: testing
the normal velocity equation with $\varphi_\nu = V_\nu^{n+1}$ cancels both the scaled geometric
driving force and all $K$ Lagrange multiplier terms against the $r_{\mathrm{g}}$ update. -/
theorem time_discrete_geometric_energy_balance (hdt : dt ≠ 0) (hrg : rg ≠ 0)
    (hstep : IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam) :
    (rg ^ 2 - rgn ^ 2) / dt + (rg - rgn) ^ 2 / dt + Gν Vν Vν + dt * Dν Vν Vν = 0 := by
  rcases (isUnconstrainedLinearSAVPart_iff.mp hstep) with ⟨hVν, _, hnorm, _, _, _⟩
  have htest := hnorm Vν hVν
  have hquad := rg_quadratic_quotient_eq hdt hrg hstep
  rw [add_div] at hquad
  linarith

/-- Exact discrete modified-energy balance for the tangential mesh subsystem: testing the
tangential velocity equation with $\varphi_\tau = V_\tau^{n+1}$ cancels the scaled tangential
driving force against the $r_{\mathrm{m}}$ update. -/
theorem time_discrete_mesh_energy_balance (hdt : dt ≠ 0)
    (hstep : IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam) :
    (rm ^ 2 - rmn ^ 2) / dt + (rm - rmn) ^ 2 / dt + Gτ Vτ Vτ + dt * Dτ Vτ Vτ = 0 := by
  rcases (isUnconstrainedLinearSAVPart_iff.mp hstep) with ⟨_, hVτ, _, _, htan, _⟩
  have htest := htan Vτ hVτ
  have hquad := rm_quadratic_quotient_eq hdt hstep
  rw [add_div] at hquad
  linarith

/-- Modified-energy dissipation for the unconstrained linear velocity-SAV subsystem alone: the
algebraic cancellation of the Lagrange multiplier and driving-force terms holds without invoking
the nonlinear global constraint equation $C_i(\bm{\gamma}^{n+1}) = 0$. -/
theorem unconstrained_modified_energy_dissipation
    (hdt : 0 < dt) (hSg : 0 < Sg) (hSm : 0 < Sm)
    (hGν : IsPosDefOn Gν Wν) (hGτ : IsPosDefOn Gτ Wτ)
    (hDν : IsPosSemidefOn Dν Wν) (hDτ : IsPosSemidefOn Dτ Wτ) (hrg : rg ≠ 0)
    (hstep : IsUnconstrainedLinearSAVPart Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      Vν Vτ rg rm lam) :
    ((rg ^ 2 - rgn ^ 2) / dt ≤ -Gν Vν Vν - dt * Dν Vν Vν ∧
        -Gν Vν Vν - dt * Dν Vν Vν ≤ 0) ∧
      ((rm ^ 2 - rmn ^ 2) / dt ≤ -Gτ Vτ Vτ - dt * Dτ Vτ Vτ ∧
        -Gτ Vτ Vτ - dt * Dτ Vτ Vτ ≤ 0) ∧
      rg ^ 2 ≤ rgn ^ 2 ∧ rm ^ 2 ≤ rmn ^ 2 := by
  have hscaled_g := time_discrete_rg_scaled_eq hdt.ne' hSg.ne' hrg hstep
  have hscaled_m := time_discrete_rm_scaled_eq hdt.ne' hSm.ne' hstep
  rcases (isUnconstrainedLinearSAVPart_iff.mp hstep) with ⟨hVν, hVτ, hnorm, _, htan, _⟩
  have htest_ν := hnorm Vν hVν
  have htest_τ := htan Vτ hVτ
  rw [add_div] at hscaled_g hscaled_m
  have hvar_g : 0 ≤ (rg - rgn) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt.le
  have hvar_m : 0 ≤ (rm - rmn) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt.le
  have hGν_nn := hGν.nonneg hVν
  have hDν_nn := mul_nonneg hdt.le (hDν.nonneg hVν)
  have hGτ_nn := hGτ.nonneg hVτ
  have hDτ_nn := mul_nonneg hdt.le (hDτ.nonneg hVτ)
  have hdiss_g : (rg ^ 2 - rgn ^ 2) / dt ≤ -Gν Vν Vν - dt * Dν Vν Vν := by linarith
  have hnonpos_g : -Gν Vν Vν - dt * Dν Vν Vν ≤ 0 := by linarith
  have hdiss_m : (rm ^ 2 - rmn ^ 2) / dt ≤ -Gτ Vτ Vτ - dt * Dτ Vτ Vτ := by linarith
  have hnonpos_m : -Gτ Vτ Vτ - dt * Dτ Vτ Vτ ≤ 0 := by linarith
  have hsub_g := mul_le_mul_of_nonneg_right (hdiss_g.trans hnonpos_g) hdt.le
  have hsub_m := mul_le_mul_of_nonneg_right (hdiss_m.trans hnonpos_m) hdt.le
  rw [div_mul_cancel₀ _ hdt.ne', zero_mul] at hsub_g hsub_m
  exact ⟨⟨hdiss_g, hnonpos_g⟩, ⟨hdiss_m, hnonpos_m⟩, by linarith, by linarith⟩

end UnconstrainedDissipation

section ConstrainedDissipation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Curve : Type*} {K : ℕ}
  {Wν Wτ : Submodule ℝ V} {Gν Gτ Dν Dτ L2n : LinearMap.BilinForm ℝ V}
  {wg wm : V} {g : Fin K → V} {Sg Sm dt rgn rmn : ℝ}
  {updateCurve : V → V → Curve} {C : Fin K → Curve → ℝ}
  {Vν Vτ : V} {rg rm : ℝ} {lam : Fin K → ℝ}

/-- Unconditional modified-energy dissipation for the zero-order stabilized semi-implicit
time-discrete dual-SAV scheme: when $r_{\mathrm{g}}^{n+1} \neq 0$, both the geometric modified SAV
energy $(r_{\mathrm{g}}^n)^2$ and the virtual mesh modified SAV energy $(r_{\mathrm{m}}^n)^2$
satisfy discrete metric-plus-stabilization dissipation inequalities and are nonincreasing for any
step size $\Delta t > 0$. -/
theorem time_discrete_modified_energy_dissipation
    (hdt : 0 < dt) (hSg : 0 < Sg) (hSm : 0 < Sm)
    (hGν : IsPosDefOn Gν Wν) (hGτ : IsPosDefOn Gτ Wτ)
    (hDν : IsPosSemidefOn Dν Wν) (hDτ : IsPosSemidefOn Dτ Wτ) (hrg : rg ≠ 0)
    (hstep : IsTimeDiscreteDualSAVStep Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      updateCurve C Vν Vτ rg rm lam) :
    ((rg ^ 2 - rgn ^ 2) / dt ≤ -Gν Vν Vν - dt * Dν Vν Vν ∧
        -Gν Vν Vν - dt * Dν Vν Vν ≤ 0) ∧
      ((rm ^ 2 - rmn ^ 2) / dt ≤ -Gτ Vτ Vτ - dt * Dτ Vτ Vτ ∧
        -Gτ Vτ Vτ - dt * Dτ Vτ Vτ ≤ 0) ∧
      rg ^ 2 ≤ rgn ^ 2 ∧ rm ^ 2 ≤ rmn ^ 2 :=
  unconstrained_modified_energy_dissipation hdt hSg hSm hGν hGτ hDν hDτ hrg
    hstep.toUnconstrainedLinearSAVPart

/-- Strict decrease $(r_{\mathrm{g}}^{n+1})^2 < (r_{\mathrm{g}}^n)^2$ of the modified geometric SAV
energy whenever the normal velocity $V_\nu^{n+1}$ is nonzero. -/
theorem time_discrete_geometric_strict_dissipation
    (hdt : 0 < dt) (hSg : 0 < Sg) (hGν : IsPosDefOn Gν Wν) (hDν : IsPosSemidefOn Dν Wν)
    (hrg : rg ≠ 0)
    (hstep : IsTimeDiscreteDualSAVStep Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      updateCurve C Vν Vτ rg rm lam) (hVν : Vν ≠ 0) :
    (rg ^ 2 - rgn ^ 2) / dt < 0 ∧ rg ^ 2 < rgn ^ 2 := by
  have hu := hstep.toUnconstrainedLinearSAVPart
  have hscaled := time_discrete_rg_scaled_eq hdt.ne' hSg.ne' hrg hu
  rcases (isUnconstrainedLinearSAVPart_iff.mp hu) with ⟨hVν_mem, _, hnorm, _, _, _⟩
  have htest := hnorm Vν hVν_mem
  rw [add_div] at hscaled
  have hvar : 0 ≤ (rg - rgn) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt.le
  have hGpos := hGν.pos hVν_mem hVν
  have hDnn := mul_nonneg hdt.le (hDν.nonneg hVν_mem)
  have hquot : (rg ^ 2 - rgn ^ 2) / dt < 0 := by linarith
  have hmul := mul_lt_mul_of_pos_right hquot hdt
  rw [div_mul_cancel₀ _ hdt.ne', zero_mul] at hmul
  exact ⟨hquot, by linarith⟩

/-- Strict decrease $(r_{\mathrm{m}}^{n+1})^2 < (r_{\mathrm{m}}^n)^2$ of the modified virtual mesh
SAV energy whenever the tangential velocity $V_\tau^{n+1}$ is nonzero. -/
theorem time_discrete_mesh_strict_dissipation
    (hdt : 0 < dt) (hSm : 0 < Sm) (hGτ : IsPosDefOn Gτ Wτ) (hDτ : IsPosSemidefOn Dτ Wτ)
    (hstep : IsTimeDiscreteDualSAVStep Wν Wτ Gν Gτ Dν Dτ L2n wg wm g Sg Sm dt rgn rmn
      updateCurve C Vν Vτ rg rm lam) (hVτ : Vτ ≠ 0) :
    (rm ^ 2 - rmn ^ 2) / dt < 0 ∧ rm ^ 2 < rmn ^ 2 := by
  have hu := hstep.toUnconstrainedLinearSAVPart
  have hscaled := time_discrete_rm_scaled_eq hdt.ne' hSm.ne' hu
  rcases (isUnconstrainedLinearSAVPart_iff.mp hu) with ⟨_, hVτ_mem, _, _, htan, _⟩
  have htest := htan Vτ hVτ_mem
  rw [add_div] at hscaled
  have hvar : 0 ≤ (rm - rmn) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt.le
  have hGpos := hGτ.pos hVτ_mem hVτ
  have hDnn := mul_nonneg hdt.le (hDτ.nonneg hVτ_mem)
  have hquot : (rm ^ 2 - rmn ^ 2) / dt < 0 := by linarith
  have hmul := mul_lt_mul_of_pos_right hquot hdt
  rw [div_mul_cancel₀ _ hdt.ne', zero_mul] at hmul
  exact ⟨hquot, by linarith⟩

end ConstrainedDissipation

/-- Multi-step cumulative dissipation and modified-energy monotonicity across any $n$-step
trajectory of the semi-implicit time-discrete dual-SAV scheme. -/
theorem time_discrete_multiStep_dissipation {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Curve : Type*} {K : ℕ}
    (Wν Wτ : ℕ → Submodule ℝ V) (Gν Gτ Dν Dτ L2 : ℕ → LinearMap.BilinForm ℝ V)
    (wg wm : ℕ → V) (g : ℕ → Fin K → V) (Sg Sm : ℕ → ℝ) (dt : ℝ)
    (updateCurve : ℕ → V → V → Curve) (C : Fin K → Curve → ℝ)
    (VνSeq VτSeq : ℕ → V) (rgSeq rmSeq : ℕ → ℝ) (lamSeq : ℕ → Fin K → ℝ)
    (n : ℕ) (hdt : 0 < dt)
    (hsteps : ∀ k < n,
      0 < Sg k ∧ 0 < Sm k ∧ IsPosDefOn (Gν k) (Wν k) ∧ IsPosDefOn (Gτ k) (Wτ k) ∧
      IsPosSemidefOn (Dν k) (Wν k) ∧ IsPosSemidefOn (Dτ k) (Wτ k) ∧ rgSeq (k + 1) ≠ 0 ∧
      IsTimeDiscreteDualSAVStep (Wν k) (Wτ k) (Gν k) (Gτ k) (Dν k) (Dτ k) (L2 k)
        (wg k) (wm k) (g k) (Sg k) (Sm k) dt (rgSeq k) (rmSeq k) (updateCurve k) C
        (VνSeq k) (VτSeq k) (rgSeq (k + 1)) (rmSeq (k + 1)) (lamSeq k)) :
    ∑ k ∈ Finset.range n,
        dt * (Gν k (VνSeq k) (VνSeq k) + dt * Dν k (VνSeq k) (VνSeq k)) ≤
        (rgSeq 0) ^ 2 - (rgSeq n) ^ 2 ∧
      ∑ k ∈ Finset.range n,
        dt * (Gτ k (VτSeq k) (VτSeq k) + dt * Dτ k (VτSeq k) (VτSeq k)) ≤
        (rmSeq 0) ^ 2 - (rmSeq n) ^ 2 ∧
      (rgSeq n) ^ 2 ≤ (rgSeq 0) ^ 2 ∧ (rmSeq n) ^ 2 ≤ (rmSeq 0) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hprev := ih fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)
    rcases hsteps m (Nat.lt_succ_self m) with ⟨hSg, hSm, hGν, hGτ, hDν, hDτ, hrg, hst⟩
    have hone := time_discrete_modified_energy_dissipation hdt hSg hSm hGν hGτ hDν hDτ hrg hst
    have hg := mul_le_mul_of_nonneg_left hone.1.1 hdt.le
    have hm := mul_le_mul_of_nonneg_left hone.2.1.1 hdt.le
    rw [mul_div_cancel₀ _ hdt.ne'] at hg hm
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ⟨by linarith [hprev.1], by linarith [hprev.2],
      hone.2.2.1.trans hprev.2.2.1, hone.2.2.2.trans hprev.2.2.2⟩

/-! ### 4. Concrete Intended-Domain Instantiation on a Closed Planar Curve -/

section ConcreteNonVacuity

private lemma closedCircleUnit_planarUnitTangent (ρ : ℝ) :
    EuclideanGeometry.planarUnitTangent (closedCircleCurve 1) ρ =
      WithLp.toLp 2 ![-Real.sin (2 * Real.pi * ρ), Real.cos (2 * Real.pi * ρ)] := by
  rw [EuclideanGeometry.planarUnitTangent_def, ← curveSpeed_def,
    curveSpeed_closedCircleCurve zero_lt_one ρ, (hasDerivAt_closedCircleCurve 1 ρ).deriv]
  have hne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  ext i; fin_cases i
  · change (2 * Real.pi * 1)⁻¹ * -(2 * Real.pi * 1 * Real.sin (2 * Real.pi * ρ)) =
      -Real.sin (2 * Real.pi * ρ)
    field_simp [hne]
  · change (2 * Real.pi * 1)⁻¹ * (2 * Real.pi * 1 * Real.cos (2 * Real.pi * ρ)) =
      Real.cos (2 * Real.pi * ρ)
    field_simp [hne]

private lemma pythagorean_circle_step_curveLength :
    curveLength (intrinsicCurveUpdate (closedCircleCurve 1) (2 / 5 : ℝ)
        (ContinuousMap.const ℝ (1 : ℝ)) (ContinuousMap.const ℝ (2 : ℝ))) =
      curveLength (closedCircleCurve 1) := by
  let γ1 := intrinsicCurveUpdate (closedCircleCurve 1) (2 / 5 : ℝ)
    (ContinuousMap.const ℝ (1 : ℝ)) (ContinuousMap.const ℝ (2 : ℝ))
  have hγ1_coord : γ1 = fun ρ ↦
      ((3 / 5 : ℝ) * Real.cos (2 * Real.pi * ρ) - (4 / 5 : ℝ) * Real.sin (2 * Real.pi * ρ)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      ((3 / 5 : ℝ) * Real.sin (2 * Real.pi * ρ) + (4 / 5 : ℝ) * Real.cos (2 * Real.pi * ρ)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext ρ i; fin_cases i <;>
      simp [γ1, intrinsicCurveUpdate_apply, closedCircleCurve_def,
        planarUnitNormal_closedCircleCurve zero_lt_one ρ, closedCircleUnit_planarUnitTangent ρ,
        EuclideanSpace.basisFun_apply] <;> ring
  have hspeed : ∀ ρ : ℝ, curveSpeed γ1 ρ = 2 * Real.pi := fun ρ ↦ by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![-(2 * Real.pi) * ((3 / 5 : ℝ) * Real.sin (2 * Real.pi * ρ) +
          (4 / 5 : ℝ) * Real.cos (2 * Real.pi * ρ)),
        (2 * Real.pi) * ((3 / 5 : ℝ) * Real.cos (2 * Real.pi * ρ) -
          (4 / 5 : ℝ) * Real.sin (2 * Real.pi * ρ))]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 * Real.pi)
    have hd0 : HasDerivAt (fun s : ℝ ↦
        (3 / 5 : ℝ) * Real.cos (2 * Real.pi * s) - (4 / 5 : ℝ) * Real.sin (2 * Real.pi * s))
        (v 0) ρ := by
      convert (hlin.cos.const_mul (3 / 5 : ℝ)).sub (hlin.sin.const_mul (4 / 5 : ℝ)) using 1
      simp [v]; ring
    have hd1 : HasDerivAt (fun s : ℝ ↦
        (3 / 5 : ℝ) * Real.sin (2 * Real.pi * s) + (4 / 5 : ℝ) * Real.cos (2 * Real.pi * s))
        (v 1) ρ := by
      convert (hlin.sin.const_mul (3 / 5 : ℝ)).add (hlin.cos.const_mul (4 / 5 : ℝ)) using 1
      simp [v]; ring
    have hdγ1 : HasDerivAt γ1 v ρ := by
      rw [hγ1_coord]
      convert (hd0.smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
        (hd1.smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1)) using 1
      ext i; fin_cases i <;> simp [v, EuclideanSpace.basisFun_apply]
    rw [curveSpeed_def, hdγ1.deriv]
    have hnsq : ‖v‖ ^ 2 = (2 * Real.pi) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linear_combination (2 * Real.pi) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * ρ)
    nlinarith [norm_nonneg v, Real.two_pi_pos]
  change curveLength γ1 = curveLength (closedCircleCurve 1)
  rw [curveLength_def, curveLength_closedCircleCurve zero_lt_one,
    show (fun ρ ↦ curveSpeed γ1 ρ) = fun _ ↦ 2 * Real.pi from funext hspeed]
  simp

/-- Concrete intended-domain non-vacuity on the closed unit circle $\bm{\gamma}_1$: over
$C(\mathbb{R}, \mathbb{R})$ with admissible space `periodicContinuousSubmodule`, $L^2(\bm{\gamma})$
metric `curveL2BilinForm`, strictly positive stabilization $\frac{5}{2}\,\mathcal{G}_{L^2}$,
Helfrich normal driving force, positive geometric and mesh SAV scalars `savScalar`, exact perimeter
constraint $C_0(\bm{\gamma}) = L(\bm{\gamma}) - L(\bm{\gamma}_1)$ ($K = 1$), and $\Delta t = 2/5 >
0$, all hypotheses of `time_discrete_modified_energy_dissipation` are jointly satisfied by nonzero
velocities $V_\nu \neq 0$, $V_\tau \neq 0$ with strict modified-energy decay
$(r_{\mathrm{g}}^{n+1})^2 < (r_{\mathrm{g}}^n)^2$ and
$(r_{\mathrm{m}}^{n+1})^2 < (r_{\mathrm{m}}^n)^2$. -/
theorem exists_concrete_timeDiscreteDualSAVStep :
    let γn := closedCircleCurve 1
    let W := periodicContinuousSubmodule
    let G := curveL2BilinForm (isClosedRegularCurve_closedCircleCurve zero_lt_one)
    let D := (5 / 2 : ℝ) • G
    let Sg := savScalar (helfrichEnergy 3) 1 γn
    let Sm := savScalar (meshDirichletEnergy (fun _ ↦ 1)) 1 γn
    let dt : ℝ := 2 / 5
    let updateCurve : C(ℝ, ℝ) → C(ℝ, ℝ) → (ℝ → EuclideanSpace ℝ (Fin 2)) :=
      fun Vν Vτ ↦ intrinsicCurveUpdate γn dt Vν Vτ
    let C : Fin 1 → (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun _ γ ↦ curveLength γ - curveLength γn
    ∃ (wg wm : C(ℝ, ℝ)) (g : Fin 1 → C(ℝ, ℝ)) (rgn rmn : ℝ)
      (Vν Vτ : C(ℝ, ℝ)) (rg rm : ℝ) (lam : Fin 1 → ℝ),
      (∀ ρ : ℝ, wg ρ = helfrichNormalForce 3 γn ρ) ∧ 0 < dt ∧ 0 < Sg ∧ 0 < Sm ∧
      IsPosDefOn G W ∧ IsPosSemidefOn D W ∧ rg ≠ 0 ∧ Vν ≠ 0 ∧ Vτ ≠ 0 ∧
      IsTimeDiscreteDualSAVStep W W G G D D G wg wm g Sg Sm dt rgn rmn
        updateCurve C Vν Vτ rg rm lam ∧ rg ^ 2 < rgn ^ 2 ∧ rm ^ 2 < rmn ^ 2 := by
  intro γn W G D Sg Sm dt updateCurve C
  let oneC : C(ℝ, ℝ) := ContinuousMap.const ℝ (1 : ℝ)
  have hdt : 0 < dt := by norm_num [dt]
  have hSg : 0 < Sg :=
    savScalar_pos (add_pos_of_nonneg_of_pos (helfrichEnergy_nonneg 3 γn) zero_lt_one)
  have hSm : 0 < Sm := savScalar_pos
    (add_pos_of_nonneg_of_pos (meshDirichletEnergy_nonneg (fun _ _ ↦ zero_le_one) γn) zero_lt_one)
  have hG : IsPosDefOn G W :=
    isPosDefOn_curveL2BilinForm (isClosedRegularCurve_closedCircleCurve zero_lt_one)
  have hD : IsPosSemidefOn D W := hG.isPosSemidefOn.smul (by norm_num)
  let wg : C(ℝ, ℝ) := (-4 : ℝ) • oneC
  let wm : C(ℝ, ℝ) := (-4 * Sm) • oneC
  let Vτ : C(ℝ, ℝ) := (2 : ℝ) • oneC
  let lam : Fin 1 → ℝ := fun _ ↦ 4 / Sg - 2
  let rgn : ℝ := 1 + dt * G oneC oneC
  let rmn : ℝ := 1 + 4 * dt * G oneC oneC
  have hVν_ne : oneC ≠ 0 := fun h0 ↦ by
    have h1 : oneC 0 = 0 := by rw [h0]; rfl
    norm_num [oneC] at h1
  have hVτ_ne : Vτ ≠ 0 := fun h0 ↦ by
    have h1 : Vτ 0 = 0 := by rw [h0]; rfl
    norm_num [Vτ, oneC] at h1
  have hone_mem : oneC ∈ W := (mem_periodicContinuousSubmodule_iff oneC).mpr fun _ ↦ rfl
  have hstep : IsTimeDiscreteDualSAVStep W W G G D D G wg wm (fun _ ↦ oneC) Sg Sm dt rgn rmn
      updateCurve C oneC Vτ 1 1 lam := by
    rw [isTimeDiscreteDualSAVStep_iff]
    refine ⟨hone_mem, W.smul_mem 2 hone_mem, ?_, ?_, ?_, ?_, ?_⟩
    · intro φν _
      simp only [D, wg, lam, dt, Fin.sum_univ_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hSg.ne']; ring
    · simp only [wg, rgn, lam, dt, Fin.sum_univ_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hSg.ne']; ring
    · intro φτ _
      simp only [D, wm, Vτ, dt, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hSm.ne']; ring
    · simp only [wm, Vτ, rmn, dt, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hSm.ne']; ring
    · intro i; fin_cases i
      change curveLength (intrinsicCurveUpdate γn (2 / 5 : ℝ) oneC (Vτ : ℝ → ℝ)) -
        curveLength γn = 0
      rw [show (Vτ : ℝ → ℝ) = ContinuousMap.const ℝ (2 : ℝ) from by ext ρ; simp [Vτ, oneC],
        sub_eq_zero]
      exact pythagorean_circle_step_curveLength
  exact ⟨wg, wm, fun _ ↦ oneC, rgn, rmn, oneC, Vτ, 1, 1, lam,
    fun ρ ↦ by
      rw [ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.const_apply, smul_eq_mul,
        helfrichNormalForce_closedCircleCurve zero_lt_one 3 ρ]; norm_num,
    hdt, hSg, hSm, hG, hD, one_ne_zero, hVν_ne, hVτ_ne, hstep,
    (time_discrete_geometric_strict_dissipation hdt hSg hG hD one_ne_zero hstep hVν_ne).2,
    (time_discrete_mesh_strict_dissipation hdt hSm hG hD hstep hVτ_ne).2⟩

end ConcreteNonVacuity

end Papers.arxiv_2605_11721
