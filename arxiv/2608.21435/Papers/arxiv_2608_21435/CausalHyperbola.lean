module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia-Maria Daia, "Complex-Time
   Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering",
   arXiv:2608.21435 (v1), https://arxiv.org/abs/2608.21435v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2608_21435.Metric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Hyperbolic Sections of the Complexified Null Boundary (`arXiv:2608.21435v1`)

This module formalizes Section 5 of Iulia-Maria Daia, *Complex-Time Parametrization of
Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering* (`arXiv:2608.21435v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsClassicalTimelike`, `IsClassicalLightlike`, `IsClassicalSpacelike`,
  `classicalCausal_trichotomy`, `classicalCausal_pairwise_disjoint`,
  `isClassicalLightlike_2d_factor_iff`, `isClassicalTimelike_2d_speed_iff`,
  `isClassicalLightlike_2d_speed_iff`, `isClassicalSpacelike_2d_speed_iff`,
  `origin_isClassicalLightlike`, `classicalTimelike_future_or_past`: the classical `(3+1)`D
  and `(1+1)`D Minkowski causal partition, null-line factorization `dx = ± c dt`, speed bounds
  `|dx / dt| < c`, `= c`, `> c`, and separation of future/past cones at the lightlike origin.
* `complexTimeInterval_ne_ofReal_re`, `IsExtendedTimelike`, `IsExtendedLightlike`,
  `IsExtendedSpacelike`, `isExtendedTimelike_2d_iff`, `isExtendedLightlike_2d_iff`,
  `isExtendedSpacelike_2d_iff`, `extendedCausal_trichotomy`, `extendedCausal_pairwise_disjoint`,
  `isExtendedTimelike_zero_dκ_iff`, `isExtendedLightlike_zero_dκ_iff`,
  `isExtendedSpacelike_zero_dκ_iff`: extended causal classification via `Re(ds^2)` when
  `Im(ds^2) ≠ 0`, `2D` cross-section inequalities, and exact `dκ = 0` reduction.
* `isExtendedLightlike_null_hyperbola`, `isExtendedLightlike_div_iff`,
  `isExtendedLightlike_hyperboloid_iff`, `lightHyperboloid_sheets`,
  `lightHyperboloid_sheets_disjoint`, `lightHyperbola_vertices`,
  `lightHyperboloid_temporal_gap_spacelike`, `lightHyperbola_strict_cone_bound`,
  `lightHyperbolaBranch`, `isExtendedLightlike_eq_branch_iff`, `lightHyperbola_asymptotic_cone`,
  `lightHyperbola_zero_depth_iff`: transformation of the null cone at nonzero auxiliary depth
  `κ₀` into a vertical light hyperbola (and two-sheeted hyperboloid in `(t, x, y)`), disjoint
  future/past sheets separated by a spacelike temporal gap `-|κ₀| < t < |κ₀|`, strict subluminal
  cone bound `|x| < c |t|`, asymptotic convergence `x₊(t) / t → c` and `c t - x₊(t) → 0` as
  `t → ∞`, and `κ₀ = 0` collapse to the classical lightcone.
* `isExtendedLightlike_velocity_eq`, `isExtendedTimelike_velocity_lt`,
  `spatial_velocity_le_of_extendedLightlike`, `spatial_velocity_strict_lt_of_aux_traversal`,
  `isExtendedSpacelike_sub_iff`, `isExtendedSpacelike_div_iff`, `origin_mem_extendedSpacelike`,
  `origin_mem_extendedSpacelike_iff`: combined complex-time velocity relation
  `c^2 = (dx / dt)^2 + c^2 (dκ / dt)^2`, strict spatial slowdown under auxiliary traversal, and
  absorption of the physical spacetime origin `(t = 0, x = 0)` into Elsewhere when `κ₀ ≠ 0`.

## Source correspondence

* Section 5.1 (`\label{Sec:standardlightcone}`, lines 740–819, inline TikZ lightcone figure at
  lines 789–818): `IsClassicalTimelike` through `isClassicalSpacelike_zero_dt_iff`.
* Section 5.2 (`\label{Sec:lighthyperbola}`, lines 820–863, Eq. `\eqref{lightlike}`):
  `complexTimeInterval_ne_ofReal_re` through `isExtendedSpacelike_zero_dκ_iff`.
* Section 5.2 macroscopic light hyperbola, two-sheeted hyperboloid, asymptotic cones, and
  Correspondence Principle (lines 864–930, Eq. `\eqref{null}`, Fig. `\ref{hyperbola}` inline
  TikZ figure at lines 899–927): `isExtendedLightlike_null_hyperbola` through
  `lightHyperbolaBranch_zero_depth`.
* Section 5.2 combined velocity limit and physical origin in Elsewhere (lines 931–951):
  `isExtendedLightlike_velocity_eq` through `origin_mem_extendedSpacelike_iff`.
-/

public section

namespace Papers.arxiv_2608_21435

open Filter

/-! ### Classical (3+1)D and (1+1)D Causal Baseline -/

/-- Classical `(3+1)`D timelike causal condition `ds^2 < 0` with respect to `minkowskiMetric4`. -/
def IsClassicalTimelike (c dt dx dy dz : ℝ) : Prop :=
  Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] < 0

theorem isClassicalTimelike_def (c dt dx dy dz : ℝ) :
    IsClassicalTimelike c dt dx dy dz =
      (Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] < 0) := by
  rfl

/-- Classical `(3+1)`D lightlike (null) boundary condition `ds^2 = 0` with respect to
`minkowskiMetric4`. -/
def IsClassicalLightlike (c dt dx dy dz : ℝ) : Prop :=
  Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] = 0

theorem isClassicalLightlike_def (c dt dx dy dz : ℝ) :
    IsClassicalLightlike c dt dx dy dz =
      (Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] = 0) := by
  rfl

/-- Classical `(3+1)`D spacelike (Elsewhere) condition `ds^2 > 0` with respect to
`minkowskiMetric4`. -/
def IsClassicalSpacelike (c dt dx dy dz : ℝ) : Prop :=
  0 < Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz]

theorem isClassicalSpacelike_def (c dt dx dy dz : ℝ) :
    IsClassicalSpacelike c dt dx dy dz =
      (0 < Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz]) := by
  rfl

/-- Coordinate characterization `dx^2 + dy^2 + dz^2 < c^2 dt^2` of the classical `(3+1)`D
timelike region. -/
@[simp]
theorem isClassicalTimelike_iff (c dt dx dy dz : ℝ) :
    IsClassicalTimelike c dt dx dy dz ↔ dx ^ 2 + dy ^ 2 + dz ^ 2 < c ^ 2 * dt ^ 2 := by
  rw [isClassicalTimelike_def, minkowskiMetric4_interval]; constructor <;> intro h <;> linarith

/-- Coordinate characterization `dx^2 + dy^2 + dz^2 = c^2 dt^2` of the classical `(3+1)`D
lightlike boundary. -/
@[simp]
theorem isClassicalLightlike_iff (c dt dx dy dz : ℝ) :
    IsClassicalLightlike c dt dx dy dz ↔ dx ^ 2 + dy ^ 2 + dz ^ 2 = c ^ 2 * dt ^ 2 := by
  rw [isClassicalLightlike_def, minkowskiMetric4_interval]; constructor <;> intro h <;> linarith

/-- Coordinate characterization `c^2 dt^2 < dx^2 + dy^2 + dz^2` of the classical `(3+1)`D
spacelike Elsewhere region. -/
@[simp]
theorem isClassicalSpacelike_iff (c dt dx dy dz : ℝ) :
    IsClassicalSpacelike c dt dx dy dz ↔ c ^ 2 * dt ^ 2 < dx ^ 2 + dy ^ 2 + dz ^ 2 := by
  rw [isClassicalSpacelike_def, minkowskiMetric4_interval]; constructor <;> intro h <;> linarith

/-- In the `(1+1)`D cross-section (`dy = 0`, `dz = 0`), an interval is classical timelike if
and only if `dx^2 < c^2 dt^2`. -/
theorem isClassicalTimelike_2d_iff (c dt dx : ℝ) :
    IsClassicalTimelike c dt dx 0 0 ↔ dx ^ 2 < c ^ 2 * dt ^ 2 := by simp

/-- In the `(1+1)`D cross-section (`dy = 0`, `dz = 0`), an interval is classical lightlike if
and only if `dx^2 = c^2 dt^2`. -/
theorem isClassicalLightlike_2d_iff (c dt dx : ℝ) :
    IsClassicalLightlike c dt dx 0 0 ↔ dx ^ 2 = c ^ 2 * dt ^ 2 := by simp

/-- In the `(1+1)`D cross-section (`dy = 0`, `dz = 0`), an interval is classical spacelike if
and only if `c^2 dt^2 < dx^2`. -/
theorem isClassicalSpacelike_2d_iff (c dt dx : ℝ) :
    IsClassicalSpacelike c dt dx 0 0 ↔ c ^ 2 * dt ^ 2 < dx ^ 2 := by simp

/-- Every classical `(3+1)`D displacement is timelike, lightlike, or spacelike. -/
theorem classicalCausal_trichotomy (c dt dx dy dz : ℝ) :
    IsClassicalTimelike c dt dx dy dz ∨ IsClassicalLightlike c dt dx dy dz ∨
      IsClassicalSpacelike c dt dx dy dz := by
  simp only [isClassicalTimelike_iff, isClassicalLightlike_iff, isClassicalSpacelike_iff]
  exact lt_trichotomy (dx ^ 2 + dy ^ 2 + dz ^ 2) (c ^ 2 * dt ^ 2)

/-- The classical timelike, lightlike, and spacelike causal classes are pairwise disjoint. -/
theorem classicalCausal_pairwise_disjoint (c dt dx dy dz : ℝ) :
    ¬(IsClassicalTimelike c dt dx dy dz ∧ IsClassicalLightlike c dt dx dy dz) ∧
      ¬(IsClassicalTimelike c dt dx dy dz ∧ IsClassicalSpacelike c dt dx dy dz) ∧
      ¬(IsClassicalLightlike c dt dx dy dz ∧ IsClassicalSpacelike c dt dx dy dz) := by
  simp only [isClassicalTimelike_iff, isClassicalLightlike_iff, isClassicalSpacelike_iff]
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;> linarith

/-- The `(1+1)`D classical null boundary factors into the two intersecting null lines
`dx = c dt` and `dx = -c dt`. -/
theorem isClassicalLightlike_2d_factor_iff (c dt dx : ℝ) :
    IsClassicalLightlike c dt dx 0 0 ↔ dx = c * dt ∨ dx = -(c * dt) := by
  rw [isClassicalLightlike_2d_iff, ← mul_pow, sq_eq_sq_iff_eq_or_eq_neg]

/-- For `0 < c` and `dt ≠ 0`, a `(1+1)`D displacement is classical timelike if and only if its
coordinate speed `|dx / dt|` is strictly subluminal (`|dx / dt| < c`). -/
theorem isClassicalTimelike_2d_speed_iff {c dt dx : ℝ} (hc : 0 < c) (hdt : dt ≠ 0) :
    IsClassicalTimelike c dt dx 0 0 ↔ |dx / dt| < c := by
  rw [isClassicalTimelike_2d_iff, ← div_lt_iff₀ (sq_pos_of_ne_zero hdt), ← div_pow,
    ← sq_abs (dx / dt), sq_lt_sq₀ (abs_nonneg _) hc.le]

/-- For `0 < c` and `dt ≠ 0`, a `(1+1)`D displacement is classical lightlike if and only if its
coordinate speed equals `c` (`|dx / dt| = c`). -/
theorem isClassicalLightlike_2d_speed_iff {c dt dx : ℝ} (hc : 0 < c) (hdt : dt ≠ 0) :
    IsClassicalLightlike c dt dx 0 0 ↔ |dx / dt| = c := by
  rw [isClassicalLightlike_2d_iff, ← div_eq_iff (pow_ne_zero 2 hdt), ← div_pow,
    ← sq_abs (dx / dt), sq_eq_sq₀ (abs_nonneg _) hc.le]

/-- For `0 < c` and `dt ≠ 0`, a `(1+1)`D displacement is classical spacelike if and only if its
coordinate speed exceeds `c` (`c < |dx / dt|`). -/
theorem isClassicalSpacelike_2d_speed_iff {c dt dx : ℝ} (hc : 0 < c) (hdt : dt ≠ 0) :
    IsClassicalSpacelike c dt dx 0 0 ↔ c < |dx / dt| := by
  rw [isClassicalSpacelike_2d_iff, ← lt_div_iff₀ (sq_pos_of_ne_zero hdt), ← div_pow,
    ← sq_abs (dx / dt), sq_lt_sq₀ hc.le (abs_nonneg _)]

/-- In classical Minkowski spacetime, the spacetime origin `(dt = 0, dx = dy = dz = 0)` lies on
the lightlike vertex. -/
theorem origin_isClassicalLightlike (c : ℝ) : IsClassicalLightlike c 0 0 0 0 := by simp

/-- No simultaneous (`dt = 0`) displacement lies in the classical timelike region. -/
theorem not_isClassicalTimelike_zero_dt (c dx dy dz : ℝ) :
    ¬IsClassicalTimelike c 0 dx dy dz := by
  simp only [isClassicalTimelike_iff, mul_zero, zero_pow (by norm_num : 2 ≠ 0), not_lt]
  positivity

/-- Every classical timelike displacement belongs strictly to either the causal future (`0 < dt`)
or the causal past (`dt < 0`), separated by the lightlike vertex at `dt = 0`. -/
theorem classicalTimelike_future_or_past {c dt dx dy dz : ℝ}
    (h : IsClassicalTimelike c dt dx dy dz) : 0 < dt ∨ dt < 0 := by
  have hne : dt ≠ 0 := fun h0 ↦ not_isClassicalTimelike_zero_dt c dx dy dz (h0 ▸ h)
  exact hne.lt_or_gt.symm

/-- On the simultaneous hyperplane `dt = 0`, every nonzero spatial displacement lies in the
classical Elsewhere (`IsClassicalSpacelike`) region. -/
theorem isClassicalSpacelike_zero_dt_iff (c dx dy dz : ℝ) :
    IsClassicalSpacelike c 0 dx dy dz ↔ dx ≠ 0 ∨ dy ≠ 0 ∨ dz ≠ 0 := by
  rw [isClassicalSpacelike_iff]
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hall; push Not at hall; rcases hall with ⟨rfl, rfl, rfl⟩; norm_num at h
  · rintro (h | h | h)
    · linarith [sq_pos_of_ne_zero h, sq_nonneg dy, sq_nonneg dz]
    · linarith [sq_pos_of_ne_zero h, sq_nonneg dx, sq_nonneg dz]
    · linarith [sq_pos_of_ne_zero h, sq_nonneg dx, sq_nonneg dy]

/-! ### Extended Causal Regions in the Complex Temporal Plane -/

/-- When `c ≠ 0`, `dt ≠ 0`, and `dκ ≠ 0`, the complexified line element is strictly non-real
(`ds^2 ≠ Re(ds^2)` in `ℂ`), motivating causal classification via `Re(ds^2)`. -/
theorem complexTimeInterval_ne_ofReal_re {c dt dκ : ℝ} (hc : c ≠ 0) (hdt : dt ≠ 0)
    (hdκ : dκ ≠ 0) (dx dy dz : ℝ) :
    complexTimeInterval c dt dx dy dz dκ ≠
      ((complexTimeInterval c dt dx dy dz dκ).re : ℂ) := by
  intro heq
  have him := congrArg Complex.im heq
  rw [Complex.ofReal_im] at him
  exact complexTimeInterval_im_ne_zero hc hdt hdκ dx dy dz him

/-- Extended timelike causal condition `Re(ds^2) < 0` in complexified Minkowski spacetime. -/
def IsExtendedTimelike (c dt dx dy dz dκ : ℝ) : Prop :=
  (complexTimeInterval c dt dx dy dz dκ).re < 0

theorem isExtendedTimelike_def (c dt dx dy dz dκ : ℝ) :
    IsExtendedTimelike c dt dx dy dz dκ =
      ((complexTimeInterval c dt dx dy dz dκ).re < 0) := by rfl

/-- Extended lightlike (null) causal condition `Re(ds^2) = 0` in complexified Minkowski
spacetime. -/
def IsExtendedLightlike (c dt dx dy dz dκ : ℝ) : Prop :=
  (complexTimeInterval c dt dx dy dz dκ).re = 0

theorem isExtendedLightlike_def (c dt dx dy dz dκ : ℝ) :
    IsExtendedLightlike c dt dx dy dz dκ =
      ((complexTimeInterval c dt dx dy dz dκ).re = 0) := by rfl

/-- Extended spacelike (Elsewhere) causal condition `Re(ds^2) > 0` in complexified Minkowski
spacetime. -/
def IsExtendedSpacelike (c dt dx dy dz dκ : ℝ) : Prop :=
  0 < (complexTimeInterval c dt dx dy dz dκ).re

theorem isExtendedSpacelike_def (c dt dx dy dz dκ : ℝ) :
    IsExtendedSpacelike c dt dx dy dz dκ =
      (0 < (complexTimeInterval c dt dx dy dz dκ).re) := by rfl

/-- Evaluation of the coupled `5 × 5` metric tensor `extendedMetric5` reproduces the real part
governing extended causal regions. -/
theorem extendedMetric5_interval_re (c dt dx dy dz dκ : ℝ) :
    (Matrix.toBilin' extendedMetric5
        ![(c * dt : ℂ), dx, dy, dz, c * dκ] ![(c * dt : ℂ), dx, dy, dz, c * dκ]).re =
      (complexTimeInterval c dt dx dy dz dκ).re := by
  rw [extendedMetric5_interval]

/-- Full `(3+1+1)`D characterization `c^2 dκ^2 + dx^2 + dy^2 + dz^2 < c^2 dt^2` of the extended
timelike region. -/
@[simp]
theorem isExtendedTimelike_iff (c dt dx dy dz dκ : ℝ) :
    IsExtendedTimelike c dt dx dy dz dκ ↔
      c ^ 2 * dκ ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 < c ^ 2 * dt ^ 2 := by
  rw [isExtendedTimelike_def, complexTimeInterval_re]; constructor <;> intro h <;> linarith

/-- Full `(3+1+1)`D characterization `c^2 dt^2 = c^2 dκ^2 + dx^2 + dy^2 + dz^2` of the extended
lightlike boundary. -/
@[simp]
theorem isExtendedLightlike_iff (c dt dx dy dz dκ : ℝ) :
    IsExtendedLightlike c dt dx dy dz dκ ↔
      c ^ 2 * dt ^ 2 = c ^ 2 * dκ ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 := by
  rw [isExtendedLightlike_def, complexTimeInterval_re]; constructor <;> intro h <;> linarith

/-- Full `(3+1+1)`D characterization `c^2 dt^2 < c^2 dκ^2 + dx^2 + dy^2 + dz^2` of the extended
spacelike Elsewhere region. -/
@[simp]
theorem isExtendedSpacelike_iff (c dt dx dy dz dκ : ℝ) :
    IsExtendedSpacelike c dt dx dy dz dκ ↔
      c ^ 2 * dt ^ 2 < c ^ 2 * dκ ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 := by
  rw [isExtendedSpacelike_def, complexTimeInterval_re]; constructor <;> intro h <;> linarith

/-- In the `2D` cross-section (`dy = 0`, `dz = 0`), an interval is extended timelike if and only
if `c^2 dκ^2 + dx^2 < c^2 dt^2`. -/
theorem isExtendedTimelike_2d_iff (c dt dx dκ : ℝ) :
    IsExtendedTimelike c dt dx 0 0 dκ ↔ c ^ 2 * dκ ^ 2 + dx ^ 2 < c ^ 2 * dt ^ 2 := by simp

/-- In the `2D` cross-section (`dy = 0`, `dz = 0`), an interval is extended lightlike if and
only if `c^2 dt^2 = c^2 dκ^2 + dx^2`. -/
theorem isExtendedLightlike_2d_iff (c dt dx dκ : ℝ) :
    IsExtendedLightlike c dt dx 0 0 dκ ↔ c ^ 2 * dt ^ 2 = c ^ 2 * dκ ^ 2 + dx ^ 2 := by simp

/-- In the `2D` cross-section (`dy = 0`, `dz = 0`), an interval is extended spacelike if and
only if `c^2 dt^2 < c^2 dκ^2 + dx^2`. -/
theorem isExtendedSpacelike_2d_iff (c dt dx dκ : ℝ) :
    IsExtendedSpacelike c dt dx 0 0 dκ ↔ c ^ 2 * dt ^ 2 < c ^ 2 * dκ ^ 2 + dx ^ 2 := by simp

/-- Every displacement in extended complex-time spacetime is extended timelike, extended
lightlike, or extended spacelike. -/
theorem extendedCausal_trichotomy (c dt dx dy dz dκ : ℝ) :
    IsExtendedTimelike c dt dx dy dz dκ ∨ IsExtendedLightlike c dt dx dy dz dκ ∨
      IsExtendedSpacelike c dt dx dy dz dκ := by
  rw [isExtendedTimelike_def, isExtendedLightlike_def, isExtendedSpacelike_def]
  exact lt_trichotomy (complexTimeInterval c dt dx dy dz dκ).re 0

/-- The extended timelike, lightlike, and spacelike causal classes are pairwise disjoint. -/
theorem extendedCausal_pairwise_disjoint (c dt dx dy dz dκ : ℝ) :
    ¬(IsExtendedTimelike c dt dx dy dz dκ ∧ IsExtendedLightlike c dt dx dy dz dκ) ∧
      ¬(IsExtendedTimelike c dt dx dy dz dκ ∧ IsExtendedSpacelike c dt dx dy dz dκ) ∧
      ¬(IsExtendedLightlike c dt dx dy dz dκ ∧ IsExtendedSpacelike c dt dx dy dz dκ) := by
  rw [isExtendedTimelike_def, isExtendedLightlike_def, isExtendedSpacelike_def]
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;> linarith

/-- Setting `dκ = 0` reduces `IsExtendedTimelike` to `IsClassicalTimelike`. -/
theorem isExtendedTimelike_zero_dκ_iff (c dt dx dy dz : ℝ) :
    IsExtendedTimelike c dt dx dy dz 0 ↔ IsClassicalTimelike c dt dx dy dz := by
  rw [isExtendedTimelike_def, complexTimeInterval_zero_dκ, Complex.ofReal_re,
    isClassicalTimelike_def]

/-- Setting `dκ = 0` reduces `IsExtendedLightlike` to `IsClassicalLightlike`. -/
theorem isExtendedLightlike_zero_dκ_iff (c dt dx dy dz : ℝ) :
    IsExtendedLightlike c dt dx dy dz 0 ↔ IsClassicalLightlike c dt dx dy dz := by
  rw [isExtendedLightlike_def, complexTimeInterval_zero_dκ, Complex.ofReal_re,
    isClassicalLightlike_def]

/-- Setting `dκ = 0` reduces `IsExtendedSpacelike` to `IsClassicalSpacelike`. -/
theorem isExtendedSpacelike_zero_dκ_iff (c dt dx dy dz : ℝ) :
    IsExtendedSpacelike c dt dx dy dz 0 ↔ IsClassicalSpacelike c dt dx dy dz := by
  rw [isExtendedSpacelike_def, complexTimeInterval_zero_dκ, Complex.ofReal_re,
    isClassicalSpacelike_def]

/-! ### Light Hyperbola, Two-Sheeted Hyperboloid, Temporal Gap, and Asymptotic Cones -/

/-- Macroscopic null-boundary equation `c^2 t^2 - x^2 = c^2 κ₀^2` at auxiliary depth `κ₀`. -/
theorem isExtendedLightlike_null_hyperbola (c t x κ₀ : ℝ) :
    IsExtendedLightlike c t x 0 0 κ₀ ↔ c ^ 2 * t ^ 2 - x ^ 2 = c ^ 2 * κ₀ ^ 2 := by
  rw [isExtendedLightlike_2d_iff]; constructor <;> intro h <;> linarith

private theorem normalized_hyperboloid_quotient {c κ₀ : ℝ} (hc : c ≠ 0) (hκ : κ₀ ≠ 0)
    (t x y : ℝ) :
    t ^ 2 / κ₀ ^ 2 - (x ^ 2 + y ^ 2) / (c * κ₀) ^ 2 =
      (c ^ 2 * t ^ 2 - x ^ 2 - y ^ 2) / (c ^ 2 * κ₀ ^ 2) := by
  field_simp; ring

/-- In `(t, x, y)` coordinates (`dz = 0`) with `c ≠ 0` and `κ₀ ≠ 0`, the extended null surface
forms a hyperboloid of two sheets `t^2 / κ₀^2 - (x^2 + y^2) / (c κ₀)^2 = 1`. -/
theorem isExtendedLightlike_hyperboloid_iff {c t x y κ₀ : ℝ} (hc : c ≠ 0) (hκ : κ₀ ≠ 0) :
    IsExtendedLightlike c t x y 0 κ₀ ↔
      t ^ 2 / κ₀ ^ 2 - (x ^ 2 + y ^ 2) / (c * κ₀) ^ 2 = 1 := by
  have hd : c ^ 2 * κ₀ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hκ)
  rw [isExtendedLightlike_iff, normalized_hyperboloid_quotient hc hκ t x y, div_eq_one_iff_eq hd]
  constructor <;> intro h <;> linarith

/-- For `c ≠ 0` and `κ₀ ≠ 0`, the `2D` extended null boundary satisfies the normalized vertical
hyperbola equation `t^2 / κ₀^2 - x^2 / (c κ₀)^2 = 1`. -/
theorem isExtendedLightlike_div_iff {c t x κ₀ : ℝ} (hc : c ≠ 0) (hκ : κ₀ ≠ 0) :
    IsExtendedLightlike c t x 0 0 κ₀ ↔ t ^ 2 / κ₀ ^ 2 - x ^ 2 / (c * κ₀) ^ 2 = 1 := by
  simpa using isExtendedLightlike_hyperboloid_iff (t := t) (x := x) (y := 0) hc hκ

/-- For `c ≠ 0`, every point on the `(t, x, y)` null hyperboloid lies either on the Absolute
Future upper sheet (`|κ₀| ≤ t`) or on the Absolute Past lower sheet (`t ≤ -|κ₀|`). -/
theorem lightHyperboloid_sheets {c t x y κ₀ : ℝ} (hc : c ≠ 0)
    (h : IsExtendedLightlike c t x y 0 κ₀) : |κ₀| ≤ t ∨ t ≤ -|κ₀| := by
  rw [isExtendedLightlike_iff] at h
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have habs : |κ₀| ≤ |t| := sq_le_sq.mp (by nlinarith [sq_nonneg x, sq_nonneg y])
  rcases le_or_gt 0 t with ht | ht
  · exact Or.inl (by rwa [abs_of_nonneg ht] at habs)
  · exact Or.inr (by rw [abs_of_neg ht] at habs; linarith)

/-- For nonzero auxiliary depth `κ₀ ≠ 0`, the Absolute Future sheet (`|κ₀| ≤ t`) and the
Absolute Past sheet (`t ≤ -|κ₀|`) are strictly disjoint. -/
theorem lightHyperboloid_sheets_disjoint {t κ₀ : ℝ} (hκ : κ₀ ≠ 0) :
    ¬(|κ₀| ≤ t ∧ t ≤ -|κ₀|) := by
  have hpos : 0 < |κ₀| := abs_pos.mpr hκ
  rintro ⟨h₁, h₂⟩; linarith

/-- Along the spatial origin `(x = 0, y = 0)` with `c ≠ 0`, the null hyperboloid intersects the
real time axis precisely at its two vertices `t = |κ₀|` and `t = -|κ₀|`. -/
theorem lightHyperbola_vertices {c t κ₀ : ℝ} (hc : c ≠ 0) :
    IsExtendedLightlike c t 0 0 0 κ₀ ↔ t = |κ₀| ∨ t = -|κ₀| := by
  rw [isExtendedLightlike_iff]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rw [← sq_eq_sq_iff_eq_or_eq_neg, sq_abs]
  constructor <;> intro h <;> nlinarith

/-- Inside the strict temporal gap `-|κ₀| < t < |κ₀|` with `c ≠ 0`, every point `(t, x, y)` in
the `(dz = 0)` spacetime slice is strictly extended spacelike (`Re(ds^2) > 0`). -/
theorem lightHyperboloid_temporal_gap_spacelike {c t κ₀ : ℝ} (hc : c ≠ 0)
    (ht_low : -|κ₀| < t) (ht_high : t < |κ₀|) (x y : ℝ) :
    IsExtendedSpacelike c t x y 0 κ₀ := by
  rw [isExtendedSpacelike_iff]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hsq : t ^ 2 < κ₀ ^ 2 := sq_lt_sq.mpr (abs_lt.mpr ⟨ht_low, ht_high⟩)
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- For `0 < c` and any nonzero auxiliary depth `κ₀ ≠ 0`, every point on the `2D` light
hyperbola is strictly bounded inside the classical asymptotic lightcone (`|x| < c |t|`). -/
theorem lightHyperbola_strict_cone_bound {c t x κ₀ : ℝ} (hc : 0 < c) (hκ : κ₀ ≠ 0)
    (h : IsExtendedLightlike c t x 0 0 κ₀) : |x| < c * |t| := by
  rw [isExtendedLightlike_2d_iff] at h
  have hκ2 : 0 < c ^ 2 * κ₀ ^ 2 := by positivity
  exact abs_lt_of_sq_lt_sq (by rw [mul_pow, sq_abs]; linarith) (by positivity)

/-- Positive spatial branch `x₊(t) = c √(t^2 - κ₀^2)` of the upper light hyperbola sheet. -/
noncomputable def lightHyperbolaBranch (c κ₀ t : ℝ) : ℝ :=
  c * Real.sqrt (t ^ 2 - κ₀ ^ 2)

theorem lightHyperbolaBranch_def (c κ₀ : ℝ) :
    lightHyperbolaBranch c κ₀ = fun t ↦ c * Real.sqrt (t ^ 2 - κ₀ ^ 2) := by rfl

@[simp]
theorem lightHyperbolaBranch_apply (c κ₀ t : ℝ) :
    lightHyperbolaBranch c κ₀ t = c * Real.sqrt (t ^ 2 - κ₀ ^ 2) := by rfl

/-- On the upper sheet `|κ₀| ≤ t`, a point `(t, x)` lies on the extended lightlike hyperbola if
and only if `x` equals one of the two branches `± x₊(t)`. -/
theorem isExtendedLightlike_eq_branch_iff {c κ₀ t x : ℝ} (ht : |κ₀| ≤ t) :
    IsExtendedLightlike c t x 0 0 κ₀ ↔
      x = lightHyperbolaBranch c κ₀ t ∨ x = -lightHyperbolaBranch c κ₀ t := by
  have hsub : 0 ≤ t ^ 2 - κ₀ ^ 2 :=
    sub_nonneg.mpr (sq_le_sq.mpr (ht.trans (le_abs_self t)))
  rw [isExtendedLightlike_2d_iff, ← sq_eq_sq_iff_eq_or_eq_neg, lightHyperbolaBranch_apply,
    mul_pow, Real.sq_sqrt hsub]
  constructor <;> intro h <;> linarith

/-- Both spatial branches `± x₊(t)` lie on the extended lightlike hyperbola for all `|κ₀| ≤ t`. -/
theorem lightHyperbolaBranch_isExtendedLightlike {c κ₀ t : ℝ} (ht : |κ₀| ≤ t) :
    IsExtendedLightlike c t (lightHyperbolaBranch c κ₀ t) 0 0 κ₀ ∧
      IsExtendedLightlike c t (-lightHyperbolaBranch c κ₀ t) 0 0 κ₀ :=
  ⟨(isExtendedLightlike_eq_branch_iff ht).mpr (Or.inl rfl),
    (isExtendedLightlike_eq_branch_iff ht).mpr (Or.inr rfl)⟩

private theorem sqrt_gap_bounds {κ₀ t : ℝ} (ht_abs : |κ₀| ≤ t) (ht_pos : 0 < t) :
    0 ≤ t - Real.sqrt (t ^ 2 - κ₀ ^ 2) ∧ t - Real.sqrt (t ^ 2 - κ₀ ^ 2) ≤ κ₀ ^ 2 / t := by
  have hsub : 0 ≤ t ^ 2 - κ₀ ^ 2 :=
    sub_nonneg.mpr (sq_le_sq.mpr (ht_abs.trans (le_abs_self t)))
  have hsqrt_le : Real.sqrt (t ^ 2 - κ₀ ^ 2) ≤ t :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg κ₀])).trans_eq (Real.sqrt_sq ht_pos.le)
  have hprod :
      (t - Real.sqrt (t ^ 2 - κ₀ ^ 2)) * (t + Real.sqrt (t ^ 2 - κ₀ ^ 2)) = κ₀ ^ 2 := by
    calc
      (t - Real.sqrt (t ^ 2 - κ₀ ^ 2)) * (t + Real.sqrt (t ^ 2 - κ₀ ^ 2))
        = t ^ 2 - Real.sqrt (t ^ 2 - κ₀ ^ 2) ^ 2 := by ring
      _ = κ₀ ^ 2 := by rw [Real.sq_sqrt hsub]; ring
  have hnonneg : 0 ≤ t - Real.sqrt (t ^ 2 - κ₀ ^ 2) := by linarith
  refine ⟨hnonneg, (le_div_iff₀ ht_pos).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    hnonneg).trans_eq hprod

/-- The spatial gap `c t - x₊(t)` between the classical lightcone ray and the upper light
hyperbola branch converges to `0` as `t → ∞`. -/
theorem lightHyperbolaBranch_sub_tendsto_zero (c κ₀ : ℝ) :
    Tendsto (fun t ↦ c * t - lightHyperbolaBranch c κ₀ t) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (max |κ₀| 1) (|c| * κ₀ ^ 2 / ε + 1), fun t ht ↦ ?_⟩
  have ht_left : max |κ₀| 1 ≤ t := (le_max_left _ _).trans ht
  have ht_abs : |κ₀| ≤ t := (le_max_left _ _).trans ht_left
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht_left)
  have ht_right : |c| * κ₀ ^ 2 / ε + 1 ≤ t := (le_max_right _ _).trans ht
  have ht_eps : |c| * κ₀ ^ 2 / ε < t := by linarith
  obtain ⟨hnonneg, hbound⟩ := sqrt_gap_bounds ht_abs ht_pos
  rw [Real.dist_eq, sub_zero, lightHyperbolaBranch_apply,
    show c * t - c * Real.sqrt (t ^ 2 - κ₀ ^ 2) = c * (t - Real.sqrt (t ^ 2 - κ₀ ^ 2)) by ring,
    abs_mul, abs_of_nonneg hnonneg]
  have hmul : |c| * (t - Real.sqrt (t ^ 2 - κ₀ ^ 2)) ≤ |c| * κ₀ ^ 2 / t := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbound (abs_nonneg c)
  exact hmul.trans_lt ((div_lt_iff₀ ht_pos).mpr (by linarith [(div_lt_iff₀ hε).mp ht_eps]))

/-- The secant slope `x₊(t) / t` of the positive upper light hyperbola branch converges to `c`
as `t → ∞`. -/
theorem lightHyperbolaBranch_div_tendsto (c κ₀ : ℝ) :
    Tendsto (fun t ↦ lightHyperbolaBranch c κ₀ t / t) atTop (nhds c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp (lightHyperbolaBranch_sub_tendsto_zero c κ₀) ε hε with ⟨N, hN⟩
  refine ⟨max N 1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hdist := hN t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, sub_zero] at hdist
  have hrew : lightHyperbolaBranch c κ₀ t / t - c =
      -(c * t - lightHyperbolaBranch c κ₀ t) / t := by field_simp; ring
  rw [Real.dist_eq, hrew, abs_div, abs_neg, abs_of_pos ht_pos]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one ht1).trans_lt
    (by rwa [div_one])

/-- The secant slope `-x₊(t) / t` of the negative upper light hyperbola branch converges to `-c`
as `t → ∞`. -/
theorem lightHyperbolaBranch_neg_div_tendsto (c κ₀ : ℝ) :
    Tendsto (fun t ↦ -lightHyperbolaBranch c κ₀ t / t) atTop (nhds (-c)) := by
  simpa only [neg_div] using (lightHyperbolaBranch_div_tendsto c κ₀).neg

/-- Asymptotic lightcone theorem: for `0 < c` and any auxiliary depth `κ₀`, the branch `x₊(t)`
lies strictly in the positive spatial half-plane for `|κ₀| < t`, traces the extended lightlike
hyperbola for `|κ₀| ≤ t`, and approaches the classical asymptotic cone `x = ± c t` both in
slope (`x₊(t) / t → c`, `-x₊(t) / t → -c`) and in spatial offset (`c t - x₊(t) → 0`). -/
theorem lightHyperbola_asymptotic_cone {c : ℝ} (hc : 0 < c) (κ₀ : ℝ) :
    (∀ t, |κ₀| < t → 0 < lightHyperbolaBranch c κ₀ t) ∧
      (∀ t, |κ₀| ≤ t → IsExtendedLightlike c t (lightHyperbolaBranch c κ₀ t) 0 0 κ₀) ∧
      Tendsto (fun t ↦ lightHyperbolaBranch c κ₀ t / t) atTop (nhds c) ∧
      Tendsto (fun t ↦ -lightHyperbolaBranch c κ₀ t / t) atTop (nhds (-c)) ∧
      Tendsto (fun t ↦ c * t - lightHyperbolaBranch c κ₀ t) atTop (nhds 0) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ (lightHyperbolaBranch_isExtendedLightlike ht).1,
    lightHyperbolaBranch_div_tendsto c κ₀, lightHyperbolaBranch_neg_div_tendsto c κ₀,
    lightHyperbolaBranch_sub_tendsto_zero c κ₀⟩
  have hsub : 0 < t ^ 2 - κ₀ ^ 2 :=
    sub_pos.mpr (sq_lt_sq.mpr (ht.trans_le (le_abs_self t)))
  exact mul_pos hc (Real.sqrt_pos.mpr hsub)

/-- At zero auxiliary depth `κ₀ = 0`, the extended light hyperbola collapses to the two
intersecting null lines `x = c t` and `x = -c t` of the classical lightcone. -/
theorem lightHyperbola_zero_depth_iff (c t x : ℝ) :
    IsExtendedLightlike c t x 0 0 0 ↔ x = c * t ∨ x = -(c * t) := by
  rw [isExtendedLightlike_zero_dκ_iff, isClassicalLightlike_2d_factor_iff]

/-- At zero auxiliary depth `κ₀ = 0` and `0 ≤ t`, the positive hyperbola branch reduces
identically to the classical future lightcone ray `c t`. -/
theorem lightHyperbolaBranch_zero_depth (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lightHyperbolaBranch c 0 t = c * t := by simp [Real.sqrt_sq ht]

/-! ### Combined Complex-Time Velocity Limit and Origin in Elsewhere -/

/-- For `dt ≠ 0`, the `2D` extended null condition is equivalent to the combined complex-time
velocity relation `c^2 = (dx / dt)^2 + c^2 (dκ / dt)^2`. -/
theorem isExtendedLightlike_velocity_eq {c dt dx dκ : ℝ} (hdt : dt ≠ 0) :
    IsExtendedLightlike c dt dx 0 0 dκ ↔
      c ^ 2 = (dx / dt) ^ 2 + c ^ 2 * (dκ / dt) ^ 2 := by
  rw [isExtendedLightlike_2d_iff]
  constructor <;> intro h
  · field_simp; linarith
  · have hmul := congrArg (· * dt ^ 2) h; field_simp at hmul; linarith

/-- For `dt ≠ 0`, the `2D` extended timelike condition is equivalent to the combined velocity
bound `(dx / dt)^2 + c^2 (dκ / dt)^2 < c^2`. -/
theorem isExtendedTimelike_velocity_lt {c dt dx dκ : ℝ} (hdt : dt ≠ 0) :
    IsExtendedTimelike c dt dx 0 0 dκ ↔
      (dx / dt) ^ 2 + c ^ 2 * (dκ / dt) ^ 2 < c ^ 2 := by
  have hdt2 : 0 < dt ^ 2 := sq_pos_of_ne_zero hdt
  have hsum : (dx / dt) ^ 2 + c ^ 2 * (dκ / dt) ^ 2 = (c ^ 2 * dκ ^ 2 + dx ^ 2) / dt ^ 2 := by
    field_simp; ring
  rw [isExtendedTimelike_2d_iff, hsum, div_lt_iff₀ hdt2]

/-- Nonzero auxiliary traversal `dκ ≠ 0` on the extended null boundary with `c ≠ 0` forces
nonzero real-time increment `dt ≠ 0`. -/
theorem dt_ne_zero_of_aux_traversal {c dt dx dκ : ℝ} (hc : c ≠ 0) (hdκ : dκ ≠ 0)
    (h : IsExtendedLightlike c dt dx 0 0 dκ) : dt ≠ 0 := by
  rw [isExtendedLightlike_2d_iff] at h
  rintro rfl
  nlinarith [mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hdκ), sq_nonneg dx]

/-- On the extended null boundary with `0 ≤ c` and `dt ≠ 0`, the spatial velocity magnitude
`|dx / dt|` never exceeds `c`. -/
theorem spatial_velocity_le_of_extendedLightlike {c dt dx dκ : ℝ} (hc : 0 ≤ c) (hdt : dt ≠ 0)
    (h : IsExtendedLightlike c dt dx 0 0 dκ) : |dx / dt| ≤ c := by
  have hvel := (isExtendedLightlike_velocity_eq hdt).mp h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c * (dκ / dt))]) hc

/-- When a null-boundary trajectory with `0 < c` and `dt ≠ 0` undergoes nonzero auxiliary
traversal `dκ ≠ 0`, its spatial velocity is strictly subluminal (`|dx / dt| < c`). -/
theorem spatial_velocity_strict_lt_of_aux_traversal {c dt dx dκ : ℝ} (hc : 0 < c)
    (hdt : dt ≠ 0) (hdκ : dκ ≠ 0) (h : IsExtendedLightlike c dt dx 0 0 dκ) :
    |dx / dt| < c := by
  have hvel := (isExtendedLightlike_velocity_eq hdt).mp h
  have haux : 0 < c ^ 2 * (dκ / dt) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hc.ne') (sq_pos_of_ne_zero (div_ne_zero hdκ hdt))
  exact abs_lt_of_sq_lt_sq (by linarith) hc.le

/-- Difference characterization `c^2 t^2 - x^2 < c^2 κ₀^2` of the `2D` extended spacelike
Elsewhere region at auxiliary depth `κ₀`. -/
theorem isExtendedSpacelike_sub_iff (c t x κ₀ : ℝ) :
    IsExtendedSpacelike c t x 0 0 κ₀ ↔ c ^ 2 * t ^ 2 - x ^ 2 < c ^ 2 * κ₀ ^ 2 := by
  rw [isExtendedSpacelike_2d_iff]; constructor <;> intro h <;> linarith

/-- For `c ≠ 0` and `κ₀ ≠ 0`, the `2D` extended spacelike Elsewhere region is characterized by
the normalized hyperbola inequality `t^2 / κ₀^2 - x^2 / (c κ₀)^2 < 1`. -/
theorem isExtendedSpacelike_div_iff {c t x κ₀ : ℝ} (hc : c ≠ 0) (hκ : κ₀ ≠ 0) :
    IsExtendedSpacelike c t x 0 0 κ₀ ↔ t ^ 2 / κ₀ ^ 2 - x ^ 2 / (c * κ₀) ^ 2 < 1 := by
  have hd : 0 < c ^ 2 * κ₀ ^ 2 := mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hκ)
  have hq : t ^ 2 / κ₀ ^ 2 - x ^ 2 / (c * κ₀) ^ 2 = (c ^ 2 * t ^ 2 - x ^ 2) / (c ^ 2 * κ₀ ^ 2) :=
    by simpa using normalized_hyperboloid_quotient hc hκ t x 0
  rw [isExtendedSpacelike_sub_iff, hq, div_lt_one hd]

/-- For `c ≠ 0` and `κ₀ ≠ 0`, the `2D` extended timelike interior is characterized by the
normalized hyperbola inequality `1 < t^2 / κ₀^2 - x^2 / (c κ₀)^2`. -/
theorem isExtendedTimelike_div_iff {c t x κ₀ : ℝ} (hc : c ≠ 0) (hκ : κ₀ ≠ 0) :
    IsExtendedTimelike c t x 0 0 κ₀ ↔ 1 < t ^ 2 / κ₀ ^ 2 - x ^ 2 / (c * κ₀) ^ 2 := by
  have hd : 0 < c ^ 2 * κ₀ ^ 2 := mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hκ)
  have hq : t ^ 2 / κ₀ ^ 2 - x ^ 2 / (c * κ₀) ^ 2 = (c ^ 2 * t ^ 2 - x ^ 2) / (c ^ 2 * κ₀ ^ 2) :=
    by simpa using normalized_hyperboloid_quotient hc hκ t x 0
  rw [isExtendedTimelike_2d_iff, hq, one_lt_div hd]
  constructor <;> intro h <;> linarith

/-- For `c ≠ 0` and nonzero auxiliary depth `κ₀ ≠ 0`, the physical spacetime origin
`(t = 0, x = y = z = 0)` lies strictly inside the acausal extended Elsewhere region
(`IsExtendedSpacelike`), in contrast to `IsClassicalLightlike c 0 0 0 0` at `κ₀ = 0`. -/
theorem origin_mem_extendedSpacelike {c κ₀ : ℝ} (hc : c ≠ 0) (hκ : κ₀ ≠ 0) :
    IsExtendedSpacelike c 0 0 0 0 κ₀ := by
  rw [isExtendedSpacelike_iff]
  linarith [mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hκ)]

/-- Necessary and sufficient condition for the physical spacetime origin `(t = 0, x = y = z = 0)`
to belong to the extended Elsewhere region: both `c ≠ 0` and `κ₀ ≠ 0`. -/
theorem origin_mem_extendedSpacelike_iff (c κ₀ : ℝ) :
    IsExtendedSpacelike c 0 0 0 0 κ₀ ↔ c ≠ 0 ∧ κ₀ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hκ⟩ ↦ origin_mem_extendedSpacelike hc hκ⟩
  rw [isExtendedSpacelike_iff] at h
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
  exact ⟨fun hc ↦ by simp [hc] at h, fun hκ ↦ by simp [hκ] at h⟩

end Papers.arxiv_2608_21435
