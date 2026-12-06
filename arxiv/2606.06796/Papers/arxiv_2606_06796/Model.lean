module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.LeftRightNhds

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Parallel-plate electrostatic MEMS actuator ODE model

This file formalizes the governing second-order ordinary differential equation, gap-coordinate
transformation, time-rescaling desingularization, energy conservation/dissipation, positivity,
local Picard-Lindelof existence and uniqueness, and the maximal forward continuation dichotomy for
the parallel-plate electrostatic MEMS actuator model under standard Lean axioms.

## Main declarations

* `memsAccel`, `memsVecField`: acceleration and first-order phase-space vector field.
* `gapVecField`, `desingVecField`: transformed vector field in `φ = g - x` and time-rescaled
  polynomial vector field for `dt / ds = φ^2`.
* `linearPullInConst`, `pullInVoltage`: linear-spring pull-in parameter `K` and critical pull-in
  voltage `V*`.
* `memsPotential`, `memsEnergy`: potential and total mechanical-electrostatic energy.
* `IsMemsPhaseSolution`, `IsMemsSolution`, `IsGlobalMemsSolution`, `IsTouchdownSolution`:
  forward solutions, global solutions, and finite-time touchdown solutions.
* `IsGapSolution`, `IsDesingSolution`: solutions in gap coordinates and desingularized time `s`,
  with bidirectional time-rescaling equivalences and local construction of `t(s)`.
* `IsMemsPhaseSolution.energy_le_zero`, `IsMemsPhaseSolution.nonneg`,
  `IsMemsPhaseSolution.norm_vel_le_of_le`: energy dissipation, nonnegativity `0 ≤ x t`, and
  a priori velocity bounds below `g`.
* `exists_local_memsPhaseSolution`, `IsMemsPhaseSolution.eqOn`,
  `exists_global_or_touchdownApproach`: local existence, uniqueness, and the maximal forward
  continuation dichotomy (either global existence or finite-time approach `x(t) → g`).

## Source correspondence

* Section 1 (`(1.1)`-`(1.8)`): `memsAccel`, `memsVecField`, `gapVecField`, `gapVecField_conj`.
* Section 2 (Definition `2.1`, `(2.2)`): `IsTouchdownSolution`, `linearPullInConst`,
  `pullInVoltage`.
* Section 3 (`(3.1)`-`(3.3)`): `desingVecField`, `IsDesingSolution`, time-rescaling
  equivalences.

## Formalization Notes

* In Section 2, the identity comparing the `b = 0` pullback polynomial at `2g / 3` to `K` omits
  the mass factor `m`; the exact identity `pullback_two_thirds_linear` has `m * K` on the right.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2606_06796

/-! ### Physical vector fields, energy, and pull-in voltage -/

/-- Acceleration `x''` of the parallel-plate electrostatic MEMS actuator with mass `m`, damping `c`,
linear stiffness `k`, cubic stiffness `b`, initial gap `g`, permittivity `ε₀`, plate area `S`,
and constant voltage `V`. -/
noncomputable def memsAccel (m c k b g ε₀ S V x v : ℝ) : ℝ :=
  (-c * v - k * x - b * x ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / (g - x) ^ 2) / m

/-- Definitional unfolding for `memsAccel`. -/
theorem memsAccel_def (m c k b g ε₀ S V x v : ℝ) :
    memsAccel m c k b g ε₀ S V x v =
      (-c * v - k * x - b * x ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / (g - x) ^ 2) / m := by rfl

/-- Evaluation of `memsAccel` at the initial state `(0, 0)`. -/
@[simp]
theorem memsAccel_zero_zero (m c k b g ε₀ S V : ℝ) :
    memsAccel m c k b g ε₀ S V 0 0 = (1 / 2) * ε₀ * S * V ^ 2 / g ^ 2 / m := by
  simp [memsAccel_def]

/-- Positivity of initial acceleration `(0, 0)` under positive physical parameters. -/
theorem memsAccel_zero_zero_pos {m g ε₀ S V : ℝ} (hm : 0 < m) (hg : 0 < g) (hε₀ : 0 < ε₀)
    (hS : 0 < S) (hV : 0 < V) (c k b : ℝ) :
    0 < memsAccel m c k b g ε₀ S V 0 0 := by
  rw [memsAccel_zero_zero]; positivity

/-- Algebraic equivalence relating `m * memsAccel + c * v` to the degree-5 pullback polynomial in
`φ = g - x` divided by `(g - x)^2`. -/
theorem memsAccel_eq_sub_div {m g : ℝ} (hm : m ≠ 0) {x : ℝ} (hx : x ≠ g)
    (c k b ε₀ S V v : ℝ) :
    m * memsAccel m c k b g ε₀ S V x v + c * v =
      (b * (g - x) ^ 5 - 3 * b * g * (g - x) ^ 4 + (k + 3 * b * g ^ 2) * (g - x) ^ 3 -
        (k * g + b * g ^ 3) * (g - x) ^ 2 + (1 / 2) * ε₀ * S * V ^ 2) / (g - x) ^ 2 := by
  have hgx : g - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [memsAccel_def, mul_div_cancel₀ _ hm]; field_simp [hgx]; ring

/-- First-order phase-space vector field `(v, x'')` on `ℝ × ℝ` for the MEMS actuator. -/
noncomputable def memsVecField (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, memsAccel m c k b g ε₀ S V p.1 p.2)

/-- Definitional unfolding for `memsVecField`. -/
theorem memsVecField_def (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    memsVecField m c k b g ε₀ S V p = (p.2, memsAccel m c k b g ε₀ S V p.1 p.2) := by rfl

/-- First component of `memsVecField`. -/
@[simp]
theorem memsVecField_fst (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    (memsVecField m c k b g ε₀ S V p).1 = p.2 := by rfl

/-- Second component of `memsVecField`. -/
theorem memsVecField_snd (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    (memsVecField m c k b g ε₀ S V p).2 = memsAccel m c k b g ε₀ S V p.1 p.2 := by rfl

/-- Transformed phase-space vector field in gap coordinates `(φ, ψ) = (g - x, -v)`. -/
noncomputable def gapVecField (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2,
    -(c / m) * p.2 - (b / m) * p.1 ^ 3 + (3 * g * b / m) * p.1 ^ 2 -
      ((3 * g ^ 2 * b + k) / m) * p.1 + (k * g + b * g ^ 3) / m -
      ε₀ * S * V ^ 2 / (2 * m) / p.1 ^ 2)

/-- Definitional unfolding for `gapVecField`. -/
theorem gapVecField_def (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    gapVecField m c k b g ε₀ S V p =
      (p.2,
        -(c / m) * p.2 - (b / m) * p.1 ^ 3 + (3 * g * b / m) * p.1 ^ 2 -
          ((3 * g ^ 2 * b + k) / m) * p.1 + (k * g + b * g ^ 3) / m -
          ε₀ * S * V ^ 2 / (2 * m) / p.1 ^ 2) := by rfl

/-- First component of `gapVecField`. -/
@[simp]
theorem gapVecField_fst (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    (gapVecField m c k b g ε₀ S V p).1 = p.2 := by rfl

/-- Second component of `gapVecField`. -/
theorem gapVecField_snd (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    (gapVecField m c k b g ε₀ S V p).2 =
      -(c / m) * p.2 - (b / m) * p.1 ^ 3 + (3 * g * b / m) * p.1 ^ 2 -
        ((3 * g ^ 2 * b + k) / m) * p.1 + (k * g + b * g ^ 3) / m -
        ε₀ * S * V ^ 2 / (2 * m) / p.1 ^ 2 := by rfl

/-- Integer-power expression for the second component of `gapVecField`. -/
theorem gapVecField_eq_zpow (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    (gapVecField m c k b g ε₀ S V p).2 =
      -(c / m) * p.2 - (b / m) * p.1 ^ 3 + (3 * g * b / m) * p.1 ^ 2 -
        ((3 * g ^ 2 * b + k) / m) * p.1 + (k * g + b * g ^ 3) / m -
        ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ (-2 : ℤ) := by
  rw [gapVecField_snd, zpow_neg]; norm_cast

/-- Conjugacy between `gapVecField` and `memsAccel` under `(φ, ψ) = (g - x, -v)`. -/
theorem gapVecField_conj (m c k b g ε₀ S V x v : ℝ) :
    gapVecField m c k b g ε₀ S V (g - x, -v) = (-v, -memsAccel m c k b g ε₀ S V x v) := by
  ext
  · rfl
  · simp only [gapVecField_snd, memsAccel_def]; ring

/-- Polynomial vector field obtained by time-rescaling `dt / ds = φ ^ 2`. -/
noncomputable def desingVecField (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 * p.2,
    -(c / m) * p.1 ^ 2 * p.2 - (b / m) * p.1 ^ 5 + (3 * g * b / m) * p.1 ^ 4 -
      ((3 * g ^ 2 * b + k) / m) * p.1 ^ 3 + ((k * g + b * g ^ 3) / m) * p.1 ^ 2 -
      ε₀ * S * V ^ 2 / (2 * m))

/-- Definitional unfolding for `desingVecField`. -/
theorem desingVecField_def (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    desingVecField m c k b g ε₀ S V p =
      (p.1 ^ 2 * p.2,
        -(c / m) * p.1 ^ 2 * p.2 - (b / m) * p.1 ^ 5 + (3 * g * b / m) * p.1 ^ 4 -
          ((3 * g ^ 2 * b + k) / m) * p.1 ^ 3 + ((k * g + b * g ^ 3) / m) * p.1 ^ 2 -
          ε₀ * S * V ^ 2 / (2 * m)) := by rfl

/-- First component of `desingVecField`. -/
@[simp]
theorem desingVecField_fst (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    (desingVecField m c k b g ε₀ S V p).1 = p.1 ^ 2 * p.2 := by rfl

/-- Second component of `desingVecField`. -/
theorem desingVecField_snd (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    (desingVecField m c k b g ε₀ S V p).2 =
      -(c / m) * p.1 ^ 2 * p.2 - (b / m) * p.1 ^ 5 + (3 * g * b / m) * p.1 ^ 4 -
        ((3 * g ^ 2 * b + k) / m) * p.1 ^ 3 + ((k * g + b * g ^ 3) / m) * p.1 ^ 2 -
        ε₀ * S * V ^ 2 / (2 * m) := by rfl

/-- Away from `φ = 0`, `desingVecField` equals `φ^2 • gapVecField`. -/
theorem desingVecField_eq_smul_gapVecField (m c k b g ε₀ S V : ℝ) {φ : ℝ} (hφ : φ ≠ 0)
    (ψ : ℝ) :
    desingVecField m c k b g ε₀ S V (φ, ψ) =
      φ ^ 2 • gapVecField m c k b g ε₀ S V (φ, ψ) := by
  ext
  · simp [desingVecField_fst, gapVecField_fst]
  · simp only [desingVecField_snd, gapVecField_snd, Prod.smul_snd, smul_eq_mul]; field_simp [hφ]

/-- Any equilibrium of `desingVecField` under positive electrostatic forcing has `φ ≠ 0`. -/
theorem ne_zero_of_desingVecField_eq_zero {m ε₀ S V : ℝ} (hm : 0 < m) (hε₀ : 0 < ε₀)
    (hS : 0 < S) (hV : 0 < V) {c k b g φ ψ : ℝ}
    (h : desingVecField m c k b g ε₀ S V (φ, ψ) = (0, 0)) : φ ≠ 0 := by
  intro hφ
  have h2 := congrArg Prod.snd h
  rw [desingVecField_snd, hφ] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    sub_zero, add_zero, zero_sub, neg_eq_zero] at h2
  have hpos : 0 < ε₀ * S * V ^ 2 / (2 * m) := by positivity
  linarith

/-- Characterization of the finite equilibria of `desingVecField`. -/
theorem desingVecField_eq_zero_iff {m ε₀ S V : ℝ} (hm : 0 < m) (hε₀ : 0 < ε₀)
    (hS : 0 < S) (hV : 0 < V) (c k b g φ ψ : ℝ) :
    desingVecField m c k b g ε₀ S V (φ, ψ) = (0, 0) ↔
      ψ = 0 ∧
        b * φ ^ 5 - 3 * b * g * φ ^ 4 + (k + 3 * b * g ^ 2) * φ ^ 3 -
          (k * g + b * g ^ 3) * φ ^ 2 + (1 / 2) * ε₀ * S * V ^ 2 = 0 := by
  constructor
  · intro h
    have hφ : φ ≠ 0 := ne_zero_of_desingVecField_eq_zero hm hε₀ hS hV h
    have h1 := congrArg Prod.fst h
    rw [desingVecField_fst] at h1; dsimp only at h1
    have hψ : ψ = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hφ)
    have h2 := congrArg Prod.snd h
    rw [desingVecField_snd, hψ] at h2; dsimp only at h2
    refine ⟨hψ, ?_⟩
    have h2' : -(b * φ ^ 5 - 3 * b * g * φ ^ 4 + (k + 3 * b * g ^ 2) * φ ^ 3 -
        (k * g + b * g ^ 3) * φ ^ 2 + (1 / 2) * ε₀ * S * V ^ 2) / m = 0 := by
      have : -(b * φ ^ 5 - 3 * b * g * φ ^ 4 + (k + 3 * b * g ^ 2) * φ ^ 3 -
          (k * g + b * g ^ 3) * φ ^ 2 + (1 / 2) * ε₀ * S * V ^ 2) / m =
          -(c / m) * φ ^ 2 * 0 - b / m * φ ^ 5 + 3 * g * b / m * φ ^ 4 -
            (3 * g ^ 2 * b + k) / m * φ ^ 3 + (k * g + b * g ^ 3) / m * φ ^ 2 -
            ε₀ * S * V ^ 2 / (2 * m) := by ring
      rw [this]; exact h2
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp h2').resolve_right hm.ne')
  · rintro ⟨rfl, hpoly⟩
    ext
    · simp [desingVecField_fst]
    · simp only [desingVecField_snd, mul_zero]
      have hsub : 0 - (b / m) * φ ^ 5 + (3 * g * b / m) * φ ^ 4 -
          ((3 * g ^ 2 * b + k) / m) * φ ^ 3 + ((k * g + b * g ^ 3) / m) * φ ^ 2 -
          ε₀ * S * V ^ 2 / (2 * m) =
          -(b * φ ^ 5 - 3 * b * g * φ ^ 4 + (k + 3 * b * g ^ 2) * φ ^ 3 -
            (k * g + b * g ^ 3) * φ ^ 2 + (1 / 2) * ε₀ * S * V ^ 2) / m := by ring
      rw [hsub, hpoly, neg_zero, zero_div]

/-- Linear-spring critical pull-in constant `K = (2m)⁻¹ ε₀ S V² - (27m)⁻¹ 4 k g³`. -/
noncomputable def linearPullInConst (m k g ε₀ S V : ℝ) : ℝ :=
  (2 * m)⁻¹ * ε₀ * S * V ^ 2 - (27 * m)⁻¹ * 4 * k * g ^ 3

/-- Definitional unfolding for `linearPullInConst`. -/
theorem linearPullInConst_def (m k g ε₀ S V : ℝ) :
    linearPullInConst m k g ε₀ S V =
      (2 * m)⁻¹ * ε₀ * S * V ^ 2 - (27 * m)⁻¹ * 4 * k * g ^ 3 := by rfl

/-- Critical pull-in voltage `V* = sqrt((8 / 27) * (k / (ε₀ * S)) * g^3)` for a linear spring. -/
noncomputable def pullInVoltage (k g ε₀ S : ℝ) : ℝ :=
  Real.sqrt (8 / 27 * (k / (ε₀ * S)) * g ^ 3)

/-- Definitional unfolding for `pullInVoltage`. -/
theorem pullInVoltage_def (k g ε₀ S : ℝ) :
    pullInVoltage k g ε₀ S = Real.sqrt (8 / 27 * (k / (ε₀ * S)) * g ^ 3) := by rfl

/-- Positivity of `pullInVoltage` under positive physical parameters. -/
theorem pullInVoltage_pos {k g ε₀ S : ℝ} (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀)
    (hS : 0 < S) : 0 < pullInVoltage k g ε₀ S := by
  rw [pullInVoltage_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square of `pullInVoltage` under nonnegative physical parameters. -/
theorem pullInVoltage_sq {k g ε₀ S : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ g) (hε₀ : 0 ≤ ε₀)
    (hS : 0 ≤ S) : pullInVoltage k g ε₀ S ^ 2 = 8 / 27 * (k / (ε₀ * S)) * g ^ 3 := by
  rw [pullInVoltage_def]
  exact Real.sq_sqrt (by positivity)

/-- Factorization of `linearPullInConst` in terms of `V^2 - (V*)^2`. -/
theorem linearPullInConst_eq_mul {m k g ε₀ S : ℝ} (hm : m ≠ 0) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (V : ℝ) :
    linearPullInConst m k g ε₀ S V =
      (2 * m)⁻¹ * ε₀ * S * (V ^ 2 - pullInVoltage k g ε₀ S ^ 2) := by
  rw [linearPullInConst_def, pullInVoltage_sq hk hg hε₀.le hS.le]
  have hεS : ε₀ * S ≠ 0 := (mul_pos hε₀ hS).ne'
  field_simp [hm, hεS]
  ring

/-- `linearPullInConst = 0` iff `V = pullInVoltage`. -/
theorem linearPullInConst_eq_zero_iff {m k g ε₀ S V : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) :
    linearPullInConst m k g ε₀ S V = 0 ↔ V = pullInVoltage k g ε₀ S := by
  rw [linearPullInConst_eq_mul hm.ne' hk.le hg.le hε₀ hS V]
  have hcoef : (2 * m)⁻¹ * ε₀ * S ≠ 0 := by positivity
  have hVstar : 0 < pullInVoltage k g ε₀ S := pullInVoltage_pos hk hg hε₀ hS
  rw [mul_eq_zero, or_iff_right hcoef, sub_eq_zero, sq_eq_sq₀ hV.le hVstar.le]

/-- `linearPullInConst < 0` iff `V < pullInVoltage`. -/
theorem linearPullInConst_lt_zero_iff {m k g ε₀ S V : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) :
    linearPullInConst m k g ε₀ S V < 0 ↔ V < pullInVoltage k g ε₀ S := by
  rw [linearPullInConst_eq_mul hm.ne' hk.le hg.le hε₀ hS V]
  have hcoef : 0 < (2 * m)⁻¹ * ε₀ * S := by positivity
  have hVstar : 0 < pullInVoltage k g ε₀ S := pullInVoltage_pos hk hg hε₀ hS
  rw [mul_neg_iff, or_iff_left (fun hc ↦ hcoef.asymm hc.1), and_iff_right hcoef, sub_lt_zero,
    sq_lt_sq₀ hV.le hVstar.le]

/-- `0 < linearPullInConst` iff `pullInVoltage < V`. -/
theorem linearPullInConst_pos_iff {m k g ε₀ S V : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) :
    0 < linearPullInConst m k g ε₀ S V ↔ pullInVoltage k g ε₀ S < V := by
  rw [linearPullInConst_eq_mul hm.ne' hk.le hg.le hε₀ hS V]
  have hcoef : 0 < (2 * m)⁻¹ * ε₀ * S := by positivity
  have hVstar : 0 < pullInVoltage k g ε₀ S := pullInVoltage_pos hk hg hε₀ hS
  rw [mul_pos_iff_of_pos_left hcoef, sub_pos, sq_lt_sq₀ hVstar.le hV.le]

/-- For `b = 0`, the degree-5 pullback polynomial evaluated at `φ = 2g / 3` equals
`m * linearPullInConst`. -/
theorem pullback_two_thirds_linear {m : ℝ} (hm : m ≠ 0) (k g ε₀ S V : ℝ) :
    k * (2 * g / 3) ^ 3 - k * g * (2 * g / 3) ^ 2 + (1 / 2) * ε₀ * S * V ^ 2 =
      m * linearPullInConst m k g ε₀ S V := by
  rw [linearPullInConst_def]; field_simp [hm]; ring

/-- Potential energy `U(x) = (1/2) k x^2 + (1/4) b x^4 - (1/2) ε₀ S V^2 / (g - x)`. -/
noncomputable def memsPotential (k b g ε₀ S V x : ℝ) : ℝ :=
  (1 / 2) * k * x ^ 2 + (1 / 4) * b * x ^ 4 - (1 / 2) * ε₀ * S * V ^ 2 / (g - x)

/-- Definitional unfolding for `memsPotential`. -/
theorem memsPotential_def (k b g ε₀ S V x : ℝ) :
    memsPotential k b g ε₀ S V x =
      (1 / 2) * k * x ^ 2 + (1 / 4) * b * x ^ 4 - (1 / 2) * ε₀ * S * V ^ 2 / (g - x) := by rfl

/-- Potential energy at the origin `x = 0`. -/
@[simp]
theorem memsPotential_zero (k b g ε₀ S V : ℝ) :
    memsPotential k b g ε₀ S V 0 = -(1 / 2) * ε₀ * S * V ^ 2 / g := by
  simp only [memsPotential_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, sub_zero, zero_sub]
  ring

/-- Derivative of `memsPotential` away from `x = g`. -/
theorem hasDerivAt_memsPotential (k b g ε₀ S V : ℝ) {x : ℝ} (hx : x ≠ g) :
    HasDerivAt (memsPotential k b g ε₀ S V)
      (k * x + b * x ^ 3 - (1 / 2) * ε₀ * S * V ^ 2 / (g - x) ^ 2) x := by
  have hgx : g - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 := (hasDerivAt_pow 2 x).const_mul ((1 / 2) * k)
  have h2 := (hasDerivAt_pow 4 x).const_mul ((1 / 4) * b)
  have hsub : HasDerivAt (fun y : ℝ ↦ g - y) (-1 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_sub g
  have h3 := (hsub.inv hgx).const_mul ((1 / 2) * ε₀ * S * V ^ 2)
  convert (h1.add h2).sub h3 using 1
  · ext y; simp [memsPotential_def, div_eq_mul_inv]
  · ring

/-- Derivative of `memsPotential` expressed via the degree-5 pullback polynomial in `g - x`. -/
theorem hasDerivAt_memsPotential_eq_poly (k b g ε₀ S V : ℝ) {x : ℝ} (hx : x ≠ g) :
    HasDerivAt (memsPotential k b g ε₀ S V)
      (-(b * (g - x) ^ 5 - 3 * b * g * (g - x) ^ 4 + (k + 3 * b * g ^ 2) * (g - x) ^ 3 -
        (k * g + b * g ^ 3) * (g - x) ^ 2 + (1 / 2) * ε₀ * S * V ^ 2) / (g - x) ^ 2) x := by
  have hgx : g - x ≠ 0 := sub_ne_zero.mpr hx.symm
  convert hasDerivAt_memsPotential k b g ε₀ S V hx using 1
  field_simp [hgx]; ring

/-- Uniform lower bound for `memsPotential` on `[0, r]` when `r < g` and `0 ≤ ε₀, S`. -/
theorem memsPotential_ge_of_nonneg_le {k b g ε₀ S V r x : ℝ} (hε₀ : 0 ≤ ε₀) (hS : 0 ≤ S)
    (hrg : r < g) (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    min 0 (1 / 2 * k) * r ^ 2 + min 0 (1 / 4 * b) * r ^ 4 -
        (1 / 2) * ε₀ * S * V ^ 2 / (g - r) ≤
      memsPotential k b g ε₀ S V x := by
  rw [memsPotential_def]
  have hx2 : x ^ 2 ≤ r ^ 2 := by nlinarith
  have h1 : min 0 (1 / 2 * k) * r ^ 2 ≤ (1 / 2) * k * x ^ 2 := by
    by_cases hk : 0 ≤ 1 / 2 * k
    · rw [min_eq_left hk, zero_mul]; positivity
    · push Not at hk; rw [min_eq_right hk.le]; nlinarith
  have h2 : min 0 (1 / 4 * b) * r ^ 4 ≤ (1 / 4) * b * x ^ 4 := by
    by_cases hb : 0 ≤ 1 / 4 * b
    · rw [min_eq_left hb, zero_mul]; positivity
    · push Not at hb; rw [min_eq_right hb.le]
      have hx4 : x ^ 4 ≤ r ^ 4 := by
        calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ ≤ (r ^ 2) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg r]
        _ = r ^ 4 := by ring
      nlinarith
  have hnum : 0 ≤ (1 / 2) * ε₀ * S * V ^ 2 := by positivity
  have h3 := div_le_div_of_nonneg_left hnum (sub_pos.mpr hrg) (sub_le_sub_left hxr g)
  linarith

/-- Total mechanical and electrostatic energy `(1/2) m v^2 + memsPotential x`. -/
noncomputable def memsEnergy (m k b g ε₀ S V x v : ℝ) : ℝ :=
  (1 / 2) * m * v ^ 2 + memsPotential k b g ε₀ S V x

/-- Definitional unfolding for `memsEnergy`. -/
theorem memsEnergy_def (m k b g ε₀ S V x v : ℝ) :
    memsEnergy m k b g ε₀ S V x v = (1 / 2) * m * v ^ 2 + memsPotential k b g ε₀ S V x := by rfl

/-- Total energy at the initial state `(0, 0)`. -/
@[simp]
theorem memsEnergy_zero_zero (m k b g ε₀ S V : ℝ) :
    memsEnergy m k b g ε₀ S V 0 0 = -(1 / 2) * ε₀ * S * V ^ 2 / g := by
  simp [memsEnergy_def]

/-! ### Solution predicates and coordinate equivalences -/

/-- Forward phase-space solution `(x, v)` to the MEMS actuator system on `[0, T)` starting from
`(x(0), v(0)) = (0, 0)`. -/
def IsMemsPhaseSolution (m c k b g ε₀ S V T : ℝ) (x v : ℝ → ℝ) : Prop :=
  0 < T ∧ x 0 = 0 ∧ v 0 = 0 ∧
    ∀ t ∈ Ico 0 T, x t < g ∧
      HasDerivWithinAt x (v t) (Ici 0) t ∧
      HasDerivWithinAt v (memsAccel m c k b g ε₀ S V (x t) (v t)) (Ici 0) t

/-- Definitional unfolding for `IsMemsPhaseSolution`. -/
theorem isMemsPhaseSolution_def (m c k b g ε₀ S V T : ℝ) (x v : ℝ → ℝ) :
    IsMemsPhaseSolution m c k b g ε₀ S V T x v ↔
      0 < T ∧ x 0 = 0 ∧ v 0 = 0 ∧
        ∀ t ∈ Ico 0 T, x t < g ∧
          HasDerivWithinAt x (v t) (Ici 0) t ∧
          HasDerivWithinAt v (memsAccel m c k b g ε₀ S V (x t) (v t)) (Ici 0) t := by exact Iff.rfl

namespace IsMemsPhaseSolution

theorem pos {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) : 0 < T := h.1

theorem zero_fst {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) : x 0 = 0 := h.2.1

theorem zero_snd {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) : v 0 = 0 := h.2.2.1

theorem lt_gap {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) {t : ℝ} (ht : t ∈ Ico 0 T) : x t < g :=
  (h.2.2.2 t ht).1

theorem hasDerivWithinAt_pos {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt x (v t) (Ici 0) t := (h.2.2.2 t ht).2.1

theorem hasDerivWithinAt_vel {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt v (memsAccel m c k b g ε₀ S V (x t) (v t)) (Ici 0) t := (h.2.2.2 t ht).2.2

/-- Interior differentiability of `x` on `(0, T)`. -/
theorem hasDerivAt_pos {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt x (v t) t :=
  (h.hasDerivWithinAt_pos ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)

/-- Interior differentiability of `v` on `(0, T)`. -/
theorem hasDerivAt_vel {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt v (memsAccel m c k b g ε₀ S V (x t) (v t)) t :=
  (h.hasDerivWithinAt_vel ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)

/-- Continuity of `x` on `[0, T)`. -/
theorem continuousOn_pos {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) : ContinuousOn x (Ico 0 T) :=
  fun _ ht ↦ (h.hasDerivWithinAt_pos ht).continuousWithinAt.mono Ico_subset_Ici_self

/-- Continuity of `v` on `[0, T)`. -/
theorem continuousOn_vel {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) : ContinuousOn v (Ico 0 T) :=
  fun _ ht ↦ (h.hasDerivWithinAt_vel ht).continuousWithinAt.mono Ico_subset_Ici_self

/-- First-order vector derivative for `(x, v)` along `memsVecField`. -/
theorem hasDerivWithinAt_prod {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ (x s, v s)) (memsVecField m c k b g ε₀ S V (x t, v t))
      (Ici 0) t :=
  (h.hasDerivWithinAt_pos ht).prodMk (h.hasDerivWithinAt_vel ht)

/-- Restricting a phase solution to a shorter positive time horizon. -/
theorem mono {m c k b g ε₀ S V T T' : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hT' : 0 < T') (hTT' : T' ≤ T) :
    IsMemsPhaseSolution m c k b g ε₀ S V T' x v :=
  ⟨hT', h.zero_fst, h.zero_snd, fun t ht ↦ h.2.2.2 t ⟨ht.1, ht.2.trans_le hTT'⟩⟩

end IsMemsPhaseSolution

/-- Forward scalar solution `x` to the second-order MEMS actuator equation on `[0, T)` starting
from `x(0) = 0`, `x'(0) = 0`. -/
def IsMemsSolution (m c k b g ε₀ S V T : ℝ) (x : ℝ → ℝ) : Prop :=
  IsMemsPhaseSolution m c k b g ε₀ S V T x (derivWithin x (Ici 0))

/-- Definitional unfolding for `IsMemsSolution`. -/
theorem isMemsSolution_def (m c k b g ε₀ S V T : ℝ) (x : ℝ → ℝ) :
    IsMemsSolution m c k b g ε₀ S V T x ↔
      IsMemsPhaseSolution m c k b g ε₀ S V T x (derivWithin x (Ici 0)) := by exact Iff.rfl

theorem IsMemsSolution.zero {m c k b g ε₀ S V T : ℝ} {x : ℝ → ℝ}
    (h : IsMemsSolution m c k b g ε₀ S V T x) : x 0 = 0 := h.zero_fst

theorem IsMemsSolution.derivWithin_zero {m c k b g ε₀ S V T : ℝ} {x : ℝ → ℝ}
    (h : IsMemsSolution m c k b g ε₀ S V T x) : derivWithin x (Ici 0) 0 = 0 := h.zero_snd

/-- Restricting a scalar solution to a shorter positive time horizon. -/
theorem IsMemsSolution.mono {m c k b g ε₀ S V T T' : ℝ} {x : ℝ → ℝ}
    (h : IsMemsSolution m c k b g ε₀ S V T x) (hT' : 0 < T') (hTT' : T' ≤ T) :
    IsMemsSolution m c k b g ε₀ S V T' x := IsMemsPhaseSolution.mono h hT' hTT'

/-- Agreement between `derivWithin x (Ici 0)` and `deriv x` on `(0, T)`. -/
theorem IsMemsSolution.derivWithin_eq_deriv {m c k b g ε₀ S V T : ℝ} {x : ℝ → ℝ}
    (h : IsMemsSolution m c k b g ε₀ S V T x) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    derivWithin x (Ici 0) t = deriv x t := by
  have hd := h.hasDerivAt_pos ht
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t (mem_Ici.mpr ht.1.le)), hd.deriv]

/-- Equivalence between `IsMemsSolution` and the existence of a phase velocity `v` solving
`IsMemsPhaseSolution`. -/
theorem isMemsSolution_iff_exists (m c k b g ε₀ S V T : ℝ) (x : ℝ → ℝ) :
    IsMemsSolution m c k b g ε₀ S V T x ↔ ∃ v, IsMemsPhaseSolution m c k b g ε₀ S V T x v := by
  constructor
  · exact fun h ↦ ⟨derivWithin x (Ici 0), h⟩
  · rintro ⟨v, h⟩
    have hv : EqOn (derivWithin x (Ici 0)) v (Ico 0 T) := fun t ht ↦
      (h.hasDerivWithinAt_pos ht).derivWithin (uniqueDiffOn_Ici 0 t (mem_Ici.mpr ht.1))
    refine ⟨h.pos, h.zero_fst, by rw [hv ⟨le_rfl, h.pos⟩, h.zero_snd], fun t ht ↦ ?_⟩
    have hnhds : Ico 0 T ∈ 𝓝[Ici 0] t := by
      rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)
    have hev : derivWithin x (Ici 0) =ᶠ[𝓝[Ici 0] t] v :=
      Filter.eventuallyEq_of_mem hnhds fun s hs ↦ hv hs
    refine ⟨h.lt_gap ht, ?_, ?_⟩
    · rw [hv ht]; exact h.hasDerivWithinAt_pos ht
    · rw [hv ht]; exact (h.hasDerivWithinAt_vel ht).congr_of_eventuallyEq hev (hv ht)

/-- On the open interval `(0, T)`, a MEMS solution satisfies the classical second-order ODE
with `deriv x` and `deriv (deriv x)`. -/
theorem IsMemsSolution.secondOrderODE {m c k b g ε₀ S V T : ℝ} {x : ℝ → ℝ}
    (h : IsMemsSolution m c k b g ε₀ S V T x) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt x (deriv x t) t ∧
      HasDerivAt (deriv x) (memsAccel m c k b g ε₀ S V (x t) (deriv x t)) t := by
  have hev : deriv x =ᶠ[𝓝 t] derivWithin x (Ici 0) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ (h.derivWithin_eq_deriv hs).symm
  refine ⟨?_, ?_⟩
  · have hx := h.hasDerivAt_pos ht; rwa [h.derivWithin_eq_deriv ht] at hx
  · rw [← h.derivWithin_eq_deriv ht]; exact (h.hasDerivAt_vel ht).congr_of_eventuallyEq hev

/-- Global forward solution `x` to the MEMS actuator system defined for all `T > 0`. -/
def IsGlobalMemsSolution (m c k b g ε₀ S V : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ T > 0, IsMemsSolution m c k b g ε₀ S V T x

/-- Definitional unfolding for `IsGlobalMemsSolution`. -/
theorem isGlobalMemsSolution_def (m c k b g ε₀ S V : ℝ) (x : ℝ → ℝ) :
    IsGlobalMemsSolution m c k b g ε₀ S V x ↔ ∀ T > 0, IsMemsSolution m c k b g ε₀ S V T x :=
  Iff.rfl

/-- Characterization of `IsGlobalMemsSolution` via pointwise conditions for all `t ≥ 0`. -/
theorem isGlobalMemsSolution_iff (m c k b g ε₀ S V : ℝ) (x : ℝ → ℝ) :
    IsGlobalMemsSolution m c k b g ε₀ S V x ↔
      x 0 = 0 ∧ derivWithin x (Ici 0) 0 = 0 ∧
        ∀ t ≥ 0, x t < g ∧
          HasDerivWithinAt x (derivWithin x (Ici 0) t) (Ici 0) t ∧
          HasDerivWithinAt (derivWithin x (Ici 0))
            (memsAccel m c k b g ε₀ S V (x t) (derivWithin x (Ici 0) t)) (Ici 0) t := by
  refine ⟨fun h ↦ ⟨(h 1 zero_lt_one).zero, (h 1 zero_lt_one).derivWithin_zero, fun t ht ↦ ?_⟩,
    fun ⟨hx0, hv0, hall⟩ T hT ↦ ⟨hT, hx0, hv0, fun t ht ↦ hall t ht.1⟩⟩
  exact (h (t + 1) (by linarith)).2.2.2 t ⟨ht, by linarith⟩

/-- On `(0, ∞)`, a global solution satisfies the classical second-order ODE. -/
theorem IsGlobalMemsSolution.secondOrderODE {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (h : IsGlobalMemsSolution m c k b g ε₀ S V x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (deriv x t) t ∧
      HasDerivAt (deriv x) (memsAccel m c k b g ε₀ S V (x t) (deriv x t)) t :=
  (h (t + 1) (by linarith)).secondOrderODE ⟨ht, by linarith⟩

/-- Finite-time touchdown (quench) solution: `x` approaches `g` and `deriv x` diverges to `+∞`
as `t` approaches a finite positive time `tPlus` from below. -/
def IsTouchdownSolution (m c k b g ε₀ S V : ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ tPlus : ℝ, 0 < tPlus ∧ IsMemsSolution m c k b g ε₀ S V tPlus x ∧
    Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧ Tendsto (deriv x) (𝓝[<] tPlus) atTop

/-- Definitional unfolding for `IsTouchdownSolution`. -/
theorem isTouchdownSolution_def (m c k b g ε₀ S V : ℝ) (x : ℝ → ℝ) :
    IsTouchdownSolution m c k b g ε₀ S V x ↔
      ∃ tPlus : ℝ, 0 < tPlus ∧ IsMemsSolution m c k b g ε₀ S V tPlus x ∧
        Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧ Tendsto (deriv x) (𝓝[<] tPlus) atTop := by exact Iff.rfl

/-- A touchdown solution cannot be a global MEMS solution. -/
theorem IsTouchdownSolution.not_isGlobalMemsSolution {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (htd : IsTouchdownSolution m c k b g ε₀ S V x) :
    ¬ IsGlobalMemsSolution m c k b g ε₀ S V x := by
  rintro hglob
  rcases htd with ⟨tPlus, htPlus, _, hx_lim, _⟩
  have hsol := hglob (tPlus + 1) (by linarith)
  have hcont : ContinuousWithinAt x (Iio tPlus) tPlus :=
    (hsol.hasDerivAt_pos ⟨htPlus, by linarith⟩).continuousAt.continuousWithinAt
  have heq : x tPlus = g := tendsto_nhds_unique hcont.tendsto hx_lim
  linarith [hsol.lt_gap ⟨htPlus.le, by linarith⟩]

/-- Forward solution `(φ, ψ)` in gap coordinates `φ = g - x`, `ψ = -x'` on `[0, T)`. -/
def IsGapSolution (m c k b g ε₀ S V T : ℝ) (φ ψ : ℝ → ℝ) : Prop :=
  0 < T ∧ φ 0 = g ∧ ψ 0 = 0 ∧
    ∀ t ∈ Ico 0 T, 0 < φ t ∧
      HasDerivWithinAt φ (ψ t) (Ici 0) t ∧
      HasDerivWithinAt ψ (gapVecField m c k b g ε₀ S V (φ t, ψ t)).2 (Ici 0) t

/-- Definitional unfolding for `IsGapSolution`. -/
theorem isGapSolution_def (m c k b g ε₀ S V T : ℝ) (φ ψ : ℝ → ℝ) :
    IsGapSolution m c k b g ε₀ S V T φ ψ ↔
      0 < T ∧ φ 0 = g ∧ ψ 0 = 0 ∧
        ∀ t ∈ Ico 0 T, 0 < φ t ∧
          HasDerivWithinAt φ (ψ t) (Ici 0) t ∧
          HasDerivWithinAt ψ (gapVecField m c k b g ε₀ S V (φ t, ψ t)).2 (Ici 0) t := by
  exact Iff.rfl

theorem IsGapSolution.zero_fst {m c k b g ε₀ S V T : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsGapSolution m c k b g ε₀ S V T φ ψ) : φ 0 = g := h.2.1

theorem IsGapSolution.zero_snd {m c k b g ε₀ S V T : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsGapSolution m c k b g ε₀ S V T φ ψ) : ψ 0 = 0 := h.2.2.1

/-- Equivalence between `IsGapSolution` and `IsMemsPhaseSolution` under `(x, v) = (g - φ, -ψ)`. -/
theorem isGapSolution_iff_isMemsPhaseSolution (m c k b g ε₀ S V T : ℝ) (φ ψ : ℝ → ℝ) :
    IsGapSolution m c k b g ε₀ S V T φ ψ ↔
      IsMemsPhaseSolution m c k b g ε₀ S V T (fun t ↦ g - φ t) (fun t ↦ -ψ t) := by
  constructor
  · rintro ⟨hT, hφ0, hψ0, hall⟩
    refine ⟨hT, by simp [hφ0], by simp [hψ0], fun t ht ↦ ?_⟩
    rcases hall t ht with ⟨hφpos, hφd, hψd⟩
    refine ⟨by linarith, ?_, ?_⟩
    · simpa using (hasDerivWithinAt_const t (Ici 0) g).fun_sub hφd
    · have hconj := congrArg Prod.snd (gapVecField_conj m c k b g ε₀ S V (g - φ t) (-ψ t))
      simp only [sub_sub_cancel, neg_neg] at hconj
      have hneg : -(gapVecField m c k b g ε₀ S V (φ t, ψ t)).2 =
          memsAccel m c k b g ε₀ S V (g - φ t) (-ψ t) := by linarith [hconj]
      simpa only [hneg] using hψd.fun_neg
  · rintro ⟨hT, hx0, hv0, hall⟩
    refine ⟨hT, by linarith, by linarith, fun t ht ↦ ?_⟩
    rcases hall t ht with ⟨hxlt, hxd, hvd⟩
    refine ⟨by linarith, ?_, ?_⟩
    · exact (((hasDerivWithinAt_const t (Ici 0) g).fun_sub hxd).congr
        (fun s _ ↦ (sub_sub_cancel g (φ s)).symm)
        (sub_sub_cancel g (φ t)).symm).congr_deriv (by ring)
    · have hconj := congrArg Prod.snd (gapVecField_conj m c k b g ε₀ S V (g - φ t) (-ψ t))
      simp only [sub_sub_cancel, neg_neg] at hconj
      exact (hvd.fun_neg.congr (fun s _ ↦ (neg_neg (ψ s)).symm)
        (neg_neg (ψ t)).symm).congr_deriv (by linarith [hconj])

/-- Transforming a phase solution `(x, v)` into gap coordinates `(g - x, -v)`. -/
theorem IsMemsPhaseSolution.isGapSolution {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) :
    IsGapSolution m c k b g ε₀ S V T (fun t ↦ g - x t) (fun t ↦ -v t) := by
  rw [isGapSolution_iff_isMemsPhaseSolution]
  simpa only [sub_sub_cancel, neg_neg] using h

/-- Forward solution `(φs, ψs)` to the time-rescaled polynomial system on `[0, S_len)` starting
from `(g, 0)`. -/
def IsDesingSolution (m c k b g ε₀ S V S_len : ℝ) (φs ψs : ℝ → ℝ) : Prop :=
  0 < S_len ∧ φs 0 = g ∧ ψs 0 = 0 ∧
    ∀ s ∈ Ico 0 S_len,
      HasDerivWithinAt (fun u ↦ (φs u, ψs u))
        (desingVecField m c k b g ε₀ S V (φs s, ψs s)) (Ici 0) s

/-- Definitional unfolding for `IsDesingSolution`. -/
theorem isDesingSolution_def (m c k b g ε₀ S V S_len : ℝ) (φs ψs : ℝ → ℝ) :
    IsDesingSolution m c k b g ε₀ S V S_len φs ψs ↔
      0 < S_len ∧ φs 0 = g ∧ ψs 0 = 0 ∧
        ∀ s ∈ Ico 0 S_len,
          HasDerivWithinAt (fun u ↦ (φs u, ψs u))
            (desingVecField m c k b g ε₀ S V (φs s, ψs s)) (Ici 0) s := by exact Iff.rfl

theorem IsDesingSolution.zero_fst {m c k b g ε₀ S V S_len : ℝ} {φs ψs : ℝ → ℝ}
    (h : IsDesingSolution m c k b g ε₀ S V S_len φs ψs) : φs 0 = g := h.2.1

theorem IsDesingSolution.zero_snd {m c k b g ε₀ S V S_len : ℝ} {φs ψs : ℝ → ℝ}
    (h : IsDesingSolution m c k b g ε₀ S V S_len φs ψs) : ψs 0 = 0 := h.2.2.1

/-- Time-rescaling from `IsGapSolution` to `IsDesingSolution`: if `dt / ds = φ(t(s))^2`, then
`(φ ∘ t, ψ ∘ t)` solves `desingVecField`. -/
theorem isDesingSolution_comp_of_isGapSolution {m c k b g ε₀ S V T S_len : ℝ}
    {φ ψ t : ℝ → ℝ} (hgap : IsGapSolution m c k b g ε₀ S V T φ ψ) (hS : 0 < S_len)
    (ht0 : t 0 = 0)
    (ht : ∀ s ∈ Ico 0 S_len, t s ∈ Ico 0 T ∧ HasDerivWithinAt t (φ (t s) ^ 2) (Ici 0) s) :
    IsDesingSolution m c k b g ε₀ S V S_len (φ ∘ t) (ψ ∘ t) := by
  refine ⟨hS, by simp [ht0, hgap.zero_fst], by simp [ht0, hgap.zero_snd], fun s hs ↦ ?_⟩
  rcases ht s hs with ⟨hts, htd⟩
  rcases hgap.2.2.2 (t s) hts with ⟨hφpos, hφd, hψd⟩
  have hmaps : MapsTo t (Ico 0 S_len) (Ici 0) := fun u hu ↦ (ht u hu).1.1
  have htd' := htd.mono (Ico_subset_Ici_self : Ico 0 S_len ⊆ Ici 0)
  have hd := desingVecField_eq_smul_gapVecField m c k b g ε₀ S V hφpos.ne' (ψ (t s))
  have h1 : ψ (t s) * φ (t s) ^ 2 =
      (desingVecField m c k b g ε₀ S V ((φ ∘ t) s, (ψ ∘ t) s)).1 := by
    simp only [Function.comp_def, desingVecField_fst]; ring
  have h2 : (gapVecField m c k b g ε₀ S V (φ (t s), ψ (t s))).2 * φ (t s) ^ 2 =
      (desingVecField m c k b g ε₀ S V ((φ ∘ t) s, (ψ ∘ t) s)).2 := by
    simp only [Function.comp_def, hd, Prod.smul_snd, smul_eq_mul]; ring
  have hprod : HasDerivWithinAt (fun u ↦ ((φ ∘ t) u, (ψ ∘ t) u))
      (desingVecField m c k b g ε₀ S V ((φ ∘ t) s, (ψ ∘ t) s)) (Ico 0 S_len) s :=
    ((hφd.comp s htd' hmaps).congr_deriv h1).prodMk ((hψd.comp s htd' hmaps).congr_deriv h2)
  exact hprod.mono_of_mem_nhdsWithin
    (by rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds hs.2))

/-- Reverse time-rescaling from `IsDesingSolution` (with `0 < φs`) to `IsGapSolution`. -/
theorem isGapSolution_comp_of_isDesingSolution {m c k b g ε₀ S V S_len T : ℝ}
    {φs ψs sOfT : ℝ → ℝ} (hdes : IsDesingSolution m c k b g ε₀ S V S_len φs ψs)
    (hφs_pos : ∀ s ∈ Ico 0 S_len, 0 < φs s) (hT : 0 < T) (hs0 : sOfT 0 = 0)
    (hs : ∀ t ∈ Ico 0 T,
      sOfT t ∈ Ico 0 S_len ∧ HasDerivWithinAt sOfT ((φs (sOfT t) ^ 2)⁻¹) (Ici 0) t) :
    IsGapSolution m c k b g ε₀ S V T (φs ∘ sOfT) (ψs ∘ sOfT) := by
  refine ⟨hT, by simp [hs0, hdes.zero_fst], by simp [hs0, hdes.zero_snd], fun t ht ↦ ?_⟩
  rcases hs t ht with ⟨hst, hsd⟩
  have hφpos : 0 < φs (sOfT t) := hφs_pos (sOfT t) hst
  have hnhds : Ico 0 T ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iio]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)
  have hmaps : MapsTo sOfT (Ico 0 T) (Ici 0) := fun u hu ↦ (hs u hu).1.1
  have hsd' := hsd.mono (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0)
  have hdes_t := hdes.2.2.2 (sOfT t) hst
  have hφd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt _
    hdes_t).comp t hsd' hmaps
  have hψd := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt _
    hdes_t).comp t hsd' hmaps
  have h1 : (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (desingVecField m c k b g ε₀ S V (φs (sOfT t), ψs (sOfT t))) * (φs (sOfT t) ^ 2)⁻¹ =
      ψs (sOfT t) := by
    simp only [ContinuousLinearMap.coe_fst', desingVecField_fst]
    field_simp [hφpos.ne']
  have h2 : (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (desingVecField m c k b g ε₀ S V (φs (sOfT t), ψs (sOfT t))) * (φs (sOfT t) ^ 2)⁻¹ =
      (gapVecField m c k b g ε₀ S V (φs (sOfT t), ψs (sOfT t))).2 := by
    rw [desingVecField_eq_smul_gapVecField m c k b g ε₀ S V hφpos.ne' (ψs (sOfT t))]
    simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul]
    field_simp [hφpos.ne']
  exact ⟨hφpos, (hφd.congr_deriv h1).mono_of_mem_nhdsWithin hnhds,
    (hψd.congr_deriv h2).mono_of_mem_nhdsWithin hnhds⟩

/-- Construction of a time-rescaling map `t : ℝ → ℝ` on `[0, S_len)` covering `[0, T₀)` for any
`0 < T₀ < T` along an `IsGapSolution`. -/
theorem exists_timeRescaling_of_isGapSolution {m c k b g ε₀ S V T T₀ : ℝ}
    {φ ψ : ℝ → ℝ} (hgap : IsGapSolution m c k b g ε₀ S V T φ ψ) (hT₀ : T₀ ∈ Ioo 0 T) :
    ∃ S_len > 0, ∃ t : ℝ → ℝ,
      t 0 = 0 ∧ StrictMonoOn t (Ico 0 S_len) ∧ t '' Ico 0 S_len = Ico 0 T₀ ∧
      (∀ s ∈ Ico 0 S_len, t s ∈ Ico 0 T ∧ HasDerivWithinAt t (φ (t s) ^ 2) (Ici 0) s) ∧
      IsDesingSolution m c k b g ε₀ S V S_len (φ ∘ t) (ψ ∘ t) := by
  classical
  have hsub : Icc 0 T₀ ⊆ Ico 0 T := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hT₀.2⟩
  have hφ_cont : ContinuousOn φ (Icc 0 T₀) := fun u hu ↦
    (hgap.2.2.2 u (hsub hu)).2.1.continuousWithinAt.mono (hsub.trans Ico_subset_Ici_self)
  let invSq : ℝ → ℝ := fun τ ↦ (φ τ ^ 2)⁻¹
  have hinvSq_cont : ContinuousOn invSq (Icc 0 T₀) :=
    (hφ_cont.pow 2).inv₀ fun u hu ↦ pow_ne_zero 2 (hgap.2.2.2 u (hsub hu)).1.ne'
  obtain ⟨tm, htm_mem, htm_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT₀.1.le⟩ hinvSq_cont
  let c₀ : ℝ := invSq tm
  have hc₀_pos : 0 < c₀ := by
    have : 0 < φ tm := (hgap.2.2.2 tm (hsub htm_mem)).1
    dsimp only [c₀, invSq]; positivity
  let sFun : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, invSq τ
  have hs0 : sFun 0 = 0 := intervalIntegral.integral_same
  have hs_deriv : ∀ u ∈ Icc 0 T₀, HasDerivWithinAt sFun (invSq u) (Icc 0 T₀) u := by
    intro u hu
    have : Fact (u ∈ Icc 0 T₀) := ⟨hu⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hinvSq_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT₀.1.le⟩ hu)).intervalIntegrable)
      (hinvSq_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hinvSq_cont u hu)
  have hs_diff_lower : ∀ u₁ u₂ : ℝ, u₁ ∈ Icc 0 T₀ → u₂ ∈ Icc 0 T₀ → u₁ ≤ u₂ →
      c₀ * (u₂ - u₁) ≤ sFun u₂ - sFun u₁ := by
    intro u₁ u₂ hu₁ hu₂ h12
    have hd : ∀ u ∈ Icc 0 T₀,
        HasDerivWithinAt (fun x ↦ sFun x - c₀ * x) (invSq u - c₀) (Icc 0 T₀) u := fun u hu ↦
      (hs_deriv u hu).fun_sub (((hasDerivAt_id' u).const_mul c₀).hasDerivWithinAt.congr_deriv
        (by ring))
    have hmono : MonotoneOn (fun x ↦ sFun x - c₀ * x) (Icc 0 T₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T₀)
        (fun u hu ↦ (hd u hu).continuousWithinAt)
        (fun u hu ↦ (hd u (interior_subset hu)).mono interior_subset)
        (fun _ hu ↦ sub_nonneg.mpr (htm_min (interior_subset hu)))
    linarith [hmono hu₁ hu₂ h12]
  have hs_strict : StrictMonoOn sFun (Icc 0 T₀) := fun u₁ hu₁ u₂ hu₂ h12 ↦ by
    linarith [hs_diff_lower u₁ u₂ hu₁ hu₂ h12.le, mul_pos hc₀_pos (sub_pos.mpr h12)]
  let S_len : ℝ := sFun T₀
  have hS_pos : 0 < S_len := hs0 ▸ hs_strict ⟨le_rfl, hT₀.1.le⟩ ⟨hT₀.1.le, le_rfl⟩ hT₀.1
  have hs_surj : Icc 0 S_len ⊆ sFun '' Icc 0 T₀ := fun _ hy ↦
    intermediate_value_Icc hT₀.1.le (fun u hu ↦ (hs_deriv u hu).continuousWithinAt)
      (by simpa only [hs0] using hy)
  let t : ℝ → ℝ := fun y ↦ if y ∈ Ico 0 S_len then Function.invFunOn sFun (Icc 0 T₀) y else T₀
  have ht_spec : ∀ y ∈ Ico 0 S_len, t y ∈ Ico 0 T₀ ∧ sFun (t y) = y := by
    intro y hy
    obtain ⟨u, huIcc, rfl⟩ := hs_surj ⟨hy.1, hy.2.le⟩
    have hu_eq : Function.invFunOn sFun (Icc 0 T₀) (sFun u) = u :=
      hs_strict.injOn (Function.invFunOn_mem ⟨u, huIcc, rfl⟩) huIcc
        (Function.invFunOn_eq ⟨u, huIcc, rfl⟩)
    have hu_lt : u < T₀ := by
      by_contra hge; push Not at hge
      have heq : u = T₀ := le_antisymm huIcc.2 hge
      rw [heq] at hy; exact hy.2.ne rfl
    have htu : t (sFun u) = u := by dsimp only [t]; rw [ite_eq_left hy, hu_eq]
    rw [htu]; exact ⟨⟨huIcc.1, hu_lt⟩, rfl⟩
  have ht0 : t 0 = 0 := by
    have h0 := ht_spec 0 ⟨le_rfl, hS_pos⟩
    exact hs_strict.injOn ⟨h0.1.1, h0.1.2.le⟩ ⟨le_rfl, hT₀.1.le⟩ (h0.2.trans hs0.symm)
  have ht_mono : StrictMonoOn t (Ico 0 S_len) := by
    intro y₁ hy₁ y₂ hy₂ hy12
    have h1 := ht_spec y₁ hy₁; have h2 := ht_spec y₂ hy₂
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [h2.2.symm.trans (congrArg sFun heq |>.trans h1.2)]
    · linarith [h2.2 ▸ h1.2 ▸ hs_strict ⟨h2.1.1, h2.1.2.le⟩ ⟨h1.1.1, h1.1.2.le⟩ hlt]
  have ht_img : t '' Ico 0 S_len = Ico 0 T₀ := by
    ext u
    refine ⟨by rintro ⟨y, hy, rfl⟩; exact (ht_spec y hy).1, fun hu ↦ ?_⟩
    have huIcc : u ∈ Icc 0 T₀ := ⟨hu.1, hu.2.le⟩
    have hsu : sFun u ∈ Ico 0 S_len := by
      refine ⟨?_, hs_strict huIcc ⟨hT₀.1.le, le_rfl⟩ hu.2⟩
      by_cases hu0 : u = 0
      · rw [hu0, hs0]
      · exact hs0 ▸ (hs_strict ⟨le_rfl, hT₀.1.le⟩ huIcc (lt_of_le_of_ne hu.1 (Ne.symm hu0))).le
    exact ⟨sFun u, hsu, hs_strict.injOn ⟨(ht_spec _ hsu).1.1, (ht_spec _ hsu).1.2.le⟩ huIcc
      (ht_spec _ hsu).2⟩
  have ht_lip : LipschitzOnWith c₀⁻¹.toNNReal t (Ico 0 S_len) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    wlog h12 : y₁ ≤ y₂ generalizing y₁ y₂
    · rw [dist_comm, dist_comm y₁]; exact this y₂ hy₂ y₁ hy₁ (le_of_not_ge h12)
    have ht12 := ht_mono.monotoneOn hy₁ hy₂ h12
    have h1 := ht_spec y₁ hy₁; have h2 := ht_spec y₂ hy₂
    have hlow := hs_diff_lower (t y₁) (t y₂) ⟨h1.1.1, h1.1.2.le⟩ ⟨h2.1.1, h2.1.2.le⟩ ht12
    rw [h1.2, h2.2] at hlow
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (t y₁), abs_sub_comm y₁,
      abs_of_nonneg (sub_nonneg.mpr ht12), abs_of_nonneg (sub_nonneg.mpr h12),
      Real.coe_toNNReal _ (inv_pos.mpr hc₀_pos).le]
    exact (le_inv_mul_iff₀ hc₀_pos).mpr hlow
  have ht_deriv :
      ∀ s ∈ Ico 0 S_len, t s ∈ Ico 0 T ∧ HasDerivWithinAt t (φ (t s) ^ 2) (Ici 0) s := by
    intro s hs
    have hspec := ht_spec s hs
    have hts : t s ∈ Ico 0 T := ⟨hspec.1.1, hspec.1.2.trans hT₀.2⟩
    have hnhds_s : Ico 0 S_len ∈ 𝓝[Ici 0] s := by
      rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds hs.2)
    have hinv_ne : invSq (t s) ≠ 0 := by
      have : 0 < φ (t s) := (hgap.2.2.2 (t s) hts).1
      dsimp only [invSq]; positivity
    have ht_lim : Tendsto t (𝓝[Ico 0 S_len \ {s}] s) (𝓝[Icc 0 T₀ \ {t s}] (t s)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(ht_lip.continuousOn s hs).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset),
        eventually_nhdsWithin_of_forall fun y hy ↦
          ⟨⟨(ht_spec y hy.1).1.1, (ht_spec y hy.1).1.2.le⟩,
            fun heq ↦ hy.2 (ht_mono.injOn hy.1 hs heq)⟩⟩
    have hrecip := ((hasDerivWithinAt_iff_tendsto_slope.mp
      (hs_deriv (t s) ⟨hspec.1.1, hspec.1.2.le⟩)).comp ht_lim).inv₀ hinv_ne
    have ht_within : HasDerivWithinAt t (φ (t s) ^ 2) (Ico 0 S_len) s := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hinv_val : (invSq (t s))⁻¹ = φ (t s) ^ 2 := by simp [invSq]
      rw [← hinv_val]
      refine hrecip.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
      simp only [Function.comp_def, slope_def_field]
      rw [(ht_spec y hy.1).2, hspec.2]
      have hys : y - s ≠ 0 := sub_ne_zero.mpr hy.2
      have htys : t y - t s ≠ 0 := sub_ne_zero.mpr fun heq ↦ hy.2 (ht_mono.injOn hy.1 hs heq)
      field_simp [hys, htys]
    exact ⟨hts, ht_within.mono_of_mem_nhdsWithin hnhds_s⟩
  exact ⟨S_len, hS_pos, t, ht0, ht_mono, ht_img, ht_deriv,
    isDesingSolution_comp_of_isGapSolution hgap hS_pos ht0 ht_deriv⟩

/-! ### Energy dissipation, nonnegativity, and velocity bounds -/

namespace IsMemsPhaseSolution

/-- Along any phase solution, `d/dt memsEnergy(x(t), v(t)) = -c * v(t)^2`. -/
theorem hasDerivWithinAt_energy {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : m ≠ 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ memsEnergy m k b g ε₀ S V (x s) (v s)) (-c * v t ^ 2)
      (Ici 0) t := by
  have hx := h.hasDerivWithinAt_pos ht
  have hv := h.hasDerivWithinAt_vel ht
  have hkin : HasDerivWithinAt (fun s ↦ (1 / 2) * m * v s ^ 2)
      ((1 / 2) * m * (2 * v t ^ 1 * memsAccel m c k b g ε₀ S V (x t) (v t))) (Ici 0) t :=
    (hv.pow 2).const_mul ((1 / 2) * m)
  have hpot : HasDerivWithinAt (fun s ↦ memsPotential k b g ε₀ S V (x s))
      ((k * x t + b * x t ^ 3 - (1 / 2) * ε₀ * S * V ^ 2 / (g - x t) ^ 2) * v t) (Ici 0) t :=
    (hasDerivAt_memsPotential k b g ε₀ S V (h.lt_gap ht).ne).comp_hasDerivWithinAt t hx
  convert hkin.fun_add hpot using 1
  · funext s; rfl
  · rw [memsAccel_def]; field_simp [hm]; ring

/-- Total energy is antitone on `[0, T)` whenever `0 ≤ c` and `0 < m`. -/
theorem energy_antitoneOn {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : 0 < m) (hc : 0 ≤ c) :
    AntitoneOn (fun s ↦ memsEnergy m k b g ε₀ S V (x s) (v s)) (Ico 0 T) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hsub : Icc t₁ t₂ ⊆ Ico 0 T := fun _ hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans_lt ht₂.2⟩
  have he_deriv : ∀ s ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun u ↦ -memsEnergy m k b g ε₀ S V (x u) (v u))
        (c * v s ^ 2) (Icc t₁ t₂) s := fun s hs ↦ by
    have hd := (h.hasDerivWithinAt_energy hm.ne' (hsub hs)).fun_neg
    convert hd.mono (hsub.trans Ico_subset_Ici_self) using 1
    ring
  have hmono : MonotoneOn (fun u ↦ -memsEnergy m k b g ε₀ S V (x u) (v u)) (Icc t₁ t₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ c * v s ^ 2) (convex_Icc t₁ t₂)
      (fun s hs ↦ (he_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (he_deriv s (interior_subset hs)).mono interior_subset)
      (fun _ _ ↦ by positivity)
  linarith [hmono (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12]

/-- Total energy along any solution never exceeds its initial value `E(0, 0)`. -/
theorem energy_le_zero {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : 0 < m) (hc : 0 ≤ c)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    memsEnergy m k b g ε₀ S V (x t) (v t) ≤ memsEnergy m k b g ε₀ S V 0 0 := by
  simpa only [h.zero_fst, h.zero_snd] using
    h.energy_antitoneOn hm hc ⟨le_rfl, h.pos⟩ ht ht.1

/-- Nonnegativity of displacement `0 ≤ x(t)` on `[0, T)` for any spring parameter `b : ℝ`. -/
theorem nonneg {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : 0 < m) (hc : 0 ≤ c)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    {t : ℝ} (ht : t ∈ Ico 0 T) : 0 ≤ x t := by
  by_contra hneg; push Not at hneg
  let S₀ : Set ℝ := Icc 0 t ∩ x ⁻¹' Ici 0
  have h0_mem : (0 : ℝ) ∈ S₀ := ⟨⟨le_rfl, ht.1⟩, h.zero_fst.ge⟩
  have hS₀_ne : S₀.Nonempty := ⟨0, h0_mem⟩
  have hS₀_bdd : BddAbove S₀ := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S₀
  have ht₀_ge : 0 ≤ t₀ := le_csSup hS₀_bdd h0_mem
  have ht₀_le : t₀ ≤ t := csSup_le hS₀_ne fun _ hs ↦ hs.1.2
  have hcont : ContinuousOn x (Icc 0 t) :=
    h.continuousOn_pos.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hS₀_closed : IsClosed S₀ :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
  have ht₀_mem : t₀ ∈ S₀ := hS₀_closed.closure_eq ▸ csSup_mem_closure hS₀_ne hS₀_bdd
  have ht₀_lt : t₀ < t := by
    rcases eq_or_lt_of_le ht₀_le with heq | hlt
    · have : 0 ≤ x t := heq ▸ ht₀_mem.2; linarith
    · exact hlt
  have hgt_neg : ∀ s ∈ Ioc t₀ t, x s < 0 := by
    intro s hs; by_contra hs_nonneg; push Not at hs_nonneg
    linarith [hs.1, le_csSup hS₀_bdd (⟨⟨ht₀_ge.trans hs.1.le, hs.2⟩, hs_nonneg⟩ : s ∈ S₀)]
  have hx0_le : x t₀ ≤ 0 := by
    have ht_lim : Tendsto x (𝓝[Ioc t₀ t] t₀) (𝓝 (x t₀)) :=
      (hcont t₀ ht₀_mem.1).mono fun s hs ↦ ⟨ht₀_ge.trans hs.1.le, hs.2⟩
    have : NeBot (𝓝[Ioc t₀ t] t₀) := left_nhdsWithin_Ioc_neBot ht₀_lt
    exact le_of_tendsto ht_lim (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_neg s hs).le)
  have hx_eq_0 : x t₀ = 0 := le_antisymm hx0_le ht₀_mem.2
  have ht₀_Ico : t₀ ∈ Ico 0 T := ⟨ht₀_ge, ht₀_lt.trans ht.2⟩
  have hE : memsEnergy m k b g ε₀ S V 0 (v t₀) ≤ memsEnergy m k b g ε₀ S V 0 0 := by
    simpa only [hx_eq_0] using h.energy_le_zero hm hc ht₀_Ico
  rw [memsEnergy_def, memsEnergy_def] at hE
  have hv_eq_0 : v t₀ = 0 := by
    by_contra hv0
    have : 0 < (1 / 2) * m * v t₀ ^ 2 := by positivity
    linarith
  have hvd : HasDerivWithinAt v (memsAccel m c k b g ε₀ S V 0 0) (Ici t₀) t₀ := by
    have hd := (h.hasDerivWithinAt_vel ht₀_Ico).mono (Ici_subset_Ici.mpr ht₀_ge)
    rwa [hx_eq_0, hv_eq_0] at hd
  have hslope : Tendsto (fun s ↦ v s / (s - t₀)) (𝓝[Ici t₀ \ {t₀}] t₀)
      (𝓝 (memsAccel m c k b g ε₀ S V 0 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hvd).congr fun s ↦ by
      simp [slope_def_field, hv_eq_0]
  have hv_pos_ev : ∀ᶠ s in 𝓝[>] t₀, 0 < v s := by
    have hsub : Ioi t₀ ⊆ Ici t₀ \ {t₀} := fun _ (hs : t₀ < _) ↦ ⟨hs.le, hs.ne'⟩
    have h1 := (hslope.mono_left (nhdsWithin_mono t₀ hsub)).eventually
      (Ioi_mem_nhds (memsAccel_zero_zero_pos hm hg hε₀ hS hV c k b))
    refine (h1.and self_mem_nhdsWithin).mono fun s hs ↦ ?_
    have hmul := mul_pos hs.1 (sub_pos.mpr hs.2)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hs.2.ne')] at hmul
  obtain ⟨u₀, hu₀_gt, hu₀⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hv_pos_ev
  let t₁ : ℝ := min t u₀
  have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt hu₀_gt
  have hmono_x : MonotoneOn x (Icc t₀ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc t₀ t₁)
      (hcont.mono fun s hs ↦ ⟨ht₀_ge.trans hs.1, hs.2.trans (min_le_left _ _)⟩)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (h.hasDerivAt_pos ⟨ht₀_ge.trans_lt hs.1,
        (lt_of_lt_of_le hs.2 (min_le_left _ _)).trans ht.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hs
      exact (hu₀ ⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩).le
  linarith [hmono_x (left_mem_Icc.mpr ht₁_gt.le) (right_mem_Icc.mpr ht₁_gt.le) ht₁_gt.le,
    hgt_neg t₁ ⟨ht₁_gt, min_le_left _ _⟩]

/-- Explicit squared-velocity bound whenever `x t ≤ r < g`. -/
theorem vel_sq_le_of_le {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : 0 < m) (hc : 0 ≤ c)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    {t r : ℝ} (ht : t ∈ Ico 0 T) (hrg : r < g) (hxr : x t ≤ r) :
    v t ^ 2 ≤ 2 * (memsEnergy m k b g ε₀ S V 0 0 -
      (min 0 (1 / 2 * k) * r ^ 2 + min 0 (1 / 4 * b) * r ^ 4 -
        (1 / 2) * ε₀ * S * V ^ 2 / (g - r))) / m := by
  have hx0 := h.nonneg hm hc hg hε₀ hS hV ht
  have hpot := memsPotential_ge_of_nonneg_le (k := k) (b := b) (V := V) hε₀.le hS.le hrg hx0 hxr
  have hE := h.energy_le_zero hm hc ht
  rw [memsEnergy_def] at hE
  rw [le_div_iff₀ hm]
  linarith

/-- Explicit velocity norm bound `|v t| ≤ ...` whenever `x t ≤ r < g`. -/
theorem norm_vel_le_of_le {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : 0 < m) (hc : 0 ≤ c)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    {t r : ℝ} (ht : t ∈ Ico 0 T) (hrg : r < g) (hxr : x t ≤ r) :
    |v t| ≤ Real.sqrt (2 * (memsEnergy m k b g ε₀ S V 0 0 -
      (min 0 (1 / 2 * k) * r ^ 2 + min 0 (1 / 4 * b) * r ^ 4 -
        (1 / 2) * ε₀ * S * V ^ 2 / (g - r))) / m) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.vel_sq_le_of_le hm hc hg hε₀ hS hV ht hrg hxr)

/-- Uniform acceleration bound when `0 ≤ x ≤ r < g` and `|v| ≤ M`. -/
theorem accel_abs_le_of_le {m c k b g ε₀ S V x v r M : ℝ} (hm : 0 < m)
    (hε₀ : 0 ≤ ε₀) (hS : 0 ≤ S) (hrg : r < g) (hx0 : 0 ≤ x) (hxr : x ≤ r) (hv : |v| ≤ M) :
    |memsAccel m c k b g ε₀ S V x v| ≤
      (|c| * M + |k| * r + |b| * r ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / (g - r) ^ 2) / m := by
  rw [memsAccel_def, abs_div, abs_of_pos hm]
  gcongr
  have hgr : 0 < g - r := sub_pos.mpr hrg
  have hgx : g - r ≤ g - x := sub_le_sub_left hxr g
  have hnum : 0 ≤ (1 / 2) * ε₀ * S * V ^ 2 := by positivity
  have hdiv : |(1 / 2) * ε₀ * S * V ^ 2 / (g - x) ^ 2| ≤
      (1 / 2) * ε₀ * S * V ^ 2 / (g - r) ^ 2 := by
    rw [abs_of_nonneg (div_nonneg hnum (sq_nonneg _))]
    exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos hgr) (by nlinarith)
  have h1 : |-c * v| ≤ |c| * M := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg c)
  have h2 : |-k * x| ≤ |k| * r := by
    rw [abs_mul, abs_neg, abs_of_nonneg hx0]; exact mul_le_mul_of_nonneg_left hxr (abs_nonneg k)
  have h3 : |-b * x ^ 3| ≤ |b| * r ^ 3 := by
    rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxr 3) (abs_nonneg b)
  have htri : |-c * v - k * x - b * x ^ 3| ≤ |-c * v| + |-k * x| + |-b * x ^ 3| := by
    rw [show -c * v - k * x - b * x ^ 3 = (-c * v + -(k * x)) + -(b * x ^ 3) by ring]
    calc
      |(-c * v + -(k * x)) + -(b * x ^ 3)|
          ≤ |-c * v + -(k * x)| + |-(b * x ^ 3)| := abs_add_le _ _
      _ ≤ (|-c * v| + |-(k * x)|) + |-(b * x ^ 3)| := by gcongr; exact abs_add_le _ _
      _ = |-c * v| + |-k * x| + |-b * x ^ 3| := by simp [neg_mul]
  linarith [abs_add_le (-c * v - k * x - b * x ^ 3) ((1 / 2) * ε₀ * S * V ^ 2 / (g - x) ^ 2)]

end IsMemsPhaseSolution

/-- Nonnegativity of scalar MEMS solutions on `[0, T)`. -/
theorem IsMemsSolution.nonneg {m c k b g ε₀ S V T : ℝ} {x : ℝ → ℝ}
    (h : IsMemsSolution m c k b g ε₀ S V T x) (hm : 0 < m) (hc : 0 ≤ c)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    {t : ℝ} (ht : t ∈ Ico 0 T) : 0 ≤ x t :=
  IsMemsPhaseSolution.nonneg h hm hc hg hε₀ hS hV ht

/-- Nonnegativity of global MEMS solutions for all `t ≥ 0`. -/
theorem IsGlobalMemsSolution.nonneg {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (h : IsGlobalMemsSolution m c k b g ε₀ S V x) (hm : 0 < m) (hc : 0 ≤ c)
    (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t :=
  (h (t + 1) (by linarith)).nonneg hm hc hg hε₀ hS hV ⟨ht, by linarith⟩

/-! ### Local existence, uniqueness, and maximal forward continuation -/

/-- Smoothness (`C^1`) of `memsVecField` on the half-plane `{p : ℝ × ℝ | p.1 < g}`. -/
theorem contDiffOn_memsVecField (m c k b g ε₀ S V : ℝ) :
    ContDiffOn ℝ 1 (memsVecField m c k b g ε₀ S V) {p : ℝ × ℝ | p.1 < g} := by
  have hf : memsVecField m c k b g ε₀ S V = fun p : ℝ × ℝ ↦
      (p.2, (-c * p.2 - k * p.1 - b * p.1 ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / (g - p.1) ^ 2) / m) := by
    ext p <;> simp [memsVecField_def, memsAccel_def]
  rw [hf]
  refine contDiffOn_snd.prodMk (ContDiffOn.div_const ?_ m)
  refine (((((contDiffOn_const.mul contDiffOn_snd).sub (contDiffOn_const.mul contDiffOn_fst)).sub
    (contDiffOn_const.mul (contDiffOn_fst.pow 3)))).add ?_)
  exact ContDiffOn.div contDiffOn_const ((contDiffOn_const.sub contDiffOn_fst).pow 2)
    fun _ hp ↦ pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hp))

/-- `memsVecField` is `C^1` at any `(x₀, v₀)` with `x₀ < g`. -/
theorem contDiffAt_memsVecField (m c k b g ε₀ S V : ℝ) {p : ℝ × ℝ} (hp : p.1 < g) :
    ContDiffAt ℝ 1 (memsVecField m c k b g ε₀ S V) p :=
  (contDiffOn_memsVecField m c k b g ε₀ S V).contDiffAt
    ((isOpen_lt continuous_fst continuous_const).mem_nhds hp)

/-- Local Picard-Lindelof existence around any initial time `t₀` and initial state `(x₀, v₀)` with
`x₀ < g`. -/
theorem exists_local_memsPhaseSolution_from (m c k b g ε₀ S V t₀ x₀ v₀ : ℝ) (hx₀ : x₀ < g) :
    ∃ ε > 0, ∃ x v : ℝ → ℝ, x t₀ = x₀ ∧ v t₀ = v₀ ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), x t < g ∧
        HasDerivAt x (v t) t ∧ HasDerivAt v (memsAccel m c k b g ε₀ S V (x t) (v t)) t := by
  have hcd := contDiffAt_memsVecField m c k b g ε₀ S V (p := (x₀, v₀)) hx₀
  obtain ⟨γ, hγ0, ε₁, hε₁, hγ⟩ :=
    hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  let x : ℝ → ℝ := fun t ↦ (γ t).1
  let v : ℝ → ℝ := fun t ↦ (γ t).2
  have hx_eq : x t₀ = x₀ := congrArg Prod.fst hγ0
  have hv_eq : v t₀ = v₀ := congrArg Prod.snd hγ0
  have hcont_x : ContinuousAt x t₀ :=
    continuous_fst.continuousAt.comp (hγ t₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨ε₂, hε₂, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_x.eventually (Iio_mem_nhds (hx_eq ▸ hx₀)))
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, x, v, hx_eq, hv_eq, fun t ht ↦ ?_⟩
  have ht1 : t ∈ Ioo (t₀ - ε₁) (t₀ + ε₁) :=
    ⟨by linarith [ht.1, min_le_left ε₁ ε₂], by linarith [ht.2, min_le_left ε₁ ε₂]⟩
  have ht2 : dist t t₀ < ε₂ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε₁ ε₂], by linarith [ht.2, min_le_right ε₁ ε₂]⟩
  have hdt := hγ t ht1
  refine ⟨hball ht2, ?_, ?_⟩
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', memsVecField_fst] using
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hdt
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', memsVecField_snd] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hdt

/-- Local existence of an `IsMemsPhaseSolution` starting from `(0, 0)` at `t = 0`. -/
theorem exists_local_memsPhaseSolution (m c k b g ε₀ S V : ℝ) (hg : 0 < g) :
    ∃ T > 0, ∃ x v : ℝ → ℝ, IsMemsPhaseSolution m c k b g ε₀ S V T x v := by
  obtain ⟨T, hT, x, v, hx0, hv0, hall⟩ :=
    exists_local_memsPhaseSolution_from m c k b g ε₀ S V 0 0 0 hg
  refine ⟨T, hT, x, v, hT, hx0, hv0, fun t ht ↦ ?_⟩
  have hpt := hall t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨hpt.1, hpt.2.1.hasDerivWithinAt, hpt.2.2.hasDerivWithinAt⟩

/-- Uniqueness of solutions to `γ' = memsVecField ∘ γ` on `[a, b]` inside `{p | p.1 < g}`. -/
private theorem mems_ode_unique_Icc {m c k b_stiff g ε₀ S V a b : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hab : a ≤ b)
    (hγ₁_cont : ContinuousOn γ₁ (Icc a b)) (hγ₂_cont : ContinuousOn γ₂ (Icc a b))
    (hγ₁_lt : ∀ t ∈ Icc a b, (γ₁ t).1 < g) (hγ₂_lt : ∀ t ∈ Icc a b, (γ₂ t).1 < g)
    (hγ₁_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt γ₁ (memsVecField m c k b_stiff g ε₀ S V (γ₁ t))
      (Ici t) t)
    (hγ₂_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt γ₂ (memsVecField m c k b_stiff g ε₀ S V (γ₂ t))
      (Ici t) t)
    (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) := by
  let Kset : Set (ℝ × ℝ) := (γ₁ '' Icc a b) ∪ (γ₂ '' Icc a b)
  have hK_cpt : IsCompact Kset :=
    (isCompact_Icc.image_of_continuousOn hγ₁_cont).union
      (isCompact_Icc.image_of_continuousOn hγ₂_cont)
  have hK_ne : Kset.Nonempty := ⟨γ₁ a, Or.inl ⟨a, left_mem_Icc.mpr hab, rfl⟩⟩
  obtain ⟨pmax, hpmax, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_fst.continuousOn
  obtain ⟨pmin, _, hmin⟩ := hK_cpt.exists_isMinOn hK_ne continuous_fst.continuousOn
  obtain ⟨pvel, _, hvel⟩ :=
    hK_cpt.exists_isMaxOn hK_ne (continuous_abs.comp continuous_snd).continuousOn
  have hpmax_lt : pmax.1 < g := by
    rcases hpmax with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> [exact hγ₁_lt t ht; exact hγ₂_lt t ht]
  let Sbox : Set (ℝ × ℝ) := Icc pmin.1 pmax.1 ×ˢ Icc (-|pvel.2|) |pvel.2|
  obtain ⟨_, hLip⟩ := ((contDiffOn_memsVecField m c k b_stiff g ε₀ S V).mono
    fun (_ : ℝ × ℝ) (hp : _ ∈ Icc pmin.1 pmax.1 ×ˢ Icc (-|pvel.2|) |pvel.2|) ↦
      hp.1.2.trans_lt hpmax_lt).exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  have hmem_box : ∀ t ∈ Icc a b, γ₁ t ∈ Sbox ∧ γ₂ t ∈ Sbox := fun t ht ↦
    ⟨⟨⟨hmin (Or.inl ⟨t, ht, rfl⟩), hmax (Or.inl ⟨t, ht, rfl⟩)⟩,
        abs_le.mp (hvel (Or.inl ⟨t, ht, rfl⟩))⟩,
     ⟨⟨hmin (Or.inr ⟨t, ht, rfl⟩), hmax (Or.inr ⟨t, ht, rfl⟩)⟩,
        abs_le.mp (hvel (Or.inr ⟨t, ht, rfl⟩))⟩⟩
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip) hγ₁_cont hγ₁_deriv
    (fun t ht ↦ (hmem_box t (Ico_subset_Icc_self ht)).1) hγ₂_cont hγ₂_deriv
    (fun t ht ↦ (hmem_box t (Ico_subset_Icc_self ht)).2) ha

/-- Uniqueness of two phase solutions on `Ico 0 (min T₁ T₂)`. -/
theorem IsMemsPhaseSolution.eqOn {m c k b g ε₀ S V T₁ T₂ : ℝ} {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (h₁ : IsMemsPhaseSolution m c k b g ε₀ S V T₁ x₁ v₁)
    (h₂ : IsMemsPhaseSolution m c k b g ε₀ S V T₂ x₂ v₂) :
    EqOn x₁ x₂ (Ico 0 (min T₁ T₂)) ∧ EqOn v₁ v₂ (Ico 0 (min T₁ T₂)) := by
  have hboth : ∀ t ∈ Ico 0 (min T₁ T₂), (x₁ t, v₁ t) = (x₂ t, v₂ t) := fun t ht ↦ by
    have hsub₁ : Icc 0 t ⊆ Ico 0 T₁ :=
      fun _ hs ↦ ⟨hs.1, hs.2.trans_lt (ht.2.trans_le (min_le_left _ _))⟩
    have hsub₂ : Icc 0 t ⊆ Ico 0 T₂ :=
      fun _ hs ↦ ⟨hs.1, hs.2.trans_lt (ht.2.trans_le (min_le_right _ _))⟩
    exact mems_ode_unique_Icc (m := m) (c := c) (k := k) (b_stiff := b) (g := g)
      (ε₀ := ε₀) (S := S) (V := V) ht.1
      ((h₁.continuousOn_pos.prodMk h₁.continuousOn_vel).mono hsub₁)
      ((h₂.continuousOn_pos.prodMk h₂.continuousOn_vel).mono hsub₂)
      (fun s hs ↦ h₁.lt_gap (hsub₁ hs)) (fun s hs ↦ h₂.lt_gap (hsub₂ hs))
      (fun s hs ↦ (h₁.hasDerivWithinAt_prod (hsub₁ (Ico_subset_Icc_self hs))).mono
        (Ici_subset_Ici.mpr hs.1))
      (fun s hs ↦ (h₂.hasDerivWithinAt_prod (hsub₂ (Ico_subset_Icc_self hs))).mono
        (Ici_subset_Ici.mpr hs.1))
      (by simp [h₁.zero_fst, h₁.zero_snd, h₂.zero_fst, h₂.zero_snd]) ⟨ht.1, le_rfl⟩
  exact ⟨fun t ht ↦ congrArg Prod.fst (hboth t ht), fun t ht ↦ congrArg Prod.snd (hboth t ht)⟩

/-- Uniqueness of two scalar MEMS solutions on `Ico 0 (min T₁ T₂)`. -/
theorem IsMemsSolution.eqOn {m c k b g ε₀ S V T₁ T₂ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h₁ : IsMemsSolution m c k b g ε₀ S V T₁ x₁)
    (h₂ : IsMemsSolution m c k b g ε₀ S V T₂ x₂) :
    EqOn x₁ x₂ (Ico 0 (min T₁ T₂)) :=
  (IsMemsPhaseSolution.eqOn h₁ h₂).1

/-- Uniqueness of two global MEMS solutions on `Ici 0`. -/
theorem IsGlobalMemsSolution.eqOn {m c k b g ε₀ S V : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h₁ : IsGlobalMemsSolution m c k b g ε₀ S V x₁)
    (h₂ : IsGlobalMemsSolution m c k b g ε₀ S V x₂) :
    EqOn x₁ x₂ (Ici 0) := fun t ht ↦
  IsMemsSolution.eqOn (h₁ (t + 1) (by linarith [mem_Ici.mp ht]))
    (h₂ (t + 1) (by linarith [mem_Ici.mp ht])) ⟨ht, lt_min (lt_add_one t) (lt_add_one t)⟩

/-- Lipschitz bound on `[0, T)` from a uniform derivative bound. -/
private theorem mems_lipOn_of_deriv_bound {f f' : ℝ → ℝ} {T : ℝ} {M : ℝ≥0}
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hb : ∀ t ∈ Ico 0 T, |f' t| ≤ M) :
    LipschitzOnWith M f (Ico 0 T) := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge h12)
  have hsub : Icc t₁ t₂ ⊆ Ico 0 T := fun _ hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans_lt ht₂.2⟩
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hd s (hsub hs)).mono (hsub.trans Ico_subset_Ici_self))
    (fun s hs ↦ (Real.norm_eq_abs _).trans_le (hb s (hsub (Ico_subset_Icc_self hs))))
    t₂ (right_mem_Icc.mpr h12)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f t₁) (f t₂), abs_sub_comm t₁ t₂]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] using hmvt

/-- Left-endpoint derivative of a piecewisely glued function `if t < tPlus then f t else g t`. -/
private theorem mems_hasDerivWithinAt_Iic_ite {f f' g : ℝ → ℝ} {tPlus fLim f'Lim : ℝ}
    (htPlus : 0 < tPlus) (hdiff : ∀ t ∈ Ioo 0 tPlus, HasDerivAt f (f' t) t)
    (hfLim : Tendsto f (𝓝[<] tPlus) (𝓝 fLim)) (hf'Lim : Tendsto f' (𝓝[<] tPlus) (𝓝 f'Lim))
    (hgLim : g tPlus = fLim) :
    HasDerivWithinAt (fun t ↦ if t < tPlus then f t else g t) f'Lim (Iic tPlus) tPlus := by
  let h : ℝ → ℝ := fun t ↦ if t < tPlus then f t else g t
  have hev : ∀ t ∈ Ioo 0 tPlus, h =ᶠ[𝓝 t] f := fun t ht ↦
    Filter.eventuallyEq_of_mem (Iio_mem_nhds ht.2) fun s hs ↦ ite_eq_left hs
  have hIoo_lt : Ioo 0 tPlus ∈ 𝓝[<] tPlus := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds htPlus))
      self_mem_nhdsWithin
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (fun t ht ↦ ?_) ?_ hIoo_lt ?_
  · exact ((hdiff t ht).congr_of_eventuallyEq (hev t ht)).differentiableAt.differentiableWithinAt
  · change ContinuousWithinAt h (Ioo 0 tPlus) tPlus
    rw [ContinuousWithinAt, show h tPlus = fLim by simp [h, hgLim]]
    exact (hfLim.congr' (eventually_nhdsWithin_of_forall fun _ (hs : _ < tPlus) ↦
      (ite_eq_left hs).symm)).mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)
  · have hIoo_ev : ∀ᶠ t in 𝓝[<] tPlus, t ∈ Ioo 0 tPlus := hIoo_lt
    refine hf'Lim.congr' (hIoo_ev.mono fun t ht ↦ ?_)
    exact ((hdiff t ht).congr_of_eventuallyEq (hev t ht)).deriv.symm

/-- If a finite-time solution does not tend to `g` as `t → tPlus⁻`, it stays bounded strictly
below `g` on `[0, tPlus)`. -/
private theorem mems_bounded_of_not_tendsto_gap {m c k b g ε₀ S V tPlus : ℝ} {x : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x)
    (hnot : ¬ Tendsto x (𝓝[<] tPlus) (𝓝 g)) :
    ∃ rAll < g, ∀ t ∈ Ico 0 tPlus, x t ≤ rAll := by
  have htPlus_pos : 0 < tPlus := hsol.pos
  have hnot_all : ¬ ∀ r < g, ∀ᶠ t in 𝓝[<] tPlus, r < x t := by
    intro hall; apply hnot
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hev1 := hall (g - ε / 2) (by linarith)
    have hev2 : ∀ᶠ t in 𝓝[<] tPlus, t ∈ Ico 0 tPlus := by
      rw [← Ici_inter_Iio]
      exact (eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds htPlus_pos)).and
        self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev1.and hev2))
    refine ⟨δ, hδ, fun t ht_lt ht_dist ↦ ?_⟩
    have hp := hδ_prop ht_dist ht_lt; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hp.1], by linarith [hsol.lt_gap hp.2]⟩
  push Not at hnot_all
  obtain ⟨r, hrg, hr_freq⟩ := hnot_all
  let r₀ : ℝ := max r 0
  let r₁ : ℝ := (r₀ + g) / 2
  have hr₀_r₁ : r₀ < r₁ := by dsimp only [r₁, r₀]; linarith [max_lt hrg hg]
  have hr₁_g : r₁ < g := by dsimp only [r₁, r₀]; linarith [max_lt hrg hg]
  let V₁ : ℝ := Real.sqrt (2 * (memsEnergy m k b g ε₀ S V 0 0 -
    (min 0 (1 / 2 * k) * r₁ ^ 2 + min 0 (1 / 4 * b) * r₁ ^ 4 -
      (1 / 2) * ε₀ * S * V ^ 2 / (g - r₁))) / m)
  let V₂ : ℝ := max V₁ 1
  have hV₂_pos : 0 < V₂ := by positivity
  have hgap_pos : 0 < (r₁ - r₀) / (2 * V₂) := div_pos (sub_pos.mpr hr₀_r₁) (mul_pos two_pos hV₂_pos)
  have h_ev_int : ∀ᶠ t in 𝓝[<] tPlus, t ∈ Ioo (max 0 (tPlus - (r₁ - r₀) / (2 * V₂))) tPlus := by
    refine eventually_nhdsWithin_iff.mpr ?_
    have hmem : Ioi (max 0 (tPlus - (r₁ - r₀) / (2 * V₂))) ∈ 𝓝 tPlus :=
      Ioi_mem_nhds (max_lt htPlus_pos (sub_lt_self tPlus hgap_pos))
    exact (eventually_mem_set.mpr hmem).mono fun _ ht hlt ↦ ⟨ht, hlt⟩
  obtain ⟨t₀, ht₀_le_r₀, ht₀_Ioo⟩ :=
    ((hr_freq.mono fun _ ht ↦ ht.trans (le_max_left _ _)).and_eventually h_ev_int).exists
  have ht₀_pos : 0 < t₀ := (le_max_left _ _).trans_lt ht₀_Ioo.1
  have ht₀_gap : tPlus - t₀ < (r₁ - r₀) / V₂ := by
    have h1 : tPlus - (r₁ - r₀) / (2 * V₂) < t₀ := (le_max_right _ _).trans_lt ht₀_Ioo.1
    have h2 : (r₁ - r₀) / (2 * V₂) < (r₁ - r₀) / V₂ := by
      have : 0 < (r₁ - r₀) / V₂ := div_pos (sub_pos.mpr hr₀_r₁) hV₂_pos
      linarith [show (r₁ - r₀) / (2 * V₂) = (1 / 2) * ((r₁ - r₀) / V₂) by ring]
    linarith
  have hx_le_r₁ : ∀ t ∈ Ico t₀ tPlus, x t ≤ r₁ := by
    intro t ht; by_contra hgt; push Not at hgt
    let U : Set ℝ := Icc t₀ t ∩ x ⁻¹' Ici r₁
    have hU_ne : U.Nonempty := ⟨t, ⟨⟨ht.1, le_rfl⟩, hgt.le⟩⟩
    have hU_bdd : BddBelow U := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    let tStar : ℝ := sInf U
    have htStar_ge : t₀ ≤ tStar := le_csInf hU_ne fun _ hs ↦ hs.1.1
    have htStar_le : tStar ≤ t := csInf_le hU_bdd ⟨⟨ht.1, le_rfl⟩, hgt.le⟩
    have hcont : ContinuousOn x (Icc t₀ t) :=
      hsol.continuousOn_pos.mono fun s hs ↦ ⟨ht₀_pos.le.trans hs.1, hs.2.trans_lt ht.2⟩
    have hU_closed : IsClosed U :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := r₁))
    have htStar_mem : tStar ∈ U := hU_closed.closure_eq ▸ csInf_mem_closure hU_ne hU_bdd
    have hr₁_le : r₁ ≤ x tStar := mem_Ici.mp htStar_mem.2
    have hle_r₀ : x t₀ ≤ r₀ := ht₀_le_r₀
    have htStar_gt : t₀ < tStar := by
      rcases eq_or_lt_of_le htStar_ge with heq | hlt
      · rw [← heq] at hr₁_le; linarith [hr₀_r₁]
      · exact hlt
    have hbound_v : ∀ s ∈ Ico t₀ tStar, ‖derivWithin x (Ici 0) s‖ ≤ V₂ := fun s hs ↦ by
      have hs_le_r₁ : x s ≤ r₁ := by
        by_contra hs_gt; push Not at hs_gt
        linarith [hs.2, csInf_le hU_bdd (⟨⟨hs.1, hs.2.le.trans htStar_le⟩, hs_gt.le⟩ : s ∈ U)]
      have hs_Ico : s ∈ Ico 0 tPlus :=
        ⟨ht₀_pos.le.trans hs.1, lt_trans hs.2 (lt_of_le_of_lt htStar_le ht.2)⟩
      exact (Real.norm_eq_abs _).trans_le
        ((hsol.norm_vel_le_of_le hm hc hg hε₀ hS hV hs_Ico hr₁_g hs_le_r₁).trans (le_max_left _ _))
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hsol.hasDerivWithinAt_pos ⟨ht₀_pos.le.trans hs.1,
        hs.2.trans_lt (htStar_le.trans_lt ht.2)⟩).mono fun _ hu ↦ ht₀_pos.le.trans hu.1)
      hbound_v tStar (right_mem_Icc.mpr htStar_gt.le)
    rw [Real.norm_eq_abs] at hmvt
    have hdiff1 : r₁ - r₀ ≤ |x tStar - x t₀| := le_trans (by linarith) (le_abs_self _)
    have hdiff2 : V₂ * (tStar - t₀) < r₁ - r₀ := by
      calc V₂ * (tStar - t₀) < V₂ * (tPlus - t₀) :=
            mul_lt_mul_of_pos_left (by linarith [htStar_le.trans_lt ht.2]) hV₂_pos
        _ < V₂ * ((r₁ - r₀) / V₂) := mul_lt_mul_of_pos_left ht₀_gap hV₂_pos
        _ = r₁ - r₀ := mul_div_cancel₀ _ hV₂_pos.ne'
    linarith
  obtain ⟨tL, htL_mem, htL_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht₀_pos.le⟩
    (hsol.continuousOn_pos.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht₀_Ioo.2⟩)
  refine ⟨max (x tL) r₁, max_lt (hsol.lt_gap ⟨htL_mem.1, htL_mem.2.trans_lt ht₀_Ioo.2⟩) hr₁_g,
    fun t ht ↦ ?_⟩
  by_cases ht_le : t ≤ t₀
  · exact (htL_max ⟨ht.1, ht_le⟩).trans (le_max_left _ _)
  · exact (hx_le_r₁ t ⟨le_of_not_ge ht_le, ht.2⟩).trans (le_max_right _ _)

/-- Extending a finite-time solution past `tPlus` whenever `x(t) ≤ rAll < g` on `[0, tPlus)`. -/
private theorem mems_extend_of_bounded {m c k b g ε₀ S V tPlus rAll : ℝ} {x : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x) (hrAll_lt : rAll < g)
    (hx_le : ∀ t ∈ Ico 0 tPlus, x t ≤ rAll) :
    ∃ ε > 0, ∃ xExt : ℝ → ℝ, IsMemsSolution m c k b g ε₀ S V (tPlus + ε) xExt := by
  have htPlus_pos : 0 < tPlus := hsol.pos
  let v : ℝ → ℝ := derivWithin x (Ici 0)
  let VAll : ℝ := Real.sqrt (2 * (memsEnergy m k b g ε₀ S V 0 0 -
    (min 0 (1 / 2 * k) * rAll ^ 2 + min 0 (1 / 4 * b) * rAll ^ 4 -
      (1 / 2) * ε₀ * S * V ^ 2 / (g - rAll))) / m)
  let VAllNN : ℝ≥0 := VAll.toNNReal
  have hv_bound : ∀ t ∈ Ico 0 tPlus, |v t| ≤ VAllNN := fun t ht ↦
    (hsol.norm_vel_le_of_le hm hc hg hε₀ hS hV ht hrAll_lt (hx_le t ht)).trans
      (Real.le_coe_toNNReal _)
  let AAll : ℝ := (|c| * VAllNN + |k| * rAll + |b| * rAll ^ 3 +
    (1 / 2) * ε₀ * S * V ^ 2 / (g - rAll) ^ 2) / m
  let AAllNN : ℝ≥0 := AAll.toNNReal
  have ha_bound : ∀ t ∈ Ico 0 tPlus, |memsAccel m c k b g ε₀ S V (x t) (v t)| ≤ AAllNN :=
    fun t ht ↦ (IsMemsPhaseSolution.accel_abs_le_of_le hm hε₀.le hS.le hrAll_lt
      (hsol.nonneg hm hc hg hε₀ hS hV ht) (hx_le t ht) (hv_bound t ht)).trans
      (Real.le_coe_toNNReal _)
  have hx_lip := mems_lipOn_of_deriv_bound (fun t ht ↦ hsol.hasDerivWithinAt_pos ht) hv_bound
  have hv_lip := mems_lipOn_of_deriv_bound (fun t ht ↦ hsol.hasDerivWithinAt_vel ht) ha_bound
  have h_Ico_lt : 𝓝[<] tPlus ≤ 𝓟 (Ico 0 tPlus) := by
    rw [le_principal_iff, ← Ici_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds htPlus_pos))
      self_mem_nhdsWithin
  have hc_base : Cauchy (𝓝[<] tPlus) := cauchy_nhds.mono nhdsWithin_le_nhds
  obtain ⟨xLim, (hxLim : Tendsto x (𝓝[<] tPlus) (𝓝 xLim))⟩ := CompleteSpace.complete
    (hc_base.map_of_le hx_lip.uniformContinuousOn h_Ico_lt)
  obtain ⟨vLim, (hvLim : Tendsto v (𝓝[<] tPlus) (𝓝 vLim))⟩ := CompleteSpace.complete
    (hc_base.map_of_le hv_lip.uniformContinuousOn h_Ico_lt)
  have hxLim_lt : xLim < g :=
    (le_of_tendsto hxLim ((eventually_mem_set.mpr (le_principal_iff.mp h_Ico_lt)).mono
      fun t ht ↦ hx_le t ht)).trans_lt hrAll_lt
  obtain ⟨ε, hε, xLoc, vLoc, hxLoc0, hvLoc0, hLoc⟩ :=
    exists_local_memsPhaseSolution_from m c k b g ε₀ S V tPlus xLim vLim hxLim_lt
  let xExt : ℝ → ℝ := fun t ↦ if t < tPlus then x t else xLoc t
  let vExt : ℝ → ℝ := fun t ↦ if t < tPlus then v t else vLoc t
  have hxExt_at : xExt tPlus = xLim := by simp [xExt, hxLoc0]
  have hvExt_at : vExt tPlus = vLim := by simp [vExt, hvLoc0]
  have ha_lim : Tendsto (fun t ↦ memsAccel m c k b g ε₀ S V (x t) (v t))
      (𝓝[<] tPlus) (𝓝 (memsAccel m c k b g ε₀ S V xLim vLim)) := by
    simp only [memsAccel_def]
    exact (((((hvLim.const_mul (-c)).sub (hxLim.const_mul k)).sub
      ((hxLim.pow 3).const_mul b)).add
      (tendsto_const_nhds.div ((tendsto_const_nhds.sub hxLim).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr hxLim_lt.ne.symm)))).div_const m)
  have hx_Iic := mems_hasDerivWithinAt_Iic_ite htPlus_pos (fun t ht ↦ hsol.hasDerivAt_pos ht)
    hxLim hvLim hxLoc0
  have hv_Iic := mems_hasDerivWithinAt_Iic_ite htPlus_pos (fun t ht ↦ hsol.hasDerivAt_vel ht)
    hvLim ha_lim hvLoc0
  have hx_at : HasDerivAt xExt vLim tPlus := by
    have hloc := (hLoc tPlus ⟨by linarith, by linarith⟩).2.1; rw [hvLoc0] at hloc
    have hIci : HasDerivWithinAt xExt vLim (Ici tPlus) tPlus :=
      (hloc.hasDerivWithinAt (s := Ici tPlus)).congr
        (fun s hs ↦ ite_eq_right (not_lt.mpr hs)) (ite_eq_right (lt_irrefl tPlus))
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hx_Iic.union hIci)
  have hv_at : HasDerivAt vExt (memsAccel m c k b g ε₀ S V xLim vLim) tPlus := by
    have hloc := (hLoc tPlus ⟨by linarith, by linarith⟩).2.2; rw [hxLoc0, hvLoc0] at hloc
    have hIci : HasDerivWithinAt vExt (memsAccel m c k b g ε₀ S V xLim vLim) (Ici tPlus) tPlus :=
      (hloc.hasDerivWithinAt (s := Ici tPlus)).congr
        (fun s hs ↦ ite_eq_right (not_lt.mpr hs)) (ite_eq_right (lt_irrefl tPlus))
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hv_Iic.union hIci)
  refine ⟨ε, hε, xExt, (isMemsSolution_iff_exists m c k b g ε₀ S V (tPlus + ε) xExt).mpr ⟨vExt, ?_⟩⟩
  refine ⟨by linarith, by simp [xExt, htPlus_pos, hsol.zero],
    by simp [vExt, v, htPlus_pos, hsol.derivWithin_zero], fun t ht ↦ ?_⟩
  rcases lt_trichotomy t tPlus with hlt | rfl | hgt
  · have hmem : Iio tPlus ∈ 𝓝 t := Iio_mem_nhds hlt
    have hevx : xExt =ᶠ[𝓝 t] x := Filter.eventuallyEq_of_mem hmem fun s hs ↦ ite_eq_left hs
    have hevv : vExt =ᶠ[𝓝 t] v := Filter.eventuallyEq_of_mem hmem fun s hs ↦ ite_eq_left hs
    have hsolt := hsol.2.2.2 t ⟨ht.1, hlt⟩
    refine ⟨by simpa [xExt, hlt] using hsolt.1, ?_, ?_⟩
    · simpa [xExt, vExt, hlt] using hsolt.2.1.congr_of_eventuallyEq
        (hevx.filter_mono nhdsWithin_le_nhds) (ite_eq_left hlt)
    · simpa [xExt, vExt, hlt] using hsolt.2.2.congr_of_eventuallyEq
        (hevv.filter_mono nhdsWithin_le_nhds) (ite_eq_left hlt)
  · exact ⟨by simpa [hxExt_at] using hxLim_lt,
      by simpa [hvExt_at] using hx_at.hasDerivWithinAt,
      by simpa [hxExt_at, hvExt_at] using hv_at.hasDerivWithinAt⟩
  · have hmem : Ioi tPlus ∈ 𝓝 t := Ioi_mem_nhds hgt
    have hevx : xExt =ᶠ[𝓝 t] xLoc :=
      Filter.eventuallyEq_of_mem hmem fun s hs ↦ ite_eq_right (not_lt.mpr hs.le)
    have hevv : vExt =ᶠ[𝓝 t] vLoc :=
      Filter.eventuallyEq_of_mem hmem fun s hs ↦ ite_eq_right (not_lt.mpr hs.le)
    have hloct := hLoc t ⟨by linarith, ht.2⟩
    refine ⟨by simpa [xExt, ite_eq_right (not_lt.mpr hgt.le)] using hloct.1, ?_, ?_⟩
    · simpa [xExt, vExt, ite_eq_right (not_lt.mpr hgt.le)] using
        (hloct.2.1.congr_of_eventuallyEq hevx).hasDerivWithinAt
    · simpa [xExt, vExt, ite_eq_right (not_lt.mpr hgt.le)] using
        (hloct.2.2.congr_of_eventuallyEq hevv).hasDerivWithinAt

/-- Maximal forward continuation dichotomy: under positive `m, g, ε₀, S, V` and `0 ≤ c`, there
exists a solution `x` which is either a global forward solution (`IsGlobalMemsSolution`) or exists
up to a finite maximal time `tPlus > 0` with `x(t) → g` as `t → tPlus⁻`. -/
theorem exists_global_or_touchdownApproach {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) :
    ∃ x : ℝ → ℝ,
      IsGlobalMemsSolution m c k b g ε₀ S V x ∨
        ∃ tPlus : ℝ, 0 < tPlus ∧ IsMemsSolution m c k b g ε₀ S V tPlus x ∧
          Tendsto x (𝓝[<] tPlus) (𝓝 g) := by
  classical
  let ST : Set ℝ := {T : ℝ | 0 < T ∧ ∃ x : ℝ → ℝ, IsMemsSolution m c k b g ε₀ S V T x}
  have hST_ne : ST.Nonempty := by
    obtain ⟨T₀, hT₀, x₀, v₀, hsol₀⟩ := exists_local_memsPhaseSolution m c k b g ε₀ S V hg
    exact ⟨T₀, hT₀, x₀, (isMemsSolution_iff_exists m c k b g ε₀ S V T₀ x₀).mpr ⟨v₀, hsol₀⟩⟩
  let xMax : ℝ → ℝ := fun t ↦
    if h : ∃ T ∈ ST, t < T then Classical.choose h.choose_spec.1.2 t else 0
  have hxMax_eqOn : ∀ {T : ℝ} {x : ℝ → ℝ},
      IsMemsSolution m c k b g ε₀ S V T x → EqOn xMax x (Ico 0 T) := fun {T x} hx t ht ↦ by
    have hex : ∃ T' ∈ ST, t < T' := ⟨T, ⟨hx.pos, x, hx⟩, ht.2⟩
    simp only [xMax, dite_eq_left hex]
    exact (Classical.choose_spec hex.choose_spec.1.2).eqOn hx ⟨ht.1, lt_min hex.choose_spec.2 ht.2⟩
  have hxMax_sol : ∀ T ∈ ST, IsMemsSolution m c k b g ε₀ S V T xMax := by
    intro T ⟨hTpos, x, hx⟩
    have heq : EqOn xMax x (Ico 0 T) := hxMax_eqOn hx
    have hnhds : ∀ t ∈ Ico 0 T, Ico 0 T ∈ 𝓝[Ici 0] t := fun t ht ↦ by
      rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)
    have hderiv_eq : ∀ t ∈ Ico 0 T, derivWithin xMax (Ici 0) t = derivWithin x (Ici 0) t :=
      fun t ht ↦ Filter.EventuallyEq.derivWithin_eq
        (Filter.eventuallyEq_of_mem (hnhds t ht) fun s hs ↦ heq hs) (heq ht)
    refine ⟨hTpos, by rw [heq ⟨le_rfl, hTpos⟩, hx.zero],
      by rw [hderiv_eq 0 ⟨le_rfl, hTpos⟩, hx.derivWithin_zero], fun t ht ↦ ?_⟩
    have hxd : HasDerivWithinAt xMax (derivWithin xMax (Ici 0) t) (Ici 0) t := by
      rw [hderiv_eq t ht]
      exact (hx.hasDerivWithinAt_pos ht).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hnhds t ht) fun s hs ↦ heq hs) (heq ht)
    have hvd : HasDerivWithinAt (derivWithin xMax (Ici 0))
        (memsAccel m c k b g ε₀ S V (xMax t) (derivWithin xMax (Ici 0) t)) (Ici 0) t := by
      rw [heq ht, hderiv_eq t ht]
      exact (hx.hasDerivWithinAt_vel ht).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hnhds t ht) fun s hs ↦ hderiv_eq s hs) (hderiv_eq t ht)
    exact ⟨(heq ht).symm ▸ hx.lt_gap ht, hxd, hvd⟩
  by_cases hbdd : BddAbove ST
  · let tPlus : ℝ := sSup ST
    have ⟨T₀, hT₀_mem⟩ := hST_ne
    have htPlus_pos : 0 < tPlus := hT₀_mem.1.trans_le (le_csSup hbdd hT₀_mem)
    have htPlus_sol : IsMemsSolution m c k b g ε₀ S V tPlus xMax := by
      refine ⟨htPlus_pos, (hxMax_sol T₀ hT₀_mem).zero,
        (hxMax_sol T₀ hT₀_mem).derivWithin_zero, fun t ht ↦ ?_⟩
      obtain ⟨T₁, hT₁_mem, htT₁⟩ := exists_lt_of_lt_csSup hST_ne ht.2
      exact (hxMax_sol T₁ hT₁_mem).2.2.2 t ⟨ht.1, htT₁⟩
    refine ⟨xMax, Or.inr ⟨tPlus, htPlus_pos, htPlus_sol, ?_⟩⟩
    by_contra hnot_lim
    obtain ⟨rAll, hrAll_lt, hx_le⟩ :=
      mems_bounded_of_not_tendsto_gap hm hc hg hε₀ hS hV htPlus_sol hnot_lim
    obtain ⟨ε, hε, xExt, hExt_sol⟩ :=
      mems_extend_of_bounded hm hc hg hε₀ hS hV htPlus_sol hrAll_lt hx_le
    linarith [le_csSup hbdd (⟨by linarith, xExt, hExt_sol⟩ : tPlus + ε ∈ ST)]
  · refine ⟨xMax, Or.inl fun T hT ↦ ?_⟩
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨T₁, hT₁_mem, hTT₁⟩ := hbdd T
    exact (hxMax_sol T₁ hT₁_mem).mono hT hTT₁.le

/-- Global existence whenever every finite-time solution remains uniformly bounded below `r < g`. -/
theorem IsGlobalMemsSolution.of_upper_bound {m c k b g ε₀ S V r : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hrg : r < g)
    (hbound : ∀ T > 0, ∀ x : ℝ → ℝ, IsMemsSolution m c k b g ε₀ S V T x →
      ∀ t ∈ Ico 0 T, x t ≤ r) :
    ∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x := by
  obtain ⟨x, hx | ⟨tPlus, htPlus, hx_sol, hx_lim⟩⟩ :=
    exists_global_or_touchdownApproach (k := k) (b := b) hm hc hg hε₀ hS hV
  · exact ⟨x, hx⟩
  · exfalso
    have hmem : Ico 0 tPlus ∈ 𝓝[<] tPlus := by
      rw [← Ici_inter_Iio]
      exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds htPlus))
        self_mem_nhdsWithin
    have hle : g ≤ r := le_of_tendsto hx_lim
      ((eventually_mem_set.mpr hmem).mono fun t ht ↦ hbound tPlus htPlus x hx_sol t ht)
    linarith

attribute [nolint defsWithUnderscore] memsAccel memsVecField gapVecField desingVecField
attribute [nolint defsWithUnderscore] linearPullInConst pullInVoltage memsPotential memsEnergy
attribute [nolint defsWithUnderscore] IsMemsPhaseSolution IsMemsSolution IsGlobalMemsSolution
attribute [nolint defsWithUnderscore] IsTouchdownSolution IsGapSolution IsDesingSolution

end Papers.arxiv_2606_06796
