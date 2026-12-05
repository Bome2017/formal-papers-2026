module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Search and Rescue on the Plane", arXiv:2608.12039,
   https://arxiv.org/abs/2608.12039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Search and Rescue: Model, Scaling Reduction, and Algorithm Family `A_s`

This module formalizes the planar search-and-rescue model of Coleman, Kranakis, Krizanc, and
Morales-Ponce (*Search and Rescue on the Plane*, `arXiv:2608.12039`, Sections 1.1 and 2).

An agent starts at `P_{θ,r} = (r cos θ, r sin θ)` in the Euclidean plane `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`), moves with maximum unit speed (`LipschitzOnWith 1` on `[0, ∞)`),
and must locate an object at an unknown point `D = (d, 0)` on the positive `x`-axis (`d > 0`)
and deliver it to the origin `O = (0, 0)`.

## Main definitions

* `Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `xPoint`: the point `(q, 0)` on the `x`-axis.
* `startPoint`: the polar starting position `P_{θ,r} = (r cos θ, r sin θ)`.
* `rho`: the unit-circle distance `ρ(θ, q) = √(1 - 2 q cos θ + q²)` (Equation `eq:rho_def`).
* `offlineTime` / `unitOfflineTime`: optimal offline delivery time `‖P_{θ,r} - (d, 0)‖ + d`.
* `OnlineAlgorithm`: a causal family of unit-speed planar trajectories starting at `P_{θ,r}`.
* `deliveryTime`, `competitiveRatio`, `IsOptimal`: delivery time, worst-case competitive ratio
  (valued in `ℝ≥0∞` to faithfully handle unbounded ratios without real-supremum totalization),
  and optimality over all online algorithms.
* `OnlineAlgorithm.ofSearch`: canonical online algorithm induced by a blind unit-speed search curve
  with direct delivery upon first encounter.
* `OnlineAlgorithm.rescale`: coordinate rescaling by `r > 0` (Lemma `lem:reduction`).
* `OnlineAlgorithm.reflect`: reflection across the `x`-axis (`θ ↦ -θ`).
* `gammaAs`, `algAs`, `algAsScaled`: the canonical algorithm family `A_s` (Algorithm `alg:as`).

## Main results

* `dist_startPoint_xPoint`, `dist_startPoint_one_xPoint`: Euclidean distance identities.
* `offlineTime_le_deliveryTime`: no trajectory can beat the optimal offline delivery time.
* `competitiveRatio_rescale`, `isOptimal_rescale_iff`: scale invariance in `r > 0`
  (Lemma `lem:reduction`).
* `competitiveRatio_reflect`, `isOptimal_reflect_iff`: symmetry about the `x`-axis.
-/

public section

namespace Papers.arxiv_2608_12039

open scoped ENNReal

/-- The Euclidean plane `ℝ²` equipped with its standard `L²` Euclidean metric. -/
public abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in the Euclidean plane `Plane`. -/
@[expose] public def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- The point `(q, 0)` on the `x`-axis. -/
@[expose] public def xPoint (q : ℝ) : Plane :=
  mkPlane q 0

/-- The agent's polar starting position `P_{θ,r} = (r cos θ, r sin θ)`. -/
@[expose] public noncomputable def startPoint (θ r : ℝ) : Plane :=
  mkPlane (r * Real.cos θ) (r * Real.sin θ)

/-- Unit-circle distance `ρ(θ, q) = √(1 - 2 q cos θ + q²)` from `P_θ` to `(q, 0)`
(`main.tex`, Equation `eq:rho_def`). -/
public noncomputable def rho (θ q : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2)

/-- Optimal offline delivery time `√(r² - 2 d r cos θ + d²) + d` from `P_{θ,r}` via `(d, 0)` to
the origin `O = (0, 0)` (`main.tex`, Section 1.1). -/
public noncomputable def offlineTime (d θ r : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - 2 * d * r * Real.cos θ + d ^ 2) + d

/-- Optimal offline delivery time on the unit circle (`r = 1`): `T^*(d, θ) = ρ(θ, d) + d`
(`main.tex`, Section 2.1). -/
public noncomputable def unitOfflineTime (d θ : ℝ) : ℝ :=
  rho θ d + d

/-- Reflection across the `x`-axis `(x, y) ↦ (x, -y)`. -/
public def reflectX (p : Plane) : Plane :=
  mkPlane (p 0) (-(p 1))

section GeometryLemmas

@[simp] public theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := rfl

@[simp] public theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := rfl

@[simp] public theorem mkPlane_zero : mkPlane 0 0 = (0 : Plane) := by
  ext i
  fin_cases i <;> rfl

@[simp] public theorem xPoint_zero : xPoint 0 = (0 : Plane) := mkPlane_zero

@[simp] public theorem xPoint_apply_zero (q : ℝ) : xPoint q 0 = q := rfl

@[simp] public theorem xPoint_apply_one (q : ℝ) : xPoint q 1 = 0 := rfl

@[simp] public theorem startPoint_apply_zero (θ r : ℝ) : startPoint θ r 0 = r * Real.cos θ := rfl

@[simp] public theorem startPoint_apply_one (θ r : ℝ) : startPoint θ r 1 = r * Real.sin θ := rfl

/-- `xPoint` is continuous as a map `ℝ → Plane`. -/
@[fun_prop] public theorem continuous_xPoint : Continuous xPoint := by
  have : xPoint = fun q : ℝ ↦ q • xPoint 1 := by
    ext q i
    fin_cases i <;> simp [xPoint]
  rw [this]
  fun_prop

/-- `xPoint` is injective on `ℝ`. -/
public theorem xPoint_injective : Function.Injective xPoint := by
  intro a b h
  have h0 : xPoint a 0 = xPoint b 0 := congrArg (fun p : Plane ↦ p 0) h
  simpa using h0

@[simp] public theorem xPoint_eq_iff {a b : ℝ} : xPoint a = xPoint b ↔ a = b :=
  xPoint_injective.eq_iff

@[simp] public theorem smul_mkPlane (c x y : ℝ) :
    c • mkPlane x y = mkPlane (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp [mkPlane]

@[simp] public theorem smul_xPoint (c q : ℝ) : c • xPoint q = xPoint (c * q) := by
  simp [xPoint]

@[simp] public theorem smul_startPoint (c θ r : ℝ) :
    c • startPoint θ r = startPoint θ (c * r) := by
  ext i
  fin_cases i <;> simp [startPoint, mkPlane, mul_assoc]

/-- The squared Euclidean distance between two points of `Plane`. -/
public theorem dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt]
  · simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  · positivity

/-- The Euclidean distance between two points of `Plane`. -/
public theorem dist_eq_sqrt (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]

/-- Distance between two points on the `x`-axis equals `|a - b|`. -/
public theorem dist_xPoint (a b : ℝ) : dist (xPoint a) (xPoint b) = |a - b| := by
  rw [dist_eq_sqrt]
  simp [Real.sqrt_sq_eq_abs]

/-- Distance from `(d, 0)` to the origin is `|d|`. -/
public theorem dist_xPoint_zero (d : ℝ) : dist (xPoint d) 0 = |d| := by
  simpa [xPoint_zero] using dist_xPoint d 0

/-- Norm of `(d, 0)` is `|d|`. -/
public theorem norm_xPoint (d : ℝ) : ‖xPoint d‖ = |d| := by
  simpa [dist_zero_right] using dist_xPoint_zero d

/-- Norm of `startPoint θ r` is `|r|`. -/
public theorem norm_startPoint (θ r : ℝ) : ‖startPoint θ r‖ = |r| := by
  rw [← dist_zero_right, dist_eq_sqrt]
  have htrig : (r * Real.cos θ - 0) ^ 2 + (r * Real.sin θ - 0) ^ 2 = r ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [show (startPoint θ r 0 - (0 : Plane) 0) ^ 2 +
      (startPoint θ r 1 - (0 : Plane) 1) ^ 2 = r ^ 2 from by
    simpa [startPoint] using htrig]
  exact Real.sqrt_sq_eq_abs r

/-- Distance formula `‖P_{θ,r} - (q, 0)‖ = √(r² - 2 q r cos θ + q²)` (`main.tex`, Section 1.1). -/
public theorem dist_startPoint_xPoint (θ r q : ℝ) :
    dist (startPoint θ r) (xPoint q) =
      Real.sqrt (r ^ 2 - 2 * q * r * Real.cos θ + q ^ 2) := by
  rw [dist_eq_sqrt]
  congr 1
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [startPoint, xPoint, mkPlane_apply_zero, mkPlane_apply_one, sub_zero]
  nlinarith

/-- Unit-circle distance formula `‖P_θ - (q, 0)‖ = ρ(θ, q)`. -/
public theorem dist_startPoint_one_xPoint (θ q : ℝ) :
    dist (startPoint θ 1) (xPoint q) = rho θ q := by
  rw [dist_startPoint_xPoint, rho]
  ring_nf

/-- Nonnegativity of the radicand `1 - 2 q cos θ + q²`. -/
public theorem rho_radicand_nonneg (θ q : ℝ) :
    0 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (q - Real.cos θ), sq_nonneg (Real.sin θ)]

/-- Pythagorean identity `1 - 2 q cos θ + q² = (q - cos θ)² + sin² θ`. -/
public theorem rho_radicand_eq (θ q : ℝ) :
    1 - 2 * q * Real.cos θ + q ^ 2 = (q - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Definitional equation for `rho θ q`. -/
public theorem rho_eq (θ q : ℝ) : rho θ q = Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) := by rfl

/-- Squared value of `ρ(θ, q)`. -/
public theorem rho_sq (θ q : ℝ) :
    rho θ q ^ 2 = 1 - 2 * q * Real.cos θ + q ^ 2 :=
  Real.sq_sqrt (rho_radicand_nonneg θ q)

/-- Nonnegativity of `ρ(θ, q)`. -/
public theorem rho_nonneg (θ q : ℝ) : 0 ≤ rho θ q :=
  Real.sqrt_nonneg _

/-- Positivity of `ρ(θ, q)` whenever `sin θ ≠ 0`. -/
public theorem rho_pos_of_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (q : ℝ) :
    0 < rho θ q := by
  rw [rho, Real.sqrt_pos, rho_radicand_eq]
  have h1 : 0 ≤ (q - Real.cos θ) ^ 2 := sq_nonneg _
  have h2 : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  linarith

/-- `ρ(θ, 0) = 1`. -/
@[simp] public theorem rho_zero (θ : ℝ) : rho θ 0 = 1 := by
  simp [rho]

/-- `ρ` is even in `θ`. -/
public theorem rho_neg (θ q : ℝ) : rho (-θ) q = rho θ q := by
  simp [rho, Real.cos_neg]

/-- `ρ(0, q) = |1 - q|`. -/
public theorem rho_angle_zero (q : ℝ) : rho 0 q = |1 - q| := by
  rw [rho, Real.cos_zero]
  have h : 1 - 2 * q * 1 + q ^ 2 = (1 - q) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- `ρ(π, q) = 1 + q` for `q ≥ 0`. -/
public theorem rho_angle_pi {q : ℝ} (hq : 0 ≤ q) : rho Real.pi q = 1 + q := by
  rw [rho, Real.cos_pi]
  have h : 1 - 2 * q * -1 + q ^ 2 = (1 + q) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

/-- Upper bound `ρ(θ, q) ≤ 1 + q` for `q ≥ 0`. -/
public theorem rho_le_one_add (θ : ℝ) {q : ℝ} (hq : 0 ≤ q) : rho θ q ≤ 1 + q := by
  rw [rho]
  have hsq : 1 - 2 * q * Real.cos θ + q ^ 2 ≤ (1 + q) ^ 2 := by
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith
  calc Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2)
      ≤ Real.sqrt ((1 + q) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 + q := Real.sqrt_sq (by linarith)

/-- `q ↦ ρ(θ, q)` is continuous. -/
@[fun_prop] public theorem continuous_rho (θ : ℝ) : Continuous (fun q : ℝ ↦ rho θ q) := by
  unfold rho
  fun_prop

/-- `q ↦ unitOfflineTime q θ` is continuous. -/
@[fun_prop] public theorem continuous_unitOfflineTime (θ : ℝ) :
    Continuous (fun q : ℝ ↦ unitOfflineTime q θ) := by
  unfold unitOfflineTime
  fun_prop

/-- `unitOfflineTime 0 θ = 1`. -/
@[simp] public theorem unitOfflineTime_zero (θ : ℝ) : unitOfflineTime 0 θ = 1 := by
  simp [unitOfflineTime]

/-- `unitOfflineTime d θ = rho θ d + d`. -/
public theorem unitOfflineTime_eq (d θ : ℝ) : unitOfflineTime d θ = rho θ d + d := by rfl

/-- For all `θ` and `q ≥ 0`, `1 ≤ ρ(θ, q) + q`. -/
public theorem one_le_rho_add (θ : ℝ) {q : ℝ} (hq : 0 ≤ q) : 1 ≤ rho θ q + q := by
  by_cases hq1 : 1 ≤ q
  · linarith [rho_nonneg θ q]
  · push Not at hq1
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : (1 - q) ^ 2 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := by nlinarith
    have hsqrt : 1 - q ≤ rho θ q := by
      calc 1 - q = Real.sqrt ((1 - q) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ rho θ q := Real.sqrt_le_sqrt hsq
    linarith

/-- For all `θ` and `d > 0`, `unitOfflineTime d θ > 0`. -/
public theorem unitOfflineTime_pos {d : ℝ} (hd : 0 < d) (θ : ℝ) :
    0 < unitOfflineTime d θ := by
  have h := one_le_rho_add θ (le_of_lt hd)
  rw [unitOfflineTime]
  linarith

/-- Scaling identity for `offlineTime`: `offlineTime (r * d) θ r = r * unitOfflineTime d θ`
for `r > 0`. -/
public theorem offlineTime_scale {r : ℝ} (hr : 0 < r) (d θ : ℝ) :
    offlineTime (r * d) θ r = r * unitOfflineTime d θ := by
  rw [offlineTime, unitOfflineTime, rho]
  have hrad : r ^ 2 - 2 * (r * d) * r * Real.cos θ + (r * d) ^ 2 =
      r ^ 2 * (1 - 2 * d * Real.cos θ + d ^ 2) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
  ring

/-- `offlineTime d θ 1 = unitOfflineTime d θ`. -/
public theorem offlineTime_one (d θ : ℝ) : offlineTime d θ 1 = unitOfflineTime d θ := by
  simpa using offlineTime_scale one_pos d θ

/-- `offlineTime` equals `dist (startPoint θ r) (xPoint d) + d`. -/
public theorem offlineTime_eq_dist_add (d θ r : ℝ) :
    offlineTime d θ r = dist (startPoint θ r) (xPoint d) + d := by
  rw [offlineTime, dist_startPoint_xPoint]

/-- Positivity of `offlineTime d θ r` for `r > 0` and `d > 0`. -/
public theorem offlineTime_pos {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (θ : ℝ) :
    0 < offlineTime d θ r := by
  have h : offlineTime d θ r = r * unitOfflineTime (d / r) θ := by
    have hmul : r * (d / r) = d := mul_div_cancel₀ d (ne_of_gt hr)
    simpa [hmul] using offlineTime_scale hr (d / r) θ
  rw [h]
  exact mul_pos hr (unitOfflineTime_pos (div_pos hd hr) θ)

/-- `offlineTime` is even in `θ`. -/
public theorem offlineTime_neg_angle (d θ r : ℝ) :
    offlineTime d (-θ) r = offlineTime d θ r := by
  simp [offlineTime, Real.cos_neg]

/-- `reflectX` is an involution. -/
@[simp] public theorem reflectX_reflectX (p : Plane) : reflectX (reflectX p) = p := by
  ext i
  fin_cases i <;> simp [reflectX]

/-- `reflectX` preserves distances. -/
public theorem dist_reflectX (p q : Plane) : dist (reflectX p) (reflectX q) = dist p q := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  congr 1
  simp only [reflectX, mkPlane_apply_zero, mkPlane_apply_one]
  ring

/-- `reflectX` is an isometry on `Plane`. -/
public theorem isometry_reflectX : Isometry reflectX :=
  Isometry.of_dist_eq dist_reflectX

@[simp] public theorem reflectX_zero : reflectX 0 = (0 : Plane) := by
  ext i
  fin_cases i <;> simp [reflectX]

@[simp] public theorem reflectX_xPoint (q : ℝ) : reflectX (xPoint q) = xPoint q := by
  ext i
  fin_cases i <;> simp [reflectX, xPoint]

@[simp] public theorem reflectX_startPoint (θ r : ℝ) :
    reflectX (startPoint θ r) = startPoint (-θ) r := by
  ext i
  fin_cases i <;> simp [reflectX, startPoint, Real.cos_neg, Real.sin_neg]

end GeometryLemmas

section OnlineModel

/-- A deterministic online search-and-rescue algorithm for an agent starting at
`P_{θ,r} = (r cos θ, r sin θ)` in the Euclidean plane (`main.tex`, Section 1.1).

For each possible object distance `d > 0`, `traj d hd : ℝ → Plane` is the agent's trajectory on
`[0, ∞)`: it starts at `P_{θ,r}`, moves at maximum unit speed (`LipschitzOnWith 1` on `[0, ∞)`),
and obeys online causality (two trajectories agree at time `t ≥ 0` whenever neither has yet
encountered its object on `[0, t)`). -/
@[ext]
public structure OnlineAlgorithm (θ r : ℝ) where
  /-- The agent's trajectory when the unknown object lies at `(d, 0)` (`d > 0`). -/
  traj : (d : ℝ) → 0 < d → ℝ → Plane
  /-- Every trajectory starts at `P_{θ,r}` at time `t = 0`. -/
  start_eq : ∀ (d : ℝ) (hd : 0 < d), traj d hd 0 = startPoint θ r
  /-- Maximum unit speed on `[0, ∞)`. -/
  lipschitz : ∀ (d : ℝ) (hd : 0 < d), LipschitzOnWith 1 (traj d hd) (Set.Ici 0)
  /-- Online non-anticipativity: trajectories cannot depend on `d` before encountering `(d, 0)`. -/
  causal : ∀ (d₁ : ℝ) (hd₁ : 0 < d₁) (d₂ : ℝ) (hd₂ : 0 < d₂) (t : ℝ), 0 ≤ t →
    (∀ s ∈ Set.Ico 0 t, traj d₁ hd₁ s ≠ xPoint d₁) →
    (∀ s ∈ Set.Ico 0 t, traj d₂ hd₂ s ≠ xPoint d₂) →
    traj d₁ hd₁ t = traj d₂ hd₂ t

/-- Distance bound implied by `LipschitzOnWith 1` on `[0, ∞)`. -/
public theorem OnlineAlgorithm.dist_traj_le {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    dist (A.traj d hd t₁) (A.traj d hd t₂) ≤ |t₁ - t₂| := by
  have h := (A.lipschitz d hd).dist_le_mul t₁ ht₁ t₂ ht₂
  simpa [Real.dist_eq] using h

/-- Delivery time `T_A(d, θ, r)` in `ℝ≥0∞`: the infimum of times `t₂ ≥ t₁ ≥ 0` at which the
agent has visited `(d, 0)` at time `t₁` and subsequently reached the origin `0` at time `t₂`
(taking value `⊤` if `(d, 0)` is never delivered). -/
public noncomputable def deliveryTime {θ r : ℝ} (A : OnlineAlgorithm θ r)
    (d : ℝ) (hd : 0 < d) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
    A.traj d hd t₁ = xPoint d ∧ A.traj d hd t₂ = 0 ∧ t = ENNReal.ofReal t₂}

/-- Worst-case competitive ratio `CR(A, θ, r) = sup_{d > 0} T_A(d, θ, r) / T^*(d, θ, r)` in
`ℝ≥0∞` (`main.tex`, Section 1.1). -/
public noncomputable def competitiveRatio {θ r : ℝ} (A : OnlineAlgorithm θ r) : ℝ≥0∞ :=
  ⨆ (d : {d : ℝ // 0 < d}),
    deliveryTime A d.1 d.2 / ENNReal.ofReal (offlineTime d.1 θ r)

/-- An online algorithm `A` for `(θ, r)` is optimal if it minimizes `competitiveRatio` over all
online algorithms starting at `P_{θ,r}` (`main.tex`, Section 1.1). -/
public def IsOptimal {θ r : ℝ} (A : OnlineAlgorithm θ r) : Prop :=
  ∀ B : OnlineAlgorithm θ r, competitiveRatio A ≤ competitiveRatio B

/-- Unfolding characterization of `IsOptimal`. -/
public theorem isOptimal_iff {θ r : ℝ} (A : OnlineAlgorithm θ r) :
    IsOptimal A ↔ ∀ B : OnlineAlgorithm θ r, competitiveRatio A ≤ competitiveRatio B := by rfl

/-- Every feasible delivery of `(d, 0)` takes at least `offlineTime d θ r` time. -/
public theorem offlineTime_le_delivery_witness {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hfind : A.traj d hd t₁ = xPoint d) (hdeliv : A.traj d hd t₂ = 0) :
    offlineTime d θ r ≤ t₂ := by
  have ht₂ : 0 ≤ t₂ := le_trans ht₁ ht₁₂
  have h1 : dist (startPoint θ r) (xPoint d) ≤ t₁ := by
    have h := A.dist_traj_le hd le_rfl ht₁
    rw [A.start_eq d hd, hfind, zero_sub, abs_neg, abs_of_nonneg ht₁] at h
    exact h
  have h2 : d ≤ t₂ - t₁ := by
    have h := A.dist_traj_le hd ht₁ ht₂
    rw [hfind, hdeliv, dist_xPoint_zero, abs_of_pos hd] at h
    have habs : |t₁ - t₂| = t₂ - t₁ := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht₁₂), neg_sub]
    rwa [habs] at h
  rw [offlineTime_eq_dist_add]
  linarith

/-- Lower bound `offlineTime d θ r ≤ deliveryTime A d hd` for every online algorithm `A`. -/
public theorem offlineTime_le_deliveryTime {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (offlineTime d θ r) ≤ deliveryTime A d hd := by
  apply le_sInf
  rintro t ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
  exact ENNReal.ofReal_le_ofReal (offlineTime_le_delivery_witness A hd ht₁ ht₁₂ hfind hdeliv)

/-- Every online algorithm has competitive ratio at least `1` when `r > 0`. -/
public theorem one_le_competitiveRatio {θ r : ℝ} (hr : 0 < r) (A : OnlineAlgorithm θ r) :
    1 ≤ competitiveRatio A := by
  refine le_trans ?_ (le_iSup (fun d : {d : ℝ // 0 < d} ↦
    deliveryTime A d.1 d.2 / ENNReal.ofReal (offlineTime d.1 θ r)) ⟨1, one_pos⟩)
  have hoff : 0 < offlineTime 1 θ r := offlineTime_pos one_pos hr θ
  have hne0 : ENNReal.ofReal (offlineTime 1 θ r) ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using hoff
  have hneT : ENNReal.ofReal (offlineTime 1 θ r) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneT), one_mul]
  exact offlineTime_le_deliveryTime A one_pos

/-- Upper-bound characterization of `deliveryTime`: any witness `(t₁, t₂)` bounds `deliveryTime`. -/
public theorem deliveryTime_le_of_witness {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hfind : A.traj d hd t₁ = xPoint d) (hdeliv : A.traj d hd t₂ = 0) :
    deliveryTime A d hd ≤ ENNReal.ofReal t₂ :=
  sInf_le ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩

/-- Lower-bound characterization of `deliveryTime`: if every feasible delivery witness takes time at
least `b`, then `b ≤ deliveryTime A d hd`. -/
public theorem le_deliveryTime_of_forall {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) {b : ℝ≥0∞}
    (h : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      A.traj d hd t₁ = xPoint d → A.traj d hd t₂ = 0 → b ≤ ENNReal.ofReal t₂) :
    b ≤ deliveryTime A d hd := by
  refine le_sInf ?_
  rintro t ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
  exact h t₁ t₂ ht₁ ht₁₂ hfind hdeliv

/-- Strict upper-bound extraction for `deliveryTime`: if `deliveryTime A d hd < b`, there exists a
feasible delivery witness with `ENNReal.ofReal t₂ < b`. -/
public theorem exists_delivery_witness_of_lt {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) {b : ℝ≥0∞} (hlt : deliveryTime A d hd < b) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
      A.traj d hd t₁ = xPoint d ∧ A.traj d hd t₂ = 0 ∧ ENNReal.ofReal t₂ < b := by
  rcases sInf_lt_iff.mp hlt with ⟨t, ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩, ht_lt⟩
  exact ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, ht_lt⟩

/-- Pointwise ratio bound: for every `d > 0`, the ratio at `d` is at most `competitiveRatio A`. -/
public theorem ratio_le_competitiveRatio {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) :
    deliveryTime A d hd / ENNReal.ofReal (offlineTime d θ r) ≤ competitiveRatio A :=
  le_iSup (fun x : {x : ℝ // 0 < x} ↦
    deliveryTime A x.1 x.2 / ENNReal.ofReal (offlineTime x.1 θ r)) ⟨d, hd⟩

/-- Upper-bound characterization of `competitiveRatio`. -/
public theorem competitiveRatio_le_iff {θ r : ℝ} (A : OnlineAlgorithm θ r) {C : ℝ≥0∞} :
    competitiveRatio A ≤ C ↔
      ∀ (d : ℝ) (hd : 0 < d),
        deliveryTime A d hd / ENNReal.ofReal (offlineTime d θ r) ≤ C := by
  simp only [competitiveRatio, iSup_le_iff, Subtype.forall]

end OnlineModel

section RescaleAndReflect

/-- Rescale an algorithm starting at `P_{θ,r}` (`r > 0`) to the unit circle `P_{θ,1}` by dividing
space and time coordinates by `r` (`main.tex`, Lemma `lem:reduction`). -/
public noncomputable def OnlineAlgorithm.rescale {θ r : ℝ} (hr : 0 < r)
    (A : OnlineAlgorithm θ r) : OnlineAlgorithm θ 1 where
  traj d hd t := r⁻¹ • A.traj (r * d) (mul_pos hr hd) (r * t)
  start_eq d hd := by
    simp [A.start_eq, inv_mul_cancel₀ (ne_of_gt hr)]
  lipschitz d hd := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have h1 : 0 ≤ r * t₁ := mul_nonneg (le_of_lt hr) ht₁
    have h2 : 0 ≤ r * t₂ := mul_nonneg (le_of_lt hr) ht₂
    have hlip := A.dist_traj_le (mul_pos hr hd) h1 h2
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
    have habs : |r * t₁ - r * t₂| = r * |t₁ - t₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos hr]
    rw [habs] at hlip
    calc r⁻¹ * dist (A.traj (r * d) (mul_pos hr hd) (r * t₁))
            (A.traj (r * d) (mul_pos hr hd) (r * t₂))
        ≤ r⁻¹ * (r * |t₁ - t₂|) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (le_of_lt hr))
      _ = |t₁ - t₂| := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), one_mul]
      _ = (1 : NNReal) * dist t₁ t₂ := by simp [Real.dist_eq]
  causal d₁ hd₁ d₂ hd₂ t ht h₁ h₂ := by
    congr 1
    apply A.causal (r * d₁) (mul_pos hr hd₁) (r * d₂) (mul_pos hr hd₂) (r * t)
      (mul_nonneg (le_of_lt hr) ht)
    · intro s hs hEq
      have hs' : s / r ∈ Set.Ico 0 t :=
        ⟨div_nonneg hs.1 (le_of_lt hr), (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hs.2)⟩
      apply h₁ (s / r) hs'
      have hmul : r * (s / r) = s := mul_div_cancel₀ s (ne_of_gt hr)
      rw [hmul, hEq, smul_xPoint, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), one_mul]
    · intro s hs hEq
      have hs' : s / r ∈ Set.Ico 0 t :=
        ⟨div_nonneg hs.1 (le_of_lt hr), (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hs.2)⟩
      apply h₂ (s / r) hs'
      have hmul : r * (s / r) = s := mul_div_cancel₀ s (ne_of_gt hr)
      rw [hmul, hEq, smul_xPoint, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), one_mul]

/-- Scale a unit-circle algorithm at `P_{θ,1}` up to `P_{θ,r}` (`r > 0`). -/
public noncomputable def OnlineAlgorithm.scaleUp {θ r : ℝ} (hr : 0 < r)
    (A : OnlineAlgorithm θ 1) : OnlineAlgorithm θ r where
  traj d hd t := r • A.traj (d / r) (div_pos hd hr) (t / r)
  start_eq d hd := by
    simp [A.start_eq]
  lipschitz d hd := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have h1 : 0 ≤ t₁ / r := div_nonneg ht₁ (le_of_lt hr)
    have h2 : 0 ≤ t₂ / r := div_nonneg ht₂ (le_of_lt hr)
    have hlip := A.dist_traj_le (div_pos hd hr) h1 h2
    rw [dist_smul₀, Real.norm_of_nonneg (le_of_lt hr)]
    have habs : |t₁ / r - t₂ / r| = |t₁ - t₂| / r := by
      rw [← sub_div, abs_div, abs_of_pos hr]
    rw [habs] at hlip
    calc r * dist (A.traj (d / r) (div_pos hd hr) (t₁ / r))
            (A.traj (d / r) (div_pos hd hr) (t₂ / r))
        ≤ r * (|t₁ - t₂| / r) := mul_le_mul_of_nonneg_left hlip (le_of_lt hr)
      _ = |t₁ - t₂| := mul_div_cancel₀ _ (ne_of_gt hr)
      _ = (1 : NNReal) * dist t₁ t₂ := by simp [Real.dist_eq]
  causal d₁ hd₁ d₂ hd₂ t ht h₁ h₂ := by
    congr 1
    apply A.causal (d₁ / r) (div_pos hd₁ hr) (d₂ / r) (div_pos hd₂ hr) (t / r)
      (div_nonneg ht (le_of_lt hr))
    · intro s hs hEq
      have hs' : r * s ∈ Set.Ico 0 t :=
        ⟨mul_nonneg (le_of_lt hr) hs.1, by
          calc r * s < r * (t / r) := mul_lt_mul_of_pos_left hs.2 hr
            _ = t := mul_div_cancel₀ t (ne_of_gt hr)⟩
      apply h₁ (r * s) hs'
      have hdiv : r * s / r = s := mul_div_cancel_left₀ s (ne_of_gt hr)
      rw [hdiv, hEq, smul_xPoint, mul_div_cancel₀ d₁ (ne_of_gt hr)]
    · intro s hs hEq
      have hs' : r * s ∈ Set.Ico 0 t :=
        ⟨mul_nonneg (le_of_lt hr) hs.1, by
          calc r * s < r * (t / r) := mul_lt_mul_of_pos_left hs.2 hr
            _ = t := mul_div_cancel₀ t (ne_of_gt hr)⟩
      apply h₂ (r * s) hs'
      have hdiv : r * s / r = s := mul_div_cancel_left₀ s (ne_of_gt hr)
      rw [hdiv, hEq, smul_xPoint, mul_div_cancel₀ d₂ (ne_of_gt hr)]

/-- `rescale` and `scaleUp` are inverse operations. -/
public theorem OnlineAlgorithm.rescale_scaleUp {θ r : ℝ} (hr : 0 < r)
    (A : OnlineAlgorithm θ 1) : (A.scaleUp hr).rescale hr = A := by
  ext d hd t
  simp [OnlineAlgorithm.rescale, OnlineAlgorithm.scaleUp,
    mul_div_cancel_left₀ _ (ne_of_gt hr), inv_smul_smul₀ (ne_of_gt hr)]

/-- `scaleUp` and `rescale` are inverse operations. -/
public theorem OnlineAlgorithm.scaleUp_rescale {θ r : ℝ} (hr : 0 < r)
    (A : OnlineAlgorithm θ r) : (A.rescale hr).scaleUp hr = A := by
  ext d hd t
  simp [OnlineAlgorithm.rescale, OnlineAlgorithm.scaleUp,
    mul_div_cancel₀ _ (ne_of_gt hr), smul_inv_smul₀ (ne_of_gt hr)]

/-- Delivery time scales linearly under `OnlineAlgorithm.rescale`. -/
public theorem deliveryTime_rescale {θ r : ℝ} (hr : 0 < r) (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) :
    deliveryTime (A.rescale hr) d hd =
      ENNReal.ofReal r⁻¹ * deliveryTime A (r * d) (mul_pos hr hd) := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hofne0 : ENNReal.ofReal r⁻¹ ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using inv_pos.mpr hr
  have hofneT : ENNReal.ofReal r⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  apply le_antisymm
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hofne0) (Or.inl hofneT)]
    refine le_sInf ?_
    rintro t ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
    rw [ENNReal.div_le_iff_le_mul (Or.inl hofne0) (Or.inl hofneT), mul_comm]
    have hmul : ENNReal.ofReal r⁻¹ * ENNReal.ofReal t₂ = ENNReal.ofReal (t₂ / r) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hr)), inv_mul_eq_div]
    rw [hmul]
    refine deliveryTime_le_of_witness (A.rescale hr) hd
      (div_nonneg ht₁ (le_of_lt hr)) (div_le_div_of_nonneg_right ht₁₂ (le_of_lt hr)) ?_ ?_
    · simp only [OnlineAlgorithm.rescale, mul_div_cancel₀ _ hrne, hfind, smul_xPoint,
        ← mul_assoc, inv_mul_cancel₀ hrne, one_mul]
    · simp only [OnlineAlgorithm.rescale, mul_div_cancel₀ _ hrne, hdeliv, smul_zero]
  · refine le_sInf ?_
    rintro t ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
    have hrt₁ : 0 ≤ r * t₁ := mul_nonneg (le_of_lt hr) ht₁
    have hrt₁₂ : r * t₁ ≤ r * t₂ := mul_le_mul_of_nonneg_left ht₁₂ (le_of_lt hr)
    have hfind' : A.traj (r * d) (mul_pos hr hd) (r * t₁) = xPoint (r * d) := by
      have h := congrArg (fun p : Plane ↦ r • p) hfind
      simpa [OnlineAlgorithm.rescale, smul_inv_smul₀ hrne, smul_xPoint] using h
    have hdeliv' : A.traj (r * d) (mul_pos hr hd) (r * t₂) = 0 := by
      have h := congrArg (fun p : Plane ↦ r • p) hdeliv
      simpa [OnlineAlgorithm.rescale, smul_inv_smul₀ hrne] using h
    have hle := deliveryTime_le_of_witness A (mul_pos hr hd) hrt₁ hrt₁₂ hfind' hdeliv'
    calc ENNReal.ofReal r⁻¹ * deliveryTime A (r * d) (mul_pos hr hd)
        ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r * t₂) := by gcongr
      _ = ENNReal.ofReal (r⁻¹ * (r * t₂)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hr))).symm
      _ = ENNReal.ofReal t₂ := by rw [← mul_assoc, inv_mul_cancel₀ hrne, one_mul]

/-- **Lemma 2.1 (`lem:reduction`)**: For any `r > 0`, rescaling coordinates by `r` leaves the
competitive ratio invariant: `CR(A, θ, r) = CR(A', θ, 1)`. -/
public theorem competitiveRatio_rescale {θ r : ℝ} (hr : 0 < r) (A : OnlineAlgorithm θ r) :
    competitiveRatio (A.rescale hr) = competitiveRatio A := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hterm : ∀ (d : ℝ) (hd : 0 < d),
      deliveryTime (A.rescale hr) d hd / ENNReal.ofReal (offlineTime d θ 1) =
        deliveryTime A (r * d) (mul_pos hr hd) /
          ENNReal.ofReal (offlineTime (r * d) θ r) := by
    intro d hd
    rw [deliveryTime_rescale hr A hd, offlineTime_scale hr d θ, offlineTime_one,
      ENNReal.ofReal_mul (le_of_lt hr)]
    have hinv : ENNReal.ofReal r⁻¹ = (ENNReal.ofReal r)⁻¹ := ENNReal.ofReal_inv_of_pos hr
    rw [hinv, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv
      (Or.inl (by simpa [ENNReal.ofReal_eq_zero] using hr)) (Or.inl ENNReal.ofReal_ne_top)]
    ring
  apply le_antisymm
  · rw [competitiveRatio_le_iff]
    intro d hd
    rw [hterm d hd]
    exact le_iSup (fun x : {x : ℝ // 0 < x} ↦
      deliveryTime A x.1 x.2 / ENNReal.ofReal (offlineTime x.1 θ r)) ⟨r * d, mul_pos hr hd⟩
  · rw [competitiveRatio_le_iff]
    intro d hd
    have hmul : r * (d / r) = d := mul_div_cancel₀ d hrne
    have hEq := hterm (d / r) (div_pos hd hr)
    have hEq' : deliveryTime (A.rescale hr) (d / r) (div_pos hd hr) /
        ENNReal.ofReal (offlineTime (d / r) θ 1) =
        deliveryTime A d hd / ENNReal.ofReal (offlineTime d θ r) := by
      simpa [hmul] using hEq
    rw [← hEq']
    exact le_iSup (fun x : {x : ℝ // 0 < x} ↦
      deliveryTime (A.rescale hr) x.1 x.2 / ENNReal.ofReal (offlineTime x.1 θ 1))
      ⟨d / r, div_pos hd hr⟩

/-- Scaling a unit-circle algorithm up to distance `r > 0` preserves competitive ratio. -/
public theorem competitiveRatio_scaleUp {θ r : ℝ} (hr : 0 < r) (A : OnlineAlgorithm θ 1) :
    competitiveRatio (A.scaleUp hr) = competitiveRatio A := by
  have h := competitiveRatio_rescale hr (A.scaleUp hr)
  rw [OnlineAlgorithm.rescale_scaleUp hr A] at h
  exact h.symm

/-- Optimality is invariant under rescaling to the unit circle (`Lemma 2.1`, `lem:reduction`). -/
public theorem isOptimal_rescale_iff {θ r : ℝ} (hr : 0 < r) (A : OnlineAlgorithm θ r) :
    IsOptimal (A.rescale hr) ↔ IsOptimal A := by
  constructor
  · intro hopt B
    rw [← competitiveRatio_rescale hr A, ← competitiveRatio_rescale hr B]
    exact hopt (B.rescale hr)
  · intro hopt B
    rw [competitiveRatio_rescale hr A, ← competitiveRatio_scaleUp hr B]
    exact hopt (B.scaleUp hr)

/-- Optimality is invariant under scaling up from the unit circle (`Lemma 2.1`). -/
public theorem isOptimal_scaleUp_iff {θ r : ℝ} (hr : 0 < r) (A : OnlineAlgorithm θ 1) :
    IsOptimal (A.scaleUp hr) ↔ IsOptimal A := by
  rw [← isOptimal_rescale_iff hr (A.scaleUp hr), OnlineAlgorithm.rescale_scaleUp hr A]

/-- Reflect an online algorithm across the `x`-axis (`θ ↦ -θ`). -/
public noncomputable def OnlineAlgorithm.reflect {θ r : ℝ} (A : OnlineAlgorithm θ r) :
    OnlineAlgorithm (-θ) r where
  traj d hd t := reflectX (A.traj d hd t)
  start_eq d hd := by simp [A.start_eq]
  lipschitz d hd := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [dist_reflectX]
    simpa [Real.dist_eq] using A.dist_traj_le hd ht₁ ht₂
  causal d₁ hd₁ d₂ hd₂ t ht h₁ h₂ := by
    congr 1
    apply A.causal d₁ hd₁ d₂ hd₂ t ht
    · intro s hs hEq
      apply h₁ s hs
      rw [hEq, reflectX_xPoint]
    · intro s hs hEq
      apply h₂ s hs
      rw [hEq, reflectX_xPoint]

/-- Reflect an online algorithm from `(-θ, r)` back to `(θ, r)` across the `x`-axis. -/
public noncomputable def OnlineAlgorithm.unreflect {θ r : ℝ} (A : OnlineAlgorithm (-θ) r) :
    OnlineAlgorithm θ r where
  traj d hd t := reflectX (A.traj d hd t)
  start_eq d hd := by simp [A.start_eq]
  lipschitz d hd := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [dist_reflectX]
    simpa [Real.dist_eq] using A.dist_traj_le hd ht₁ ht₂
  causal d₁ hd₁ d₂ hd₂ t ht h₁ h₂ := by
    congr 1
    apply A.causal d₁ hd₁ d₂ hd₂ t ht
    · intro s hs hEq
      apply h₁ s hs
      rw [hEq, reflectX_xPoint]
    · intro s hs hEq
      apply h₂ s hs
      rw [hEq, reflectX_xPoint]

/-- Reflection preserves delivery times. -/
public theorem deliveryTime_reflect {θ r : ℝ} (A : OnlineAlgorithm θ r)
    {d : ℝ} (hd : 0 < d) :
    deliveryTime A.reflect d hd = deliveryTime A d hd := by
  unfold deliveryTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, OnlineAlgorithm.reflect]
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
    refine ⟨t₁, t₂, ht₁, ht₁₂, ?_, ?_, rfl⟩
    · have h := congrArg reflectX hfind
      simpa using h
    · have h := congrArg reflectX hdeliv
      simpa using h
  · rintro ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
    exact ⟨t₁, t₂, ht₁, ht₁₂, by simp [hfind], by simp [hdeliv], rfl⟩

/-- `unreflect` preserves delivery times. -/
public theorem deliveryTime_unreflect {θ r : ℝ} (A : OnlineAlgorithm (-θ) r)
    {d : ℝ} (hd : 0 < d) :
    deliveryTime A.unreflect d hd = deliveryTime A d hd := by
  unfold deliveryTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, OnlineAlgorithm.unreflect]
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
    refine ⟨t₁, t₂, ht₁, ht₁₂, ?_, ?_, rfl⟩
    · have h := congrArg reflectX hfind
      simpa using h
    · have h := congrArg reflectX hdeliv
      simpa using h
  · rintro ⟨t₁, t₂, ht₁, ht₁₂, hfind, hdeliv, rfl⟩
    exact ⟨t₁, t₂, ht₁, ht₁₂, by simp [hfind], by simp [hdeliv], rfl⟩

/-- Reflection across the `x`-axis preserves competitive ratio (`main.tex`, Section 2.1). -/
public theorem competitiveRatio_reflect {θ r : ℝ} (A : OnlineAlgorithm θ r) :
    competitiveRatio A.reflect = competitiveRatio A := by
  simp only [competitiveRatio, deliveryTime_reflect, offlineTime_neg_angle]

/-- `unreflect` preserves competitive ratio. -/
public theorem competitiveRatio_unreflect {θ r : ℝ} (A : OnlineAlgorithm (-θ) r) :
    competitiveRatio A.unreflect = competitiveRatio A := by
  simp only [competitiveRatio, deliveryTime_unreflect, offlineTime_neg_angle]

/-- Optimality is invariant under reflection across the `x`-axis. -/
public theorem isOptimal_reflect_iff {θ r : ℝ} (A : OnlineAlgorithm θ r) :
    IsOptimal A.reflect ↔ IsOptimal A := by
  constructor
  · intro hopt B
    rw [← competitiveRatio_reflect A, ← competitiveRatio_reflect B]
    exact hopt B.reflect
  · intro hopt B
    rw [competitiveRatio_reflect A, ← competitiveRatio_unreflect B]
    exact hopt B.unreflect

end RescaleAndReflect

section OfSearch

/-- First encounter time `inf {t ≥ 0 | γ t = (d, 0)}` of a blind search curve `γ` with `(d, 0)`. -/
public noncomputable def firstHitTime (γ : ℝ → Plane) (d : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ γ t = xPoint d}

/-- Any valid hitting time `t ≥ 0` with `γ t = (d, 0)` upper-bounds `firstHitTime γ d`. -/
public theorem firstHitTime_le {γ : ℝ → Plane} {d t : ℝ} (ht : 0 ≤ t) (h : γ t = xPoint d) :
    firstHitTime γ d ≤ t :=
  csInf_le ⟨0, fun _ hu ↦ hu.1⟩ ⟨ht, h⟩

/-- If `γ` is continuous on `[0, ∞)` and visits `(d, 0)`, then `firstHitTime γ d ≥ 0` and
`γ (firstHitTime γ d) = (d, 0)`. -/
public theorem firstHitTime_spec {γ : ℝ → Plane} (hcont : ContinuousOn γ (Set.Ici 0))
    {d : ℝ} (hvis : ∃ t ≥ 0, γ t = xPoint d) :
    0 ≤ firstHitTime γ d ∧ γ (firstHitTime γ d) = xPoint d ∧
      ∀ s ∈ Set.Ico 0 (firstHitTime γ d), γ s ≠ xPoint d := by
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ γ t = xPoint d}
  have hne : S.Nonempty := hvis
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  have hnonneg : 0 ≤ sInf S := le_csInf hne fun t ht ↦ ht.1
  have hclosed : IsClosed S := by
    have heq : S = Set.Ici (0 : ℝ) ∩ {t : ℝ | γ t = xPoint d} := rfl
    rw [heq]
    have hpre : Set.Ici (0 : ℝ) ∩ {t : ℝ | γ t = xPoint d} =
        Set.Ici (0 : ℝ) ∩ γ ⁻¹' {xPoint d} := rfl
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne hbdd
  refine ⟨hnonneg, hmem.2, fun s hs hEq ↦ ?_⟩
  have hle : sInf S ≤ s := csInf_le hbdd ⟨hs.1, hEq⟩
  have hlt : s < sInf S := hs.2
  linarith

/-- Canonical online algorithm built from a blind unit-speed search trajectory `γ : ℝ → Plane`
starting at `P_{θ,r}` that visits every `(d, 0)` (`d > 0`): follow `γ` until first hitting
`(d, 0)` at `t₁ = firstHitTime γ d`, then move straight to `0` at unit speed, and stay at `0`. -/
public noncomputable def OnlineAlgorithm.ofSearch {θ r : ℝ} (γ : ℝ → Plane)
    (h0 : γ 0 = startPoint θ r) (hlip : LipschitzOnWith 1 γ (Set.Ici 0))
    (hvis : ∀ d : ℝ, 0 < d → ∃ t ≥ 0, γ t = xPoint d) : OnlineAlgorithm θ r where
  traj d _ t :=
    let t₁ := firstHitTime γ d
    if t ≤ t₁ then γ t
    else if t ≤ t₁ + d then ((t₁ + d - t) / d) • xPoint d
    else 0
  start_eq d hd := by
    have hspec := firstHitTime_spec hlip.continuousOn (hvis d hd)
    simp only [hspec.1, ↓reduceIte, h0]
  lipschitz d hd := by
    have hspec := firstHitTime_spec hlip.continuousOn (hvis d hd)
    set t₁ := firstHitTime γ d
    have ht₁ : 0 ≤ t₁ := hspec.1
    have hγt₁ : γ t₁ = xPoint d := hspec.2.1
    set f : ℝ → Plane := fun t ↦
      if t ≤ t₁ then γ t
      else if t ≤ t₁ + d then ((t₁ + d - t) / d) • xPoint d
      else 0
    have hf_seg : ∀ a b : ℝ, t₁ ≤ a → a ≤ t₁ + d → t₁ ≤ b → b ≤ t₁ + d →
        dist (f a) (f b) ≤ |a - b| := by
      intro a b ha1 ha2 hb1 hb2
      have hfa : f a = ((t₁ + d - a) / d) • xPoint d := by
        by_cases ha : a ≤ t₁
        · have heq : a = t₁ := le_antisymm ha ha1
          simp [f, heq, hγt₁, ne_of_gt hd]
        · simp [f, ha, ha2]
      have hfb : f b = ((t₁ + d - b) / d) • xPoint d := by
        by_cases hb : b ≤ t₁
        · have heq : b = t₁ := le_antisymm hb hb1
          simp [f, heq, hγt₁, ne_of_gt hd]
        · simp [f, hb, hb2]
      rw [hfa, hfb, dist_eq_norm, ← sub_smul, norm_smul, norm_xPoint, abs_of_pos hd]
      have hsub : (t₁ + d - a) / d - (t₁ + d - b) / d = (b - a) / d := by ring
      rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_mul_cancel₀ _ (ne_of_gt hd),
        abs_sub_comm]
    have hf_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → dist (f a) (f b) ≤ b - a := by
      intro a b ha hab
      by_cases hb1 : b ≤ t₁
      · have ha1 : a ≤ t₁ := le_trans hab hb1
        simp only [f, ha1, hb1, ↓reduceIte]
        have h := hlip.dist_le_mul a ha b (le_trans ha hab)
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at h
        simpa using h
      · push Not at hb1
        by_cases hb2 : b ≤ t₁ + d
        · by_cases ha1 : a ≤ t₁
          · calc dist (f a) (f b)
                ≤ dist (f a) (f t₁) + dist (f t₁) (f b) := dist_triangle _ _ _
              _ ≤ (t₁ - a) + (b - t₁) := by
                  apply add_le_add
                  · simp only [f, ha1, le_rfl, ↓reduceIte]
                    have h := hlip.dist_le_mul a ha t₁ ht₁
                    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha1), neg_sub] at h
                    simpa using h
                  · have h := hf_seg t₁ b le_rfl (by linarith) (le_of_lt hb1) hb2
                    rwa [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hb1)), neg_sub] at h
              _ = b - a := by ring
          · push Not at ha1
            have h := hf_seg a b (le_of_lt ha1) (le_trans hab hb2) (le_of_lt hb1) hb2
            rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at h
        · push Not at hb2
          have hfb0 : f b = 0 := by
            have hb1' : ¬ b ≤ t₁ := not_le.mpr hb1
            have hb2' : ¬ b ≤ t₁ + d := not_le.mpr hb2
            simp [f, hb1', hb2']
          have hftd : f (t₁ + d) = 0 := by
            have h1 : ¬ t₁ + d ≤ t₁ := by linarith
            simp [f, h1]
          by_cases ha2 : a ≤ t₁ + d
          · by_cases ha1 : a ≤ t₁
            · calc dist (f a) (f b)
                  = dist (f a) (f (t₁ + d)) := by rw [hfb0, hftd]
                _ ≤ dist (f a) (f t₁) + dist (f t₁) (f (t₁ + d)) := dist_triangle _ _ _
                _ ≤ (t₁ - a) + ((t₁ + d) - t₁) := by
                    apply add_le_add
                    · simp only [f, ha1, le_rfl, ↓reduceIte]
                      have h := hlip.dist_le_mul a ha t₁ ht₁
                      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha1), neg_sub] at h
                      simpa using h
                    · have h := hf_seg t₁ (t₁ + d) le_rfl (by linarith) (by linarith) le_rfl
                      have habs : |t₁ - (t₁ + d)| = d := by
                        rw [show t₁ - (t₁ + d) = -d by ring, abs_neg, abs_of_pos hd]
                      linarith
                _ ≤ b - a := by linarith
            · push Not at ha1
              calc dist (f a) (f b)
                  = dist (f a) (f (t₁ + d)) := by rw [hfb0, hftd]
                _ ≤ |a - (t₁ + d)| := hf_seg a (t₁ + d) (le_of_lt ha1) ha2 (by linarith) le_rfl
                _ = (t₁ + d) - a := by rw [abs_of_nonpos (sub_nonpos.mpr ha2), neg_sub]
                _ ≤ b - a := by linarith
          · push Not at ha2
            have hfa0 : f a = 0 := by
              have ha1' : ¬ a ≤ t₁ := by linarith
              have ha2' : ¬ a ≤ t₁ + d := not_le.mpr ha2
              simp [f, ha1', ha2']
            rw [hfa0, hfb0, dist_self]
            linarith
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      exact hf_le a b ha hab
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hf_le b a hb hba
  causal d₁ hd₁ d₂ hd₂ t ht h₁ h₂ := by
    have hspec₁ := firstHitTime_spec hlip.continuousOn (hvis d₁ hd₁)
    have hspec₂ := firstHitTime_spec hlip.continuousOn (hvis d₂ hd₂)
    have ht₁ : t ≤ firstHitTime γ d₁ := by
      by_contra hlt
      push Not at hlt
      apply h₁ (firstHitTime γ d₁) ⟨hspec₁.1, hlt⟩
      simp [hspec₁.2.1]
    have ht₂ : t ≤ firstHitTime γ d₂ := by
      by_contra hlt
      push Not at hlt
      apply h₂ (firstHitTime γ d₂) ⟨hspec₂.1, hlt⟩
      simp [hspec₂.2.1]
    simp only [ht₁, ht₂, ↓reduceIte]

/-- Exact delivery time of `OnlineAlgorithm.ofSearch γ`: `firstHitTime γ d + d`. -/
public theorem deliveryTime_ofSearch {θ r : ℝ} (γ : ℝ → Plane)
    (h0 : γ 0 = startPoint θ r) (hlip : LipschitzOnWith 1 γ (Set.Ici 0))
    (hvis : ∀ d : ℝ, 0 < d → ∃ t ≥ 0, γ t = xPoint d) {d : ℝ} (hd : 0 < d) :
    deliveryTime (OnlineAlgorithm.ofSearch γ h0 hlip hvis) d hd =
      ENNReal.ofReal (firstHitTime γ d + d) := by
  have hspec := firstHitTime_spec hlip.continuousOn (hvis d hd)
  apply le_antisymm
  · refine deliveryTime_le_of_witness _ hd hspec.1 (by linarith) ?_ ?_
    · dsimp only [OnlineAlgorithm.ofSearch]
      simp only [le_rfl, ↓reduceIte]
      exact hspec.2.1
    · dsimp only [OnlineAlgorithm.ofSearch]
      have hnot : ¬ firstHitTime γ d + d ≤ firstHitTime γ d := by linarith
      simp [hnot]
  · refine le_sInf ?_
    rintro t ⟨s₁, s₂, hs₁, hs₁₂, hfind, hdeliv, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    have ht₁_le_s₁ : firstHitTime γ d ≤ s₁ := by
      by_contra hlt
      push Not at hlt
      have hEq : (OnlineAlgorithm.ofSearch γ h0 hlip hvis).traj d hd s₁ = γ s₁ := by
        dsimp only [OnlineAlgorithm.ofSearch]
        simp only [le_of_lt hlt, ↓reduceIte]
      rw [hEq] at hfind
      exact hspec.2.2 s₁ ⟨hs₁, hlt⟩ hfind
    have hd_le : d ≤ s₂ - s₁ := by
      have h := (OnlineAlgorithm.ofSearch γ h0 hlip hvis).dist_traj_le hd hs₁ (le_trans hs₁ hs₁₂)
      rw [hfind, hdeliv, dist_xPoint_zero, abs_of_pos hd] at h
      have habs : |s₁ - s₂| = s₂ - s₁ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hs₁₂), neg_sub]
      rwa [habs] at h
    linarith

end OfSearch

section AlgorithmAs

/-- Linear unit-speed interpolation from `p` to `q` over `[0, dist p q]`. -/
private noncomputable def segInterp (p q : Plane) (t : ℝ) : Plane :=
  if dist p q = 0 then q else p + (t / dist p q) • (q - p)

private theorem segInterp_zero (p q : Plane) : segInterp p q 0 = p := by
  unfold segInterp
  split_ifs with h
  · exact (dist_eq_zero.mp h).symm
  · simp

private theorem segInterp_end (p q : Plane) : segInterp p q (dist p q) = q := by
  unfold segInterp
  split_ifs with h
  · rfl
  · simp [div_self h]

private theorem dist_segInterp_le (p q : Plane) (t₁ t₂ : ℝ) :
    dist (segInterp p q t₁) (segInterp p q t₂) ≤ |t₁ - t₂| := by
  unfold segInterp
  split_ifs with h
  · simp
  · rw [dist_eq_norm]
    have hsub : (p + (t₁ / dist p q) • (q - p)) - (p + (t₂ / dist p q) • (q - p)) =
        ((t₁ - t₂) / dist p q) • (q - p) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, sub_div]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm h)),
      ← dist_eq_norm, dist_comm q p, div_mul_cancel₀ _ h]

/-- The blind search trajectory of Algorithm `A_s` starting at `P_θ = (cos θ, sin θ)`
(`main.tex`, Algorithm `alg:as`): move directly to `(s, 0)` (duration `ρ(θ, s)`), then to `0`
(duration `s`), then move along the positive `x`-axis at unit speed. -/
public noncomputable def gammaAs (s θ : ℝ) (t : ℝ) : Plane :=
  let r₀ := rho θ s
  if t ≤ 0 then startPoint θ 1
  else if t ≤ r₀ then segInterp (startPoint θ 1) (xPoint s) t
  else if t ≤ r₀ + s then xPoint (s - (t - r₀))
  else xPoint (t - (r₀ + s))

/-- `gammaAs s θ 0 = startPoint θ 1`. -/
@[simp] public theorem gammaAs_zero (s θ : ℝ) : gammaAs s θ 0 = startPoint θ 1 := by
  simp [gammaAs]

/-- On the return segment `[ρ(θ, s), ρ(θ, s) + s]`, `gammaAs s θ t = (s - (t - ρ(θ, s)), 0)`. -/
public theorem gammaAs_of_mem_return {s θ t : ℝ} (hrt : rho θ s ≤ t) (htrs : t ≤ rho θ s + s) :
    gammaAs s θ t = xPoint (s - (t - rho θ s)) := by
  have hr₀ : 0 ≤ rho θ s := rho_nonneg θ s
  have hdist : dist (startPoint θ 1) (xPoint s) = rho θ s := dist_startPoint_one_xPoint θ s
  have hseg1 : segInterp (startPoint θ 1) (xPoint s) (rho θ s) = xPoint s := by
    rw [← hdist]; exact segInterp_end _ _
  unfold gammaAs
  dsimp only
  split_ifs with ht0 htr
  · have ht : t = 0 := le_antisymm ht0 (le_trans hr₀ hrt)
    have hr : rho θ s = 0 := le_antisymm (by linarith) hr₀
    have hps : startPoint θ 1 = xPoint s := dist_eq_zero.mp (by rw [hdist, hr])
    rw [hps, ht, hr, sub_zero, sub_zero]
  · have ht : t = rho θ s := le_antisymm htr hrt
    rw [ht, hseg1, sub_self, sub_zero]
  · rfl

/-- On the search ray `[ρ(θ, s) + s, ∞)`, `gammaAs s θ t = (t - (ρ(θ, s) + s), 0)`. -/
public theorem gammaAs_of_ge_return {s θ t : ℝ} (hs : 0 ≤ s) (htrs : rho θ s + s ≤ t) :
    gammaAs s θ t = xPoint (t - (rho θ s + s)) := by
  have hr₀ : 0 ≤ rho θ s := rho_nonneg θ s
  have hdist : dist (startPoint θ 1) (xPoint s) = rho θ s := dist_startPoint_one_xPoint θ s
  have hseg1 : segInterp (startPoint θ 1) (xPoint s) (rho θ s) = xPoint s := by
    rw [← hdist]; exact segInterp_end _ _
  unfold gammaAs
  dsimp only
  split_ifs with ht0 htr htrs'
  · have ht : t = 0 := le_antisymm ht0 (by linarith)
    have hr : rho θ s = 0 := le_antisymm (by linarith) hr₀
    have hs0 : s = 0 := le_antisymm (by linarith) hs
    have hps : startPoint θ 1 = xPoint s := dist_eq_zero.mp (by rw [hdist, hr])
    rw [hps, ht, hr, hs0, add_zero, sub_zero]
  · have ht : t = rho θ s := le_antisymm htr (by linarith)
    have hs0 : s = 0 := le_antisymm (by linarith) hs
    rw [ht, hseg1, hs0, add_zero, sub_self]
  · have ht : t = rho θ s + s := le_antisymm htrs' htrs
    rw [ht]
    congr 1
    ring
  · rfl

/-- When `sin θ > 0`, `gammaAs s θ t` stays in the upper half-plane for `t ∈ [0, ρ(θ, s))`. -/
public theorem gammaAs_apply_one_pos {s θ t : ℝ} (hsin : 0 < Real.sin θ)
    (ht0 : 0 ≤ t) (ht : t < rho θ s) :
    0 < gammaAs s θ t 1 := by
  have hdist : dist (startPoint θ 1) (xPoint s) = rho θ s := dist_startPoint_one_xPoint θ s
  have hne : dist (startPoint θ 1) (xPoint s) ≠ 0 := by
    rw [hdist]
    exact ne_of_gt (lt_of_le_of_lt ht0 ht)
  unfold gammaAs
  dsimp only
  split_ifs with h0 hle
  · simpa [startPoint] using hsin
  · unfold segInterp
    simp only [hne, ↓reduceIte]
    have hcoord : (startPoint θ 1 + (t / dist (startPoint θ 1) (xPoint s)) •
        (xPoint s - startPoint θ 1)) 1 = (1 - t / rho θ s) * Real.sin θ := by
      rw [hdist]
      simp [startPoint, xPoint]
      ring
    have hpos : 0 < 1 - t / rho θ s := by
      rw [sub_pos, div_lt_one (lt_of_le_of_lt ht0 ht)]
      exact ht
    rw [hcoord]
    exact mul_pos hpos hsin
  · exact absurd (le_of_lt ht) hle
  · exact absurd (le_of_lt ht) hle

/-- `gammaAs s θ` is `1`-Lipschitz on `[0, ∞)` for `s ≥ 0`. -/
public theorem lipschitzOnWith_gammaAs {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    LipschitzOnWith 1 (gammaAs s θ) (Set.Ici 0) := by
  set r₀ := rho θ s
  have hr₀ : 0 ≤ r₀ := rho_nonneg θ s
  have hseg0 : segInterp (startPoint θ 1) (xPoint s) 0 = startPoint θ 1 :=
    segInterp_zero _ _
  have h1 : ∀ t, 0 ≤ t → t ≤ r₀ →
      gammaAs s θ t = segInterp (startPoint θ 1) (xPoint s) t := by
    intro t ht htr
    unfold gammaAs
    by_cases ht0 : t ≤ 0
    · have : t = 0 := le_antisymm ht0 ht
      simp [this, hseg0]
    · simp [ht0, htr, r₀]
  have h2 : ∀ t, r₀ ≤ t → t ≤ r₀ + s →
      gammaAs s θ t = xPoint (s - (t - r₀)) :=
    fun _ hrt htrs ↦ gammaAs_of_mem_return hrt htrs
  have h3 : ∀ t, r₀ + s ≤ t → gammaAs s θ t = xPoint (t - (r₀ + s)) :=
    fun _ htrs ↦ gammaAs_of_ge_return hs htrs
  have hle_piece : ∀ a b, 0 ≤ a → a ≤ b → dist (gammaAs s θ a) (gammaAs s θ b) ≤ b - a := by
    intro a b ha hab
    have step12 : ∀ u v, 0 ≤ u → u ≤ r₀ → r₀ ≤ v → v ≤ r₀ + s →
        dist (gammaAs s θ u) (gammaAs s θ v) ≤ v - u := by
      intro u v hu hur hrv hvrs
      calc dist (gammaAs s θ u) (gammaAs s θ v)
          ≤ dist (gammaAs s θ u) (gammaAs s θ r₀) +
              dist (gammaAs s θ r₀) (gammaAs s θ v) := dist_triangle _ _ _
        _ ≤ (r₀ - u) + (v - r₀) := by
            apply add_le_add
            · rw [h1 u hu hur, h1 r₀ hr₀ le_rfl]
              have hd := dist_segInterp_le (startPoint θ 1) (xPoint s) u r₀
              rwa [abs_of_nonpos (sub_nonpos.mpr hur), neg_sub] at hd
            · rw [h2 r₀ le_rfl (by linarith), h2 v hrv hvrs, dist_xPoint]
              rw [show s - (r₀ - r₀) - (s - (v - r₀)) = v - r₀ by ring,
                abs_of_nonneg (by linarith)]
        _ = v - u := by ring
    have step23 : ∀ u v, r₀ ≤ u → u ≤ r₀ + s → r₀ + s ≤ v →
        dist (gammaAs s θ u) (gammaAs s θ v) ≤ v - u := by
      intro u v hru hurs hvrs
      calc dist (gammaAs s θ u) (gammaAs s θ v)
          ≤ dist (gammaAs s θ u) (gammaAs s θ (r₀ + s)) +
              dist (gammaAs s θ (r₀ + s)) (gammaAs s θ v) := dist_triangle _ _ _
        _ ≤ ((r₀ + s) - u) + (v - (r₀ + s)) := by
            apply add_le_add
            · rw [h2 u hru hurs, h2 (r₀ + s) (by linarith) le_rfl, dist_xPoint]
              rw [show s - (u - r₀) - (s - (r₀ + s - r₀)) = r₀ + s - u by ring,
                abs_of_nonneg (by linarith)]
            · rw [h3 (r₀ + s) le_rfl, h3 v hvrs, dist_xPoint]
              rw [show r₀ + s - (r₀ + s) - (v - (r₀ + s)) = -(v - (r₀ + s)) by ring,
                abs_neg, abs_of_nonneg (by linarith)]
        _ = v - u := by ring
    by_cases hb1 : b ≤ r₀
    · rw [h1 a ha (le_trans hab hb1), h1 b (le_trans ha hab) hb1]
      have hd := dist_segInterp_le (startPoint θ 1) (xPoint s) a b
      rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hd
    · push Not at hb1
      by_cases hb2 : b ≤ r₀ + s
      · by_cases ha1 : a ≤ r₀
        · exact step12 a b ha ha1 (le_of_lt hb1) hb2
        · push Not at ha1
          rw [h2 a (le_of_lt ha1) (le_trans hab hb2), h2 b (le_of_lt hb1) hb2, dist_xPoint]
          rw [show s - (a - r₀) - (s - (b - r₀)) = b - a by ring,
            abs_of_nonneg (by linarith)]
      · push Not at hb2
        by_cases ha1 : a ≤ r₀
        · calc dist (gammaAs s θ a) (gammaAs s θ b)
              ≤ dist (gammaAs s θ a) (gammaAs s θ (r₀ + s)) +
                  dist (gammaAs s θ (r₀ + s)) (gammaAs s θ b) := dist_triangle _ _ _
            _ ≤ ((r₀ + s) - a) + (b - (r₀ + s)) := by
                apply add_le_add
                · exact step12 a (r₀ + s) ha ha1 (by linarith) le_rfl
                · exact step23 (r₀ + s) b (by linarith) le_rfl (le_of_lt hb2)
            _ = b - a := by ring
        · push Not at ha1
          by_cases ha2 : a ≤ r₀ + s
          · exact step23 a b (le_of_lt ha1) ha2 (le_of_lt hb2)
          · push Not at ha2
            rw [h3 a (le_of_lt ha2), h3 b (le_of_lt hb2), dist_xPoint]
            rw [show a - (r₀ + s) - (b - (r₀ + s)) = -(b - a) by ring,
              abs_neg, abs_of_nonneg (by linarith)]
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hle_piece a b ha hab
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle_piece b a hb hba

/-- `gammaAs s θ` visits every point `(d, 0)` on the positive `x`-axis (`d > 0`). -/
public theorem gammaAs_visits {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) (d : ℝ) (hd : 0 < d) :
    ∃ t ≥ 0, gammaAs s θ t = xPoint d := by
  refine ⟨rho θ s + s + d, by linarith [rho_nonneg θ s], ?_⟩
  have h1 : ¬ rho θ s + s + d ≤ 0 := by linarith [rho_nonneg θ s]
  have h2 : ¬ rho θ s + s + d ≤ rho θ s := by linarith
  have h3 : ¬ rho θ s + s + d ≤ rho θ s + s := by linarith
  simp [gammaAs, h1, h2, h3]

/-- Algorithm `A_s` on the unit circle (`main.tex`, Algorithm `alg:as`), for `s ≥ 0`. -/
public noncomputable def algAs (s : ℝ) (hs : 0 ≤ s) (θ : ℝ) : OnlineAlgorithm θ 1 :=
  OnlineAlgorithm.ofSearch (gammaAs s θ) (gammaAs_zero s θ)
    (lipschitzOnWith_gammaAs hs θ) (gammaAs_visits hs θ)

/-- Delivery time of `algAs s hs θ` expressed via `firstHitTime (gammaAs s θ)`. -/
public theorem deliveryTime_algAs_eq {s d : ℝ} (hs : 0 ≤ s) (θ : ℝ) (hd : 0 < d) :
    deliveryTime (algAs s hs θ) d hd = ENNReal.ofReal (firstHitTime (gammaAs s θ) d + d) :=
  deliveryTime_ofSearch (gammaAs s θ) (gammaAs_zero s θ)
    (lipschitzOnWith_gammaAs hs θ) (gammaAs_visits hs θ) hd

/-- Reflection of `algAs s hs θ` has the same competitive ratio as `algAs s hs (-θ)`. -/
public theorem competitiveRatio_algAs_neg_angle {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    competitiveRatio (algAs s hs (-θ)) = competitiveRatio (algAs s hs θ) := by
  have hγ : ∀ t : ℝ, reflectX (gammaAs s θ t) = gammaAs s (-θ) t := by
    intro t
    unfold gammaAs
    dsimp only
    rw [rho_neg]
    split_ifs with h1 h2 h3
    · exact reflectX_startPoint θ 1
    · unfold segInterp
      have hdist : dist (startPoint (-θ) 1) (xPoint s) = dist (startPoint θ 1) (xPoint s) := by
        rw [dist_startPoint_one_xPoint, dist_startPoint_one_xPoint, rho_neg]
      rw [hdist]
      split_ifs with hz
      · exact reflectX_xPoint s
      · ext i
        fin_cases i
        · simp [reflectX, startPoint, xPoint, Real.cos_neg]
        · simp [reflectX, startPoint, xPoint, Real.sin_neg]
          ring
    · exact reflectX_xPoint _
    · exact reflectX_xPoint _
  have hhit : ∀ d : ℝ, firstHitTime (gammaAs s (-θ)) d = firstHitTime (gammaAs s θ) d := by
    intro d
    unfold firstHitTime
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, ← hγ t]
    constructor
    · rintro ⟨ht, hEq⟩
      refine ⟨ht, ?_⟩
      have := congrArg reflectX hEq
      simpa using this
    · rintro ⟨ht, hEq⟩
      exact ⟨ht, by rw [hEq, reflectX_xPoint]⟩
  simp only [competitiveRatio, deliveryTime_algAs_eq, hhit, offlineTime_neg_angle]

/-- Scaled Algorithm `A_s` for an agent starting at `P_{θ,r}` (`r > 0`) with checkpoint
`(r * s, 0)` on the `x`-axis. -/
public noncomputable def algAsScaled (s : ℝ) (hs : 0 ≤ s) (θ r : ℝ) (hr : 0 < r) :
    OnlineAlgorithm θ r :=
  (algAs s hs θ).scaleUp hr

/-- `algAsScaled` is `algAs` scaled up by `r`. -/
public theorem algAsScaled_eq (s : ℝ) (hs : 0 ≤ s) (θ r : ℝ) (hr : 0 < r) :
    algAsScaled s hs θ r hr = (algAs s hs θ).scaleUp hr := by rfl

/-- `algAsScaled` has the same competitive ratio as `algAs`. -/
public theorem competitiveRatio_algAsScaled {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (θ : ℝ) :
    competitiveRatio (algAsScaled s hs θ r hr) = competitiveRatio (algAs s hs θ) :=
  competitiveRatio_scaleUp hr (algAs s hs θ)

end AlgorithmAs

end Papers.arxiv_2608_12039
