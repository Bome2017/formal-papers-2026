module

/- Source paper attribution (adapted work):
   Authors: Ram Massas, Michael Margaliot.
   Title: "Gain of Entrainment in Nonlinear Cascades", arXiv:2608.15214 (v1),
   https://arxiv.org/abs/2608.15214.
   Copyright (c) 2026 Ram Massas, Michael Margaliot, retained under Creative Commons Attribution
   4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per Section 5
   / disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.PeriodicFilter.Basic
public import PaperLib.Analysis.ODE.PeriodicFilter.Convexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected

/-!
# Exact Decomposition of Gain of Entrainment in Nonlinear Feedforward Cascades

This module formalizes Section II (through Section II-B) of Ram Massas and Michael Margaliot,
*Gain of Entrainment in Nonlinear Cascades* (`arXiv:2608.15214v1`):

1. **Feedforward cascade dynamics, forward well-posedness, and global entrainment**:
   - The `n`-stage feedforward cascade `x₁' = -a₁ x₁ + φ₁(u)`, `xᵢ' = -aᵢ xᵢ + φᵢ(xᵢ₋₁)` with
     scalar output `y = xₙ`, formalized via `cascadePredecessorSignal`, `IsCascadeSolOn`,
     `IsCascadeSol`, and the explicit recursive trajectory `cascadeTrajectory`.
   - Global forward existence, uniqueness, boundedness, unique `T`-periodic limit cycle
     `cascadePeriodicOrbit` (`γ^v`), global asymptotic entrainment `x(t) - γ^v(t) → 0` as
     `t → ∞` from every initial state, and constant-control equilibrium `cascadeEquilibrium`
     (`e^{⟨v⟩}`).
2. **Gain of entrainment (`cascadeGOE`) and exact stagewise decomposition**:
   - Stagewise mean displacements `cascadeDisplacement` (`Δᵢ(v)`), local Jensen gaps
     `cascadeJensenGap` (`Jᵢ(v)`), extended secant gains `cascadeSecantGain` (`Lᵢ(v)`),
     and downstream propagation weights `cascadeWeight` (`Wₖ(v)`).
   - Exact decomposition `GOE(v) = ∑ k, Wₖ(v) * Jₖ(v)`
     (`cascadeGOE_eq_sum_weight_mul_jensenGap`), both under global continuity of `φᵢ` and on
     forward-invariant convex state sets (such as `[0, ∞)` for enzymatic cascades with poles
     outside the domain).
   - Vanishing Jensen gap for affine stages (`cascadeJensenGap_eq_zero_of_affine`), sign
     criteria under convexity/concavity and downstream monotonicity
     (`cascadeGOE_nonneg_of_convex`, `cascadeGOE_nonpos_of_concave`), strict positivity and
     strict negativity criteria (`cascadeGOE_pos_of_convex`, `cascadeGOE_neg_of_concave`,
     `cascadeJensenGap_pos_of_strictConvexOn`, `cascadeJensenGap_neg_of_strictConcaveOn`),
     and the Bregman-divergence decomposition (`cascadeBregmanTerm`,
     `cascadeGOE_eq_sum_weight_mul_bregmanTerm`).

## Main declarations

- `cascadePredecessorSignal`, `IsCascadeSolOn`, `IsCascadeSol`,
  `cascadeTrajectory`, `isCascadeSolOn_cascadeTrajectory_Ici`,
  `eqOn_cascadeTrajectory_of_isCascadeSolOn`
- `cascadePeriodicOrbitExt`, `cascadePeriodicOrbit`,
  `isCascadeSol_cascadePeriodicOrbit`, `eq_cascadePeriodicOrbit_of_periodic_isCascadeSol`,
  `tendsto_sub_cascadePeriodicOrbit_nhds_zero`, `isBounded_cascadeSolOn_Ici`
- `cascadeEquilibriumExt`, `cascadeEquilibrium`,
  `tendsto_cascadeSolOn_cascadeEquilibrium`
- `cascadeDisplacement`, `cascadeJensenGap`, `cascadeSecantGain`,
  `cascadeWeight`, `cascadeBregmanTerm`, `cascadeGOE`
- `cascadeDisplacement_eq_sum_weight_mul_jensenGap_of_continuousOn`,
  `cascadeGOE_eq_sum_weight_mul_jensenGap_of_continuousOn`,
  `cascadeGOE_eq_sum_weight_mul_jensenGap`
- `cascadeJensenGap_eq_zero_of_affine`, `cascadeGOE_nonneg_of_convex`,
  `cascadeGOE_nonpos_of_concave`, `cascadeGOE_pos_of_convex`,
  `cascadeGOE_neg_of_concave`, `cascadeJensenGap_pos_of_strictConvexOn`,
  `cascadeJensenGap_neg_of_strictConcaveOn`
- `cascadeBregmanTerm_eq_jensenGap_of_continuousOn`,
  `cascadeBregmanTerm_eq_jensenGap`, `cascadeGOE_eq_sum_weight_mul_bregmanTerm`

## Source correspondence

- `main.tex` (`arXiv:2608.15214v1`):
  - `\eqref{eq:avgderiszero}` (lines 252–256): `ODE.periodicAverage_deriv_of_contDiff_eq_zero`
    (re-exported from `PaperLib.Analysis.PeriodicFilter`).
  - `\eqref{eq:cascade-general}` and `\eqref{eq:intro-cascade-goe}` (lines 262–335):
    `IsCascadeSolOn`, `IsCascadeSol`, `cascadePeriodicOrbit`,
    `cascadeEquilibrium`, `cascadeGOE`, `isBounded_cascadeSolOn_Ici`,
    `eq_cascadePeriodicOrbit_of_periodic_isCascadeSol`,
    `tendsto_sub_cascadePeriodicOrbit_nhds_zero`,
    `tendsto_cascadeSolOn_cascadeEquilibrium`.
  - Theorem 2 (`\label{thm:exact-decomp}`, lines 908–928):
    `cascadeGOE_eq_sum_weight_mul_jensenGap`.
  - Remark 4 (lines 1061–1064): `cascadeJensenGap_eq_zero_of_affine`.
  - Corollary 5 (`\label{cor:sign}`, lines 1071–1087): `cascadeGOE_nonneg_of_convex`,
    `cascadeGOE_nonpos_of_concave`.
  - Remark 7 (`\label{rem:strict}`, lines 1141–1155): `cascadeGOE_pos_of_convex`,
    `cascadeGOE_neg_of_concave`, `cascadeJensenGap_pos_of_strictConvexOn`,
    `cascadeJensenGap_pos_of_strictConvexOn_range`,
    `cascadeJensenGap_neg_of_strictConcaveOn`.
  - Corollary 8 (`\label{prop:bregman}`, lines 1197–1221): `cascadeBregmanTerm`,
    `cascadeBregmanTerm_eq_jensenGap`, `cascadeGOE_eq_sum_weight_mul_bregmanTerm`.
-/

@[expose] public section

namespace Papers.arxiv_2608_15214

open Filter Function MeasureTheory ODE PaperLib.Calculus PaperLib.ODE Set
open scoped Topology BigOperators

/-! ### 1. Cascade state equations, forward trajectories, equilibria, and periodic orbits -/

/-- Signal incident on stage `i : Fin n` of an `n`-stage cascade: the external input `u(t)` when
`i = 0` (stage 1) and the preceding state `x_{i-1}(t)` when `i > 0` (stages `2, ..., n`). -/
def cascadePredecessorSignal {n : ℕ} (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  if h : (i : ℕ) = 0 then u t else x t ⟨(i : ℕ) - 1, by omega⟩

@[simp]
theorem cascadePredecessorSignal_zero {n : ℕ} (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ)
    (h0 : 0 < n) (t : ℝ) :
    cascadePredecessorSignal u x ⟨0, h0⟩ t = u t := by
  simp [cascadePredecessorSignal]

@[simp]
theorem cascadePredecessorSignal_succ {n : ℕ} (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ)
    {k : ℕ} (hk : k + 1 < n) (t : ℝ) :
    cascadePredecessorSignal u x ⟨k + 1, hk⟩ t = x t ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [cascadePredecessorSignal]

/-- A state trajectory `x : ℝ → Fin n → ℝ` solves the `n`-stage feedforward cascade
`x₁' = -a₁ x₁ + φ₁(u)`, `xᵢ' = -aᵢ xᵢ + φᵢ(xᵢ₋₁)` within a time set `S ⊆ ℝ`. -/
def IsCascadeSolOn {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (u : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) (S : Set ℝ) : Prop :=
  ∀ i : Fin n, ∀ t ∈ S, HasDerivWithinAt (fun s ↦ x s i)
    (-a i * x t i + φ i (cascadePredecessorSignal u x i t)) S t

/-- A state trajectory `x : ℝ → Fin n → ℝ` solves the `n`-stage feedforward cascade everywhere on
`ℝ`. -/
def IsCascadeSol {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (u : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (fun s ↦ x s i)
    (-a i * x t i + φ i (cascadePredecessorSignal u x i t)) t

@[simp, grind =]
theorem isCascadeSolOn_iff {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (u : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) (S : Set ℝ) :
    IsCascadeSolOn a φ u x S ↔ ∀ i : Fin n, ∀ t ∈ S, HasDerivWithinAt (fun s ↦ x s i)
      (-a i * x t i + φ i (cascadePredecessorSignal u x i t)) S t := Iff.rfl

@[simp, grind =]
theorem isCascadeSol_iff {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (u : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) :
    IsCascadeSol a φ u x ↔ ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (fun s ↦ x s i)
      (-a i * x t i + φ i (cascadePredecessorSignal u x i t)) t := Iff.rfl

/-- Restrict a global cascade solution on `ℝ` to any subset `S ⊆ ℝ`. -/
theorem IsCascadeSol.on {n : ℕ} {a : Fin n → ℝ} {φ : Fin n → ℝ → ℝ} {u : ℝ → ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsCascadeSol a φ u x) (S : Set ℝ) :
    IsCascadeSolOn a φ u x S :=
  fun i t _ ↦ (hx i t).hasDerivWithinAt

/-- Extended stage trajectory indexed by `Fin (n + 1)` (`0` is the input `u`, `i.succ` is stage `i`
generated recursively via `ODE.scalarFilterIVP`). -/
noncomputable def cascadeTrajectoryExt {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (u : ℝ → ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.induction u fun i prev ↦ scalarFilterIVP (a i) t₀ (x₀ i) (fun s ↦ φ i (prev s))

/-- Explicit forward initial-value trajectory `t ↦ (x₁(t), ..., xₙ(t))` of the `n`-stage cascade
initialized at `x(t₀) = x₀`. -/
noncomputable def cascadeTrajectory {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (u : ℝ → ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  cascadeTrajectoryExt a φ u t₀ x₀ i.succ t

@[simp]
theorem cascadeTrajectoryExt_zero {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (u : ℝ → ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    cascadeTrajectoryExt a φ u t₀ x₀ 0 = u :=
  Fin.induction_zero _ _

@[simp]
theorem cascadeTrajectoryExt_succ {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (u : ℝ → ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (i : Fin n) :
    cascadeTrajectoryExt a φ u t₀ x₀ i.succ =
      scalarFilterIVP (a i) t₀ (x₀ i)
        (fun s ↦ φ i (cascadeTrajectoryExt a φ u t₀ x₀ i.castSucc s)) :=
  Fin.induction_succ _ _ i

theorem cascadeTrajectory_def {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (u : ℝ → ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    cascadeTrajectory a φ u t₀ x₀ t i =
      scalarFilterIVP (a i) t₀ (x₀ i)
        (fun s ↦ φ i (cascadeTrajectoryExt a φ u t₀ x₀ i.castSucc s)) t :=
  congrFun (cascadeTrajectoryExt_succ a φ u t₀ x₀ i) t

@[simp]
theorem cascadeTrajectory_self {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (u : ℝ → ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    cascadeTrajectory a φ u t₀ x₀ t₀ = x₀ := by
  ext i
  rw [cascadeTrajectory_def, scalarFilterIVP_self]

@[simp]
theorem cascadePredecessorSignal_cascadeTrajectory {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (u : ℝ → ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    cascadePredecessorSignal u (cascadeTrajectory a φ u t₀ x₀) i t =
      cascadeTrajectoryExt a φ u t₀ x₀ i.castSucc t := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    simp [cascadePredecessorSignal]
  | succ m =>
    have hcast : (⟨m + 1, hk⟩ : Fin n).castSucc = (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin n).succ := by
      ext; simp
    rw [cascadePredecessorSignal_succ, hcast]
    rfl

/-- Extended constant-input equilibrium indexed by `Fin (n + 1)` (`e₀ = c` and
`e_{i+1} = aᵢ⁻¹ * φᵢ(eᵢ)`). -/
noncomputable def cascadeEquilibriumExt {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (c : ℝ) : Fin (n + 1) → ℝ :=
  Fin.induction c fun i prev ↦ (a i)⁻¹ * φ i prev

/-- Constant-input equilibrium `e^c = (e₁^c, ..., eₙ^c)` of the `n`-stage cascade for a constant
input `c : ℝ`. -/
noncomputable def cascadeEquilibrium {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (c : ℝ) (i : Fin n) : ℝ :=
  cascadeEquilibriumExt a φ c i.succ

@[simp]
theorem cascadeEquilibriumExt_zero {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (c : ℝ) :
    cascadeEquilibriumExt a φ c 0 = c :=
  Fin.induction_zero _ _

@[simp]
theorem cascadeEquilibriumExt_succ {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (c : ℝ) (i : Fin n) :
    cascadeEquilibriumExt a φ c i.succ =
      (a i)⁻¹ * φ i (cascadeEquilibriumExt a φ c i.castSucc) :=
  Fin.induction_succ _ _ i

theorem cascadeEquilibrium_def {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (c : ℝ) (i : Fin n) :
    cascadeEquilibrium a φ c i = (a i)⁻¹ * φ i (cascadeEquilibriumExt a φ c i.castSucc) :=
  cascadeEquilibriumExt_succ a φ c i

@[simp]
theorem cascadeEquilibrium_zero {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (h0 : 0 < n) (c : ℝ) :
    cascadeEquilibrium a φ c ⟨0, h0⟩ = (a ⟨0, h0⟩)⁻¹ * φ ⟨0, h0⟩ c := by
  simp [cascadeEquilibrium_def]

@[simp]
theorem cascadeEquilibrium_succ {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    {k : ℕ} (hk : k + 1 < n) (c : ℝ) :
    cascadeEquilibrium a φ c ⟨k + 1, hk⟩ =
      (a ⟨k + 1, hk⟩)⁻¹ * φ ⟨k + 1, hk⟩ (cascadeEquilibrium a φ c ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have hcast : (⟨k + 1, hk⟩ : Fin n).castSucc = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).succ := by
    ext; simp
  rw [cascadeEquilibrium_def, hcast]
  rfl

/-- Extended `T`-periodic limit cycle indexed by `Fin (n + 1)`: `γ₀^v = v` and
`γ_{i+1}^v = ODE.scalarPeriodicFilter T aᵢ (φᵢ ∘ γᵢ^v)`. -/
noncomputable def cascadePeriodicOrbitExt {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.induction v fun i prev ↦ scalarPeriodicFilter T (a i) (fun t ↦ φ i (prev t))

/-- Canonical `T`-periodic limit cycle `γ^v : Fin n → ℝ → ℝ` of the `n`-stage feedforward cascade
under `T`-periodic input `v`. -/
noncomputable def cascadePeriodicOrbit {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  cascadePeriodicOrbitExt T a φ v i.succ t

@[simp]
theorem cascadePeriodicOrbitExt_zero {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) :
    cascadePeriodicOrbitExt T a φ v 0 = v :=
  Fin.induction_zero _ _

@[simp]
theorem cascadePeriodicOrbitExt_succ {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) :
    cascadePeriodicOrbitExt T a φ v i.succ =
      scalarPeriodicFilter T (a i)
        (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)) :=
  Fin.induction_succ _ _ i

/-- Stage `i` of `cascadePeriodicOrbit` equals `ODE.scalarPeriodicFilter T (a i)` applied to
`φ i` composed with the preceding extended periodic orbit `γᵢ^v`. -/
theorem cascadePeriodicOrbit_eq {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) :
    cascadePeriodicOrbit T a φ v i =
      scalarPeriodicFilter T (a i)
        (fun s ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc s)) :=
  cascadePeriodicOrbitExt_succ T a φ v i

theorem cascadePeriodicOrbit_def {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) (t : ℝ) :
    cascadePeriodicOrbit T a φ v i t =
      scalarPeriodicFilter T (a i)
        (fun s ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc s)) t :=
  congrFun (cascadePeriodicOrbitExt_succ T a φ v i) t

@[simp]
theorem cascadePredecessorSignal_periodicOrbit {n : ℕ} (T : ℝ) (a : Fin n → ℝ)
    (φ : Fin n → ℝ → ℝ) (v : ℝ → ℝ) (i : Fin n) (t : ℝ) :
    cascadePredecessorSignal v (fun s j ↦ cascadePeriodicOrbit T a φ v j s) i t =
      cascadePeriodicOrbitExt T a φ v i.castSucc t := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    simp [cascadePredecessorSignal]
  | succ m =>
    have hcast : (⟨m + 1, hk⟩ : Fin n).castSucc = (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin n).succ := by
      ext; simp
    rw [cascadePredecessorSignal_succ, hcast]
    rfl

/-- `T`-periodicity of every extended stage `cascadePeriodicOrbitExt T a φ v k` for a
`T`-periodic input `v`. -/
theorem periodic_cascadePeriodicOrbitExt {n : ℕ} {T : ℝ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    {v : ℝ → ℝ} (hv_per : Function.Periodic v T) (k : Fin (n + 1)) :
    Function.Periodic (cascadePeriodicOrbitExt T a φ v k) T := by
  induction k using Fin.induction with
  | zero => simpa using hv_per
  | succ i ih =>
    rw [cascadePeriodicOrbitExt_succ]
    exact periodic_scalarPeriodicFilter (a i) fun t ↦ by simp [ih t]

/-- `T`-periodicity of every stage `cascadePeriodicOrbit T a φ v i` for a `T`-periodic input
`v`. -/
theorem periodic_cascadePeriodicOrbit {n : ℕ} {T : ℝ} (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    {v : ℝ → ℝ} (hv_per : Function.Periodic v T) (i : Fin n) :
    Function.Periodic (cascadePeriodicOrbit T a φ v i) T :=
  periodic_cascadePeriodicOrbitExt a φ hv_per i.succ

/-- Under a constant input `v ≡ c` (`0 < T`, `∀ i, 0 < a i`), the `T`-periodic limit cycle
`cascadePeriodicOrbit` reduces identically to `cascadeEquilibrium a φ c`. -/
theorem cascadePeriodicOrbitExt_const {n : ℕ} {T : ℝ} (hT : 0 < T) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (φ : Fin n → ℝ → ℝ) (c : ℝ) (k : Fin (n + 1)) (t : ℝ) :
    cascadePeriodicOrbitExt T a φ (fun _ ↦ c) k t = cascadeEquilibriumExt a φ c k := by
  induction k using Fin.induction generalizing t with
  | zero => simp
  | succ i ih =>
    rw [cascadePeriodicOrbitExt_succ, cascadeEquilibriumExt_succ]
    have hfun : (fun s ↦ φ i (cascadePeriodicOrbitExt T a φ (fun _ ↦ c) i.castSucc s)) =
        fun _ ↦ φ i (cascadeEquilibriumExt a φ c i.castSucc) :=
      funext fun s ↦ congrArg (φ i) (ih s)
    rw [hfun, scalarPeriodicFilter_const hT (ha i)]

@[simp]
theorem cascadePeriodicOrbit_const {n : ℕ} {T : ℝ} (hT : 0 < T) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (φ : Fin n → ℝ → ℝ) (c : ℝ) (i : Fin n) (t : ℝ) :
    cascadePeriodicOrbit T a φ (fun _ ↦ c) i t = cascadeEquilibrium a φ c i :=
  cascadePeriodicOrbitExt_const hT ha φ c i.succ t

/-! ### 2. Well-posedness, boundedness, and global entrainment of the cascade -/

section WellPosedAndEntrainment

variable {n : ℕ} {a : Fin n → ℝ} {φ : Fin n → ℝ → ℝ}

private lemma continuousOn_cascadeTrajectoryExt_Ici (hφ : ∀ i, Continuous (φ i))
    {u : ℝ → ℝ} {t₀ : ℝ} (hu : ContinuousOn u (Ici t₀)) (x₀ : Fin n → ℝ) (k : Fin (n + 1)) :
    ContinuousOn (cascadeTrajectoryExt a φ u t₀ x₀ k) (Ici t₀) := by
  induction k using Fin.induction with
  | zero => simpa using hu
  | succ i ih =>
    rw [cascadeTrajectoryExt_succ]
    have hp : ContinuousOn (fun s ↦ φ i (cascadeTrajectoryExt a φ u t₀ x₀ i.castSucc s))
        (Ici t₀) := (hφ i).comp_continuousOn ih
    exact fun t ht ↦ (hasDerivWithinAt_scalarFilterIVP_Ici (a i) t₀ (x₀ i) hp ht).continuousWithinAt

/-- **Global forward existence**: for continuous `φᵢ` and `u` continuous on `[t₀, ∞)`,
`cascadeTrajectory a φ u t₀ x₀` solves the cascade on `[t₀, ∞)`. -/
theorem isCascadeSolOn_cascadeTrajectory_Ici (hφ : ∀ i, Continuous (φ i))
    {u : ℝ → ℝ} {t₀ : ℝ} (hu : ContinuousOn u (Ici t₀)) (x₀ : Fin n → ℝ) :
    IsCascadeSolOn a φ u (cascadeTrajectory a φ u t₀ x₀) (Ici t₀) := by
  intro i t ht
  rw [cascadePredecessorSignal_cascadeTrajectory]
  have hp : ContinuousOn (fun s ↦ φ i (cascadeTrajectoryExt a φ u t₀ x₀ i.castSucc s))
      (Ici t₀) :=
    (hφ i).comp_continuousOn (continuousOn_cascadeTrajectoryExt_Ici hφ hu x₀ i.castSucc)
  exact hasDerivWithinAt_scalarFilterIVP_Ici (a i) t₀ (x₀ i) hp ht

/-- **Forward uniqueness**: any cascade solution `x` on `[t₀, ∞)` agrees on `[t₀, ∞)` with
`cascadeTrajectory a φ u t₀ (x t₀)` (requiring only continuity, not Lipschitzness, of `φᵢ`). -/
theorem eqOn_cascadeTrajectory_of_isCascadeSolOn (hφ : ∀ i, Continuous (φ i))
    {u : ℝ → ℝ} {t₀ : ℝ} (hu : ContinuousOn u (Ici t₀)) {x : ℝ → Fin n → ℝ}
    (hx : IsCascadeSolOn a φ u x (Ici t₀)) :
    EqOn x (cascadeTrajectory a φ u t₀ (x t₀)) (Ici t₀) := by
  have hstage : ∀ (m : ℕ) (hm : m < n), ∀ t ∈ Ici t₀,
      x t ⟨m, hm⟩ = cascadeTrajectory a φ u t₀ (x t₀) t ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm t ht
      have hz := hx ⟨0, hm⟩
      simp only [cascadePredecessorSignal_zero _ _ hm] at hz
      have hp : ContinuousOn (fun s ↦ φ ⟨0, hm⟩ (u s)) (Ici t₀) := (hφ _).comp_continuousOn hu
      rw [eq_scalarFilterIVP_of_hasDerivWithinAt hp hz ht, cascadeTrajectory_def]
      simp
    | succ k ih =>
      intro hm t ht
      have hk : k < n := Nat.lt_of_succ_lt hm
      have hpred_eq : EqOn (fun s ↦ φ ⟨k + 1, hm⟩ (x s ⟨k, hk⟩))
          (fun s ↦ φ ⟨k + 1, hm⟩
            (cascadeTrajectoryExt a φ u t₀ (x t₀) (⟨k + 1, hm⟩ : Fin n).castSucc s))
          (Ici t₀) := by
        intro s hs
        dsimp only
        have hcast : (⟨k + 1, hm⟩ : Fin n).castSucc = (⟨k, hk⟩ : Fin n).succ := by ext; simp
        rw [hcast, ih hk s hs]; rfl
      have hp : ContinuousOn (fun s ↦ φ ⟨k + 1, hm⟩ (x s ⟨k, hk⟩)) (Ici t₀) :=
        ((hφ _).comp_continuousOn
          (continuousOn_cascadeTrajectoryExt_Ici hφ hu (x t₀) _)).congr hpred_eq
      have hz := hx ⟨k + 1, hm⟩
      simp only [cascadePredecessorSignal_succ _ _ hm] at hz
      rw [eq_scalarFilterIVP_of_hasDerivWithinAt hp hz ht, cascadeTrajectory_def]
      rw [scalarFilterIVP_def, scalarFilterIVP_def]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hs_eq : φ ⟨k + 1, hm⟩ (x s ⟨k, hk⟩) =
          φ ⟨k + 1, hm⟩
            (cascadeTrajectoryExt a φ u t₀ (x t₀) (⟨k + 1, hm⟩ : Fin n).castSucc s) :=
        hpred_eq hs.1
      rw [hs_eq]
  intro t ht
  ext ⟨m, hm⟩
  exact hstage m hm t ht

/-- Continuity of `cascadePeriodicOrbitExt T a φ v k` under `0 < T`, `aᵢ > 0`, continuous
`φᵢ`, and continuous `T`-periodic `v`. -/
theorem continuous_cascadePeriodicOrbitExt {T : ℝ} (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ} (hv_cont : Continuous v)
    (hv_per : Function.Periodic v T) (k : Fin (n + 1)) :
    Continuous (cascadePeriodicOrbitExt T a φ v k) := by
  induction k using Fin.induction with
  | zero => simpa using hv_cont
  | succ i ih =>
    rw [cascadePeriodicOrbitExt_succ]
    exact continuous_scalarPeriodicFilter hT (ha i) ((hφ i).comp ih)
      (fun t ↦ congrArg (φ i) (periodic_cascadePeriodicOrbitExt a φ hv_per i.castSucc t))

/-- Continuity of `cascadePeriodicOrbit T a φ v i`. -/
theorem continuous_cascadePeriodicOrbit {T : ℝ} (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ} (hv_cont : Continuous v)
    (hv_per : Function.Periodic v T) (i : Fin n) :
    Continuous (cascadePeriodicOrbit T a φ v i) :=
  continuous_cascadePeriodicOrbitExt hT ha hφ hv_cont hv_per i.succ

/-- `cascadePeriodicOrbit T a φ v` is a global classical solution of the cascade. -/
theorem isCascadeSol_cascadePeriodicOrbit {T : ℝ} (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ} (hv_cont : Continuous v)
    (hv_per : Function.Periodic v T) :
    IsCascadeSol a φ v (fun t i ↦ cascadePeriodicOrbit T a φ v i t) := by
  intro i t
  rw [cascadePredecessorSignal_periodicOrbit]
  have hp_cont : Continuous (fun s ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc s)) :=
    (hφ i).comp (continuous_cascadePeriodicOrbitExt hT ha hφ hv_cont hv_per i.castSucc)
  have hp_per : Function.Periodic (fun s ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc s)) T :=
    fun s ↦ congrArg (φ i) (periodic_cascadePeriodicOrbitExt a φ hv_per i.castSucc s)
  exact hasDerivAt_scalarPeriodicFilter hT (ha i) hp_cont hp_per t

/-- **Uniqueness of the `T`-periodic limit cycle**: any `T`-periodic global solution `x` of the
cascade coincides with `cascadePeriodicOrbit T a φ v`. -/
theorem eq_cascadePeriodicOrbit_of_periodic_isCascadeSol {T : ℝ} (hT : 0 < T)
    (ha : ∀ i, 0 < a i) (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) {x : ℝ → Fin n → ℝ}
    (hx_per : Function.Periodic x T) (hx_sol : IsCascadeSol a φ v x) :
    x = fun t i ↦ cascadePeriodicOrbit T a φ v i t := by
  have hstage : ∀ (m : ℕ) (hm : m < n),
      (fun t ↦ x t ⟨m, hm⟩) = cascadePeriodicOrbit T a φ v ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hz := hx_sol ⟨0, hm⟩
      simp only [cascadePredecessorSignal_zero _ _ hm] at hz
      have hp_cont : Continuous (fun s ↦ φ ⟨0, hm⟩ (v s)) := (hφ _).comp hv_cont
      have hp_per : Function.Periodic (fun s ↦ φ ⟨0, hm⟩ (v s)) T :=
        fun s ↦ congrArg (φ ⟨0, hm⟩) (hv_per s)
      have h := eq_scalarPeriodicFilter_of_periodic_hasDerivAt hT (ha _) hp_cont hp_per
        (fun s ↦ congrFun (hx_per s) ⟨0, hm⟩) hz
      rw [h, cascadePeriodicOrbit_eq]
      simp
    | succ k ih =>
      intro hm
      have hk : k < n := Nat.lt_of_succ_lt hm
      have hcast : (⟨k + 1, hm⟩ : Fin n).castSucc = (⟨k, hk⟩ : Fin n).succ := by ext; simp
      have hz := hx_sol ⟨k + 1, hm⟩
      simp only [cascadePredecessorSignal_succ _ _ hm] at hz
      have hprev : (fun s ↦ x s ⟨k, hk⟩) =
          cascadePeriodicOrbitExt T a φ v (⟨k + 1, hm⟩ : Fin n).castSucc := by
        rw [hcast]; exact ih hk
      simp_rw [congrFun hprev] at hz
      have hp_cont : Continuous (fun s ↦ φ ⟨k + 1, hm⟩
          (cascadePeriodicOrbitExt T a φ v (⟨k + 1, hm⟩ : Fin n).castSucc s)) :=
        (hφ _).comp (continuous_cascadePeriodicOrbitExt hT ha hφ hv_cont hv_per _)
      have hp_per : Function.Periodic (fun s ↦ φ ⟨k + 1, hm⟩
          (cascadePeriodicOrbitExt T a φ v (⟨k + 1, hm⟩ : Fin n).castSucc s)) T :=
        fun s ↦ congrArg (φ _) (periodic_cascadePeriodicOrbitExt a φ hv_per _ s)
      exact eq_scalarPeriodicFilter_of_periodic_hasDerivAt hT (ha _) hp_cont hp_per
        (fun s ↦ congrFun (hx_per s) ⟨k + 1, hm⟩) hz
  ext t ⟨m, hm⟩
  exact congrFun (hstage m hm) t

private lemma exists_abs_le_of_continuous_periodic {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ M ≥ 0, ∀ t : ℝ, |f t| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T) hf_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  let r : ℝ := Int.fract (t / T) * T
  have hr : r ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT)
  have heq : f t = f r := by
    conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne']
    exact hf_per.zsmul ⌊t / T⌋ r
  rw [heq, ← Real.norm_eq_abs]
  exact (hC r hr).trans (le_max_left _ _)

/-- **Forward boundedness**: under `0 < T`, `aᵢ > 0`, continuous `φᵢ`, and continuous `T`-periodic
`v`, every forward solution `x` on `[t₀, ∞)` is uniformly bounded on `[t₀, ∞)`. -/
theorem isBounded_cascadeSolOn_Ici {T t₀ : ℝ} (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ} (hv_cont : Continuous v)
    (hv_per : Function.Periodic v T) {x : ℝ → Fin n → ℝ}
    (hx : IsCascadeSolOn a φ v x (Ici t₀)) :
    Bornology.IsBounded (x '' Ici t₀) := by
  have heq := eqOn_cascadeTrajectory_of_isCascadeSolOn hφ hv_cont.continuousOn hx
  have hbdd_ext : ∀ k : Fin (n + 1), ∃ M ≥ 0, ∀ t ∈ Ici t₀,
      |cascadeTrajectoryExt a φ v t₀ (x t₀) k t| ≤ M := by
    intro k
    induction k using Fin.induction with
    | zero =>
      obtain ⟨M, hM, hb⟩ := exists_abs_le_of_continuous_periodic hT hv_cont hv_per
      exact ⟨M, hM, fun t _ ↦ by simpa using hb t⟩
    | succ i ih =>
      obtain ⟨M₀, hM₀, hb₀⟩ := ih
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-M₀) M₀) (hφ i).continuousOn
      set C' : ℝ := max C 0
      have hai : 0 < a i := ha i
      have hC'_nn : 0 ≤ C' := le_max_right _ _
      refine ⟨|x t₀ i| + C' / a i, by positivity, fun t ht ↦ ?_⟩
      rw [cascadeTrajectoryExt_succ]
      refine abs_scalarFilterIVP_le hai hC'_nn (fun s hs ↦ ?_) ht
      have hmem : cascadeTrajectoryExt a φ v t₀ (x t₀) i.castSucc s ∈ Icc (-M₀) M₀ :=
        abs_le.mp (hb₀ s hs)
      exact (Real.norm_eq_abs _ ▸ hC _ hmem).trans (le_max_left _ _)
  rw [isBounded_iff_forall_norm_le]
  choose M hM_nn hM using fun i : Fin n ↦ hbdd_ext i.succ
  set B : ℝ := ∑ i : Fin n, M i
  refine ⟨B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [heq ht, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ hM_nn i)]
  intro i
  rw [Real.norm_eq_abs, cascadeTrajectory]
  exact (hM i t ht).trans (Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ i))

/-- **Global entrainment of the cascade**: for every continuous `T`-periodic input `v` (`0 < T`,
`aᵢ > 0`, `φᵢ` continuous) and every forward solution `x` on `[t₀, ∞)` from any initial state,
`x(t) - γ^v(t) → 0` as `t → ∞`. -/
theorem tendsto_sub_cascadePeriodicOrbit_nhds_zero {T t₀ : ℝ} (hT : 0 < T)
    (ha : ∀ i, 0 < a i) (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) {x : ℝ → Fin n → ℝ}
    (hx : IsCascadeSolOn a φ v x (Ici t₀)) :
    Tendsto (fun t ↦ x t - fun i ↦ cascadePeriodicOrbit T a φ v i t) atTop (𝓝 0) := by
  have hγ_sol := (isCascadeSol_cascadePeriodicOrbit hT ha hφ hv_cont hv_per).on (Ici t₀)
  have hx_cont : ∀ i : Fin n, ContinuousOn (fun s ↦ x s i) (Ici t₀) :=
    fun i s hs ↦ (hx i s hs).continuousWithinAt
  have hstage : ∀ (m : ℕ) (hm : m < n),
      Tendsto (fun t ↦ x t ⟨m, hm⟩ - cascadePeriodicOrbit T a φ v ⟨m, hm⟩ t) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero =>
      intro hm
      let i₀ : Fin n := ⟨0, hm⟩
      have hdiff : ∀ t ∈ Ici t₀, HasDerivWithinAt
          (fun s ↦ x s i₀ - cascadePeriodicOrbit T a φ v i₀ s)
          (-a i₀ * (x t i₀ - cascadePeriodicOrbit T a φ v i₀ t) + 0) (Ici t₀) t := by
        intro t ht
        have h1 := hx i₀ t ht
        have h2 := hγ_sol i₀ t ht
        simp only [i₀, cascadePredecessorSignal_zero _ _ hm] at h1 h2
        exact (h1.sub h2).congr_deriv (by ring)
      exact tendsto_zero_of_hasDerivWithinAt_neg_mul_add (ha i₀) continuousOn_const hdiff
        tendsto_const_nhds
    | succ k ih =>
      intro hm
      have hk : k < n := Nat.lt_of_succ_lt hm
      let ik : Fin n := ⟨k, hk⟩
      let isucc : Fin n := ⟨k + 1, hm⟩
      let q : ℝ → ℝ := fun s ↦
        φ isucc (x s ik) - φ isucc (cascadePeriodicOrbit T a φ v ik s)
      have hγ_ik_cont := continuous_cascadePeriodicOrbit hT ha hφ hv_cont hv_per ik
      have hq_cont : ContinuousOn q (Ici t₀) :=
        ((hφ isucc).comp_continuousOn (hx_cont ik)).sub ((hφ isucc).comp hγ_ik_cont).continuousOn
      obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous_periodic hT
        hγ_ik_cont (periodic_cascadePeriodicOrbit a φ hv_per ik)
      have huc : UniformContinuousOn (φ isucc) (Icc (-(M + 1)) (M + 1)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hφ isucc).continuousOn
      have hq_lim : Tendsto q atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
        obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (ih hk) (min (δ / 2) 1)
          (lt_min (half_pos hδ) zero_lt_one)
        refine ⟨T₁, fun t ht ↦ ?_⟩
        have hdist := hT₁ t ht
        rw [Real.dist_eq, sub_zero] at hdist
        have hγ_mem : cascadePeriodicOrbit T a φ v ik t ∈ Icc (-(M + 1)) (M + 1) := by
          have := abs_le.mp (hM t)
          exact ⟨by linarith, by linarith⟩
        have hx_mem : x t ik ∈ Icc (-(M + 1)) (M + 1) := by
          have := abs_le.mp (hM t)
          have := abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))
          exact ⟨by linarith, by linarith⟩
        have hlt_δ : dist (x t ik) (cascadePeriodicOrbit T a φ v ik t) < δ := by
          rw [Real.dist_eq]
          exact lt_of_lt_of_le hdist ((min_le_left _ _).trans (half_le_self hδ.le))
        simpa only [q, Real.dist_eq, sub_zero] using
          huc_δ (x t ik) hx_mem (cascadePeriodicOrbit T a φ v ik t) hγ_mem hlt_δ
      have hdiff : ∀ t ∈ Ici t₀, HasDerivWithinAt
          (fun s ↦ x s isucc - cascadePeriodicOrbit T a φ v isucc s)
          (-a isucc * (x t isucc - cascadePeriodicOrbit T a φ v isucc t) + q t) (Ici t₀) t := by
        intro t ht
        have h1 := hx isucc t ht
        have h2 := hγ_sol isucc t ht
        simp only [isucc, cascadePredecessorSignal_succ _ _ hm] at h1 h2
        exact (h1.sub h2).congr_deriv (by dsimp [q]; ring)
      exact tendsto_zero_of_hasDerivWithinAt_neg_mul_add (ha isucc) hq_cont hdiff hq_lim
  rw [tendsto_pi_nhds]
  intro ⟨m, hm⟩
  exact hstage m hm

/-- **Convergence to constant-control equilibrium**: under constant control `u ≡ c` (`aᵢ > 0`,
`φᵢ` continuous), every forward solution `x` on `[t₀, ∞)` converges to
`cascadeEquilibrium a φ c` as `t → ∞`. -/
theorem tendsto_cascadeSolOn_cascadeEquilibrium {t₀ : ℝ} (ha : ∀ i, 0 < a i)
    (hφ : ∀ i, Continuous (φ i)) (c : ℝ) {x : ℝ → Fin n → ℝ}
    (hx : IsCascadeSolOn a φ (fun _ ↦ c) x (Ici t₀)) :
    Tendsto x atTop (𝓝 (cascadeEquilibrium a φ c)) := by
  have hlim := tendsto_sub_cascadePeriodicOrbit_nhds_zero (T := 1) zero_lt_one ha hφ
    continuous_const (fun _ ↦ rfl) hx
  simp only [cascadePeriodicOrbit_const zero_lt_one ha φ c] at hlim
  have heq : x = fun t ↦ (x t - cascadeEquilibrium a φ c) + cascadeEquilibrium a φ c := by
    ext t i; simp
  rw [heq]
  simpa only [zero_add] using hlim.add tendsto_const_nhds

end WellPosedAndEntrainment

/-! ### 3. Gain of entrainment, Jensen gaps, secant gains, and Theorem 2 -/

/-- Mean state displacement `Δᵢ(v) = ⟨γᵢ^v⟩_T - eᵢ^{⟨v⟩_T}` at stage `i : Fin n`. -/
noncomputable def cascadeDisplacement {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) : ℝ :=
  periodicAverage T (cascadePeriodicOrbit T a φ v i) -
    cascadeEquilibrium a φ (periodicAverage T v) i

/-- Local Jensen gap `Jᵢ(v) = ⟨φᵢ(γᵢ₋₁^v)⟩_T - φᵢ(⟨γᵢ₋₁^v⟩_T)` generated at stage `i : Fin n`
(with `γ₀^v = v`). -/
noncomputable def cascadeJensenGap {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) : ℝ :=
  periodicAverage T (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)) -
    φ i (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc))

/-- Extended incremental secant gain `Lᵢ(v)` at stage `i : Fin n`, defined via
`dslope (φ i) (eᵢ₋₁^{⟨v⟩}) (⟨γᵢ₋₁^v⟩)`: equals `(φᵢ(⟨γᵢ₋₁^v⟩) - φᵢ(eᵢ₋₁^{⟨v⟩})) / Δᵢ₋₁(v)` when
`Δᵢ₋₁(v) ≠ 0`, `φᵢ'(eᵢ₋₁^{⟨v⟩})` when `Δᵢ₋₁(v) = 0` and `φᵢ` is differentiable at `eᵢ₋₁^{⟨v⟩}`
(the continuous extension of the secant ratio), and `0` otherwise. -/
noncomputable def cascadeSecantGain {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) : ℝ :=
  dslope (φ i) (cascadeEquilibriumExt a φ (periodicAverage T v) i.castSucc)
    (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc))

/-- Downstream propagation weight `Wₖ(v) = aₖ⁻¹ * ∏_{j > k} aⱼ⁻¹ * Lⱼ(v)` for stage `k : Fin n`. -/
noncomputable def cascadeWeight {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (k : Fin n) : ℝ :=
  (a k)⁻¹ * ∏ j ∈ Finset.Ioi k, (a j)⁻¹ * cascadeSecantGain T a φ v j

/-- Local average Bregman divergence `Bᵢ(v) = ⟨D_{φᵢ}(γᵢ₋₁^v, ⟨γᵢ₋₁^v⟩_T)⟩_T` at stage `i`. -/
noncomputable def cascadeBregmanTerm {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) : ℝ :=
  periodicAverage T (fun t ↦
    bregmanDivergence (φ i) (cascadePeriodicOrbitExt T a φ v i.castSucc t)
      (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc)))

/-- **Gain of Entrainment** `GOE(v) = ⟨γₙ^v⟩_T - eₙ^{⟨v⟩_T}` at the terminal output stage `xₙ`
of a nonempty `n`-stage feedforward cascade (`[NeZero n]`). -/
noncomputable def cascadeGOE {n : ℕ} [NeZero n] (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) : ℝ :=
  cascadeDisplacement T a φ v ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩

theorem cascadeDisplacement_def {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) :
    cascadeDisplacement T a φ v i =
      periodicAverage T (cascadePeriodicOrbit T a φ v i) -
        cascadeEquilibrium a φ (periodicAverage T v) i := rfl

theorem cascadeJensenGap_def {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) :
    cascadeJensenGap T a φ v i =
      periodicAverage T (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)) -
        φ i (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc)) := rfl

theorem cascadeSecantGain_def {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) :
    cascadeSecantGain T a φ v i =
      dslope (φ i) (cascadeEquilibriumExt a φ (periodicAverage T v) i.castSucc)
        (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc)) := rfl

theorem cascadeWeight_def {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (k : Fin n) :
    cascadeWeight T a φ v k =
      (a k)⁻¹ * ∏ j ∈ Finset.Ioi k, (a j)⁻¹ * cascadeSecantGain T a φ v j := rfl

theorem cascadeBregmanTerm_def {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) :
    cascadeBregmanTerm T a φ v i =
      periodicAverage T (fun t ↦
        bregmanDivergence (φ i) (cascadePeriodicOrbitExt T a φ v i.castSucc t)
          (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc))) := rfl

theorem cascadeGOE_def {n : ℕ} [NeZero n] (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) :
    cascadeGOE T a φ v =
      periodicAverage T
        (cascadePeriodicOrbit T a φ v ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
      cascadeEquilibrium a φ (periodicAverage T v)
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := rfl

/-- Exact secant identity `φᵢ(⟨γᵢ₋₁^v⟩) - φᵢ(eᵢ₋₁^{⟨v⟩}) = Lᵢ(v) * Δᵢ₋₁(v)` unconditionally
(including when `Δᵢ₋₁(v) = 0`). -/
theorem sub_apply_eq_cascadeSecantGain_mul {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) (i : Fin n) :
    φ i (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc)) -
        φ i (cascadeEquilibriumExt a φ (periodicAverage T v) i.castSucc) =
      cascadeSecantGain T a φ v i *
        (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc) -
          cascadeEquilibriumExt a φ (periodicAverage T v) i.castSucc) := by
  have h := sub_smul_dslope (φ i)
    (cascadeEquilibriumExt a φ (periodicAverage T v) i.castSucc)
    (periodicAverage T (cascadePeriodicOrbitExt T a φ v i.castSucc))
  rw [smul_eq_mul, mul_comm] at h
  exact h.symm

/-- For internal stage `i = k + 1`, when `Δₖ(v) ≠ 0`, `cascadeSecantGain` equals the explicit
secant quotient `(φᵢ(⟨γₖ^v⟩) - φᵢ(eₖ^{⟨v⟩})) / Δₖ(v)`. -/
theorem cascadeSecantGain_succ_of_ne {n : ℕ} (T : ℝ) (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (v : ℝ → ℝ) {k : ℕ} (hk : k + 1 < n)
    (hne : cascadeDisplacement T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ 0) :
    cascadeSecantGain T a φ v ⟨k + 1, hk⟩ =
      (φ ⟨k + 1, hk⟩ (periodicAverage T (cascadePeriodicOrbit T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩)) -
        φ ⟨k + 1, hk⟩ (cascadeEquilibrium a φ (periodicAverage T v) ⟨k, Nat.lt_of_succ_lt hk⟩)) /
      cascadeDisplacement T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have hcast : (⟨k + 1, hk⟩ : Fin n).castSucc = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).succ := by
    ext; simp
  rw [cascadeSecantGain_def, hcast]
  change dslope (φ ⟨k + 1, hk⟩)
      (cascadeEquilibrium a φ (periodicAverage T v) ⟨k, Nat.lt_of_succ_lt hk⟩)
      (periodicAverage T (cascadePeriodicOrbit T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩)) = _
  rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
  rfl

/-- Stagewise displacement recursion on orbit-continuous nonlinearities:
- Stage `0`: `Δ₀(v) = a₀⁻¹ * J₀(v)`.
- Stage `k + 1`: `Δ_{k+1}(v) = a_{k+1}⁻¹ * (J_{k+1}(v) + L_{k+1}(v) * Δₖ(v))`. -/
theorem cascadeDisplacement_zero_of_continuous {n : ℕ} {T : ℝ} (hT : 0 < T) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} {v : ℝ → ℝ} (h0 : 0 < n)
    (hp0 : Continuous (fun t ↦ φ ⟨0, h0⟩ (v t))) (hv_per : Function.Periodic v T) :
    cascadeDisplacement T a φ v ⟨0, h0⟩ =
      (a ⟨0, h0⟩)⁻¹ * cascadeJensenGap T a φ v ⟨0, h0⟩ := by
  let i₀ : Fin n := ⟨0, h0⟩
  have hp0_per : Function.Periodic (fun t ↦ φ i₀ (v t)) T := fun t ↦ congrArg (φ i₀) (hv_per t)
  have havg := periodicAverage_scalarPeriodicFilter hT (ha i₀) hp0 hp0_per
  rw [cascadeDisplacement_def, cascadePeriodicOrbit_eq, cascadeEquilibrium_zero _ _ h0,
    cascadeJensenGap_def]
  have h0_cast : (⟨0, h0⟩ : Fin n).castSucc = 0 := by ext; simp
  rw [h0_cast, cascadePeriodicOrbitExt_zero]
  dsimp only [i₀] at havg
  rw [havg]
  ring

/-- Stagewise displacement recursion for internal stages `k + 1 < n`. -/
theorem cascadeDisplacement_succ_of_continuous {n : ℕ} {T : ℝ} (hT : 0 < T) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} {v : ℝ → ℝ} {k : ℕ} (hk : k + 1 < n)
    (hp : Continuous (fun t ↦ φ ⟨k + 1, hk⟩
      (cascadePeriodicOrbit T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩ t)))
    (hv_per : Function.Periodic v T) :
    cascadeDisplacement T a φ v ⟨k + 1, hk⟩ =
      (a ⟨k + 1, hk⟩)⁻¹ * (cascadeJensenGap T a φ v ⟨k + 1, hk⟩ +
        cascadeSecantGain T a φ v ⟨k + 1, hk⟩ *
          cascadeDisplacement T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  let ik : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let isucc : Fin n := ⟨k + 1, hk⟩
  have hcast : isucc.castSucc = ik.succ := by ext; simp [isucc, ik]
  have hp_per : Function.Periodic (fun t ↦ φ isucc (cascadePeriodicOrbit T a φ v ik t)) T :=
    fun t ↦ congrArg (φ isucc) (periodic_cascadePeriodicOrbit a φ hv_per ik t)
  have havg := periodicAverage_scalarPeriodicFilter hT (ha isucc) hp hp_per
  have hsec := sub_apply_eq_cascadeSecantGain_mul T a φ v isucc
  rw [hcast] at hsec
  change φ isucc (periodicAverage T (cascadePeriodicOrbit T a φ v ik)) -
      φ isucc (cascadeEquilibrium a φ (periodicAverage T v) ik) =
    cascadeSecantGain T a φ v isucc * cascadeDisplacement T a φ v ik at hsec
  rw [cascadeDisplacement_def, cascadePeriodicOrbit_eq, cascadeEquilibrium_succ _ _ hk,
    cascadeJensenGap_def]
  change periodicAverage T (scalarPeriodicFilter T (a isucc)
      (fun s ↦ φ isucc (cascadePeriodicOrbitExt T a φ v isucc.castSucc s))) -
    (a isucc)⁻¹ * φ isucc (cascadeEquilibrium a φ (periodicAverage T v) ik) =
    (a isucc)⁻¹ * ((periodicAverage T
      (fun t ↦ φ isucc (cascadePeriodicOrbitExt T a φ v isucc.castSucc t)) -
      φ isucc (periodicAverage T (cascadePeriodicOrbitExt T a φ v isucc.castSucc))) +
      cascadeSecantGain T a φ v isucc * cascadeDisplacement T a φ v ik)
  rw [hcast]
  dsimp only [isucc, ik] at havg ⊢
  change periodicAverage T (scalarPeriodicFilter T (a ⟨k + 1, hk⟩)
      (fun s ↦ φ ⟨k + 1, hk⟩ (cascadePeriodicOrbit T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩ s))) -
    (a ⟨k + 1, hk⟩)⁻¹ * φ ⟨k + 1, hk⟩
      (cascadeEquilibrium a φ (periodicAverage T v) ⟨k, Nat.lt_of_succ_lt hk⟩) =
    (a ⟨k + 1, hk⟩)⁻¹ * ((periodicAverage T
      (fun t ↦ φ ⟨k + 1, hk⟩ (cascadePeriodicOrbit T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩ t)) -
      φ ⟨k + 1, hk⟩ (periodicAverage T (cascadePeriodicOrbit T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩))) +
      cascadeSecantGain T a φ v ⟨k + 1, hk⟩ *
        cascadeDisplacement T a φ v ⟨k, Nat.lt_of_succ_lt hk⟩)
  rw [havg, ← hsec]
  ring

/-- **Stagewise exact decomposition on orbit-continuous domains**: if `t ↦ φᵢ(γᵢ₋₁^v(t))` is
continuous for every stage `i : Fin n`, then for every stage `m : Fin n`,
`Δₘ(v) = ∑ k ∈ Iic m, (aₖ⁻¹ * ∏ j ∈ Ioc k m, aⱼ⁻¹ * Lⱼ(v)) * Jₖ(v)`. -/
theorem cascadeDisplacement_eq_sum_weight_mul_jensenGap_of_continuous {n : ℕ} {T : ℝ}
    (hT : 0 < T) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} {v : ℝ → ℝ}
    (hv_per : Function.Periodic v T)
    (hcont : ∀ i : Fin n, Continuous (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)))
    (m : Fin n) :
    cascadeDisplacement T a φ v m =
      ∑ k ∈ Finset.Iic m,
        ((a k)⁻¹ * ∏ j ∈ Finset.Ioc k m, (a j)⁻¹ * cascadeSecantGain T a φ v j) *
          cascadeJensenGap T a φ v k := by
  rcases m with ⟨m, hm⟩
  induction m with
  | zero =>
    have hIic : Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by
      ext j; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
    rw [hIic, Finset.sum_singleton, Finset.Ioc_self, Finset.prod_empty, mul_one]
    have h0_cast : (⟨0, hm⟩ : Fin n).castSucc = 0 := by ext; simp
    exact cascadeDisplacement_zero_of_continuous hT ha hm
      (by simpa [h0_cast] using hcont ⟨0, hm⟩) hv_per
  | succ r ih =>
    have hr : r < n := Nat.lt_of_succ_lt hm
    let ir : Fin n := ⟨r, hr⟩
    let isucc : Fin n := ⟨r + 1, hm⟩
    have hcast : isucc.castSucc = ir.succ := by ext; simp [isucc, ir]
    have hp : Continuous (fun t ↦ φ isucc (cascadePeriodicOrbit T a φ v ir t)) := by
      simpa only [cascadePeriodicOrbit, ← hcast] using hcont isucc
    rw [cascadeDisplacement_succ_of_continuous hT ha hm hp hv_per, ih hr]
    have hsplit_Iic : Finset.Iic isucc = insert isucc (Finset.Iic ir) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, isucc, ir]
      omega
    have hnot_mem : isucc ∉ Finset.Iic ir := by
      simp [Finset.mem_Iic, Fin.le_iff_val_le_val, isucc, ir]
    rw [hsplit_Iic, Finset.sum_insert hnot_mem, Finset.Ioc_self, Finset.prod_empty, mul_one,
      mul_add, ← mul_assoc, Finset.mul_sum]
    refine congrArg ((a isucc)⁻¹ * cascadeJensenGap T a φ v isucc + ·) ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ ir := Finset.mem_Iic.mp hk
    have hsplit_Ioc : Finset.Ioc k isucc = insert isucc (Finset.Ioc k ir) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert, Fin.lt_def, Fin.le_iff_val_le_val,
        Fin.ext_iff, isucc, ir]
      have hkr : (k : ℕ) ≤ r := Fin.le_iff_val_le_val.mp hk_le
      omega
    have hnot_ioc : isucc ∉ Finset.Ioc k ir := by
      simp [Finset.mem_Ioc, Fin.le_iff_val_le_val, isucc, ir]
    rw [hsplit_Ioc, Finset.prod_insert hnot_ioc]
    dsimp only [isucc]
    ring

/-- **Exact GOE decomposition on forward-invariant domains**: if `v` takes values in `I ⊆ ℝ`,
`φᵢ` is continuous on `I`, and `x ∈ I → aᵢ⁻¹ * φᵢ(x) ∈ I` (with `I` convex), then every stage of
`γ^v` stays in `I` and `GOE(v) = ∑ k, Wₖ(v) * Jₖ(v)`. -/
theorem cascadePeriodicOrbitExt_mem_of_invariant {n : ℕ} {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hφ_cont : ∀ i, ContinuousOn (φ i) I)
    (hinv : ∀ i x, x ∈ I → (a i)⁻¹ * φ i x ∈ I) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) (hv_mem : ∀ t, v t ∈ I)
    (k : Fin (n + 1)) :
    Continuous (cascadePeriodicOrbitExt T a φ v k) ∧
      ∀ t, cascadePeriodicOrbitExt T a φ v k t ∈ I := by
  induction k using Fin.induction with
  | zero => exact ⟨hv_cont, hv_mem⟩
  | succ i ih =>
    obtain ⟨hprev_c, hprev_m⟩ := ih
    rw [cascadePeriodicOrbitExt_succ]
    have hp_cont : Continuous (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)) :=
      (hφ_cont i).comp_continuous hprev_c hprev_m
    have hp_per : Function.Periodic
        (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)) T :=
      fun t ↦ congrArg (φ i) (periodic_cascadePeriodicOrbitExt a φ hv_per i.castSucc t)
    refine ⟨continuous_scalarPeriodicFilter hT (ha i) hp_cont hp_per, fun t ↦ ?_⟩
    obtain ⟨t₁, _, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr hT.le⟩ hp_cont.continuousOn
    obtain ⟨t₂, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr hT.le⟩ hp_cont.continuousOn
    have hall : ∀ s, φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t₁) ≤
        φ i (cascadePeriodicOrbitExt T a φ v i.castSucc s) ∧
        φ i (cascadePeriodicOrbitExt T a φ v i.castSucc s) ≤
          φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t₂) := by
      intro s
      let r : ℝ := Int.fract (s / T) * T
      have hr : r ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T s hT)
      have heq : φ i (cascadePeriodicOrbitExt T a φ v i.castSucc s) =
          φ i (cascadePeriodicOrbitExt T a φ v i.castSucc r) := by
        conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T s hT.ne']
        exact hp_per.zsmul ⌊s / T⌋ r
      rw [heq]
      exact ⟨hmin hr, hmax hr⟩
    have hlow := le_scalarPeriodicFilter_of_forall_le hT (ha i) hp_cont (fun s ↦ (hall s).1) t
    have hhigh := scalarPeriodicFilter_le_of_forall_le hT (ha i) hp_cont (fun s ↦ (hall s).2) t
    rw [div_eq_inv_mul] at hlow hhigh
    exact hI_conv.ordConnected.out (hinv i _ (hprev_m t₁)) (hinv i _ (hprev_m t₂)) ⟨hlow, hhigh⟩

/-- **Exact GOE decomposition on forward-invariant convex domains**. -/
theorem cascadeGOE_eq_sum_weight_mul_jensenGap_of_continuousOn {n : ℕ} [NeZero n] {T : ℝ}
    (hT : 0 < T) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hφ_cont : ∀ i, ContinuousOn (φ i) I)
    (hinv : ∀ i x, x ∈ I → (a i)⁻¹ * φ i x ∈ I) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) (hv_mem : ∀ t, v t ∈ I) :
    cascadeGOE T a φ v =
      ∑ k : Fin n, cascadeWeight T a φ v k * cascadeJensenGap T a φ v k := by
  have horb := cascadePeriodicOrbitExt_mem_of_invariant hT ha hI_conv hφ_cont hinv
    hv_cont hv_per hv_mem
  have hcont : ∀ i : Fin n, Continuous
      (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)) :=
    fun i ↦ (hφ_cont i).comp_continuous (horb i.castSucc).1 (horb i.castSucc).2
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hdisp := cascadeDisplacement_eq_sum_weight_mul_jensenGap_of_continuous hT ha hv_per
    hcont last
  have hIic : Finset.Iic last = Finset.univ := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val, last]
    omega
  rw [cascadeGOE, hdisp, hIic]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hIoc : Finset.Ioc k last = Finset.Ioi k := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_Ioi, Fin.le_iff_val_le_val, last]
    omega
  rw [hIoc, cascadeWeight_def]

/-- **Exact formula for the Gain of Entrainment of a nonlinear cascade**: for every continuous
`T`-periodic input `v` (`0 < T`, `aᵢ > 0`, `φᵢ : ℝ → ℝ` continuous),
`GOE(v) = ∑ k, Wₖ(v) * Jₖ(v)`. -/
theorem cascadeGOE_eq_sum_weight_mul_jensenGap {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i))
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T) :
    cascadeGOE T a φ v =
      ∑ k : Fin n, cascadeWeight T a φ v k * cascadeJensenGap T a φ v k :=
  cascadeGOE_eq_sum_weight_mul_jensenGap_of_continuousOn hT ha convex_univ
    (fun i ↦ (hφ i).continuousOn) (fun _ _ _ ↦ mem_univ _) hv_cont hv_per (fun _ ↦ mem_univ _)

/-! ### 4. Affine stages, sign corollaries, strictness, and Bregman decomposition -/

/-- If `φₖ(x) = α * x + β` is affine, then the local Jensen gap `Jₖ(v)` vanishes (`0 < T`, with
the stage argument continuous on `[0, T]`). -/
theorem cascadeJensenGap_eq_zero_of_affine {n : ℕ} {T : ℝ} (hT : 0 < T) (a : Fin n → ℝ)
    (φ : Fin n → ℝ → ℝ) (v : ℝ → ℝ) (k : Fin n) {α β : ℝ} (haff : ∀ x, φ k x = α * x + β)
    (hu_cont : ContinuousOn (cascadePeriodicOrbitExt T a φ v k.castSucc) (Icc 0 T)) :
    cascadeJensenGap T a φ v k = 0 := by
  set u := cascadePeriodicOrbitExt T a φ v k.castSucc
  have hu_int : IntervalIntegrable u volume 0 T := hu_cont.intervalIntegrable_of_Icc hT.le
  rw [cascadeJensenGap_def]
  have hfun : (fun t ↦ φ k (u t)) = fun t ↦ α * u t + β := funext fun t ↦ haff (u t)
  rw [hfun, haff (periodicAverage T u),
    periodicAverage_add (f := fun t ↦ α * u t) (g := fun _ ↦ β) (hu_int.const_mul α)
      intervalIntegrable_const,
    periodicAverage_const_mul, periodicAverage_const hT.ne']
  ring

/-- Nonnegativity of `Jₖ(v)` when `φₖ` is convex on `ℝ`. -/
theorem cascadeJensenGap_nonneg_of_convexOn {n : ℕ} {T : ℝ} (hT : 0 < T) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) {k : Fin n}
    (hconv : ConvexOn ℝ univ (φ k)) :
    0 ≤ cascadeJensenGap T a φ v k := by
  have hu := continuous_cascadePeriodicOrbitExt hT ha hφ hv_cont hv_per k.castSucc
  rw [cascadeJensenGap_def, sub_nonneg]
  exact map_periodicAverage_le_of_convexOn hT hconv hu.continuousOn (fun _ _ ↦ mem_univ _)
    (((hφ k).comp hu).intervalIntegrable 0 T)

/-- Nonpositivity of `Jₖ(v)` when `φₖ` is concave on `ℝ`. -/
theorem cascadeJensenGap_nonpos_of_concaveOn {n : ℕ} {T : ℝ} (hT : 0 < T) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) {k : Fin n}
    (hconc : ConcaveOn ℝ univ (φ k)) :
    cascadeJensenGap T a φ v k ≤ 0 := by
  have hu := continuous_cascadePeriodicOrbitExt hT ha hφ hv_cont hv_per k.castSucc
  rw [cascadeJensenGap_def, sub_nonpos]
  exact le_map_periodicAverage_of_concaveOn hT hconc hu.continuousOn (fun _ _ ↦ mem_univ _)
    (((hφ k).comp hu).intervalIntegrable 0 T)

/-- Nonnegativity of propagation weights `Wₖ(v)` when `aᵢ > 0` and downstream nonlinearities
`φ₂, ..., φₙ` (`(0 : ℕ) < j`) are nondecreasing. -/
theorem cascadeWeight_nonneg_of_monotone {n : ℕ} (T : ℝ) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {φ : Fin n → ℝ → ℝ} (hmono : ∀ j : Fin n, (0 : ℕ) < j → Monotone (φ j))
    (v : ℝ → ℝ) (k : Fin n) :
    0 ≤ cascadeWeight T a φ v k := by
  rw [cascadeWeight_def]
  refine mul_nonneg (inv_nonneg.mpr (ha k).le) (Finset.prod_nonneg fun j hj ↦ ?_)
  have hkj : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
  have hj_pos : (0 : ℕ) < j := Nat.lt_of_le_of_lt (Nat.zero_le _) hkj
  exact mul_nonneg (inv_nonneg.mpr (ha j).le)
    (dslope_nonneg_of_monotone (hmono j hj_pos) _ _)

/-- **Sign of GOE (convex case)**: if `φ₁, ..., φₙ` are convex on `ℝ` and `φ₂, ..., φₙ` are
nondecreasing, then `GOE(v) ≥ 0` for every continuous `T`-periodic input `v`. -/
theorem cascadeGOE_nonneg_of_convex {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hconv : ∀ i, ConvexOn ℝ univ (φ i))
    (hmono : ∀ j : Fin n, (0 : ℕ) < j → Monotone (φ j)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) :
    0 ≤ cascadeGOE T a φ v := by
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap hT ha hφ hv_cont hv_per]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (cascadeWeight_nonneg_of_monotone T ha hmono v k)
    (cascadeJensenGap_nonneg_of_convexOn hT ha hφ hv_cont hv_per (hconv k))

/-- **Sign of GOE (concave case)**: if `φ₁, ..., φₙ` are concave on `ℝ` and `φ₂, ..., φₙ` are
nondecreasing, then `GOE(v) ≤ 0` for every continuous `T`-periodic input `v`. -/
theorem cascadeGOE_nonpos_of_concave {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hconc : ∀ i, ConcaveOn ℝ univ (φ i))
    (hmono : ∀ j : Fin n, (0 : ℕ) < j → Monotone (φ j)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) :
    cascadeGOE T a φ v ≤ 0 := by
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap hT ha hφ hv_cont hv_per]
  exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (cascadeWeight_nonneg_of_monotone T ha hmono v k)
    (cascadeJensenGap_nonpos_of_concaveOn hT ha hφ hv_cont hv_per (hconc k))

/-- **Strict positivity of GOE**: if `φ₁, ..., φₙ` are convex, `φ₂, ..., φₙ` are nondecreasing,
and there exists a stage `k` with `Jₖ(v) > 0` and `Lⱼ(v) > 0` for all `j > k`, then
`GOE(v) > 0`. -/
theorem cascadeGOE_pos_of_convex {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hconv : ∀ i, ConvexOn ℝ univ (φ i))
    (hmono : ∀ j : Fin n, (0 : ℕ) < j → Monotone (φ j)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) {k : Fin n}
    (hJk : 0 < cascadeJensenGap T a φ v k)
    (hLj : ∀ j ∈ Finset.Ioi k, 0 < cascadeSecantGain T a φ v j) :
    0 < cascadeGOE T a φ v := by
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap hT ha hφ hv_cont hv_per]
  have hWk : 0 < cascadeWeight T a φ v k := by
    rw [cascadeWeight_def]
    exact mul_pos (inv_pos.mpr (ha k))
      (Finset.prod_pos fun j hj ↦ mul_pos (inv_pos.mpr (ha j)) (hLj j hj))
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (cascadeWeight_nonneg_of_monotone T ha hmono v i)
      (cascadeJensenGap_nonneg_of_convexOn hT ha hφ hv_cont hv_per (hconv i)))
    ⟨k, Finset.mem_univ k, mul_pos hWk hJk⟩

/-- **Strict negativity of GOE**: if `φ₁, ..., φₙ` are concave, `φ₂, ..., φₙ` are nondecreasing,
and there exists a stage `k` with `Jₖ(v) < 0` and `Lⱼ(v) > 0` for all `j > k`, then
`GOE(v) < 0`. -/
theorem cascadeGOE_neg_of_concave {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hconc : ∀ i, ConcaveOn ℝ univ (φ i))
    (hmono : ∀ j : Fin n, (0 : ℕ) < j → Monotone (φ j)) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v T) {k : Fin n}
    (hJk : cascadeJensenGap T a φ v k < 0)
    (hLj : ∀ j ∈ Finset.Ioi k, 0 < cascadeSecantGain T a φ v j) :
    cascadeGOE T a φ v < 0 := by
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap hT ha hφ hv_cont hv_per]
  have hWk : 0 < cascadeWeight T a φ v k := by
    rw [cascadeWeight_def]
    exact mul_pos (inv_pos.mpr (ha k))
      (Finset.prod_pos fun j hj ↦ mul_pos (inv_pos.mpr (ha j)) (hLj j hj))
  exact Finset.sum_neg'
    (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (cascadeWeight_nonneg_of_monotone T ha hmono v i)
      (cascadeJensenGap_nonpos_of_concaveOn hT ha hφ hv_cont hv_per (hconc i)))
    ⟨k, Finset.mem_univ k, mul_neg_of_pos_of_neg hWk hJk⟩

/-- Strict positivity of `Jₖ(v)` whenever `φₖ` is strictly convex on a convex set `I` containing
the range of its periodic argument `γₖ₋₁^v` and `γₖ₋₁^v` is nonconstant. -/
theorem cascadeJensenGap_pos_of_strictConvexOn {n : ℕ} {T : ℝ} (hT : 0 < T)
    (a : Fin n → ℝ) {φ : Fin n → ℝ → ℝ} {v : ℝ → ℝ} (hv_per : Function.Periodic v T)
    {k : Fin n} {I : Set ℝ} (hstrict : StrictConvexOn ℝ I (φ k))
    (hu_cont : Continuous (cascadePeriodicOrbitExt T a φ v k.castSucc))
    (hφu_cont : Continuous (fun t ↦ φ k (cascadePeriodicOrbitExt T a φ v k.castSucc t)))
    (hu_mem : ∀ t, cascadePeriodicOrbitExt T a φ v k.castSucc t ∈ I)
    (hnc : ∃ t₁ t₂ : ℝ, cascadePeriodicOrbitExt T a φ v k.castSucc t₁ ≠
      cascadePeriodicOrbitExt T a φ v k.castSucc t₂) :
    0 < cascadeJensenGap T a φ v k := by
  rw [cascadeJensenGap_def, sub_pos]
  exact map_periodicAverage_lt_of_strictConvexOn_periodic hT hstrict hu_cont
    (periodic_cascadePeriodicOrbitExt a φ hv_per k.castSucc) hu_mem
    (hφu_cont.intervalIntegrable 0 T) hnc

/-- Specialization of `cascadeJensenGap_pos_of_strictConvexOn` directly to
`Set.range (cascadePeriodicOrbitExt T a φ v k.castSucc)`. -/
theorem cascadeJensenGap_pos_of_strictConvexOn_range {n : ℕ} {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i))
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T) {k : Fin n}
    (hstrict : StrictConvexOn ℝ (Set.range (cascadePeriodicOrbitExt T a φ v k.castSucc)) (φ k))
    (hnc : ∃ t₁ t₂ : ℝ, cascadePeriodicOrbitExt T a φ v k.castSucc t₁ ≠
      cascadePeriodicOrbitExt T a φ v k.castSucc t₂) :
    0 < cascadeJensenGap T a φ v k := by
  have hu := continuous_cascadePeriodicOrbitExt hT ha hφ hv_cont hv_per k.castSucc
  exact cascadeJensenGap_pos_of_strictConvexOn hT a hv_per hstrict hu ((hφ k).comp hu)
    (fun t ↦ mem_range_self t) hnc

/-- Strict negativity of `Jₖ(v)` whenever `φₖ` is strictly concave on a convex set `I` containing
the range of its periodic argument `γₖ₋₁^v` and `γₖ₋₁^v` is nonconstant. -/
theorem cascadeJensenGap_neg_of_strictConcaveOn {n : ℕ} {T : ℝ} (hT : 0 < T)
    (a : Fin n → ℝ) {φ : Fin n → ℝ → ℝ} {v : ℝ → ℝ} (hv_per : Function.Periodic v T)
    {k : Fin n} {I : Set ℝ} (hstrict : StrictConcaveOn ℝ I (φ k))
    (hu_cont : Continuous (cascadePeriodicOrbitExt T a φ v k.castSucc))
    (hφu_cont : Continuous (fun t ↦ φ k (cascadePeriodicOrbitExt T a φ v k.castSucc t)))
    (hu_mem : ∀ t, cascadePeriodicOrbitExt T a φ v k.castSucc t ∈ I)
    (hnc : ∃ t₁ t₂ : ℝ, cascadePeriodicOrbitExt T a φ v k.castSucc t₁ ≠
      cascadePeriodicOrbitExt T a φ v k.castSucc t₂) :
    cascadeJensenGap T a φ v k < 0 := by
  rw [cascadeJensenGap_def, sub_neg]
  exact lt_map_periodicAverage_of_strictConcaveOn_periodic hT hstrict hu_cont
    (periodic_cascadePeriodicOrbitExt a φ hv_per k.castSucc) hu_mem
    (hφu_cont.intervalIntegrable 0 T) hnc

/-- Equality of the local average Bregman term `Bᵢ(v)` and local Jensen gap `Jᵢ(v)` on
orbit-continuous domains. -/
theorem cascadeBregmanTerm_eq_jensenGap_of_continuousOn {n : ℕ} {T : ℝ} (hT : 0 < T)
    (a : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (v : ℝ → ℝ) (i : Fin n)
    (hu_cont : ContinuousOn (cascadePeriodicOrbitExt T a φ v i.castSucc) (Icc 0 T))
    (hφu_int : IntervalIntegrable
      (fun t ↦ φ i (cascadePeriodicOrbitExt T a φ v i.castSucc t)) volume 0 T) :
    cascadeBregmanTerm T a φ v i = cascadeJensenGap T a φ v i :=
  periodicAverage_bregmanDivergence_eq hT hu_cont hφu_int

/-- For $C^1$ nonlinearities `φᵢ`, `Bᵢ(v) = Jᵢ(v)` at every stage `i : Fin n`. -/
theorem cascadeBregmanTerm_eq_jensenGap {n : ℕ} {T : ℝ} (hT : 0 < T) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T) (i : Fin n) :
    cascadeBregmanTerm T a φ v i = cascadeJensenGap T a φ v i := by
  have hu := continuous_cascadePeriodicOrbitExt hT ha (fun j ↦ (hφ j).continuous)
    hv_cont hv_per i.castSucc
  exact cascadeBregmanTerm_eq_jensenGap_of_continuousOn hT a φ v i hu.continuousOn
    (((hφ i).continuous.comp hu).intervalIntegrable 0 T)

/-- **Geometric (Bregman-divergence) decomposition for GOE**: if all `φᵢ` are $C^1$, then
`GOE(v) = ∑ k, Wₖ(v) * Bₖ(v)` for every continuous `T`-periodic input `v`. -/
theorem cascadeGOE_eq_sum_weight_mul_bregmanTerm {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T) :
    cascadeGOE T a φ v =
      ∑ k : Fin n, cascadeWeight T a φ v k * cascadeBregmanTerm T a φ v k := by
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap hT ha (fun i ↦ (hφ i).continuous) hv_cont hv_per]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cascadeBregmanTerm_eq_jensenGap hT ha hφ hv_cont hv_per k]

end Papers.arxiv_2608_15214
