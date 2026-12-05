module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Öffner, Michael Redle, Davide
   Torlo, "High-order positivity-preserving well-balanced schemes: combining flux globalization
   with modified Patankar deferred correction methods", arXiv:2610.21857,
   https://arxiv.org/abs/2610.21857. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deferred Correction and Modified Patankar Deferred Correction (mPDeC) Schemes

This module formalizes Section 3 of Öffner, Redle, and Torlo
(`arXiv:2610.21857`):
- Production–destruction systems (`ProductionDestructionSystem`, `pdsRhs`, `IsConservative`,
  `e:pds_rhs`) and conservation of the induced ODE right-hand side (`sum_pdsRhs_eq_zero`),
- Classical Deferred Correction (DeC) operators `decL1` and `decL2` (`e:L1_L2`), Gauss–Lobatto
  subnodes and subinterval quadrature weights, the iterative scheme `IsDecIteration` bridged to
  `DeferredCorrection.IsIteration`, and linear conservation (`dec_iteration_conserves_sum`),
- The Patankar index switch `patankarIndex` (`e:mPDeC`), first-order modified Patankar Euler
  discretization `IsMPEulerStep` (`e:mP`), rational mPDeC stage system `IsMPDeCStageStep`
  (`e:mPDeC`), and the mPDeC mass matrix `mpdecMassMatrix` (`e:massmat`) together with their
  equivalence (`mpdecMassMatrix_mulVec_eq_iff`),
- M-matrix, positivity, conservation, and steady-state equilibrium properties of
  `mpdecMassMatrix`: Z-matrix structure (`mpdecMassMatrix_isZMatrix`), diagonal entries `≥ 1`
  (`mpdecMassMatrix_diag_ge_one`), unit column sums (`mpdecMassMatrix_colSum_eq_one`), strict
  column diagonal dominance (`mpdecMassMatrix_isStrictlyColDiagDominant`) and nonsingular
  M-matrix invertibility (`mpdecMassMatrix_isNonsingularMMatrix`), unconditional positivity
  (`mpdecMassMatrix_mulVec_pos_of_pos`), exact mass conservation (`mpdecMassMatrix_sum_eq`),
  and equilibrium invariance and uniqueness (`mpdecMassMatrix_mulVec_eq_self_of_rhs_zero`),
- The small-denominator desingularization `desingPatankarDiv` of Remark 3.1.

All results are established under standard Lean axioms.

## Main declarations
- `ProductionDestructionSystem`, `pdsRhs`, `ProductionDestructionSystem.IsConservative`,
  `sum_pdsRhs_eq_zero`.
- `decGaussLobattoNodes`, `decSubintervalWeight`, `decL1`, `decL2`, `IsDecIteration`,
  `dec_iteration_conserves_sum`.
- `patankarIndex`, `IsMPEulerStep`, `IsMPDeCStageStep`, `mpdecMassMatrix`,
  `mpdecMassMatrix_mulVec_eq_iff`.
- `mpdecMassMatrix_isZMatrix`, `mpdecMassMatrix_diag_ge_one`, `mpdecMassMatrix_colSum_eq_one`,
  `mpdecMassMatrix_isStrictlyColDiagDominant`, `mpdecMassMatrix_isNonsingularMMatrix`,
  `mpdecMassMatrix_mulVec_pos_of_pos`, `mpdecMassMatrix_sum_eq`,
  `mpdecMassMatrix_mulVec_eq_self_of_rhs_zero`.
- `desingPatankarDiv`, `desingPatankarDiv_nonneg`, `desingPatankarDiv_eq_div`.

## Source correspondence
- `PatankarWB.tex`, Section 3, Section 3.1
  (`\label{sec3.1}`, eqs. `(3.1)`–`(3.3)`), Section 3.2 (eqs. `(3.4)`–`(3.8)` and Remark 3.1).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_21857

/-! ### 1. Production–destruction systems (`e:pds_rhs`) -/

/-- A production–destruction system (PDS) on `S` components (`e:pds_rhs`), given by nonnegative
production terms `p_{α,β}(c)` and destruction terms `d_{α,β}(c)`. -/
structure ProductionDestructionSystem (S : ℕ) where
  /-- Production rate `p_{α,β}(c) ≥ 0` into component `α` from component `β`. -/
  prod : (Fin S → ℝ) → Fin S → Fin S → ℝ
  /-- Destruction rate `d_{α,β}(c) ≥ 0` from component `α` into component `β`. -/
  dest : (Fin S → ℝ) → Fin S → Fin S → ℝ
  /-- Nonnegativity of production rates. -/
  prod_nonneg : ∀ (c : Fin S → ℝ) (α β : Fin S), 0 ≤ prod c α β
  /-- Nonnegativity of destruction rates. -/
  dest_nonneg : ∀ (c : Fin S → ℝ) (α β : Fin S), 0 ≤ dest c α β

/-- Component `α` of the induced ODE right-hand side `f_α(c) = ∑_β (p_{α,β}(c) - d_{α,β}(c))`
(`e:pds_rhs`). -/
def ProductionDestructionSystem.rhs {S : ℕ} (pds : ProductionDestructionSystem S)
    (c : Fin S → ℝ) (α : Fin S) : ℝ :=
  ∑ β : Fin S, (pds.prod c α β - pds.dest c α β)

/-- Definitional expansion of `ProductionDestructionSystem.rhs`. -/
theorem ProductionDestructionSystem.rhs_def {S : ℕ} (pds : ProductionDestructionSystem S)
    (c : Fin S → ℝ) :
    pds.rhs c = fun α ↦ ∑ β : Fin S, (pds.prod c α β - pds.dest c α β) := by
  unfold ProductionDestructionSystem.rhs; rfl

/-- Componentwise evaluation of `ProductionDestructionSystem.rhs`. -/
@[simp, grind =]
theorem ProductionDestructionSystem.rhs_apply {S : ℕ} (pds : ProductionDestructionSystem S)
    (c : Fin S → ℝ) (α : Fin S) :
    pds.rhs c α = ∑ β : Fin S, (pds.prod c α β - pds.dest c α β) := by
  unfold ProductionDestructionSystem.rhs; rfl

/-- Induced ODE right-hand side `pdsRhs pds c α = ∑_β (p_{α,β}(c) - d_{α,β}(c))` (`e:pds_rhs`). -/
def pdsRhs {S : ℕ} (pds : ProductionDestructionSystem S) (c : Fin S → ℝ) (α : Fin S) : ℝ :=
  pds.rhs c α

/-- Definitional expansion of `pdsRhs`. -/
theorem pdsRhs_def {S : ℕ} (pds : ProductionDestructionSystem S) (c : Fin S → ℝ) :
    pdsRhs pds c = fun α ↦ ∑ β : Fin S, (pds.prod c α β - pds.dest c α β) := by
  unfold pdsRhs ProductionDestructionSystem.rhs; rfl

/-- Componentwise evaluation of `pdsRhs`. -/
@[simp, grind =]
theorem pdsRhs_apply {S : ℕ} (pds : ProductionDestructionSystem S) (c : Fin S → ℝ) (α : Fin S) :
    pdsRhs pds c α = ∑ β : Fin S, (pds.prod c α β - pds.dest c α β) := by
  unfold pdsRhs ProductionDestructionSystem.rhs; rfl

/-- A PDS is conservative if `p_{α,β}(c) = d_{β,α}(c)` for all `c, α, β`. -/
def ProductionDestructionSystem.IsConservative {S : ℕ}
    (pds : ProductionDestructionSystem S) : Prop :=
  ∀ (c : Fin S → ℝ) (α β : Fin S), pds.prod c α β = pds.dest c β α

/-- Definitional expansion of `ProductionDestructionSystem.IsConservative`. -/
theorem ProductionDestructionSystem.isConservative_def {S : ℕ}
    (pds : ProductionDestructionSystem S) :
    pds.IsConservative ↔ ∀ (c : Fin S → ℝ) (α β : Fin S), pds.prod c α β = pds.dest c β α := by
  unfold ProductionDestructionSystem.IsConservative; rfl

/-- Characterization of `ProductionDestructionSystem.IsConservative`. -/
@[simp, grind =]
theorem ProductionDestructionSystem.isConservative_iff {S : ℕ}
    {pds : ProductionDestructionSystem S} :
    pds.IsConservative ↔ ∀ (c : Fin S → ℝ) (α β : Fin S), pds.prod c α β = pds.dest c β α := by
  unfold ProductionDestructionSystem.IsConservative; rfl

/-- For a conservative PDS, the sum of all RHS components vanishes: `∑_α f_α(c) = 0`. -/
theorem sum_pdsRhs_eq_zero {S : ℕ} {pds : ProductionDestructionSystem S}
    (hcons : pds.IsConservative) (c : Fin S → ℝ) :
    ∑ α : Fin S, pdsRhs pds c α = 0 := by
  simp only [pdsRhs_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [hcons c]
  exact sub_self _

/-! ### 2. Classical deferred correction (DeC) operators (`e:L1_L2`) -/

/-- The `r + 1` Gauss–Lobatto subnodes `0 = η^0 < η^1 < … < η^r = 1` on `[0, 1]`. -/
noncomputable def decGaussLobattoNodes (r : ℕ) : Fin (r + 1) → ℝ :=
  Quadrature.gaussLobattoUnitNodes r

/-- Definitional expansion of `decGaussLobattoNodes`. -/
theorem decGaussLobattoNodes_def (r : ℕ) :
    decGaussLobattoNodes r = Quadrature.gaussLobattoUnitNodes r := by
  unfold decGaussLobattoNodes; rfl

/-- The initial Gauss–Lobatto subnode is `η^0 = 0`. -/
@[simp, grind =]
theorem decGaussLobattoNodes_zero (r : ℕ) : decGaussLobattoNodes r 0 = 0 := by
  rw [decGaussLobattoNodes_def, Quadrature.gaussLobattoUnitNodes_zero]

/-- For `1 ≤ r`, the final Gauss–Lobatto subnode is `η^r = 1`. -/
@[simp, grind =]
theorem decGaussLobattoNodes_last {r : ℕ} (hr : 1 ≤ r) :
    decGaussLobattoNodes r (Fin.last r) = 1 := by
  rw [decGaussLobattoNodes_def, Quadrature.gaussLobattoUnitNodes_last hr]

/-- Subinterval Lagrange quadrature weights `θ_{k,ℓ} = ∫_0^{η^ℓ} ℓ_k(τ) dτ` on `[0, η^ℓ]`. -/
noncomputable def decSubintervalWeight {r : ℕ} (η : Fin (r + 1) → ℝ)
    (k ℓ : Fin (r + 1)) : ℝ :=
  ∫ t in (0 : ℝ)..(η ℓ), (Lagrange.basis Finset.univ η k).eval t

/-- Definitional expansion of `decSubintervalWeight`. -/
theorem decSubintervalWeight_def {r : ℕ} (η : Fin (r + 1) → ℝ) (k ℓ : Fin (r + 1)) :
    decSubintervalWeight η k ℓ =
      ∫ t in (0 : ℝ)..(η ℓ), (Lagrange.basis Finset.univ η k).eval t := by
  unfold decSubintervalWeight; rfl

/-- On `[0, η^0] = [0, 0]`, every subinterval quadrature weight vanishes. -/
@[simp, grind =]
theorem decSubintervalWeight_zero (r : ℕ) (k : Fin (r + 1)) :
    decSubintervalWeight (decGaussLobattoNodes r) k 0 = 0 := by
  simp [decSubintervalWeight_def]

/-- For `1 ≤ r`, `θ_{k,r}` equals the `k`-th Gauss–Lobatto unit quadrature weight. -/
theorem decSubintervalWeight_last {r : ℕ} (hr : 1 ≤ r) (k : Fin (r + 1)) :
    decSubintervalWeight (decGaussLobattoNodes r) k (Fin.last r) =
      (Quadrature.gaussLobattoUnitRule r).weights k := by
  simp [decSubintervalWeight_def, decGaussLobattoNodes_def,
    Quadrature.gaussLobattoUnitNodes_last hr]

/-- Low-order forward-Euler DeC operator `ℒ^1(c)_ℓ = c^ℓ - c^0 - η^ℓ Δt f(c^0)` (`e:L1_L2`). -/
def decL1 {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (η : Fin (r + 1) → ℝ) (dt : ℝ)
    (c : Fin (r + 1) → Fin S → ℝ) (ℓ : Fin (r + 1)) (α : Fin S) : ℝ :=
  c ℓ α - c 0 α - η ℓ * dt * f (c 0) α

/-- Definitional expansion of `decL1`. -/
theorem decL1_def {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (η : Fin (r + 1) → ℝ) (dt : ℝ)
    (c : Fin (r + 1) → Fin S → ℝ) :
    decL1 f η dt c = fun ℓ α ↦ c ℓ α - c 0 α - η ℓ * dt * f (c 0) α := by
  unfold decL1; rfl

/-- Componentwise evaluation of `decL1`. -/
@[simp, grind =]
theorem decL1_apply {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (η : Fin (r + 1) → ℝ) (dt : ℝ)
    (c : Fin (r + 1) → Fin S → ℝ) (ℓ : Fin (r + 1)) (α : Fin S) :
    decL1 f η dt c ℓ α = c ℓ α - c 0 α - η ℓ * dt * f (c 0) α := by
  unfold decL1; rfl

/-- High-order quadrature DeC operator
`ℒ^2(c)_ℓ = c^ℓ - c^0 - Δt ∑_{k=0}^r θ_{k,ℓ} f(c^k)` (`e:L1_L2`). -/
def decL2 {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ)
    (c : Fin (r + 1) → Fin S → ℝ) (ℓ : Fin (r + 1)) (α : Fin S) : ℝ :=
  c ℓ α - c 0 α - dt * ∑ k : Fin (r + 1), θ k ℓ * f (c k) α

/-- Definitional expansion of `decL2`. -/
theorem decL2_def {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    (dt : ℝ) (c : Fin (r + 1) → Fin S → ℝ) :
    decL2 f θ dt c = fun ℓ α ↦ c ℓ α - c 0 α - dt * ∑ k : Fin (r + 1), θ k ℓ * f (c k) α := by
  unfold decL2; rfl

/-- Componentwise evaluation of `decL2`. -/
@[simp, grind =]
theorem decL2_apply {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    (dt : ℝ) (c : Fin (r + 1) → Fin S → ℝ) (ℓ : Fin (r + 1)) (α : Fin S) :
    decL2 f θ dt c ℓ α = c ℓ α - c 0 α - dt * ∑ k : Fin (r + 1), θ k ℓ * f (c k) α := by
  unfold decL2; rfl

/-- Classical DeC iteration sequence `c^{(m)}` initialized at `c0` (`c^{0,(m)} = c0`,
`c^{ℓ,(0)} = c0`, and `ℒ^1(c^{(m+1)}) = ℒ^1(c^{(m)}) - ℒ^2(c^{(m)})`). -/
def IsDecIteration {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (η : Fin (r + 1) → ℝ)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (c0 : Fin S → ℝ)
    (c : ℕ → Fin (r + 1) → Fin S → ℝ) : Prop :=
  (∀ m : ℕ, c m 0 = c0) ∧
    (∀ ℓ : Fin (r + 1), c 0 ℓ = c0) ∧
    DeferredCorrection.IsIteration (decL1 f η dt) (decL2 f θ dt) c

/-- Definitional expansion of `IsDecIteration`. -/
theorem isDecIteration_def {S r : ℕ} (f : (Fin S → ℝ) → Fin S → ℝ) (η : Fin (r + 1) → ℝ)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (c0 : Fin S → ℝ)
    (c : ℕ → Fin (r + 1) → Fin S → ℝ) :
    IsDecIteration f η θ dt c0 c ↔
      (∀ m : ℕ, c m 0 = c0) ∧
        (∀ ℓ : Fin (r + 1), c 0 ℓ = c0) ∧
        DeferredCorrection.IsIteration (decL1 f η dt) (decL2 f θ dt) c := by
  unfold IsDecIteration; rfl

/-- Characterization of `IsDecIteration`. -/
@[simp, grind =]
theorem isDecIteration_iff {S r : ℕ} {f : (Fin S → ℝ) → Fin S → ℝ} {η : Fin (r + 1) → ℝ}
    {θ : Fin (r + 1) → Fin (r + 1) → ℝ} {dt : ℝ} {c0 : Fin S → ℝ}
    {c : ℕ → Fin (r + 1) → Fin S → ℝ} :
    IsDecIteration f η θ dt c0 c ↔
      (∀ m : ℕ, c m 0 = c0) ∧
        (∀ ℓ : Fin (r + 1), c 0 ℓ = c0) ∧
        DeferredCorrection.IsIteration (decL1 f η dt) (decL2 f θ dt) c := by
  unfold IsDecIteration; rfl

/-- Extract the underlying abstract `DeferredCorrection.IsIteration` relation. -/
theorem IsDecIteration.to_deferredCorrection {S r : ℕ} {f : (Fin S → ℝ) → Fin S → ℝ}
    {η : Fin (r + 1) → ℝ} {θ : Fin (r + 1) → Fin (r + 1) → ℝ} {dt : ℝ} {c0 : Fin S → ℝ}
    {c : ℕ → Fin (r + 1) → Fin S → ℝ} (hc : IsDecIteration f η θ dt c0 c) :
    DeferredCorrection.IsIteration (decL1 f η dt) (decL2 f θ dt) c :=
  hc.2.2

/-- Any exact `ℒ^2`-solution `cStar` generates a constant abstract DeC iteration
`fun _ ↦ cStar` for `(decL1 f η dt, decL2 f θ dt)`. -/
theorem dec_deferredCorrection_const_of_decL2_eq_zero {S r : ℕ} {f : (Fin S → ℝ) → Fin S → ℝ}
    {η : Fin (r + 1) → ℝ} {θ : Fin (r + 1) → Fin (r + 1) → ℝ} {dt : ℝ}
    {cStar : Fin (r + 1) → Fin S → ℝ} (hL2 : decL2 f θ dt cStar = 0) :
    DeferredCorrection.IsIteration (decL1 f η dt) (decL2 f θ dt) (fun _ ↦ cStar) :=
  DeferredCorrection.isIteration_const_of_eq_zero hL2

/-- Explicit componentwise recurrence of a classical DeC iteration:
`c^{(m+1),ℓ}_α = c^0_α + Δt ∑_k θ_{k,ℓ} f_α(c^{(m),k})`. -/
theorem IsDecIteration.update_eq {S r : ℕ} {f : (Fin S → ℝ) → Fin S → ℝ}
    {η : Fin (r + 1) → ℝ} {θ : Fin (r + 1) → Fin (r + 1) → ℝ} {dt : ℝ} {c0 : Fin S → ℝ}
    {c : ℕ → Fin (r + 1) → Fin S → ℝ} (hc : IsDecIteration f η θ dt c0 c)
    (m : ℕ) (ℓ : Fin (r + 1)) (α : Fin S) :
    c (m + 1) ℓ α = c0 α + dt * ∑ k : Fin (r + 1), θ k ℓ * f (c m k) α := by
  have hstep := congrFun₂ (hc.2.2 m) ℓ α
  simp only [Pi.sub_apply, decL1_apply, decL2_apply, hc.1 (m + 1), hc.1 m] at hstep
  linarith

/-- Classical DeC iterations preserve the total component sum `∑_α c^{(m),ℓ}_α = ∑_α c^0_α` at
every iteration `m` and subnode `ℓ` whenever `∑_α f_α(u) = 0`. -/
theorem dec_iteration_conserves_sum {S r : ℕ} {f : (Fin S → ℝ) → Fin S → ℝ}
    (hf : ∀ u : Fin S → ℝ, ∑ α : Fin S, f u α = 0)
    {η : Fin (r + 1) → ℝ} {θ : Fin (r + 1) → Fin (r + 1) → ℝ} {dt : ℝ} {c0 : Fin S → ℝ}
    {c : ℕ → Fin (r + 1) → Fin S → ℝ} (hc : IsDecIteration f η θ dt c0 c)
    (m : ℕ) (ℓ : Fin (r + 1)) :
    ∑ α : Fin S, c m ℓ α = ∑ α : Fin S, c0 α := by
  cases m with
  | zero => rw [hc.2.1 ℓ]
  | succ m =>
    simp_rw [hc.update_eq m ℓ, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hf, mul_zero, Finset.sum_const_zero, mul_zero, add_zero]

/-! ### 3. Patankar index switch, mP-Euler (`e:mP`), and mPDeC (`e:mPDeC`) -/

/-- Patankar denominator index switch `γ(α, β, θ)` (`e:mPDeC`): returns `α` when `0 ≤ θ` and `β`
when `θ < 0`. -/
noncomputable def patankarIndex {S : ℕ} (α β : Fin S) (θ : ℝ) : Fin S :=
  if 0 ≤ θ then α else β

/-- Definitional expansion of `patankarIndex`. -/
theorem patankarIndex_def {S : ℕ} (α β : Fin S) (θ : ℝ) :
    patankarIndex α β θ = if 0 ≤ θ then α else β := by
  unfold patankarIndex; rfl

/-- When `0 ≤ θ`, `patankarIndex α β θ = α`. -/
@[simp, grind =]
theorem patankarIndex_of_nonneg {S : ℕ} (α β : Fin S) {θ : ℝ} (hθ : 0 ≤ θ) :
    patankarIndex α β θ = α := by
  rw [patankarIndex_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

/-- When `θ < 0`, `patankarIndex α β θ = β`. -/
@[simp, grind =]
theorem patankarIndex_of_neg {S : ℕ} (α β : Fin S) {θ : ℝ} (hθ : θ < 0) :
    patankarIndex α β θ = β := by
  rw [patankarIndex_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hθ)]

/-- First-order modified Patankar Euler step (`e:mP`):
`c^{n+1}_α = c^n_α + Δt (∑_β p_{α,β}(c^n)(c^{n+1}_β / c^n_β)
 - ∑_β d_{α,β}(c^n)(c^{n+1}_α / c^n_α))`. -/
def IsMPEulerStep {S : ℕ} (pds : ProductionDestructionSystem S) (dt : ℝ)
    (cPrev cNext : Fin S → ℝ) : Prop :=
  ∀ α : Fin S,
    cNext α = cPrev α + dt *
      (∑ β : Fin S, pds.prod cPrev α β * (cNext β / cPrev β) -
       ∑ β : Fin S, pds.dest cPrev α β * (cNext α / cPrev α))

/-- Definitional expansion of `IsMPEulerStep`. -/
theorem isMPEulerStep_def {S : ℕ} (pds : ProductionDestructionSystem S) (dt : ℝ)
    (cPrev cNext : Fin S → ℝ) :
    IsMPEulerStep pds dt cPrev cNext ↔
      ∀ α : Fin S,
        cNext α = cPrev α + dt *
          (∑ β : Fin S, pds.prod cPrev α β * (cNext β / cPrev β) -
           ∑ β : Fin S, pds.dest cPrev α β * (cNext α / cPrev α)) := by
  unfold IsMPEulerStep; rfl

/-- Characterization of `IsMPEulerStep`. -/
@[simp, grind =]
theorem isMPEulerStep_iff {S : ℕ} {pds : ProductionDestructionSystem S} {dt : ℝ}
    {cPrev cNext : Fin S → ℝ} :
    IsMPEulerStep pds dt cPrev cNext ↔
      ∀ α : Fin S,
        cNext α = cPrev α + dt *
          (∑ β : Fin S, pds.prod cPrev α β * (cNext β / cPrev β) -
           ∑ β : Fin S, pds.dest cPrev α β * (cNext α / cPrev α)) := by
  unfold IsMPEulerStep; rfl

/-- Rational Patankar-weighted mPDeC stage equation (`e:mPDeC`) for `y = c^{ℓ,(m)}` with
Patankar denominators `w = c^{ℓ,(m-1)}` and stage evaluations `cPrev k = c^{k,(m-1)}`. -/
def IsMPDeCStageStep {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (c0 w : Fin S → ℝ)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (y : Fin S → ℝ) : Prop :=
  ∀ α : Fin S,
    y α = c0 α + dt * ∑ k : Fin (r + 1), θ k l *
      ∑ β : Fin S,
        (pds.prod (cPrev k) α β *
            (y (patankarIndex β α (θ k l)) / w (patankarIndex β α (θ k l))) -
         pds.dest (cPrev k) α β *
            (y (patankarIndex α β (θ k l)) / w (patankarIndex α β (θ k l))))

/-- Definitional expansion of `IsMPDeCStageStep`. -/
theorem isMPDeCStageStep_def {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (c0 w : Fin S → ℝ)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (y : Fin S → ℝ) :
    IsMPDeCStageStep pds θ dt c0 w cPrev l y ↔
      ∀ α : Fin S,
        y α = c0 α + dt * ∑ k : Fin (r + 1), θ k l *
          ∑ β : Fin S,
            (pds.prod (cPrev k) α β *
                (y (patankarIndex β α (θ k l)) / w (patankarIndex β α (θ k l))) -
             pds.dest (cPrev k) α β *
                (y (patankarIndex α β (θ k l)) / w (patankarIndex α β (θ k l)))) := by
  unfold IsMPDeCStageStep; rfl

/-- Characterization of `IsMPDeCStageStep`. -/
@[simp, grind =]
theorem isMPDeCStageStep_iff {S r : ℕ} {pds : ProductionDestructionSystem S}
    {θ : Fin (r + 1) → Fin (r + 1) → ℝ} {dt : ℝ} {c0 w : Fin S → ℝ}
    {cPrev : Fin (r + 1) → Fin S → ℝ} {l : Fin (r + 1)} {y : Fin S → ℝ} :
    IsMPDeCStageStep pds θ dt c0 w cPrev l y ↔
      ∀ α : Fin S,
        y α = c0 α + dt * ∑ k : Fin (r + 1), θ k l *
          ∑ β : Fin S,
            (pds.prod (cPrev k) α β *
                (y (patankarIndex β α (θ k l)) / w (patankarIndex β α (θ k l))) -
             pds.dest (cPrev k) α β *
                (y (patankarIndex α β (θ k l)) / w (patankarIndex α β (θ k l)))) := by
  unfold IsMPDeCStageStep; rfl

/-! ### 4. mPDeC mass matrix (`e:massmat`), M-matrix properties, positivity, and conservation -/

/-- The linearly implicit mPDeC mass matrix `𝕄` (`e:massmat`). -/
noncomputable def mpdecMassMatrix {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (w : Fin S → ℝ)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) :
    Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun α β ↦
    if α = β then
      1 + dt * ∑ k : Fin (r + 1), ∑ γ : Fin S,
        (θ k l / w α) *
          (if 0 < θ k l then pds.dest (cPrev k) α γ
           else if θ k l < 0 then -pds.prod (cPrev k) α γ
           else 0)
    else
      -dt * ∑ k : Fin (r + 1),
        (θ k l / w β) *
          (if 0 < θ k l then pds.prod (cPrev k) α β
           else if θ k l < 0 then -pds.dest (cPrev k) α β
           else 0)

/-- Definitional expansion of `mpdecMassMatrix`. -/
theorem mpdecMassMatrix_def {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (w : Fin S → ℝ)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) :
    mpdecMassMatrix pds θ dt w cPrev l =
      Matrix.of fun α β ↦
        if α = β then
          1 + dt * ∑ k : Fin (r + 1), ∑ γ : Fin S,
            (θ k l / w α) *
              (if 0 < θ k l then pds.dest (cPrev k) α γ
               else if θ k l < 0 then -pds.prod (cPrev k) α γ
               else 0)
        else
          -dt * ∑ k : Fin (r + 1),
            (θ k l / w β) *
              (if 0 < θ k l then pds.prod (cPrev k) α β
               else if θ k l < 0 then -pds.dest (cPrev k) α β
               else 0) := by
  unfold mpdecMassMatrix; rfl

/-- Diagonal entries of `mpdecMassMatrix`. -/
@[simp, grind =]
theorem mpdecMassMatrix_apply_diag {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (w : Fin S → ℝ)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (α : Fin S) :
    mpdecMassMatrix pds θ dt w cPrev l α α =
      1 + dt * ∑ k : Fin (r + 1), ∑ γ : Fin S,
        (θ k l / w α) *
          (if 0 < θ k l then pds.dest (cPrev k) α γ
           else if θ k l < 0 then -pds.prod (cPrev k) α γ
           else 0) := by
  simp [mpdecMassMatrix_def]

/-- Off-diagonal entries (`α ≠ β`) of `mpdecMassMatrix`. -/
@[simp, grind =]
theorem mpdecMassMatrix_apply_offDiag {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (w : Fin S → ℝ)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) {α β : Fin S} (hαβ : α ≠ β) :
    mpdecMassMatrix pds θ dt w cPrev l α β =
      -dt * ∑ k : Fin (r + 1),
        (θ k l / w β) *
          (if 0 < θ k l then pds.prod (cPrev k) α β
           else if θ k l < 0 then -pds.dest (cPrev k) α β
           else 0) := by
  simp [mpdecMassMatrix_def, hαβ]

private lemma mpdec_stage_term_eq {S : ℕ} (pds : ProductionDestructionSystem S)
    {w y : Fin S → ℝ} (hw : ∀ α : Fin S, w α ≠ 0) {c : Fin S → ℝ} {α : Fin S}
    (hself : pds.prod c α α = 0 ∧ pds.dest c α α = 0) (ϑ : ℝ) :
    ϑ * ∑ β : Fin S,
        (pds.prod c α β * (y (patankarIndex β α ϑ) / w (patankarIndex β α ϑ)) -
         pds.dest c α β * (y (patankarIndex α β ϑ) / w (patankarIndex α β ϑ))) =
      (∑ β ∈ Finset.univ.erase α,
          (ϑ / w β) *
            (if 0 < ϑ then pds.prod c α β else if ϑ < 0 then -pds.dest c α β else 0) * y β) -
        (∑ γ : Fin S,
          (ϑ / w α) *
            (if 0 < ϑ then pds.dest c α γ else if ϑ < 0 then -pds.prod c α γ else 0)) * y α := by
  rcases lt_trichotomy ϑ 0 with hneg | rfl | hpos
  · have hnotpos : ¬ (0 < ϑ) := not_lt.mpr hneg.le
    simp only [patankarIndex_of_neg _ _ hneg, hnotpos, hneg, ↓reduceIte]
    have herase : ∑ β : Fin S,
        (pds.prod c α β * (y α / w α) - pds.dest c α β * (y β / w β)) =
        (∑ γ : Fin S, pds.prod c α γ) * (y α / w α) -
          ∑ β ∈ Finset.univ.erase α, pds.dest c α β * (y β / w β) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), hself.2, zero_mul, zero_add]
    rw [herase]
    have hwα : w α ≠ 0 := hw α
    have hsum1 : ∑ β ∈ Finset.univ.erase α, (ϑ / w β) * -pds.dest c α β * y β =
        -(ϑ * ∑ β ∈ Finset.univ.erase α, pds.dest c α β * (y β / w β)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hwβ : w β ≠ 0 := hw β
      field_simp [hwβ]
    have hsum2 : (∑ γ : Fin S, (ϑ / w α) * -pds.prod c α γ) * y α =
        -(ϑ * ((∑ γ : Fin S, pds.prod c α γ) * (y α / w α))) := by
      simp_rw [← Finset.mul_sum, Finset.sum_neg_distrib]
      field_simp [hwα]
    rw [hsum1, hsum2]
    ring
  · simp
  · simp only [patankarIndex_of_nonneg _ _ hpos.le, hpos, ↓reduceIte]
    have herase : ∑ β : Fin S,
        (pds.prod c α β * (y β / w β) - pds.dest c α β * (y α / w α)) =
        (∑ β ∈ Finset.univ.erase α, pds.prod c α β * (y β / w β)) -
          (∑ γ : Fin S, pds.dest c α γ) * (y α / w α) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), hself.1, zero_mul, zero_add]
    rw [herase]
    have hwα : w α ≠ 0 := hw α
    have hsum1 : ∑ β ∈ Finset.univ.erase α, (ϑ / w β) * pds.prod c α β * y β =
        ϑ * ∑ β ∈ Finset.univ.erase α, pds.prod c α β * (y β / w β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hwβ : w β ≠ 0 := hw β
      field_simp [hwβ]
    have hsum2 : (∑ γ : Fin S, (ϑ / w α) * pds.dest c α γ) * y α =
        ϑ * ((∑ γ : Fin S, pds.dest c α γ) * (y α / w α)) := by
      simp_rw [← Finset.mul_sum]
      field_simp [hwα]
    rw [hsum1, hsum2]
    ring

private lemma mpdecMassMatrix_mulVec_apply {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (w : Fin S → ℝ)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (y : Fin S → ℝ) (α : Fin S) :
    (mpdecMassMatrix pds θ dt w cPrev l *ᵥ y) α =
      y α + dt * ∑ k : Fin (r + 1),
        ((∑ γ : Fin S,
            (θ k l / w α) *
              (if 0 < θ k l then pds.dest (cPrev k) α γ
               else if θ k l < 0 then -pds.prod (cPrev k) α γ
               else 0)) * y α -
         ∑ β ∈ Finset.univ.erase α,
            (θ k l / w β) *
              (if 0 < θ k l then pds.prod (cPrev k) α β
               else if θ k l < 0 then -pds.dest (cPrev k) α β
               else 0) * y β) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
    mpdecMassMatrix_apply_diag]
  have hoff : ∑ β ∈ Finset.univ.erase α, mpdecMassMatrix pds θ dt w cPrev l α β * y β =
      -dt * ∑ k : Fin (r + 1), ∑ β ∈ Finset.univ.erase α,
        (θ k l / w β) *
          (if 0 < θ k l then pds.prod (cPrev k) α β
           else if θ k l < 0 then -pds.dest (cPrev k) α β
           else 0) * y β := by
    have hterm : ∀ β ∈ Finset.univ.erase α,
        mpdecMassMatrix pds θ dt w cPrev l α β * y β =
          -dt * ∑ k : Fin (r + 1),
            (θ k l / w β) *
              (if 0 < θ k l then pds.prod (cPrev k) α β
               else if θ k l < 0 then -pds.dest (cPrev k) α β
               else 0) * y β := fun β hβ ↦ by
      rw [mpdecMassMatrix_apply_offDiag pds θ dt w cPrev l (Finset.mem_erase.mp hβ).1.symm,
        mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  rw [hoff, add_mul, one_mul, mul_assoc]
  simp_rw [Finset.sum_mul, Finset.sum_sub_distrib, mul_sub]
  ring

/-- Equivalence between the linearly implicit mass-matrix system `𝕄 y = c^0` (`e:massmat`) and
the rational Patankar-weighted mPDeC equation (`e:mPDeC`) whenever `w_α ≠ 0` and diagonal
self-exchange terms vanish. -/
theorem mpdecMassMatrix_mulVec_eq_iff {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) {w : Fin S → ℝ} (hw : ∀ α : Fin S, w α ≠ 0)
    (cPrev : Fin (r + 1) → Fin S → ℝ)
    (hself : ∀ (k : Fin (r + 1)) (α : Fin S),
      pds.prod (cPrev k) α α = 0 ∧ pds.dest (cPrev k) α α = 0)
    (l : Fin (r + 1)) (c0 y : Fin S → ℝ) :
    mpdecMassMatrix pds θ dt w cPrev l *ᵥ y = c0 ↔
      IsMPDeCStageStep pds θ dt c0 w cPrev l y := by
  rw [funext_iff, isMPDeCStageStep_iff]
  refine forall_congr' fun α ↦ ?_
  rw [mpdecMassMatrix_mulVec_apply]
  have hsum : ∑ k : Fin (r + 1),
      θ k l * ∑ β : Fin S,
        (pds.prod (cPrev k) α β *
            (y (patankarIndex β α (θ k l)) / w (patankarIndex β α (θ k l))) -
         pds.dest (cPrev k) α β *
            (y (patankarIndex α β (θ k l)) / w (patankarIndex α β (θ k l)))) =
      -∑ k : Fin (r + 1),
        ((∑ γ : Fin S,
            (θ k l / w α) *
              (if 0 < θ k l then pds.dest (cPrev k) α γ
               else if θ k l < 0 then -pds.prod (cPrev k) α γ
               else 0)) * y α -
         ∑ β ∈ Finset.univ.erase α,
            (θ k l / w β) *
              (if 0 < θ k l then pds.prod (cPrev k) α β
               else if θ k l < 0 then -pds.dest (cPrev k) α β
               else 0) * y β) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mpdec_stage_term_eq pds hw (hself k α) (θ k l)]
    ring
  rw [hsum]
  constructor <;> intro h <;> linarith

private lemma mpdec_diag_term_nonneg {S : ℕ} (pds : ProductionDestructionSystem S)
    {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α) (c : Fin S → ℝ) (α γ : Fin S) (ϑ : ℝ) :
    0 ≤ (ϑ / w α) *
      (if 0 < ϑ then pds.dest c α γ else if ϑ < 0 then -pds.prod c α γ else 0) := by
  split_ifs with hpos hneg
  · exact mul_nonneg (div_nonneg hpos.le (hw α).le) (pds.dest_nonneg c α γ)
  · have h1 : ϑ / w α ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg.le (hw α).le
    have h2 : -pds.prod c α γ ≤ 0 := neg_nonpos.mpr (pds.prod_nonneg c α γ)
    nlinarith
  · simp

private lemma mpdec_offDiag_term_nonneg {S : ℕ} (pds : ProductionDestructionSystem S)
    {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α) (c : Fin S → ℝ) (α β : Fin S) (ϑ : ℝ) :
    0 ≤ (ϑ / w β) *
      (if 0 < ϑ then pds.prod c α β else if ϑ < 0 then -pds.dest c α β else 0) := by
  split_ifs with hpos hneg
  · exact mul_nonneg (div_nonneg hpos.le (hw β).le) (pds.prod_nonneg c α β)
  · have h1 : ϑ / w β ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg.le (hw β).le
    have h2 : -pds.dest c α β ≤ 0 := neg_nonpos.mpr (pds.dest_nonneg c α β)
    nlinarith
  · simp

/-- **(a) Z-matrix property**: for `0 ≤ dt` and `0 < w`, all off-diagonal entries of
`mpdecMassMatrix` are nonpositive. -/
theorem mpdecMassMatrix_isZMatrix {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) :
    (mpdecMassMatrix pds θ dt w cPrev l).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro α β hαβ
  rw [mpdecMassMatrix_apply_offDiag pds θ dt w cPrev l hαβ]
  have hsum : 0 ≤ ∑ k : Fin (r + 1),
      (θ k l / w β) *
        (if 0 < θ k l then pds.prod (cPrev k) α β
         else if θ k l < 0 then -pds.dest (cPrev k) α β
         else 0) :=
    Finset.sum_nonneg fun k _ ↦ mpdec_offDiag_term_nonneg pds hw (cPrev k) α β (θ k l)
  nlinarith

/-- **(b) Diagonal lower bound**: for `0 ≤ dt` and `0 < w`, every diagonal entry of
`mpdecMassMatrix` satisfies `1 ≤ 𝕄_{α,α}`. -/
theorem mpdecMassMatrix_diag_ge_one {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (α : Fin S) :
    1 ≤ mpdecMassMatrix pds θ dt w cPrev l α α := by
  rw [mpdecMassMatrix_apply_diag]
  have hsum : 0 ≤ ∑ k : Fin (r + 1), ∑ γ : Fin S,
      (θ k l / w α) *
        (if 0 < θ k l then pds.dest (cPrev k) α γ
         else if θ k l < 0 then -pds.prod (cPrev k) α γ
         else 0) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun γ _ ↦
      mpdec_diag_term_nonneg pds hw (cPrev k) α γ (θ k l)
  nlinarith

/-- Every diagonal entry of `mpdecMassMatrix` is strictly positive (`0 < 𝕄_{α,α}`). -/
theorem mpdecMassMatrix_diag_pos {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (α : Fin S) :
    0 < mpdecMassMatrix pds θ dt w cPrev l α α :=
  lt_of_lt_of_le zero_lt_one (mpdecMassMatrix_diag_ge_one pds θ hdt hw cPrev l α)

private lemma mpdecMassMatrix_colSum_formula {S r : ℕ} {pds : ProductionDestructionSystem S}
    (hcons : pds.IsConservative) (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ)
    (w : Fin S → ℝ) (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (β : Fin S) :
    ∑ α : Fin S, mpdecMassMatrix pds θ dt w cPrev l α β =
      1 + dt * ∑ k : Fin (r + 1),
        (θ k l / w β) *
          (if 0 < θ k l then pds.dest (cPrev k) β β
           else if θ k l < 0 then -pds.prod (cPrev k) β β
           else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β), mpdecMassMatrix_apply_diag]
  have hoff : ∑ α ∈ Finset.univ.erase β, mpdecMassMatrix pds θ dt w cPrev l α β =
      -dt * ∑ k : Fin (r + 1), ∑ α ∈ Finset.univ.erase β,
        (θ k l / w β) *
          (if 0 < θ k l then pds.dest (cPrev k) β α
           else if θ k l < 0 then -pds.prod (cPrev k) β α
           else 0) := by
    have hterm : ∀ α ∈ Finset.univ.erase β,
        mpdecMassMatrix pds θ dt w cPrev l α β =
          -dt * ∑ k : Fin (r + 1),
            (θ k l / w β) *
              (if 0 < θ k l then pds.dest (cPrev k) β α
               else if θ k l < 0 then -pds.prod (cPrev k) β α
               else 0) := fun α hα ↦ by
      rw [mpdecMassMatrix_apply_offDiag pds θ dt w cPrev l (Finset.mem_erase.mp hα).1]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcons (cPrev k) α β, hcons (cPrev k) β α]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  rw [hoff]
  have hsplit : ∀ k : Fin (r + 1),
      (∑ γ : Fin S,
        (θ k l / w β) *
          (if 0 < θ k l then pds.dest (cPrev k) β γ
           else if θ k l < 0 then -pds.prod (cPrev k) β γ
           else 0)) -
      (∑ α ∈ Finset.univ.erase β,
        (θ k l / w β) *
          (if 0 < θ k l then pds.dest (cPrev k) β α
           else if θ k l < 0 then -pds.prod (cPrev k) β α
           else 0)) =
      (θ k l / w β) *
        (if 0 < θ k l then pds.dest (cPrev k) β β
         else if θ k l < 0 then -pds.prod (cPrev k) β β
         else 0) := fun k ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β)]
    ring
  simp_rw [← hsplit, Finset.sum_sub_distrib]
  ring

/-- **(c) Unit column sums**: for a conservative PDS without self-exchange (`p_{α,α} = 0`), every
column of `mpdecMassMatrix` sums to `1`. -/
theorem mpdecMassMatrix_colSum_eq_one {S r : ℕ} {pds : ProductionDestructionSystem S}
    (hcons : pds.IsConservative) (hdiag : ∀ c α, pds.prod c α α = 0)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ)
    (w : Fin S → ℝ) (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) (β : Fin S) :
    ∑ α : Fin S, mpdecMassMatrix pds θ dt w cPrev l α β = 1 := by
  rw [mpdecMassMatrix_colSum_formula hcons]
  have hzero : ∀ k : Fin (r + 1),
      (θ k l / w β) *
        (if 0 < θ k l then pds.dest (cPrev k) β β
         else if θ k l < 0 then -pds.prod (cPrev k) β β
         else 0) = 0 := fun k ↦ by
    have hd : pds.dest (cPrev k) β β = 0 := by rw [← hcons (cPrev k) β β, hdiag]
    simp [hd, hdiag]
  simp [hzero]

/-- **(d1) Strict column diagonal dominance**: for a conservative PDS, `0 ≤ dt`, and `0 < w`,
`mpdecMassMatrix` is strictly column diagonally dominant. -/
theorem mpdecMassMatrix_isStrictlyColDiagDominant {S r : ℕ}
    {pds : ProductionDestructionSystem S} (hcons : pds.IsConservative)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) :
    (mpdecMassMatrix pds θ dt w cPrev l).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro β
  set M := mpdecMassMatrix pds θ dt w cPrev l
  have hZ := mpdecMassMatrix_isZMatrix pds θ hdt hw cPrev l
  have hdiag_pos := mpdecMassMatrix_diag_pos pds θ hdt hw cPrev l β
  rw [Matrix.offDiagColSum_def]
  have hoff_eq : ∑ α ∈ Finset.univ.erase β, ‖M α β‖ =
      -∑ α ∈ Finset.univ.erase β, M α β := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos (Finset.mem_erase.mp hα).1)]
  rw [hoff_eq, Real.norm_eq_abs, abs_of_pos hdiag_pos]
  have hcol := mpdecMassMatrix_colSum_formula hcons θ dt w cPrev l β
  have hself_nonneg : 0 ≤ ∑ k : Fin (r + 1),
      (θ k l / w β) *
        (if 0 < θ k l then pds.dest (cPrev k) β β
         else if θ k l < 0 then -pds.prod (cPrev k) β β
         else 0) :=
    Finset.sum_nonneg fun k _ ↦ mpdec_diag_term_nonneg pds hw (cPrev k) β β (θ k l)
  have hcol_ge : 1 ≤ M β β + ∑ α ∈ Finset.univ.erase β, M α β := by
    have hsplit : ∑ α : Fin S, M α β = M β β + ∑ α ∈ Finset.univ.erase β, M α β :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ β)).symm
    rw [← hsplit, hcol]
    nlinarith
  linarith

/-- **(d2) Nonsingular M-matrix property**: for a conservative PDS, `0 ≤ dt`, and `0 < w`,
`mpdecMassMatrix` is a nonsingular M-matrix (`Matrix.IsNonsingularMMatrix`). -/
theorem mpdecMassMatrix_isNonsingularMMatrix {S r : ℕ}
    {pds : ProductionDestructionSystem S} (hcons : pds.IsConservative)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1)) :
    (mpdecMassMatrix pds θ dt w cPrev l).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨mpdecMassMatrix_isZMatrix pds θ hdt hw cPrev l,
      Matrix.isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos
        (mpdecMassMatrix_isStrictlyColDiagDominant hcons θ hdt hw cPrev l)
        (mpdecMassMatrix_diag_pos pds θ hdt hw cPrev l)⟩

private theorem pos_of_isZMatrix_of_isPMatrix_of_mulVec_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hP : A.IsPMatrix)
    {b x : ι → ℝ} (hb : ∀ i, 0 < b i) (hAx : A *ᵥ x = b) :
    ∀ i, 0 < x i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  let z : ι → ℝ := fun i ↦ min (x i) 0
  have hz_nonpos : ∀ i, z i ≤ 0 := fun i ↦ min_le_right _ _
  have hz_le : ∀ i, z i ≤ x i := fun i ↦ min_le_left _ _
  by_cases hz0 : z = 0
  · have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by
      have hzi : min (x i) 0 = 0 := congrFun hz0 i
      exact le_of_eq_of_le hzi.symm (min_le_left _ _)
    have hxi₀ : x i₀ = 0 := le_antisymm hi₀ (hx_nonneg i₀)
    have hbi₀ : (A *ᵥ x) i₀ ≤ 0 := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hxi₀,
        mul_zero, zero_add]
      exact Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
        (hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm) (hx_nonneg j)
    linarith [congrFun hAx i₀, hb i₀]
  · obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos hz0
    have hzi_lt : z i < 0 := lt_of_le_of_ne (hz_nonpos i) fun h0 ↦ by
      rw [h0, zero_mul] at hi; exact lt_irrefl 0 hi
    have hAzi_lt : (A *ᵥ z) i < 0 := by
      by_contra hge
      push Not at hge
      have hle : z i * (A *ᵥ z) i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hz_nonpos i) hge
      linarith
    have hxi_lt : x i < 0 := (min_lt_iff.mp hzi_lt).resolve_right (lt_irrefl 0)
    have hzi_eq : z i = x i := min_eq_left hxi_lt.le
    have hAx_le : (A *ᵥ x) i ≤ (A *ᵥ z) i := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; rw [hzi_eq]
      · exact mul_le_mul_of_nonpos_left (hz_le j) (hZ.offDiag_nonpos (Ne.symm hji))
    linarith [congrFun hAx i, hb i]

/-- **(e) Unconditional positivity preservation**: for any `dt ≥ 0`, conservative PDS, and
positive denominators `w > 0`, if `𝕄 y = c^0` with `c^0 > 0`, then `y > 0` componentwise. -/
theorem mpdecMassMatrix_mulVec_pos_of_pos {S r : ℕ} {pds : ProductionDestructionSystem S}
    (hcons : pds.IsConservative) (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) {w : Fin S → ℝ} (hw : ∀ α : Fin S, 0 < w α)
    (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1))
    {c0 y : Fin S → ℝ} (hc0 : ∀ α : Fin S, 0 < c0 α)
    (hMy : mpdecMassMatrix pds θ dt w cPrev l *ᵥ y = c0) :
    ∀ α : Fin S, 0 < y α :=
  pos_of_isZMatrix_of_isPMatrix_of_mulVec_pos
    (mpdecMassMatrix_isZMatrix pds θ hdt hw cPrev l)
    (mpdecMassMatrix_isNonsingularMMatrix hcons θ hdt hw cPrev l).isPMatrix
    hc0 hMy

/-- **(f) Exact mass conservation**: for a conservative PDS without self-exchange, any solution
`𝕄 y = c^0` satisfies `∑_α y_α = ∑_α c^0_α`. -/
theorem mpdecMassMatrix_sum_eq {S r : ℕ} {pds : ProductionDestructionSystem S}
    (hcons : pds.IsConservative) (hdiag : ∀ c α, pds.prod c α α = 0)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ)
    (w : Fin S → ℝ) (cPrev : Fin (r + 1) → Fin S → ℝ) (l : Fin (r + 1))
    {c0 y : Fin S → ℝ}
    (hMy : mpdecMassMatrix pds θ dt w cPrev l *ᵥ y = c0) :
    ∑ α : Fin S, y α = ∑ α : Fin S, c0 α := by
  calc ∑ α : Fin S, y α
      = ∑ α : Fin S, (∑ β : Fin S, mpdecMassMatrix pds θ dt w cPrev l β α) * y α := by
        simp_rw [mpdecMassMatrix_colSum_eq_one hcons hdiag, one_mul]
    _ = ∑ α : Fin S, ∑ β : Fin S, mpdecMassMatrix pds θ dt w cPrev l β α * y α := by
        simp_rw [Finset.sum_mul]
    _ = ∑ β : Fin S, ∑ α : Fin S, mpdecMassMatrix pds θ dt w cPrev l β α * y α :=
        Finset.sum_comm
    _ = ∑ β : Fin S, (mpdecMassMatrix pds θ dt w cPrev l *ᵥ y) β := rfl
    _ = ∑ β : Fin S, c0 β := by rw [hMy]

/-- **(g) Equilibrium preservation**: if `w = c^0` with `c^0 > 0`, self-exchange vanishes, and
`pds.rhs (cPrev k) = 0` at every subnode `k`, then `𝕄 c^0 = c^0`. -/
theorem mpdecMassMatrix_mulVec_eq_self_of_rhs_zero {S r : ℕ}
    (pds : ProductionDestructionSystem S) (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ)
    {w c0 : Fin S → ℝ} (hw : w = c0) (hc0 : ∀ α : Fin S, 0 < c0 α)
    (cPrev : Fin (r + 1) → Fin S → ℝ)
    (hself : ∀ (k : Fin (r + 1)) (α : Fin S),
      pds.prod (cPrev k) α α = 0 ∧ pds.dest (cPrev k) α α = 0)
    (hrhs : ∀ (k : Fin (r + 1)) (α : Fin S), pds.rhs (cPrev k) α = 0)
    (l : Fin (r + 1)) :
    mpdecMassMatrix pds θ dt w cPrev l *ᵥ c0 = c0 := by
  subst hw
  rw [mpdecMassMatrix_mulVec_eq_iff pds θ dt (fun α ↦ (hc0 α).ne') cPrev hself,
    isMPDeCStageStep_iff]
  intro α
  have hinner : ∀ k : Fin (r + 1),
      ∑ β : Fin S,
        (pds.prod (cPrev k) α β *
            (w (patankarIndex β α (θ k l)) / w (patankarIndex β α (θ k l))) -
         pds.dest (cPrev k) α β *
            (w (patankarIndex α β (θ k l)) / w (patankarIndex α β (θ k l)))) = 0 := fun k ↦ by
    have hdiv : ∀ γ : Fin S, w γ / w γ = 1 := fun γ ↦ div_self (hc0 γ).ne'
    simp_rw [hdiv, mul_one]
    exact hrhs k α
  simp [hinner]

/-- Uniqueness of the equilibrium solution `y = c^0` when `pds` is conservative without
self-exchange, `0 ≤ dt`, `w = c^0 > 0`, and `pds.rhs (cPrev k) = 0` for every `k`. -/
theorem mpdecMassMatrix_eq_self_of_mulVec_eq_self_of_rhs_zero {S r : ℕ}
    {pds : ProductionDestructionSystem S} (hcons : pds.IsConservative)
    (hdiag : ∀ c α, pds.prod c α α = 0)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {w c0 y : Fin S → ℝ} (hw : w = c0) (hc0 : ∀ α : Fin S, 0 < c0 α)
    (cPrev : Fin (r + 1) → Fin S → ℝ)
    (hrhs : ∀ (k : Fin (r + 1)) (α : Fin S), pds.rhs (cPrev k) α = 0)
    (l : Fin (r + 1))
    (hMy : mpdecMassMatrix pds θ dt w cPrev l *ᵥ y = c0) :
    y = c0 := by
  have hself : ∀ (k : Fin (r + 1)) (α : Fin S),
      pds.prod (cPrev k) α α = 0 ∧ pds.dest (cPrev k) α α = 0 := fun k α ↦
    ⟨hdiag (cPrev k) α, by rw [← hcons (cPrev k) α α, hdiag]⟩
  have hM := mpdecMassMatrix_isNonsingularMMatrix hcons θ hdt (hw ▸ hc0) cPrev l
  have hself_eq := mpdecMassMatrix_mulVec_eq_self_of_rhs_zero pds θ dt hw hc0 cPrev hself hrhs l
  exact hM.isPMatrix.mulVec_injective (hMy.trans hself_eq.symm)

/-! ### 5. Remark 3.1 small-denominator desingularization -/

/-- Desingularized Patankar quotient `n / d` of Remark 3.1:
`0` if `d < 10^{-8}`, and `(2 d n) / (d^2 + max(d^2, 10^{-8}))` otherwise. -/
noncomputable def desingPatankarDiv (n d : ℝ) : ℝ :=
  if d < 1e-8 then 0 else (2 * d * n) / (d ^ 2 + max (d ^ 2) 1e-8)

/-- Definitional expansion of `desingPatankarDiv`. -/
theorem desingPatankarDiv_def (n d : ℝ) :
    desingPatankarDiv n d =
      if d < 1e-8 then 0 else (2 * d * n) / (d ^ 2 + max (d ^ 2) 1e-8) := by
  unfold desingPatankarDiv; rfl

/-- Below the threshold `d < 10^{-8}`, `desingPatankarDiv n d = 0`. -/
theorem desingPatankarDiv_eq_zero_of_lt (n : ℝ) {d : ℝ} (hd : d < 1e-8) :
    desingPatankarDiv n d = 0 := by
  rw [desingPatankarDiv_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

/-- Nonnegativity of the desingularized Patankar quotient whenever `0 ≤ n`. -/
theorem desingPatankarDiv_nonneg {n : ℝ} (hn : 0 ≤ n) (d : ℝ) :
    0 ≤ desingPatankarDiv n d := by
  rw [desingPatankarDiv_def]
  split_ifs with hd
  · exact le_rfl
  · have hd_ge : (1e-8 : ℝ) ≤ d := not_lt.mp hd
    have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num) hd_ge
    have hnum : 0 ≤ 2 * d * n := by positivity
    have hden : 0 < d ^ 2 + max (d ^ 2) 1e-8 := by
      have hmax : (0 : ℝ) < max (d ^ 2) 1e-8 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      linarith [sq_nonneg d]
    exact div_nonneg hnum hden.le

/-- Exact recovery `desingPatankarDiv n d = n / d` whenever `0 < d` and `10^{-8} ≤ d^2`. -/
theorem desingPatankarDiv_eq_div_of_sq_ge (n : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hdsq : (1e-8 : ℝ) ≤ d ^ 2) :
    desingPatankarDiv n d = n / d := by
  have hd_ge : (1e-8 : ℝ) ≤ d := by nlinarith
  rw [desingPatankarDiv_def, ite_eq_right_iff.mpr fun h ↦ absurd hd_ge (not_le.mpr h),
    max_eq_left hdsq]
  field_simp [hd0.ne']
  ring

/-- Exact recovery `desingPatankarDiv n d = n / d` for `10^{-4} ≤ d`
(since `(10^{-4})^2 = 10^{-8}`). -/
theorem desingPatankarDiv_eq_div (n : ℝ) {d : ℝ} (hd : (1e-4 : ℝ) ≤ d) :
    desingPatankarDiv n d = n / d :=
  desingPatankarDiv_eq_div_of_sq_ge n (lt_of_lt_of_le (by norm_num) hd) (by nlinarith)

end Papers.arxiv_2610_21857
