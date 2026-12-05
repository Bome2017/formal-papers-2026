module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2604_05167.Ellipsoids
public import Papers.arxiv_2604_05167.EnvelopeSensitivity
public import Papers.arxiv_2604_05167.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Base Zonal Security-Constrained Economic Dispatch (SCED) and Matrix Envelope Gradients

This module formalizes the zonal SCED specification, the base decoupled zonal SCED model, and
its Frobenius matrix envelope sensitivities in Lean with standard axioms:

1. **Zonal network and SCED specification** (`ZonalSCED`, `CoupledZonalSCED`): bus-to-zone and
   generator-to-zone partitions (`zonalBuses`, `zonalGens`), nodal and zonal loads (`zonalLoad`,
   `totalLoad`), generator offer costs and capacity limits, regional-to-zonal uncertainty
   allocation (`zoneExposure`), and tightened inter-zone transfer limits.
2. **Base zonal SCED model** (`scedBaseSet`, `scedObjectiveReal`, `scedObjective`,
   `scedReserveConstraint`, `decoupledSCEDFeasible`, `decoupledSCEDValue`): convexity,
   closedness, epigraph convexity, objective lower-boundedness, intrinsic-interior Slater
   characterization, exact identification with `robustValue` on ellipsoidal uncertainty sets
   (`decoupledSCEDValue_eq_robustValue`), and closed-form Frobenius envelope gradients
   (`decoupledSCED_envelopeShapeGrad_eq`, `decoupledSCED_envelopeRadiusGrad_eq`,
   `hasFDerivAt_decoupledSCEDValue_of_unique_dual`).
3. **Matrix vectorization and ellipsoidal support smoothness** (`vecToMat`, `matToVec`,
   `invertibleParamSet`, `ellipsoidSupportGrad`, `hasSupportSmoothness_ellipsoid`,
   `gradient_ellipsoid_support_eq`).

## Main declarations

- `Papers.arxiv_2604_05167.ZonalSCED`, `Papers.arxiv_2604_05167.CoupledZonalSCED`
- `Papers.arxiv_2604_05167.ZonalSCED.zonalBuses`,
  `Papers.arxiv_2604_05167.ZonalSCED.zonalGens`,
  `Papers.arxiv_2604_05167.ZonalSCED.zonalLoad`,
  `Papers.arxiv_2604_05167.ZonalSCED.totalLoad`,
  `Papers.arxiv_2604_05167.ZonalSCED.zoneExposure`
- `Papers.arxiv_2604_05167.dispatchOf`, `Papers.arxiv_2604_05167.reserveOf`,
  `Papers.arxiv_2604_05167.mkSCEDDecision`
- `Papers.arxiv_2604_05167.ZonalSCED.scedBaseSet`,
  `Papers.arxiv_2604_05167.ZonalSCED.scedObjective`,
  `Papers.arxiv_2604_05167.ZonalSCED.scedReserveConstraint`,
  `Papers.arxiv_2604_05167.ZonalSCED.decoupledSCEDFeasible`,
  `Papers.arxiv_2604_05167.ZonalSCED.decoupledSCEDValue`,
  `Papers.arxiv_2604_05167.ZonalSCED.decoupledSCEDValue_eq_robustValue`,
  `Papers.arxiv_2604_05167.ZonalSCED.decoupledSCED_envelopeShapeGrad_eq`,
  `Papers.arxiv_2604_05167.ZonalSCED.hasFDerivAt_decoupledSCEDValue_of_unique_dual`
- `Papers.arxiv_2604_05167.vecToMat`, `Papers.arxiv_2604_05167.matToVec`,
  `Papers.arxiv_2604_05167.invertibleParamSet`,
  `Papers.arxiv_2604_05167.ellipsoidSupportGrad`,
  `Papers.arxiv_2604_05167.hasSupportSmoothness_ellipsoid`,
  `Papers.arxiv_2604_05167.gradient_ellipsoid_support_eq`

## Source correspondence

- `Pre-print-2.tex`:
  - Section V.A (`\label{sec:application}`, Table `\ref{tab:zones}`): `ZonalSCED`, `zonalBuses`,
    `zonalGens`, `zonalLoad`, `totalLoad`, `zoneExposure`.
  - Section V.C: `scedBaseSet`, `scedObjective`,
    `scedReserveConstraint`, `decoupledSCEDFeasible`, `decoupledSCEDValue`,
    `decoupledSCEDValue_eq_robustValue`, `decoupledSCED_envelopeShapeGrad_eq`.
  - Section V.D: `CoupledZonalSCED`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

noncomputable section

/-! ### Section 1: Zonal Network and SCED Specification -/

/-- Specification of a single-period zonal security-constrained economic dispatch (SCED) instance
with `d` uncertainty factors, `n_z` zones, `n_b` buses, and `n_g` generators. -/
@[ext]
structure ZonalSCED (d n_z n_b n_g : ℕ) where
  /-- Assignment of each bus to a transmission zone. -/
  busZone : Fin n_b → Fin n_z
  /-- Assignment of each generator to a transmission zone. -/
  genZone : Fin n_g → Fin n_z
  /-- Deterministic nodal active-power demand at each bus. -/
  load : Fin n_b → ℝ
  /-- Linear active-power generation offer cost per generator. -/
  energyCost : Fin n_g → ℝ
  /-- Linear upward operating reserve offer cost per generator. -/
  reserveCost : Fin n_g → ℝ
  /-- Minimum active-power output limit per generator. -/
  genMin : Fin n_g → ℝ
  /-- Maximum active-power output limit per generator. -/
  genMax : Fin n_g → ℝ
  /-- Regional-to-zonal uncertainty allocation matrix `A ∈ ℝ^{n_z × d}`. -/
  alloc : Matrix (Fin n_z) (Fin d) ℝ

/-- Specification of a coupled zonal SCED instance augmenting `ZonalSCED` with a subset of
tightened zones and inter-zone net-transfer limits. -/
@[ext]
structure CoupledZonalSCED (d n_z n_b n_g : ℕ) extends ZonalSCED d n_z n_b n_g where
  /-- Subset of zones subject to explicit inter-zone net-transfer capacity limits. -/
  tightZones : Finset (Fin n_z)
  /-- Maximum allowable absolute net power export `T_z^max` per zone. -/
  transferMax : Fin n_z → ℝ

namespace ZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- The set of buses assigned to zone `z`. -/
def zonalBuses (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) : Finset (Fin n_b) :=
  univ.filter fun b ↦ S.busZone b = z

/-- Definitional characterization of `zonalBuses`. -/
theorem zonalBuses_def (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) :
    S.zonalBuses z = univ.filter fun b ↦ S.busZone b = z := rfl

/-- Membership characterization for `zonalBuses`. -/
@[simp, grind =]
theorem mem_zonalBuses_iff {S : ZonalSCED d n_z n_b n_g} {z : Fin n_z} {b : Fin n_b} :
    b ∈ S.zonalBuses z ↔ S.busZone b = z := by
  simp [zonalBuses]

/-- The set of generators assigned to zone `z`. -/
def zonalGens (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) : Finset (Fin n_g) :=
  univ.filter fun i ↦ S.genZone i = z

/-- Definitional characterization of `zonalGens`. -/
theorem zonalGens_def (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) :
    S.zonalGens z = univ.filter fun i ↦ S.genZone i = z := rfl

/-- Membership characterization for `zonalGens`. -/
@[simp, grind =]
theorem mem_zonalGens_iff {S : ZonalSCED d n_z n_b n_g} {z : Fin n_z} {i : Fin n_g} :
    i ∈ S.zonalGens z ↔ S.genZone i = z := by
  simp [zonalGens]

/-- Total nodal demand `D_z = ∑_{b ∈ B_z} D_b` in zone `z`. -/
def zonalLoad (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) : ℝ :=
  ∑ b ∈ S.zonalBuses z, S.load b

/-- Definitional characterization of `zonalLoad`. -/
theorem zonalLoad_def (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) :
    S.zonalLoad z = ∑ b ∈ S.zonalBuses z, S.load b := rfl

/-- System-wide total demand `∑_{b ∈ B} D_b`. -/
def totalLoad (S : ZonalSCED d n_z n_b n_g) : ℝ :=
  ∑ b : Fin n_b, S.load b

/-- Definitional characterization of `totalLoad`. -/
theorem totalLoad_def (S : ZonalSCED d n_z n_b n_g) :
    S.totalLoad = ∑ b : Fin n_b, S.load b := rfl

/-- Zonal demands partition system-wide total demand: `∑_{z ∈ Z} D_z = ∑_{b ∈ B} D_b`. -/
theorem sum_zonalLoad_eq_totalLoad (S : ZonalSCED d n_z n_b n_g) :
    ∑ z : Fin n_z, S.zonalLoad z = S.totalLoad := by
  simp only [zonalLoad_def, zonalBuses_def, totalLoad_def]
  rw [← Finset.sum_fiberwise_of_maps_to (g := S.busZone) (t := univ) fun _ _ ↦ mem_univ _]

/-- Zonal generator sums partition the system-wide generator sum. -/
theorem sum_zonalGens_eq_univ (S : ZonalSCED d n_z n_b n_g) (f : Fin n_g → ℝ) :
    ∑ z : Fin n_z, ∑ i ∈ S.zonalGens z, f i = ∑ i : Fin n_g, f i := by
  simp only [zonalGens_def]
  rw [← Finset.sum_fiberwise_of_maps_to (g := S.genZone) (t := univ) fun _ _ ↦ mem_univ _]

/-- Uncertainty exposure vector `A_z ∈ ℝ^d` of zone `z`, given by the `z`-th row of `S.alloc`. -/
def zoneExposure (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) : EuclideanSpace ℝ (Fin d) :=
  toEuclidean (S.alloc z)

/-- Definitional characterization of `zoneExposure`. -/
theorem zoneExposure_def (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) :
    S.zoneExposure z = toEuclidean (S.alloc z) := rfl

/-- Coordinate projection of `zoneExposure`. -/
@[simp, grind =]
theorem ofLp_zoneExposure (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) :
    (S.zoneExposure z).ofLp = S.alloc z := rfl

/-- Closed-form support function of the ellipsoidal uncertainty set `U_{L, ρ}` in direction
`zoneExposure z`: `σ_{U_{L, ρ}}(A_z) = ρ ‖Lᵀ A_z‖₂`. -/
theorem supportFun_ellipsoid_zoneExposure (S : ZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    (z : Fin n_z) :
    Convex.supportFun (uncertaintySet (ellipsoidUnitSet L) ρ) (S.zoneExposure z) =
      ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ := by
  have huniv : uncertaintySet (ellipsoidUnitSet L) ρ = ellipsoidSet L ρ := by
    ext u
    simp only [mem_uncertaintySet_iff, unitGauge_apply, gauge_ellipsoidUnitSet_eq,
      mem_ellipsoidSet_iff]
  rw [huniv, ellipsoid_support_eq hL hρ (S.zoneExposure z)]
  rfl

end ZonalSCED

/-! ### Section 2: Decision Vector Decomposition and Base Zonal SCED Model -/

section DecisionCoordinates

variable {n_g : ℕ}

/-- Extract the active-power dispatch vector `g : Fin n_g → ℝ` from a stacked SCED decision
vector `x ∈ EuclideanSpace ℝ (Fin (n_g + n_g))`. -/
def dispatchOf (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) : ℝ :=
  x (finSumFinEquiv (Sum.inl i))

/-- Definitional characterization of `dispatchOf`. -/
theorem dispatchOf_def (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) :
    dispatchOf x i = x (finSumFinEquiv (Sum.inl i)) := rfl

/-- Extract the operating-reserve vector `r : Fin n_g → ℝ` from a stacked SCED decision vector
`x ∈ EuclideanSpace ℝ (Fin (n_g + n_g))`. -/
def reserveOf (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) : ℝ :=
  x (finSumFinEquiv (Sum.inr i))

/-- Definitional characterization of `reserveOf`. -/
theorem reserveOf_def (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) :
    reserveOf x i = x (finSumFinEquiv (Sum.inr i)) := rfl

/-- Construct a stacked SCED decision vector `x = (g, r)` in
`EuclideanSpace ℝ (Fin (n_g + n_g))`. -/
def mkSCEDDecision (g r : Fin n_g → ℝ) : EuclideanSpace ℝ (Fin (n_g + n_g)) :=
  toEuclidean (Sum.elim g r ∘ finSumFinEquiv.symm)

/-- Definitional characterization of `mkSCEDDecision`. -/
theorem mkSCEDDecision_def (g r : Fin n_g → ℝ) :
    mkSCEDDecision g r = toEuclidean (Sum.elim g r ∘ finSumFinEquiv.symm) := rfl

@[simp, grind =]
theorem dispatchOf_mkSCEDDecision (g r : Fin n_g → ℝ) (i : Fin n_g) :
    dispatchOf (mkSCEDDecision g r) i = g i := by
  simp [dispatchOf_def, mkSCEDDecision_def]

@[simp, grind =]
theorem reserveOf_mkSCEDDecision (g r : Fin n_g → ℝ) (i : Fin n_g) :
    reserveOf (mkSCEDDecision g r) i = r i := by
  change Sum.elim g r (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = r i
  rw [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem mkSCEDDecision_dispatchOf_reserveOf (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    mkSCEDDecision (dispatchOf x) (reserveOf x) = x := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  cases s with
  | inl i =>
    change Sum.elim (dispatchOf x) (reserveOf x)
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = x (finSumFinEquiv (Sum.inl i))
    rw [Equiv.symm_apply_apply]
    rfl
  | inr i =>
    change Sum.elim (dispatchOf x) (reserveOf x)
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = x (finSumFinEquiv (Sum.inr i))
    rw [Equiv.symm_apply_apply]
    rfl

@[simp]
theorem dispatchOf_add (x y : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) :
    dispatchOf (x + y) i = dispatchOf x i + dispatchOf y i := by
  simp [dispatchOf_def]

@[simp]
theorem dispatchOf_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) :
    dispatchOf (c • x) i = c * dispatchOf x i := by
  simp [dispatchOf_def]

@[simp]
theorem reserveOf_add (x y : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) :
    reserveOf (x + y) i = reserveOf x i + reserveOf y i := by
  simp [reserveOf_def]

@[simp]
theorem reserveOf_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (i : Fin n_g) :
    reserveOf (c • x) i = c * reserveOf x i := by
  simp [reserveOf_def]

end DecisionCoordinates

namespace ZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- Deterministic feasible domain `X` of the base zonal SCED model (`eq:decoupled-sced`):
system-wide power balance `∑_{i ∈ G} g_i = ∑_{b ∈ B} D_b` and generator capacity/headroom limits
`g_min_i ≤ g_i ≤ g_max_i - r_i`, `0 ≤ r_i`. -/
def scedBaseSet (S : ZonalSCED d n_z n_b n_g) : Set (EuclideanSpace ℝ (Fin (n_g + n_g))) :=
  {x | (∑ i : Fin n_g, dispatchOf x i = S.totalLoad) ∧
    ∀ i : Fin n_g, S.genMin i ≤ dispatchOf x i ∧
      dispatchOf x i ≤ S.genMax i - reserveOf x i ∧ 0 ≤ reserveOf x i}

/-- Definitional characterization of `scedBaseSet`. -/
theorem scedBaseSet_def (S : ZonalSCED d n_z n_b n_g) :
    S.scedBaseSet = {x | (∑ i : Fin n_g, dispatchOf x i = S.totalLoad) ∧
      ∀ i : Fin n_g, S.genMin i ≤ dispatchOf x i ∧
        dispatchOf x i ≤ S.genMax i - reserveOf x i ∧ 0 ≤ reserveOf x i} := rfl

/-- Membership characterization for `scedBaseSet`. -/
@[simp, grind =]
theorem mem_scedBaseSet_iff {S : ZonalSCED d n_z n_b n_g}
    {x : EuclideanSpace ℝ (Fin (n_g + n_g))} :
    x ∈ S.scedBaseSet ↔ (∑ i : Fin n_g, dispatchOf x i = S.totalLoad) ∧
      ∀ i : Fin n_g, S.genMin i ≤ dispatchOf x i ∧
        dispatchOf x i ≤ S.genMax i - reserveOf x i ∧ 0 ≤ reserveOf x i := Iff.rfl

/-- Real-valued linear dispatch and reserve cost `∑_{i ∈ G} (c_i^g g_i + c_i^r r_i)`. -/
def scedObjectiveReal (S : ZonalSCED d n_z n_b n_g)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) : ℝ :=
  ∑ i : Fin n_g, (S.energyCost i * dispatchOf x i + S.reserveCost i * reserveOf x i)

/-- Definitional characterization of `scedObjectiveReal`. -/
theorem scedObjectiveReal_def (S : ZonalSCED d n_z n_b n_g)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    S.scedObjectiveReal x =
      ∑ i : Fin n_g, (S.energyCost i * dispatchOf x i + S.reserveCost i * reserveOf x i) := rfl

/-- Extended-real SCED objective function taking values in `WithTop ℝ`. -/
def scedObjective (S : ZonalSCED d n_z n_b n_g)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) : WithTop ℝ :=
  (S.scedObjectiveReal x : WithTop ℝ)

/-- Definitional characterization of `scedObjective`. -/
theorem scedObjective_def (S : ZonalSCED d n_z n_b n_g)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    S.scedObjective x = (S.scedObjectiveReal x : WithTop ℝ) := rfl

/-- Zonal operating reserve requirement `∑_{i ∈ G_z} r_i ≥ ρ ‖Lᵀ A_z‖₂` for all `z ∈ Z`. -/
def scedReserveConstraint (S : ZonalSCED d n_z n_b n_g) (L : Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) : Prop :=
  ∀ z : Fin n_z, ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ ≤ ∑ i ∈ S.zonalGens z, reserveOf x i

/-- Definitional characterization of `scedReserveConstraint`. -/
theorem scedReserveConstraint_def (S : ZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    S.scedReserveConstraint L ρ x ↔
      ∀ z : Fin n_z, ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ ≤
        ∑ i ∈ S.zonalGens z, reserveOf x i := Iff.rfl

/-- Primal feasible region of the base decoupled zonal SCED model (`eq:decoupled-sced`). -/
def decoupledSCEDFeasible (S : ZonalSCED d n_z n_b n_g) (L : Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin (n_g + n_g))) :=
  {x ∈ S.scedBaseSet | S.scedReserveConstraint L ρ x}

/-- Definitional characterization of `decoupledSCEDFeasible`. -/
theorem decoupledSCEDFeasible_def (S : ZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    S.decoupledSCEDFeasible L ρ = {x ∈ S.scedBaseSet | S.scedReserveConstraint L ρ x} := rfl

/-- Membership characterization for `decoupledSCEDFeasible`. -/
@[simp, grind =]
theorem mem_decoupledSCEDFeasible_iff {S : ZonalSCED d n_z n_b n_g}
    {L : Matrix (Fin d) (Fin d) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin (n_g + n_g))} :
    x ∈ S.decoupledSCEDFeasible L ρ ↔
      x ∈ S.scedBaseSet ∧ S.scedReserveConstraint L ρ x := Iff.rfl

/-- Optimal dispatch cost `V_decoupled(L, ρ)` of the base decoupled zonal SCED model in `EReal`. -/
def decoupledSCEDValue (S : ZonalSCED d n_z n_b n_g) (L : Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℝ) : EReal :=
  sInf ((fun x ↦ (S.scedObjective x).toEReal) '' S.decoupledSCEDFeasible L ρ)

/-- Definitional characterization of `decoupledSCEDValue`. -/
theorem decoupledSCEDValue_def (S : ZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    S.decoupledSCEDValue L ρ =
      sInf ((fun x ↦ (S.scedObjective x).toEReal) '' S.decoupledSCEDFeasible L ρ) := rfl

/-- Linearity of `scedObjectiveReal` under convex/linear combinations. -/
theorem scedObjectiveReal_comb (S : ZonalSCED d n_z n_b n_g)
    (x₁ x₂ : EuclideanSpace ℝ (Fin (n_g + n_g))) (t₁ t₂ : ℝ) :
    S.scedObjectiveReal (t₁ • x₁ + t₂ • x₂) =
      t₁ * S.scedObjectiveReal x₁ + t₂ * S.scedObjectiveReal x₂ := by
  simp only [scedObjectiveReal_def, dispatchOf_add, dispatchOf_smul, reserveOf_add,
    reserveOf_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The deterministic SCED feasible set `scedBaseSet` is convex. -/
theorem convex_scedBaseSet (S : ZonalSCED d n_z n_b n_g) : Convex ℝ S.scedBaseSet := by
  intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ ht
  rw [mem_scedBaseSet_iff] at hx₁ hx₂ ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [dispatchOf_add, dispatchOf_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx₁.1, hx₂.1, ← add_mul, ht, one_mul]
  · obtain ⟨hmin₁, hmax₁, hr₁⟩ := hx₁.2 i
    obtain ⟨hmin₂, hmax₂, hr₂⟩ := hx₂.2 i
    have hconst : S.genMin i = t₁ * S.genMin i + t₂ * S.genMin i := by
      rw [← add_mul, ht, one_mul]
    have hmaxc : S.genMax i = t₁ * S.genMax i + t₂ * S.genMax i := by
      rw [← add_mul, ht, one_mul]
    simp only [dispatchOf_add, dispatchOf_smul, reserveOf_add, reserveOf_smul]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

/-- The deterministic SCED feasible set `scedBaseSet` is closed. -/
theorem isClosed_scedBaseSet (S : ZonalSCED d n_z n_b n_g) : IsClosed S.scedBaseSet := by
  have hdisp_cont : ∀ i : Fin n_g,
      Continuous (fun x : EuclideanSpace ℝ (Fin (n_g + n_g)) ↦ dispatchOf x i) := fun i ↦
    (continuous_apply (finSumFinEquiv (Sum.inl i))).comp
      (EuclideanSpace.equiv (Fin (n_g + n_g)) ℝ).continuous
  have hres_cont : ∀ i : Fin n_g,
      Continuous (fun x : EuclideanSpace ℝ (Fin (n_g + n_g)) ↦ reserveOf x i) := fun i ↦
    (continuous_apply (finSumFinEquiv (Sum.inr i))).comp
      (EuclideanSpace.equiv (Fin (n_g + n_g)) ℝ).continuous
  have hset : S.scedBaseSet =
      {x | ∑ i : Fin n_g, dispatchOf x i = S.totalLoad} ∩
        ⋂ i : Fin n_g, ({x | S.genMin i ≤ dispatchOf x i} ∩
          {x | dispatchOf x i ≤ S.genMax i - reserveOf x i} ∩
          {x | 0 ≤ reserveOf x i}) := by
    ext x
    simp only [mem_scedBaseSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hb, hi⟩ ↦ ⟨hb, fun i ↦ ⟨⟨(hi i).1, (hi i).2.1⟩, (hi i).2.2⟩⟩,
      fun ⟨hb, hi⟩ ↦ ⟨hb, fun i ↦ ⟨(hi i).1.1, (hi i).1.2, (hi i).2⟩⟩⟩
  rw [hset]
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n_g + n_g)) ↦
      ∑ i : Fin n_g, dispatchOf x i) := by
    classical
    induction (univ : Finset (Fin n_g)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hdisp_cont i).add ih
  refine (isClosed_eq hsum_cont continuous_const).inter (isClosed_iInter fun i ↦ ?_)
  exact ((isClosed_le continuous_const (hdisp_cont i)).inter
    (isClosed_le (hdisp_cont i) (continuous_const.sub (hres_cont i)))).inter
    (isClosed_le continuous_const (hres_cont i))

/-- The real-valued SCED objective is convex on all of decision space. -/
theorem convexOn_scedObjective (S : ZonalSCED d n_z n_b n_g) :
    ConvexOn ℝ Set.univ S.scedObjectiveReal := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ _ _ _ ↦ ?_⟩
  rw [S.scedObjectiveReal_comb x₁ x₂ t₁ t₂, smul_eq_mul, smul_eq_mul]

/-- The epigraph of `scedObjective` is convex. -/
theorem convex_epigraph_scedObjective (S : ZonalSCED d n_z n_b n_g) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin (n_g + n_g)) × ℝ |
      S.scedObjective p.1 ≤ (p.2 : WithTop ℝ)} := by
  rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ t₁ t₂ ht₁ ht₂ _
  simp only [scedObjective_def, mem_ofPred_eq, WithTop.coe_le_coe] at hr₁ hr₂ ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [S.scedObjectiveReal_comb x₁ x₂ t₁ t₂]
  nlinarith

/-- The SCED objective is bounded below on `scedBaseSet`. -/
theorem bddBelow_scedObjective_on_scedBaseSet (S : ZonalSCED d n_z n_b n_g) :
    ∃ M : ℝ, ∀ x ∈ S.scedBaseSet, (M : WithTop ℝ) ≤ S.scedObjective x := by
  let M : ℝ := ∑ i : Fin n_g,
    (min (S.energyCost i * S.genMin i) (S.energyCost i * S.genMax i) +
      min 0 (S.reserveCost i * (S.genMax i - S.genMin i)))
  refine ⟨M, fun x hx ↦ ?_⟩
  rw [scedObjective_def, WithTop.coe_le_coe]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hmin, hmax, hr⟩ := (mem_scedBaseSet_iff.1 hx).2 i
  have hg_hi : dispatchOf x i ≤ S.genMax i := by linarith
  have hr_hi : reserveOf x i ≤ S.genMax i - S.genMin i := by linarith
  have he_le : min (S.energyCost i * S.genMin i) (S.energyCost i * S.genMax i) ≤
      S.energyCost i * dispatchOf x i := by
    rcases le_total 0 (S.energyCost i) with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hmin hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hg_hi hc)
  have hr_le : min 0 (S.reserveCost i * (S.genMax i - S.genMin i)) ≤
      S.reserveCost i * reserveOf x i := by
    rcases le_total 0 (S.reserveCost i) with hc | hc
    · exact (min_le_left _ _).trans (mul_nonneg hc hr)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hr_hi hc)
  linarith

/-- Any dispatch/reserve vector satisfying power balance and strict generator bounds lies in the
intrinsic interior of `scedBaseSet`. -/
theorem mem_intrinsicInterior_scedBaseSet (S : ZonalSCED d n_z n_b n_g)
    {x : EuclideanSpace ℝ (Fin (n_g + n_g))}
    (hbal : ∑ i : Fin n_g, dispatchOf x i = S.totalLoad)
    (hstrict : ∀ i : Fin n_g,
      S.genMin i < dispatchOf x i ∧
        dispatchOf x i < S.genMax i - reserveOf x i ∧
        0 < reserveOf x i) :
    x ∈ intrinsicInterior ℝ S.scedBaseSet := by
  have hx_mem : x ∈ S.scedBaseSet :=
    ⟨hbal, fun i ↦ ⟨(hstrict i).1.le, (hstrict i).2.1.le, (hstrict i).2.2.le⟩⟩
  let H : Set (EuclideanSpace ℝ (Fin (n_g + n_g))) :=
    {y | ∑ i : Fin n_g, dispatchOf y i = S.totalLoad}
  let U : Set (EuclideanSpace ℝ (Fin (n_g + n_g))) :=
    {y | ∀ i : Fin n_g, S.genMin i < dispatchOf y i ∧
      dispatchOf y i < S.genMax i - reserveOf y i ∧ 0 < reserveOf y i}
  have hdisp_cont : ∀ i : Fin n_g,
      Continuous (fun y : EuclideanSpace ℝ (Fin (n_g + n_g)) ↦ dispatchOf y i) := fun i ↦
    (continuous_apply (finSumFinEquiv (Sum.inl i))).comp
      (EuclideanSpace.equiv (Fin (n_g + n_g)) ℝ).continuous
  have hres_cont : ∀ i : Fin n_g,
      Continuous (fun y : EuclideanSpace ℝ (Fin (n_g + n_g)) ↦ reserveOf y i) := fun i ↦
    (continuous_apply (finSumFinEquiv (Sum.inr i))).comp
      (EuclideanSpace.equiv (Fin (n_g + n_g)) ℝ).continuous
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin n_g, ({y | S.genMin i < dispatchOf y i} ∩
        {y | dispatchOf y i < S.genMax i - reserveOf y i} ∩
        {y | 0 < reserveOf y i}) := by
      ext y
      simp only [U, mem_ofPred_eq, mem_iInter, mem_inter_iff]
      exact ⟨fun hi i ↦ ⟨⟨(hi i).1, (hi i).2.1⟩, (hi i).2.2⟩,
        fun hi i ↦ ⟨(hi i).1.1, (hi i).1.2, (hi i).2⟩⟩
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    exact ((isOpen_lt continuous_const (hdisp_cont i)).inter
      (isOpen_lt (hdisp_cont i) (continuous_const.sub (hres_cont i)))).inter
      (isOpen_lt continuous_const (hres_cont i))
  let Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n_g + n_g))) :=
    { carrier := H
      smul_vsub_vadd_mem' := fun c z₁ z₂ z₃ hz₁ hz₂ hz₃ ↦ by
        simp only [H, mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, sub_eq_add_neg,
          ← neg_one_smul ℝ z₂, dispatchOf_add, dispatchOf_smul, Finset.sum_add_distrib,
          ← Finset.mul_sum] at hz₁ hz₂ hz₃ ⊢
        rw [hz₁, hz₂, hz₃]
        ring }
  have hspanQ : affineSpan ℝ S.scedBaseSet ≤ Q :=
    affineSpan_le.2 fun z hz ↦ (mem_scedBaseSet_iff.1 hz).1
  rw [mem_intrinsicInterior]
  refine ⟨⟨x, subset_affineSpan ℝ S.scedBaseSet hx_mem⟩, ?_, rfl⟩
  have hpre_open : IsOpen ((↑) ⁻¹' U : Set (affineSpan ℝ S.scedBaseSet)) :=
    hU_open.preimage continuous_subtype_val
  have hsub : ((↑) ⁻¹' U : Set (affineSpan ℝ S.scedBaseSet)) ⊆
      ((↑) ⁻¹' S.scedBaseSet : Set (affineSpan ℝ S.scedBaseSet)) := by
    rintro ⟨y, hy_span⟩ hyU
    have hyH : y ∈ H := hspanQ hy_span
    exact ⟨hyH, fun i ↦ ⟨(hyU i).1.le, (hyU i).2.1.le, (hyU i).2.2.le⟩⟩
  exact interior_mono hsub (hpre_open.interior_eq.symm ▸ hstrict)

/-- Constraint left-hand side `a_z(x) = -∑_{i ∈ G_z} r_i` for the decoupled zonal SCED. -/
def decoupledReserveLHS (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) : ℝ :=
  -(∑ i ∈ S.zonalGens z, reserveOf x i)

/-- Definitional characterization of `decoupledReserveLHS`. -/
theorem decoupledReserveLHS_def (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    S.decoupledReserveLHS z x = -(∑ i ∈ S.zonalGens z, reserveOf x i) := rfl

/-- Each decoupled reserve constraint function `decoupledReserveLHS z` is convex (affine). -/
theorem convexOn_decoupledReserveLHS (S : ZonalSCED d n_z n_b n_g) (z : Fin n_z) :
    ConvexOn ℝ S.scedBaseSet (S.decoupledReserveLHS z) := by
  refine ⟨S.convex_scedBaseSet, fun x₁ _ x₂ _ t₁ t₂ _ _ _ ↦ ?_⟩
  simp only [decoupledReserveLHS_def, reserveOf_add, reserveOf_smul, Finset.sum_add_distrib,
    ← Finset.mul_sum, smul_eq_mul]
  linarith

/-- Exact identification of `decoupledSCEDFeasible` with `robustFeasible` on `ellipsoidUnitSet`. -/
theorem decoupledSCEDFeasible_eq_robustFeasible (S : ZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ) :
    S.decoupledSCEDFeasible L ρ =
      robustFeasible S.scedBaseSet S.decoupledReserveLHS S.zoneExposure 0
        (ellipsoidUnitSet L) ρ := by
  ext x
  simp only [mem_decoupledSCEDFeasible_iff, mem_robustFeasible_iff, scedReserveConstraint_def,
    decoupledReserveLHS_def, Pi.zero_apply, S.supportFun_ellipsoid_zoneExposure hL hρ]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact identification of `decoupledSCEDValue` with `robustValue` on `ellipsoidUnitSet`. -/
theorem decoupledSCEDValue_eq_robustValue (S : ZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ) :
    S.decoupledSCEDValue L ρ =
      robustValue S.scedBaseSet S.scedObjective S.decoupledReserveLHS S.zoneExposure 0
        (ellipsoidUnitSet L) ρ := by
  rw [decoupledSCEDValue_def, robustValue_def, S.decoupledSCEDFeasible_eq_robustFeasible hL hρ]

end ZonalSCED

/-! ### Section 3: Matrix Vectorization and Ellipsoidal Envelope Gradients -/

section MatrixEnvelope

/-- Reshape a flat Euclidean vector `θ ∈ EuclideanSpace ℝ (Fin (d * d))` into a `d × d` matrix. -/
def vecToMat {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d * d))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ θ (finProdFinEquiv (i, j))

/-- Definitional characterization of `vecToMat`. -/
theorem vecToMat_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d * d))) :
    vecToMat θ = Matrix.of fun i j ↦ θ (finProdFinEquiv (i, j)) := rfl

@[simp, grind =]
theorem vecToMat_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d * d))) (i j : Fin d) :
    vecToMat θ i j = θ (finProdFinEquiv (i, j)) := rfl

/-- Flatten a `d × d` real matrix `L` into `EuclideanSpace ℝ (Fin (d * d))`. -/
def matToVec {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) : EuclideanSpace ℝ (Fin (d * d)) :=
  toEuclidean fun k ↦ L (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Definitional characterization of `matToVec`. -/
theorem matToVec_def {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    matToVec L =
      toEuclidean fun k ↦ L (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp]
theorem vecToMat_matToVec {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    vecToMat (matToVec L) = L := by
  ext i j
  simp only [vecToMat_def, matToVec_def, Matrix.of_apply, ofLp_toEuclidean,
    Equiv.symm_apply_apply]

@[simp]
theorem matToVec_vecToMat {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d * d))) :
    matToVec (vecToMat θ) = θ := by
  ext k
  simp only [matToVec_def, vecToMat_def, ofLp_toEuclidean, Matrix.of_apply, Prod.mk.eta,
    Equiv.apply_symm_apply]

@[simp]
theorem vecToMat_add {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (d * d))) :
    vecToMat (θ₁ + θ₂) = vecToMat θ₁ + vecToMat θ₂ := by
  ext i j; simp

@[simp]
theorem vecToMat_smul {d : ℕ} (c : ℝ) (θ : EuclideanSpace ℝ (Fin (d * d))) :
    vecToMat (c • θ) = c • vecToMat θ := by
  ext i j; simp

/-- Open parameter domain of invertible `d × d` matrices in `EuclideanSpace ℝ (Fin (d * d))`. -/
def invertibleParamSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d * d))) :=
  {θ | IsUnit (vecToMat θ)}

/-- Definitional characterization of `invertibleParamSet`. -/
theorem invertibleParamSet_def (d : ℕ) :
    invertibleParamSet d = {θ | IsUnit (vecToMat θ)} := rfl

/-- Membership characterization for `invertibleParamSet`. -/
@[simp, grind =]
theorem mem_invertibleParamSet_iff {d : ℕ} {θ : EuclideanSpace ℝ (Fin (d * d))} :
    θ ∈ invertibleParamSet d ↔ IsUnit (vecToMat θ) := Iff.rfl

/-- Every lower-triangular Cholesky factor `L` lies in `invertibleParamSet d`. -/
theorem matToVec_mem_invertibleParamSet {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) : matToVec L ∈ invertibleParamSet d := by
  rw [mem_invertibleParamSet_iff, vecToMat_matToVec]
  exact hL.isUnit

/-- `invertibleParamSet d` is open in `EuclideanSpace ℝ (Fin (d * d))`. -/
theorem isOpen_invertibleParamSet (d : ℕ) : IsOpen (invertibleParamSet d) := by
  have hcont_entry : ∀ i j : Fin d,
      Continuous (fun θ : EuclideanSpace ℝ (Fin (d * d)) ↦ vecToMat θ i j) := fun i j ↦
    (continuous_apply (finProdFinEquiv (i, j))).comp
      (EuclideanSpace.equiv (Fin (d * d)) ℝ).continuous
  have hdet_cont : Continuous (fun θ : EuclideanSpace ℝ (Fin (d * d)) ↦ (vecToMat θ).det) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    classical
    induction (univ : Finset (Equiv.Perm (Fin d))) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert σ s hσ ih =>
      simp only [Finset.sum_insert hσ]
      have hprod : Continuous (fun θ : EuclideanSpace ℝ (Fin (d * d)) ↦
          ∏ i : Fin d, vecToMat θ (σ i) i) := by
        induction (univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert i t hi iht =>
          simp only [Finset.prod_insert hi]
          exact (hcont_entry (σ i) i).mul iht
      exact (continuous_const.mul hprod).add ih
  have hset : invertibleParamSet d =
      (fun θ : EuclideanSpace ℝ (Fin (d * d)) ↦ (vecToMat θ).det) ⁻¹' {0}ᶜ := by
    ext θ
    simp only [mem_invertibleParamSet_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [hset]
  exact isOpen_compl_singleton.preimage hdet_cont

/-- The unit ellipsoid `ellipsoidUnitSet M` is an origin convex body for every invertible
matrix `M`. -/
theorem isOriginConvexBody_ellipsoidUnitSet_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : Convex.IsOriginConvexBody (ellipsoidUnitSet M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hmul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  refine ⟨?_, convex_ellipsoidUnitSet M, zero_mem_interior_ellipsoidUnitSet M⟩
  let mulL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ toEuclidean (M *ᵥ v.ofLp)
        map_add' := fun x y ↦ by
          change toEuclidean (M *ᵥ (x.ofLp + y.ofLp)) =
            toEuclidean (M *ᵥ x.ofLp) + toEuclidean (M *ᵥ y.ofLp)
          rw [Matrix.mulVec_add, map_add]
        map_smul' := fun c x ↦ by
          change toEuclidean (M *ᵥ (c • x.ofLp)) = c • toEuclidean (M *ᵥ x.ofLp)
          rw [Matrix.mulVec_smul, map_smul] }
  have himg : ellipsoidUnitSet M = mulL '' Metric.closedBall 0 1 := by
    ext u
    simp only [mem_ellipsoidUnitSet_iff, ellipsoidGauge_def, Set.mem_image,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hu
      refine ⟨toEuclidean (M⁻¹ *ᵥ u.ofLp), hu, ?_⟩
      change toEuclidean (M *ᵥ (M⁻¹ *ᵥ u.ofLp)) = u
      simp [Matrix.mulVec_mulVec, hmul_inv]
    · rintro ⟨v, hv, rfl⟩
      change ‖toEuclidean (M⁻¹ *ᵥ (M *ᵥ v.ofLp))‖ ≤ 1
      simpa [Matrix.mulVec_mulVec, hinv_mul] using hv
  rw [himg]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image mulL.continuous

/-- Closed-form matrix gradient of the ellipsoidal support function `L ↦ σ_{U_{L, ρ}}(w)`:
`(ρ / ‖Lᵀ w‖₂) • (w wᵀ L)` for `w ≠ 0` and `0` for `w = 0`. -/
def ellipsoidSupportGrad {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  if w = 0 then 0 else
    (ρ / ‖toEuclidean (Lᵀ *ᵥ w.ofLp)‖) • (Matrix.vecMulVec w.ofLp w.ofLp * L)

/-- Definitional characterization of `ellipsoidSupportGrad`. -/
theorem ellipsoidSupportGrad_def {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ellipsoidSupportGrad L ρ w = if w = 0 then 0 else
      (ρ / ‖toEuclidean (Lᵀ *ᵥ w.ofLp)‖) • (Matrix.vecMulVec w.ofLp w.ofLp * L) := rfl

@[simp]
theorem ellipsoidSupportGrad_zero {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    ellipsoidSupportGrad L ρ 0 = 0 := by
  simp [ellipsoidSupportGrad_def]

@[simp]
theorem ellipsoidSupportGrad_of_ne_zero {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    ellipsoidSupportGrad L ρ w =
      (ρ / ‖toEuclidean (Lᵀ *ᵥ w.ofLp)‖) • (Matrix.vecMulVec w.ofLp w.ofLp * L) := by
  simp [ellipsoidSupportGrad_def, hw]

/-- On `invertibleParamSet d`, the ellipsoidal support function is smooth (`C^1`) in the matrix
parameters for every direction `w`. -/
theorem hasSupportSmoothness_ellipsoid {d m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    HasSupportSmoothness (invertibleParamSet d)
      (fun θ' ↦ ellipsoidUnitSet (vecToMat θ')) w := by
  intro j ρ hρ
  by_cases hw : w j = 0
  · have hzero : (fun θ' : EuclideanSpace ℝ (Fin (d * d)) ↦
        Convex.supportFun (uncertaintySet (ellipsoidUnitSet (vecToMat θ')) ρ) (w j)) =
        fun _ ↦ 0 := by
      ext θ'
      rw [hw]
      exact Convex.supportFun_zero_right ⟨0, by simp [mem_uncertaintySet_iff, hρ.le]⟩
    rw [hzero]
    exact contDiffOn_const
  · let linMap : EuclideanSpace ℝ (Fin (d * d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (LinearMap.toContinuousLinearMap
        { toFun := fun θ' ↦ toEuclidean ((vecToMat θ')ᵀ *ᵥ (w j).ofLp)
          map_add' := fun θ₁ θ₂ ↦ by
            rw [vecToMat_add, Matrix.transpose_add, Matrix.add_mulVec, map_add]
          map_smul' := fun c θ' ↦ by
            change toEuclidean ((vecToMat (c • θ'))ᵀ *ᵥ (w j).ofLp) =
              c • toEuclidean ((vecToMat θ')ᵀ *ᵥ (w j).ofLp)
            rw [vecToMat_smul, Matrix.transpose_smul, Matrix.smul_mulVec, map_smul] })
    have hcd_all : ContDiffOn ℝ 1
        (fun θ' : EuclideanSpace ℝ (Fin (d * d)) ↦ ρ * ‖linMap θ'‖) (invertibleParamSet d) := by
      intro θ' hθ'
      have hne : linMap θ' ≠ 0 := by
        intro h0
        have hmul0 : (vecToMat θ')ᵀ *ᵥ (w j).ofLp = 0 :=
          funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h0
        have hdet : IsUnit (vecToMat θ').det :=
          (Matrix.isUnit_iff_isUnit_det (vecToMat θ')).mp hθ'
        have hinvt : (vecToMat θ')⁻¹ᵀ * (vecToMat θ')ᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
        have hw0 : (w j).ofLp = 0 := by
          calc (w j).ofLp = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (w j).ofLp :=
                (Matrix.one_mulVec _).symm
            _ = ((vecToMat θ')⁻¹ᵀ * (vecToMat θ')ᵀ) *ᵥ (w j).ofLp := by rw [hinvt]
            _ = (vecToMat θ')⁻¹ᵀ *ᵥ ((vecToMat θ')ᵀ *ᵥ (w j).ofLp) :=
                (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
        exact hw (by ext i; exact congrFun hw0 i)
      exact ((contDiffAt_norm ℝ hne).comp θ' linMap.contDiff.contDiffAt).const_smul
        ρ |>.contDiffWithinAt
    refine hcd_all.congr fun θ' hθ' ↦ ?_
    have huniv : uncertaintySet (ellipsoidUnitSet (vecToMat θ')) ρ =
        ellipsoidSet (vecToMat θ') ρ := by
      ext u
      simp only [mem_uncertaintySet_iff, unitGauge_apply, gauge_ellipsoidUnitSet_eq,
        mem_ellipsoidSet_iff]
    rw [huniv, ellipsoid_support_eq_of_isUnit hθ' hρ (w j)]
    rfl

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

/-- Local Frobenius topological space instance for `d × d` real matrices. -/
local instance (priority := 1100) instTopMatrixFrob {d : ℕ} :
    TopologicalSpace (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Local Frobenius additive commutative monoid instance for `d × d` real matrices. -/
local instance (priority := 1100) instAddCommMonoidMatrixFrob {d : ℕ} :
    AddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toAddCommMonoid

/-- Local Frobenius normed space instance for `d × d` real matrices. -/
local instance (priority := 1100) instNormedSpaceMatrixFrob {d : ℕ} :
    NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  @InnerProductSpace.toNormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace

/-- Local Frobenius real module instance for `d × d` real matrices. -/
local instance (priority := 1100) instModuleMatrixFrob {d : ℕ} :
    Module ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  (@InnerProductSpace.toNormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace).toModule

/-- Local Frobenius completeness instance for `d × d` real matrices. -/
local instance (priority := 1100) instCompleteSpaceMatrixFrob {d : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
  @complete_of_proper (Matrix (Fin d) (Fin d) ℝ)
    Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace
    (@FiniteDimensional.proper ℝ _ (Matrix (Fin d) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace _
      Module.Finite.matrix)

private lemma frobenius_inner_eq_euclidean_inner {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, B⟫_ℝ = ⟪matToVec A, matToVec B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [matToVec_def, ofLp_toEuclidean, dotProduct, star_trivial]
  rw [← Fintype.sum_equiv finProdFinEquiv (fun p ↦ A p.1 p.2 * B p.1 p.2)
    (fun k ↦ B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
      A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)]
  · exact (Fintype.sum_prod_type fun p : Fin d × Fin d ↦ A p.1 p.2 * B p.1 p.2).symm
  · intro p
    simp [mul_comm]

private lemma frobenius_norm_eq_euclidean_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ = ‖matToVec A‖ := by
  have hsq : ‖A‖ ^ 2 = ‖matToVec A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_inner_eq_euclidean_inner]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq

private def vecToMatCLM {d : ℕ} :
    EuclideanSpace ℝ (Fin (d * d)) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ({ toFun := vecToMat
     map_add' := fun θ₁ θ₂ ↦ by
       have h1 : vecToMat (θ₁ + θ₂) =
           Matrix.of (fun i j ↦ vecToMat θ₁ i j + vecToMat θ₂ i j) := by
         ext i j; simp
       rw [h1]
       refine ext_inner_right ℝ fun B ↦ ?_
       rw [inner_add_left, Matrix.frobenius_real_inner_eq_sum_mul,
         Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
         ← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun i _ ↦ ?_
       rw [← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun j _ ↦ ?_
       simp only [Matrix.of_apply]
       ring
     map_smul' := fun c θ ↦ by
       have h1 : vecToMat (c • θ) =
           Matrix.of (fun i j ↦ c * vecToMat θ i j) := by
         ext i j; simp
       rw [h1, RingHom.id_apply]
       refine ext_inner_right ℝ fun B ↦ ?_
       rw [inner_smul_left, conj_trivial, Matrix.frobenius_real_inner_eq_sum_mul,
         Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _ ↦ ?_
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun j _ ↦ ?_
       simp only [Matrix.of_apply]
       ring } :
    EuclideanSpace ℝ (Fin (d * d)) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ).mkContinuous 1 fun θ ↦ by
      change ‖vecToMat θ‖ ≤ 1 * ‖θ‖
      rw [one_mul, frobenius_norm_eq_euclidean_norm, matToVec_vecToMat]

private lemma vecToMatCLM_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d * d))) :
    vecToMatCLM θ = vecToMat θ := rfl

/-- Identification of the Euclidean parameter gradient of the ellipsoidal support function at
`matToVec L` with `matToVec (ellipsoidSupportGrad L ρ w)`. -/
theorem gradient_ellipsoid_support_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun θ' : EuclideanSpace ℝ (Fin (d * d)) ↦
      Convex.supportFun (uncertaintySet (ellipsoidUnitSet (vecToMat θ')) ρ) w) (matToVec L) =
      matToVec (ellipsoidSupportGrad L ρ w) := by
  by_cases hw : w = 0
  · subst hw
    have hzero : (fun θ' : EuclideanSpace ℝ (Fin (d * d)) ↦
        Convex.supportFun (uncertaintySet (ellipsoidUnitSet (vecToMat θ')) ρ) 0) =
        fun _ ↦ 0 := by
      ext θ'
      exact Convex.supportFun_zero_right ⟨0, by simp [mem_uncertaintySet_iff, hρ.le]⟩
    rw [hzero, (hasGradientAt_const (matToVec L) (0 : ℝ)).gradient, ellipsoidSupportGrad_zero]
    ext k
    simp [matToVec_def]
  · have hgrad_mat := hasGradientAt_ellipsoid_support hL (ρ := ρ) hw
    have hfd_mat : HasFDerivAt
        (fun M : Matrix (Fin d) (Fin d) ℝ ↦
          ρ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Mᵀ *ᵥ w.ofLp)‖)
        (InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin d) ℝ)
          ((ρ / ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖) •
            (Matrix.vecMulVec w.ofLp w.ofLp * L))) L :=
      hasGradientAt_iff_hasFDerivAt.1 hgrad_mat
    have hfd_mat' : HasFDerivAt
        (fun M : Matrix (Fin d) (Fin d) ℝ ↦
          ρ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Mᵀ *ᵥ w.ofLp)‖)
        (InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin d) ℝ)
          ((ρ / ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖) •
            (Matrix.vecMulVec w.ofLp w.ofLp * L)))
        (vecToMatCLM (matToVec L)) := by
      rw [vecToMatCLM_apply, vecToMat_matToVec]
      exact hfd_mat
    have hcomp := hfd_mat'.comp (matToVec L) vecToMatCLM.hasFDerivAt
    have h_ev : (fun θ' : EuclideanSpace ℝ (Fin (d * d)) ↦
        Convex.supportFun (uncertaintySet (ellipsoidUnitSet (vecToMat θ')) ρ) w) =ᶠ[𝓝 (matToVec L)]
        (fun θ' : EuclideanSpace ℝ (Fin (d * d)) ↦
          ρ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm ((vecToMat θ')ᵀ *ᵥ w.ofLp)‖) := by
      filter_upwards [(isOpen_invertibleParamSet d).mem_nhds
        (matToVec_mem_invertibleParamSet hL)] with θ' hθ'
      have huniv : uncertaintySet (ellipsoidUnitSet (vecToMat θ')) ρ =
          ellipsoidSet (vecToMat θ') ρ := by
        ext u
        simp only [mem_uncertaintySet_iff, unitGauge_apply, gauge_ellipsoidUnitSet_eq,
          mem_ellipsoidSet_iff]
      rw [huniv, ellipsoid_support_eq_of_isUnit hθ' hρ w]
    have hgrad_euc : HasGradientAt
        (fun θ' : EuclideanSpace ℝ (Fin (d * d)) ↦
          Convex.supportFun (uncertaintySet (ellipsoidUnitSet (vecToMat θ')) ρ) w)
        (matToVec (ellipsoidSupportGrad L ρ w)) (matToVec L) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hcomp.congr_of_eventuallyEq h_ev).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun h ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        vecToMatCLM_apply, ellipsoidSupportGrad_of_ne_zero L ρ hw]
      rw [frobenius_inner_eq_euclidean_inner, matToVec_vecToMat]
      rfl
    exact hgrad_euc.gradient

end FrobeniusBridge

end MatrixEnvelope

namespace ZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- Closed-form matrix envelope gradient (`eq:grad-sigma-L` / Section V.C) for the decoupled
zonal SCED: `vecToMat (envelopeShapeGrad ...) = ∑ z, μ z • ellipsoidSupportGrad L ρ (A_z)`. -/
theorem decoupledSCED_envelopeShapeGrad_eq (S : ZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin n_z → ℝ) :
    vecToMat (envelopeShapeGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
      S.zoneExposure (matToVec L) ρ μ) =
      ∑ z : Fin n_z, μ z • ellipsoidSupportGrad L ρ (S.zoneExposure z) := by
  rw [envelopeShapeGrad_apply]
  ext i j
  simp only [vecToMat_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, gradient_ellipsoid_support_eq hL hρ, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [matToVec_def, ofLp_toEuclidean, Equiv.symm_apply_apply]

/-- Closed-form radius envelope derivative for the decoupled zonal SCED:
`envelopeRadiusGrad ... = ∑ z, μ z * ‖Lᵀ A_z‖₂`. -/
theorem decoupledSCED_envelopeRadiusGrad_eq (S : ZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) (μ : Fin n_z → ℝ) :
    envelopeRadiusGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
      S.zoneExposure (matToVec L) μ =
      ∑ z : Fin n_z, μ z * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ := by
  rw [envelopeRadiusGrad_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 := S.supportFun_ellipsoid_zoneExposure hL zero_lt_one z
  rw [vecToMat_matToVec, h1, one_mul]

/-- Joint Fréchet differentiability of the decoupled zonal SCED optimal value function with
respect to `(vecToMat θ', r)` at `(matToVec L, ρ)` when the dual multiplier `μStar` is unique. -/
theorem hasFDerivAt_decoupledSCEDValue_of_unique_dual (S : ZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    {μStar : Fin n_z → ℝ}
    (hslater : HasSlaterCondition S.scedBaseSet S.scedObjective S.decoupledReserveLHS
      S.zoneExposure 0 (ellipsoidUnitSet L) ρ)
    (hμ : μStar ∈ dualOptimizerSet S.scedBaseSet S.scedObjective S.decoupledReserveLHS
      S.zoneExposure 0 (ellipsoidUnitSet L) ρ)
    (huniq : Subsingleton (dualOptimizerSet S.scedBaseSet S.scedObjective S.decoupledReserveLHS
      S.zoneExposure 0 (ellipsoidUnitSet L) ρ)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (d * d)) × ℝ ↦
        (S.decoupledSCEDValue (vecToMat q.1) q.2).toReal)
      ((innerSL ℝ (envelopeShapeGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
        S.zoneExposure (matToVec L) ρ μStar)).coprod
        (envelopeRadiusGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
          S.zoneExposure (matToVec L) μStar • ContinuousLinearMap.id ℝ ℝ))
      (matToVec L, ρ) := by
  have hθ_int : matToVec L ∈ interior (invertibleParamSet d) :=
    (isOpen_invertibleParamSet d).interior_eq.symm ▸ matToVec_mem_invertibleParamSet hL
  have hC : ∀ θ' ∈ invertibleParamSet d,
      Convex.IsOriginConvexBody (ellipsoidUnitSet (vecToMat θ')) :=
    fun _ hθ' ↦ isOriginConvexBody_ellipsoidUnitSet_of_isUnit hθ'
  have hfd := hasFDerivAt_robustValue_of_unique_dual hθ_int hC hρ S.convex_scedBaseSet
    S.convex_epigraph_scedObjective S.convexOn_decoupledReserveLHS
    (by simpa [vecToMat_matToVec] using hslater)
    (hasSupportSmoothness_ellipsoid S.zoneExposure)
    (by simpa [vecToMat_matToVec] using hμ)
    (by simpa [vecToMat_matToVec] using huniq)
  have h_ev : (fun q : EuclideanSpace ℝ (Fin (d * d)) × ℝ ↦
      (S.decoupledSCEDValue (vecToMat q.1) q.2).toReal) =ᶠ[𝓝 (matToVec L, ρ)]
      (fun q : EuclideanSpace ℝ (Fin (d * d)) × ℝ ↦
        (robustValue S.scedBaseSet S.scedObjective S.decoupledReserveLHS S.zoneExposure 0
          (ellipsoidUnitSet (vecToMat q.1)) q.2).toReal) := by
    have hnhds : (invertibleParamSet d ×ˢ Set.Ioi (0 : ℝ)) ∈ 𝓝 (matToVec L, ρ) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod ((isOpen_invertibleParamSet d).mem_nhds
        (matToVec_mem_invertibleParamSet hL)) (isOpen_Ioi.mem_nhds hρ)
    filter_upwards [hnhds] with q ⟨hq1, hq2⟩
    congr 1
    rw [decoupledSCEDValue_def, robustValue_def]
    congr 2
    ext x
    have huniv : uncertaintySet (ellipsoidUnitSet (vecToMat q.1)) q.2 =
        ellipsoidSet (vecToMat q.1) q.2 := by
      ext u
      simp only [mem_uncertaintySet_iff, unitGauge_apply, gauge_ellipsoidUnitSet_eq,
        mem_ellipsoidSet_iff]
    rw [mem_decoupledSCEDFeasible_iff, mem_robustFeasible_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
    rw [decoupledReserveLHS_def, Pi.zero_apply, huniv,
      ellipsoid_support_eq_of_isUnit hq1 hq2 (S.zoneExposure z)]
    change (q.2 * ‖toEuclidean ((vecToMat q.1)ᵀ *ᵥ S.alloc z)‖ ≤
      ∑ i ∈ S.zonalGens z, reserveOf x i) ↔
      -(∑ i ∈ S.zonalGens z, reserveOf x i) +
        q.2 * ‖toEuclidean ((vecToMat q.1)ᵀ *ᵥ S.alloc z)‖ ≤ 0
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hfd.congr_of_eventuallyEq h_ev

end ZonalSCED

end

end Papers.arxiv_2604_05167
