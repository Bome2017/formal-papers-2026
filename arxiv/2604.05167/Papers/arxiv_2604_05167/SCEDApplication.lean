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
public import Papers.arxiv_2604_05167.ZonalSCED

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Finset.Card

/-!
# Coupled Security-Constrained Economic Dispatch (SCED) with Transfer Constraints

This module formalizes the coupled zonal SCED formulation with inter-zone transfer limits, its
combined dual envelope gradient formula, ex-ante transfer limit feasibility, and a non-degenerate
two-zone analytical witness in Lean with standard axioms:

1. **Coupled SCED with inter-zone transfer constraints** (`coupledTransferConstraint`,
   `coupledSCEDFeasible`, `coupledSCEDValue`): exact reformulations of robust absolute-value
   transfer limits into two linear support inequalities (`coupledTransferConstraint_iff_two_ineqs`,
   `coupledTransferConstraint_iff_forall_ellipsoid`), identification with `robustValue` over
   `n_z + 2 * tightZones.card` constraints (`coupledSCEDValue_eq_robustValue`), the coupled
   envelope gradient formula with combined dual weights (`combinedDualWeight`,
   `coupledSCED_envelopeShapeGrad_eq`, `coupledSCED_envelopeRadiusGrad_eq`,
   `hasFDerivAt_coupledSCEDValue_of_unique_dual`), ex-ante transfer limit feasibility
   (`exAnteTransferLimit`, `exAnteTransferLimit_feasible`), and cost monotonicity under coupling
   (`decoupledSCEDValue_le_coupledSCEDValue`).
2. **Non-degenerate two-zone coupled SCED instance** (`twoZoneCoupledSCED`,
   `twoZoneCoupledSCED_slater_and_optimality`): concrete verification of joint Slater
   feasibility, strict cost increase under transfer coupling, unique dual attainment with strictly
   positive combined dual weights, and closed-form Fréchet differentiability of the coupled SCED
   value function.

## Main declarations

- `Papers.arxiv_2604_05167.ZonalSCED.zonalNetExport`
- `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledTransferConstraint`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledTransferConstraint_iff_forall_ellipsoid`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledTransferConstraint_iff_two_ineqs`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledSCEDFeasible`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledSCEDValue`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledSCEDValue_eq_robustValue`,
  `Papers.arxiv_2604_05167.combinedDualWeight`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledSCED_envelopeShapeGrad_eq`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.coupledSCED_envelopeRadiusGrad_eq`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.hasFDerivAt_coupledSCEDValue_of_unique_dual`
- `Papers.arxiv_2604_05167.ZonalSCED.exAnteTransferLimit`,
  `Papers.arxiv_2604_05167.ZonalSCED.exAnteTransferLimit_feasible`,
  `Papers.arxiv_2604_05167.CoupledZonalSCED.decoupledSCEDValue_le_coupledSCEDValue`
- `Papers.arxiv_2604_05167.twoZoneCoupledSCED`,
  `Papers.arxiv_2604_05167.twoZoneCoupledSCED_slater_and_optimality`

## Source correspondence

- `Pre-print-2.tex`:
  - Section V.D:
    `coupledTransferConstraint`, `coupledTransferConstraint_iff_forall_ellipsoid`,
    `coupledTransferConstraint_iff_two_ineqs`, `coupledSCEDValue_eq_robustValue`,
    `combinedDualWeight`, `coupledSCED_envelopeShapeGrad_eq`,
    `coupledSCED_envelopeRadiusGrad_eq`, `hasFDerivAt_coupledSCEDValue_of_unique_dual`,
    `exAnteTransferLimit`, `exAnteTransferLimit_feasible`,
    `decoupledSCEDValue_le_coupledSCEDValue`.
  - Appendix E (`\label{app:zonal-reserve}`, Tables `\ref{tab:decoupled}` and
    `\ref{tab:tau-sweep}`): decoupled zonal benchmark specialization and cost comparison against
    coupled dispatch.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

noncomputable section

/-! ### Section 1: Coupled SCED with Inter-Zone Transfer Constraints -/

namespace ZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- Zonal net active-power export `∑_{i ∈ G_z} g_i - D_z` for zone `z`. -/
def zonalNetExport (S : ZonalSCED d n_z n_b n_g)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (z : Fin n_z) : ℝ :=
  (∑ i ∈ S.zonalGens z, dispatchOf x i) - S.zonalLoad z

/-- Definitional characterization of `zonalNetExport`. -/
theorem zonalNetExport_def (S : ZonalSCED d n_z n_b n_g)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) (z : Fin n_z) :
    S.zonalNetExport x z = (∑ i ∈ S.zonalGens z, dispatchOf x i) - S.zonalLoad z := rfl

end ZonalSCED

namespace CoupledZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- Inter-zone transfer constraint (`eq:coupled-sced`):
`|∑_{i ∈ G_z} g_i - D_z| + ρ ‖Lᵀ A_z‖₂ ≤ T_z^max` for every tightened zone `z ∈ Z_tight`. -/
def coupledTransferConstraint (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) : Prop :=
  ∀ z ∈ S.tightZones,
    |S.zonalNetExport x z| + ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ ≤ S.transferMax z

/-- Definitional characterization of `coupledTransferConstraint`. -/
theorem coupledTransferConstraint_def (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    S.coupledTransferConstraint L ρ x ↔
      ∀ z ∈ S.tightZones,
        |S.zonalNetExport x z| + ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ ≤ S.transferMax z :=
  Iff.rfl

/-- Robust worst-case realization equivalence (`lem:robust-abs` for centrally symmetric
ellipsoids): the coupled transfer constraint holds if and only if
`∀ u ∈ U_{L, ρ}, |(∑_{i ∈ G_z} g_i - D_z) + ⟪A_z, u⟫| ≤ T_z^max` for all `z ∈ Z_tight`. -/
theorem coupledTransferConstraint_iff_forall_ellipsoid (S : CoupledZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    S.coupledTransferConstraint L ρ x ↔
      ∀ z ∈ S.tightZones, ∀ u ∈ ellipsoidSet L ρ,
        |S.zonalNetExport x z + ⟪S.zoneExposure z, u⟫_ℝ| ≤ S.transferMax z := by
  have huniv : uncertaintySet (ellipsoidUnitSet L) ρ = ellipsoidSet L ρ := by
    ext u
    simp only [mem_uncertaintySet_iff, unitGauge_apply, gauge_ellipsoidUnitSet_eq,
      mem_ellipsoidSet_iff]
  have hne : (ellipsoidSet L ρ).Nonempty := by
    rw [← huniv, uncertaintySet_eq_smul (isOriginConvexBody_ellipsoidUnitSet hL) hρ]
    exact (ellipsoidUnitSet_nonempty L).smul_set
  have hbdd : Bornology.IsBounded (ellipsoidSet L ρ) := by
    rw [← huniv]
    exact (isCompact_uncertaintySet (isOriginConvexBody_ellipsoidUnitSet hL) ρ).isBounded
  have hsymm : ∀ u ∈ ellipsoidSet L ρ, -u ∈ ellipsoidSet L ρ := by
    intro u hu
    have hneg : -u ∈ -ellipsoidSet L ρ := Set.neg_mem_neg.2 hu
    rwa [centrallySymmetric_ellipsoidSet] at hneg
  refine forall₂_congr fun z _ ↦ ?_
  rw [forall_abs_inner_le_iff_of_centrallySymmetric hne hbdd hsymm, ← huniv,
    S.supportFun_ellipsoid_zoneExposure hL hρ z]

/-- Two-sided linear inequality reformulation of the coupled transfer constraint (`lem:robust-abs`
/ Section V.D): `|∑_{i ∈ G_z} g_i - D_z| + ρ ‖Lᵀ A_z‖₂ ≤ T_z^max` holds if and only if both
`(∑_{i ∈ G_z} g_i - D_z) + ρ ‖Lᵀ A_z‖₂ ≤ T_z^max` and
`-(∑_{i ∈ G_z} g_i - D_z) + ρ ‖Lᵀ A_z‖₂ ≤ T_z^max` hold. -/
theorem coupledTransferConstraint_iff_two_ineqs (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) :
    S.coupledTransferConstraint L ρ x ↔
      ∀ z ∈ S.tightZones,
        (S.zonalNetExport x z + ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ ≤ S.transferMax z) ∧
        (-S.zonalNetExport x z + ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ ≤ S.transferMax z) := by
  refine forall₂_congr fun z _ ↦ ?_
  set r : ℝ := ρ * ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖
  constructor
  · intro h
    have habs : |S.zonalNetExport x z| ≤ S.transferMax z - r := by linarith
    obtain ⟨h1, h2⟩ := abs_le.1 habs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have habs : |S.zonalNetExport x z| ≤ S.transferMax z - r :=
      abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- Primal feasible region of the coupled zonal SCED model (`eq:coupled-sced`). -/
def coupledSCEDFeasible (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin (n_g + n_g))) :=
  {x ∈ S.toZonalSCED.decoupledSCEDFeasible L ρ | S.coupledTransferConstraint L ρ x}

/-- Definitional characterization of `coupledSCEDFeasible`. -/
theorem coupledSCEDFeasible_def (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    S.coupledSCEDFeasible L ρ =
      {x ∈ S.toZonalSCED.decoupledSCEDFeasible L ρ | S.coupledTransferConstraint L ρ x} := rfl

/-- Membership characterization for `coupledSCEDFeasible`. -/
@[simp, grind =]
theorem mem_coupledSCEDFeasible_iff {S : CoupledZonalSCED d n_z n_b n_g}
    {L : Matrix (Fin d) (Fin d) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin (n_g + n_g))} :
    x ∈ S.coupledSCEDFeasible L ρ ↔
      x ∈ S.toZonalSCED.decoupledSCEDFeasible L ρ ∧ S.coupledTransferConstraint L ρ x :=
  Iff.rfl

/-- Optimal dispatch cost `V_coupled(L, ρ)` of the coupled zonal SCED model (`eq:coupled-sced`)
in `EReal`. -/
def coupledSCEDValue (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) : EReal :=
  sInf ((fun x ↦ (S.toZonalSCED.scedObjective x).toEReal) '' S.coupledSCEDFeasible L ρ)

/-- Definitional characterization of `coupledSCEDValue`. -/
theorem coupledSCEDValue_def (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    S.coupledSCEDValue L ρ =
      sInf ((fun x ↦ (S.toZonalSCED.scedObjective x).toEReal) '' S.coupledSCEDFeasible L ρ) :=
  rfl

/-- Canonical equivalence indexing the `n_z + 2 * tightZones.card` robust constraints of the
coupled SCED (`Fin n_z` reserve constraints plus upper and lower transfer bounds on
`tightZones`). -/
def coupledConstraintEquiv (S : CoupledZonalSCED d n_z n_b n_g) :
    (Fin n_z ⊕ (S.tightZones ⊕ S.tightZones)) ≃ Fin (n_z + 2 * S.tightZones.card) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    ring)

/-- Constraint left-hand side `a_j(x)` for the coupled SCED across all `n_z + 2 * tightZones.card`
constraints. -/
def coupledLHS (S : CoupledZonalSCED d n_z n_b n_g)
    (j : Fin (n_z + 2 * S.tightZones.card)) (x : EuclideanSpace ℝ (Fin (n_g + n_g))) : ℝ :=
  match S.coupledConstraintEquiv.symm j with
  | Sum.inl z => -(∑ i ∈ S.zonalGens z, reserveOf x i)
  | Sum.inr (Sum.inl z) => S.zonalNetExport x z.1
  | Sum.inr (Sum.inr z) => -S.zonalNetExport x z.1

/-- Constraint uncertainty direction `w_j` for the coupled SCED across all
`n_z + 2 * tightZones.card` constraints. -/
def coupledDir (S : CoupledZonalSCED d n_z n_b n_g)
    (j : Fin (n_z + 2 * S.tightZones.card)) : EuclideanSpace ℝ (Fin d) :=
  match S.coupledConstraintEquiv.symm j with
  | Sum.inl z => S.zoneExposure z
  | Sum.inr (Sum.inl z) => S.zoneExposure z.1
  | Sum.inr (Sum.inr z) => S.zoneExposure z.1

/-- Constraint right-hand side `b_j` for the coupled SCED across all `n_z + 2 * tightZones.card`
constraints. -/
def coupledRHS (S : CoupledZonalSCED d n_z n_b n_g)
    (j : Fin (n_z + 2 * S.tightZones.card)) : ℝ :=
  match S.coupledConstraintEquiv.symm j with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl z) => S.transferMax z.1
  | Sum.inr (Sum.inr z) => S.transferMax z.1

/-- Each coupled constraint left-hand side `coupledLHS j` is convex (affine) on `scedBaseSet`. -/
theorem convexOn_coupledLHS (S : CoupledZonalSCED d n_z n_b n_g)
    (j : Fin (n_z + 2 * S.tightZones.card)) :
    ConvexOn ℝ S.scedBaseSet (S.coupledLHS j) := by
  refine ⟨S.convex_scedBaseSet, fun x₁ _ x₂ _ t₁ t₂ _ _ ht ↦ ?_⟩
  simp only [coupledLHS, smul_eq_mul]
  cases S.coupledConstraintEquiv.symm j with
  | inl z =>
    simp only [reserveOf_add, reserveOf_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  | inr s =>
    cases s with
    | inl z =>
      simp only [ZonalSCED.zonalNetExport_def, dispatchOf_add, dispatchOf_smul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hload : S.zonalLoad z.1 = t₁ * S.zonalLoad z.1 + t₂ * S.zonalLoad z.1 := by
        rw [← add_mul, ht, one_mul]
      linarith
    | inr z =>
      simp only [ZonalSCED.zonalNetExport_def, dispatchOf_add, dispatchOf_smul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hload : S.zonalLoad z.1 = t₁ * S.zonalLoad z.1 + t₂ * S.zonalLoad z.1 := by
        rw [← add_mul, ht, one_mul]
      linarith

/-- Exact identification of `coupledSCEDFeasible` with `robustFeasible` over
`n_z + 2 * tightZones.card` constraints on `ellipsoidUnitSet`. -/
theorem coupledSCEDFeasible_eq_robustFeasible (S : CoupledZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ) :
    S.coupledSCEDFeasible L ρ =
      robustFeasible S.scedBaseSet S.coupledLHS S.coupledDir S.coupledRHS
        (ellipsoidUnitSet L) ρ := by
  ext x
  simp only [mem_coupledSCEDFeasible_iff, ZonalSCED.mem_decoupledSCEDFeasible_iff,
    ZonalSCED.scedReserveConstraint_def, S.coupledTransferConstraint_iff_two_ineqs,
    mem_robustFeasible_iff]
  constructor
  · rintro ⟨⟨hx_base, hres⟩, htrans⟩
    refine ⟨hx_base, fun j ↦ ?_⟩
    simp only [coupledLHS, coupledDir, coupledRHS]
    cases S.coupledConstraintEquiv.symm j with
    | inl z =>
      rw [S.supportFun_ellipsoid_zoneExposure hL hρ z]
      linarith [hres z]
    | inr s =>
      cases s with
      | inl z =>
        rw [S.supportFun_ellipsoid_zoneExposure hL hρ z.1]
        exact (htrans z.1 z.2).1
      | inr z =>
        rw [S.supportFun_ellipsoid_zoneExposure hL hρ z.1]
        exact (htrans z.1 z.2).2
  · rintro ⟨hx_base, hrob⟩
    refine ⟨⟨hx_base, fun z ↦ ?_⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
    · have h0 := hrob (S.coupledConstraintEquiv (Sum.inl z))
      simp only [coupledLHS, coupledDir, coupledRHS, Equiv.symm_apply_apply,
        S.supportFun_ellipsoid_zoneExposure hL hρ z] at h0
      linarith
    · have h1 := hrob (S.coupledConstraintEquiv (Sum.inr (Sum.inl ⟨z, hz⟩)))
      simp only [coupledLHS, coupledDir, coupledRHS, Equiv.symm_apply_apply,
        S.supportFun_ellipsoid_zoneExposure hL hρ z] at h1
      exact h1
    · have h2 := hrob (S.coupledConstraintEquiv (Sum.inr (Sum.inr ⟨z, hz⟩)))
      simp only [coupledLHS, coupledDir, coupledRHS, Equiv.symm_apply_apply,
        S.supportFun_ellipsoid_zoneExposure hL hρ z] at h2
      exact h2

/-- Exact identification of `coupledSCEDValue` with `robustValue` on `ellipsoidUnitSet`. -/
theorem coupledSCEDValue_eq_robustValue (S : CoupledZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ) :
    S.coupledSCEDValue L ρ =
      robustValue S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir S.coupledRHS
        (ellipsoidUnitSet L) ρ := by
  rw [coupledSCEDValue_def, robustValue_def, S.coupledSCEDFeasible_eq_robustFeasible hL hρ]

end CoupledZonalSCED

/-! ### Section 2: Coupled Envelope Gradient Formula (`eq:coupled-gradient`) -/

/-- Combined dual weight `μ_z + λ_z` in (`eq:coupled-gradient`), where `λ_z = λ_{z,+} + λ_{z,-}`
for tightened zones `z ∈ tightZones` and `λ_z = 0` for `z ∉ tightZones`. -/
def combinedDualWeight {n_z : ℕ} (tightZones : Finset (Fin n_z)) (μ : Fin n_z → ℝ)
    (lamPlus lamMinus : tightZones → ℝ) (z : Fin n_z) : ℝ :=
  μ z + if hz : z ∈ tightZones then lamPlus ⟨z, hz⟩ + lamMinus ⟨z, hz⟩ else 0

/-- Definitional characterization of `combinedDualWeight`. -/
theorem combinedDualWeight_def {n_z : ℕ} (tightZones : Finset (Fin n_z)) (μ : Fin n_z → ℝ)
    (lamPlus lamMinus : tightZones → ℝ) (z : Fin n_z) :
    combinedDualWeight tightZones μ lamPlus lamMinus z =
      μ z + if hz : z ∈ tightZones then lamPlus ⟨z, hz⟩ + lamMinus ⟨z, hz⟩ else 0 := rfl

@[simp]
theorem combinedDualWeight_of_mem {n_z : ℕ} {tightZones : Finset (Fin n_z)} (μ : Fin n_z → ℝ)
    (lamPlus lamMinus : tightZones → ℝ) {z : Fin n_z} (hz : z ∈ tightZones) :
    combinedDualWeight tightZones μ lamPlus lamMinus z =
      μ z + (lamPlus ⟨z, hz⟩ + lamMinus ⟨z, hz⟩) := by
  simp [combinedDualWeight_def, hz]

@[simp]
theorem combinedDualWeight_of_notMem {n_z : ℕ} {tightZones : Finset (Fin n_z)} (μ : Fin n_z → ℝ)
    (lamPlus lamMinus : tightZones → ℝ) {z : Fin n_z} (hz : z ∉ tightZones) :
    combinedDualWeight tightZones μ lamPlus lamMinus z = μ z := by
  simp [combinedDualWeight_def, hz]

namespace CoupledZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- Extract the zonal reserve shadow prices `μ : Fin n_z → ℝ` from a full coupled dual vector. -/
def reserveDualOf (S : CoupledZonalSCED d n_z n_b n_g)
    (ν : Fin (n_z + 2 * S.tightZones.card) → ℝ) (z : Fin n_z) : ℝ :=
  ν (S.coupledConstraintEquiv (Sum.inl z))

/-- Extract the upper transfer shadow prices `λ_+` on `S.tightZones`. -/
def transferUpperDualOf (S : CoupledZonalSCED d n_z n_b n_g)
    (ν : Fin (n_z + 2 * S.tightZones.card) → ℝ) (z : S.tightZones) : ℝ :=
  ν (S.coupledConstraintEquiv (Sum.inr (Sum.inl z)))

/-- Extract the lower transfer shadow prices `λ_-` on `S.tightZones`. -/
def transferLowerDualOf (S : CoupledZonalSCED d n_z n_b n_g)
    (ν : Fin (n_z + 2 * S.tightZones.card) → ℝ) (z : S.tightZones) : ℝ :=
  ν (S.coupledConstraintEquiv (Sum.inr (Sum.inr z)))

private lemma sum_coupled_weights {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (S : CoupledZonalSCED d n_z n_b n_g) (ν : Fin (n_z + 2 * S.tightZones.card) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → M) :
    (∑ j : Fin (n_z + 2 * S.tightZones.card), ν j • g (S.coupledDir j)) =
      ∑ z : Fin n_z, combinedDualWeight S.tightZones (S.reserveDualOf ν)
        (S.transferUpperDualOf ν) (S.transferLowerDualOf ν) z • g (S.zoneExposure z) := by
  rw [← Equiv.sum_comp S.coupledConstraintEquiv (fun j ↦ ν j • g (S.coupledDir j))]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h_inl : (∑ z : Fin n_z,
      ν (S.coupledConstraintEquiv (Sum.inl z)) •
        g (S.coupledDir (S.coupledConstraintEquiv (Sum.inl z)))) =
      ∑ z : Fin n_z, S.reserveDualOf ν z • g (S.zoneExposure z) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [reserveDualOf, coupledDir]
  have h_inrl : (∑ z : S.tightZones,
      ν (S.coupledConstraintEquiv (Sum.inr (Sum.inl z))) •
        g (S.coupledDir (S.coupledConstraintEquiv (Sum.inr (Sum.inl z))))) =
      ∑ z ∈ S.tightZones.attach, S.transferUpperDualOf ν z • g (S.zoneExposure z.1) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [transferUpperDualOf, coupledDir]
  have h_inrr : (∑ z : S.tightZones,
      ν (S.coupledConstraintEquiv (Sum.inr (Sum.inr z))) •
        g (S.coupledDir (S.coupledConstraintEquiv (Sum.inr (Sum.inr z))))) =
      ∑ z ∈ S.tightZones.attach, S.transferLowerDualOf ν z • g (S.zoneExposure z.1) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [transferLowerDualOf, coupledDir]
  rw [h_inl, h_inrl, h_inrr]
  have h_tight : (∑ z : Fin n_z,
      (if hz : z ∈ S.tightZones then
        S.transferUpperDualOf ν ⟨z, hz⟩ + S.transferLowerDualOf ν ⟨z, hz⟩ else 0) •
        g (S.zoneExposure z)) =
      (∑ z ∈ S.tightZones.attach, S.transferUpperDualOf ν z • g (S.zoneExposure z.1)) +
      (∑ z ∈ S.tightZones.attach, S.transferLowerDualOf ν z • g (S.zoneExposure z.1)) := by
    rw [← Finset.sum_add_distrib]
    have h_attach : (∑ z ∈ S.tightZones.attach,
        (S.transferUpperDualOf ν z • g (S.zoneExposure z.1) +
          S.transferLowerDualOf ν z • g (S.zoneExposure z.1))) =
        ∑ z ∈ S.tightZones.attach,
          (if hz : z.1 ∈ S.tightZones then
            S.transferUpperDualOf ν ⟨z.1, hz⟩ + S.transferLowerDualOf ν ⟨z.1, hz⟩ else 0) •
            g (S.zoneExposure z.1) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [z.2, ↓reduceDIte, add_smul]
    rw [h_attach, Finset.sum_attach S.tightZones (fun z ↦
      (if hz : z ∈ S.tightZones then
        S.transferUpperDualOf ν ⟨z, hz⟩ + S.transferLowerDualOf ν ⟨z, hz⟩ else 0) •
        g (S.zoneExposure z))]
    exact (Finset.sum_subset (Finset.subset_univ S.tightZones) fun z _ hz ↦ by
      simp [hz]).symm
  rw [← h_tight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [combinedDualWeight_def, add_smul]

/-- **Coupled Envelope Gradient Formula (`eq:coupled-gradient`)**:
the matrix envelope shape gradient of the coupled SCED collapses to the zonal sum weighted by
the combined dual multiplier `μ_z + λ_z`, where `λ_z = λ_{z,+} + λ_{z,-}` for `z ∈ tightZones`
and `λ_z = 0` otherwise. -/
theorem coupledSCED_envelopeShapeGrad_eq (S : CoupledZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    (ν : Fin (n_z + 2 * S.tightZones.card) → ℝ) :
    vecToMat (envelopeShapeGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
      S.coupledDir (matToVec L) ρ ν) =
      ∑ z : Fin n_z, combinedDualWeight S.tightZones (S.reserveDualOf ν)
        (S.transferUpperDualOf ν) (S.transferLowerDualOf ν) z •
        ellipsoidSupportGrad L ρ (S.zoneExposure z) := by
  rw [envelopeShapeGrad_apply]
  simp_rw [gradient_ellipsoid_support_eq hL hρ]
  have hsum := sum_coupled_weights S ν (fun w ↦ matToVec (ellipsoidSupportGrad L ρ w))
  rw [hsum]
  ext i j
  simp only [vecToMat_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [matToVec_def, ofLp_toEuclidean, Equiv.symm_apply_apply]

/-- Coupled envelope radius derivative collapsed to zonal combined dual weights:
`envelopeRadiusGrad ... = ∑ z, (μ_z + λ_z) * ‖Lᵀ A_z‖₂`. -/
theorem coupledSCED_envelopeRadiusGrad_eq (S : CoupledZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular)
    (ν : Fin (n_z + 2 * S.tightZones.card) → ℝ) :
    envelopeRadiusGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
      S.coupledDir (matToVec L) ν =
      ∑ z : Fin n_z, combinedDualWeight S.tightZones (S.reserveDualOf ν)
        (S.transferUpperDualOf ν) (S.transferLowerDualOf ν) z *
        ‖toEuclidean (Lᵀ *ᵥ S.alloc z)‖ := by
  rw [envelopeRadiusGrad_apply]
  have hsum := sum_coupled_weights S ν
    (fun w ↦ Convex.supportFun (uncertaintySet (ellipsoidUnitSet (vecToMat (matToVec L))) 1) w)
  simp only [smul_eq_mul] at hsum ⊢
  rw [hsum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 := S.supportFun_ellipsoid_zoneExposure hL zero_lt_one z
  rw [vecToMat_matToVec, h1, one_mul]

/-- Joint Fréchet differentiability of the coupled SCED optimal value function with respect to
`(vecToMat θ', r)` at `(matToVec L, ρ)` when the coupled dual multiplier `νStar` is unique. -/
theorem hasFDerivAt_coupledSCEDValue_of_unique_dual (S : CoupledZonalSCED d n_z n_b n_g)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    {νStar : Fin (n_z + 2 * S.tightZones.card) → ℝ}
    (hslater : HasSlaterCondition S.scedBaseSet S.scedObjective S.coupledLHS
      S.coupledDir S.coupledRHS (ellipsoidUnitSet L) ρ)
    (hν : νStar ∈ dualOptimizerSet S.scedBaseSet S.scedObjective S.coupledLHS
      S.coupledDir S.coupledRHS (ellipsoidUnitSet L) ρ)
    (huniq : Subsingleton (dualOptimizerSet S.scedBaseSet S.scedObjective S.coupledLHS
      S.coupledDir S.coupledRHS (ellipsoidUnitSet L) ρ)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (d * d)) × ℝ ↦
        (S.coupledSCEDValue (vecToMat q.1) q.2).toReal)
      ((innerSL ℝ (envelopeShapeGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
        S.coupledDir (matToVec L) ρ νStar)).coprod
        (envelopeRadiusGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
          S.coupledDir (matToVec L) νStar • ContinuousLinearMap.id ℝ ℝ))
      (matToVec L, ρ) := by
  have hθ_int : matToVec L ∈ interior (invertibleParamSet d) :=
    (isOpen_invertibleParamSet d).interior_eq.symm ▸ matToVec_mem_invertibleParamSet hL
  have hC : ∀ θ' ∈ invertibleParamSet d,
      Convex.IsOriginConvexBody (ellipsoidUnitSet (vecToMat θ')) :=
    fun _ hθ' ↦ isOriginConvexBody_ellipsoidUnitSet_of_isUnit hθ'
  have hfd := hasFDerivAt_robustValue_of_unique_dual hθ_int hC hρ S.convex_scedBaseSet
    S.convex_epigraph_scedObjective S.convexOn_coupledLHS
    (by simpa [vecToMat_matToVec] using hslater)
    (hasSupportSmoothness_ellipsoid S.coupledDir)
    (by simpa [vecToMat_matToVec] using hν)
    (by simpa [vecToMat_matToVec] using huniq)
  have h_ev : (fun q : EuclideanSpace ℝ (Fin (d * d)) × ℝ ↦
      (S.coupledSCEDValue (vecToMat q.1) q.2).toReal) =ᶠ[𝓝 (matToVec L, ρ)]
      (fun q : EuclideanSpace ℝ (Fin (d * d)) × ℝ ↦
        (robustValue S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir S.coupledRHS
          (ellipsoidUnitSet (vecToMat q.1)) q.2).toReal) := by
    have hnhds : (invertibleParamSet d ×ˢ Set.Ioi (0 : ℝ)) ∈ 𝓝 (matToVec L, ρ) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod ((isOpen_invertibleParamSet d).mem_nhds
        (matToVec_mem_invertibleParamSet hL)) (isOpen_Ioi.mem_nhds hρ)
    filter_upwards [hnhds] with q ⟨hq1, hq2⟩
    congr 1
    rw [coupledSCEDValue_def, robustValue_def]
    congr 2
    ext x
    have huniv : uncertaintySet (ellipsoidUnitSet (vecToMat q.1)) q.2 =
        ellipsoidSet (vecToMat q.1) q.2 := by
      ext u
      simp only [mem_uncertaintySet_iff, unitGauge_apply, gauge_ellipsoidUnitSet_eq,
        mem_ellipsoidSet_iff]
    rw [mem_coupledSCEDFeasible_iff, ZonalSCED.mem_decoupledSCEDFeasible_iff,
      ZonalSCED.scedReserveConstraint_def, S.coupledTransferConstraint_iff_two_ineqs,
      mem_robustFeasible_iff]
    constructor
    · rintro ⟨⟨hx_base, hres⟩, htrans⟩
      refine ⟨hx_base, fun j ↦ ?_⟩
      simp only [coupledLHS, coupledDir, coupledRHS, huniv,
        ellipsoid_support_eq_of_isUnit hq1 hq2]
      cases S.coupledConstraintEquiv.symm j with
      | inl z =>
        change -(∑ i ∈ S.zonalGens z, reserveOf x i) +
          q.2 * ‖toEuclidean ((vecToMat q.1)ᵀ *ᵥ S.alloc z)‖ ≤ 0
        linarith [hres z]
      | inr s => cases s with
        | inl z => exact (htrans z.1 z.2).1
        | inr z => exact (htrans z.1 z.2).2
    · rintro ⟨hx_base, hrob⟩
      refine ⟨⟨hx_base, fun z ↦ ?_⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
      · have h0 := hrob (S.coupledConstraintEquiv (Sum.inl z))
        simp only [coupledLHS, coupledDir, coupledRHS, Equiv.symm_apply_apply, huniv,
          ellipsoid_support_eq_of_isUnit hq1 hq2] at h0
        change -(∑ i ∈ S.zonalGens z, reserveOf x i) +
          q.2 * ‖toEuclidean ((vecToMat q.1)ᵀ *ᵥ S.alloc z)‖ ≤ 0 at h0
        linarith
      · have h1 := hrob (S.coupledConstraintEquiv (Sum.inr (Sum.inl ⟨z, hz⟩)))
        simp only [coupledLHS, coupledDir, coupledRHS, Equiv.symm_apply_apply, huniv,
          ellipsoid_support_eq_of_isUnit hq1 hq2,
          ZonalSCED.ofLp_zoneExposure] at h1
        exact h1
      · have h2 := hrob (S.coupledConstraintEquiv (Sum.inr (Sum.inr ⟨z, hz⟩)))
        simp only [coupledLHS, coupledDir, coupledRHS, Equiv.symm_apply_apply, huniv,
          ellipsoid_support_eq_of_isUnit hq1 hq2,
          ZonalSCED.ofLp_zoneExposure] at h2
        exact h2
  exact hfd.congr_of_eventuallyEq h_ev

end CoupledZonalSCED

/-! ### Section 3: Ex-Ante Transfer Limits and Coupling Cost Monotonicity -/

namespace ZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- Ex-ante zonal transfer capacity limit (`Pre-print-2.tex`, line 570):
`T_z^max = α_z (|∑_{i ∈ G_z} g_i^base - D_z| + ρ_hat ‖L_baseᵀ A_z‖₂)`. -/
def exAnteTransferLimit (S : ZonalSCED d n_z n_b n_g) (α : Fin n_z → ℝ)
    (xBase : EuclideanSpace ℝ (Fin (n_g + n_g))) (LBase : Matrix (Fin d) (Fin d) ℝ)
    (ρHat : ℝ) (z : Fin n_z) : ℝ :=
  α z * (|S.zonalNetExport xBase z| + ρHat * ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖)

/-- Definitional characterization of `exAnteTransferLimit`. -/
theorem exAnteTransferLimit_def (S : ZonalSCED d n_z n_b n_g) (α : Fin n_z → ℝ)
    (xBase : EuclideanSpace ℝ (Fin (n_g + n_g))) (LBase : Matrix (Fin d) (Fin d) ℝ)
    (ρHat : ℝ) (z : Fin n_z) :
    S.exAnteTransferLimit α xBase LBase ρHat z =
      α z * (|S.zonalNetExport xBase z| + ρHat * ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖) := rfl

/-- Construct a `CoupledZonalSCED` instance from a base `ZonalSCED` using ex-ante transfer
limits `exAnteTransferLimit`. -/
def withExAnteTransferLimits (S : ZonalSCED d n_z n_b n_g) (tightZones : Finset (Fin n_z))
    (α : Fin n_z → ℝ) (xBase : EuclideanSpace ℝ (Fin (n_g + n_g)))
    (LBase : Matrix (Fin d) (Fin d) ℝ) (ρHat : ℝ) : CoupledZonalSCED d n_z n_b n_g where
  toZonalSCED := S
  tightZones := tightZones
  transferMax := S.exAnteTransferLimit α xBase LBase ρHat

/-- **Ex-ante transfer limit feasibility**: whenever `xBase` is feasible for the decoupled SCED
at `(LBase, ρ)`, `1 ≤ α z` on tightened zones, and `0 ≤ ρ ≤ ρHat`, the baseline dispatch `xBase`
remains feasible for the coupled SCED with ex-ante transfer limits. -/
theorem exAnteTransferLimit_feasible (S : ZonalSCED d n_z n_b n_g)
    (tightZones : Finset (Fin n_z)) (α : Fin n_z → ℝ)
    {xBase : EuclideanSpace ℝ (Fin (n_g + n_g))} {LBase : Matrix (Fin d) (Fin d) ℝ}
    {ρ ρHat : ℝ} (hBase : xBase ∈ S.decoupledSCEDFeasible LBase ρ)
    (hα : ∀ z ∈ tightZones, 1 ≤ α z) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρHat) :
    xBase ∈ (S.withExAnteTransferLimits tightZones α xBase LBase ρHat).coupledSCEDFeasible
      LBase ρ := by
  refine ⟨hBase, fun z hz ↦ ?_⟩
  simp only [withExAnteTransferLimits, exAnteTransferLimit_def]
  have hnorm_nonneg : 0 ≤ ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖ := norm_nonneg _
  have hρHat_nonneg : 0 ≤ ρHat := hρ0.trans hρ
  have hterm_nonneg : 0 ≤ |S.zonalNetExport xBase z| + ρHat * ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖ :=
    add_nonneg (abs_nonneg _) (mul_nonneg hρHat_nonneg hnorm_nonneg)
  calc |S.zonalNetExport xBase z| + ρ * ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖
      ≤ |S.zonalNetExport xBase z| + ρHat * ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hρ hnorm_nonneg) _
    _ = 1 * (|S.zonalNetExport xBase z| + ρHat * ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖) :=
        (one_mul _).symm
    _ ≤ α z * (|S.zonalNetExport xBase z| + ρHat * ‖toEuclidean (LBaseᵀ *ᵥ S.alloc z)‖) :=
        mul_le_mul_of_nonneg_right (hα z hz) hterm_nonneg

end ZonalSCED

namespace CoupledZonalSCED

variable {d n_z n_b n_g : ℕ}

/-- Adding inter-zone transfer constraints restricts the primal feasible region and therefore
never decreases the optimal dispatch cost: `V_decoupled(L, ρ) ≤ V_coupled(L, ρ)`. -/
theorem decoupledSCEDValue_le_coupledSCEDValue (S : CoupledZonalSCED d n_z n_b n_g)
    (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    S.toZonalSCED.decoupledSCEDValue L ρ ≤ S.coupledSCEDValue L ρ := by
  rw [ZonalSCED.decoupledSCEDValue_def, coupledSCEDValue_def]
  exact sInf_le_sInf (Set.image_mono fun _ hx ↦ (mem_coupledSCEDFeasible_iff.1 hx).1)

end CoupledZonalSCED

/-! ### Section 4: Non-Degenerate Two-Zone Coupled SCED Witness -/

/-- Concrete two-zone, two-generator, two-factor coupled SCED instance (`d = 2, n_z = 2, n_b = 2,
n_g = 2`) with nodal loads `(1, 3)`, energy costs `(1, 4)`, reserve costs `(2, 3)`, capacity
bounds `[0, 5]`, identity allocation `I₂`, tightened zone `0`, and transfer limit `T_0^max = 2`. -/
def twoZoneCoupledSCED : CoupledZonalSCED 2 2 2 2 where
  busZone := id
  genZone := id
  load := ![1, 3]
  energyCost := ![1, 4]
  reserveCost := ![2, 3]
  genMin := ![0, 0]
  genMax := ![5, 5]
  alloc := 1
  tightZones := {0}
  transferMax := ![2, 2]

/-- **Non-vacuity and closed-form optimality for `twoZoneCoupledSCED`**:
At `L = I₂` and `ρ = 1`:
1. Slater's condition holds jointly for all base, reserve, and coupled transfer constraints.
2. Coupling strictly raises optimal dispatch cost from `9` (decoupled) to `15` (coupled).
3. The coupled dual optimizer `νStar` is unique with strictly positive combined dual weights
   `5` (zone `0`) and `3` (zone `1`), and `coupledSCEDValue` is jointly Fréchet differentiable at
   `(matToVec 1, 1)` with derivative given by `coupledSCED_envelopeShapeGrad_eq` and
   `coupledSCED_envelopeRadiusGrad_eq`. -/
theorem twoZoneCoupledSCED_slater_and_optimality :
    let S := twoZoneCoupledSCED
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ρ : ℝ := 1
    L.IsPosDiagLowerTriangular ∧ 0 < ρ ∧
      HasSlaterCondition S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir S.coupledRHS
        (ellipsoidUnitSet L) ρ ∧
      S.toZonalSCED.decoupledSCEDValue L ρ = (9 : EReal) ∧
      S.coupledSCEDValue L ρ = (15 : EReal) ∧
      ∃ νStar ∈ dualOptimizerSet S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir
          S.coupledRHS (ellipsoidUnitSet L) ρ,
        Subsingleton (dualOptimizerSet S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir
          S.coupledRHS (ellipsoidUnitSet L) ρ) ∧
        combinedDualWeight S.tightZones (S.reserveDualOf νStar)
          (S.transferUpperDualOf νStar) (S.transferLowerDualOf νStar) 0 = 5 ∧
        combinedDualWeight S.tightZones (S.reserveDualOf νStar)
          (S.transferUpperDualOf νStar) (S.transferLowerDualOf νStar) 1 = 3 ∧
        HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦
            (S.coupledSCEDValue (vecToMat q.1) q.2).toReal)
          ((innerSL ℝ (envelopeShapeGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
            S.coupledDir (matToVec L) ρ νStar)).coprod
            (envelopeRadiusGrad (fun θ' ↦ ellipsoidUnitSet (vecToMat θ'))
              S.coupledDir (matToVec L) νStar • ContinuousLinearMap.id ℝ ℝ))
          (matToVec L, ρ) := by
  intro S L ρ
  have hL : L.IsPosDiagLowerTriangular := Matrix.isPosDiagLowerTriangular_one
  have hρ : 0 < ρ := zero_lt_one
  have htotal : S.totalLoad = 4 := by
    simp [S, twoZoneCoupledSCED, ZonalSCED.totalLoad_def, Fin.sum_univ_two]
    norm_num
  have hzload0 : S.zonalLoad 0 = 1 := by
    simp [S, twoZoneCoupledSCED, ZonalSCED.zonalLoad_def, ZonalSCED.zonalBuses_def,
      Finset.sum_filter]
  have hzload1 : S.zonalLoad 1 = 3 := by
    simp [S, twoZoneCoupledSCED, ZonalSCED.zonalLoad_def, ZonalSCED.zonalBuses_def,
      Finset.sum_filter]
  have hzgens0 : S.zonalGens 0 = {0} := by
    ext i; fin_cases i <;> simp [S, twoZoneCoupledSCED, ZonalSCED.zonalGens_def]
  have hzgens1 : S.zonalGens 1 = {1} := by
    ext i; fin_cases i <;> simp [S, twoZoneCoupledSCED, ZonalSCED.zonalGens_def]
  have hnorm0 : ‖toEuclidean (Lᵀ *ᵥ S.alloc 0)‖ = 1 := by
    have hvec : toEuclidean (Lᵀ *ᵥ S.alloc 0) = EuclideanSpace.single 0 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [S, L, twoZoneCoupledSCED]
    rw [hvec]; simp
  have hnorm1 : ‖toEuclidean (Lᵀ *ᵥ S.alloc 1)‖ = 1 := by
    have hvec : toEuclidean (Lᵀ *ᵥ S.alloc 1) = EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [S, L, twoZoneCoupledSCED]
    rw [hvec]; simp
  have hecost0 : S.energyCost 0 = 1 := rfl
  have hecost1 : S.energyCost 1 = 4 := rfl
  have hrcost0 : S.reserveCost 0 = 2 := rfl
  have hrcost1 : S.reserveCost 1 = 3 := rfl
  have hgmin0 : S.genMin 0 = 0 := rfl
  have hgmin1 : S.genMin 1 = 0 := rfl
  have hgmax0 : S.genMax 0 = 5 := rfl
  have hgmax1 : S.genMax 1 = 5 := rfl
  have htmax0 : S.transferMax 0 = 2 := rfl
  -- 1. Slater's condition at xbar = (3/2, 5/2, 3/2, 3/2)
  let xbar : EuclideanSpace ℝ (Fin 4) := mkSCEDDecision ![3 / 2, 5 / 2] ![3 / 2, 3 / 2]
  have hslater : HasSlaterCondition S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir
      S.coupledRHS (ellipsoidUnitSet L) ρ := by
    refine ⟨S.bddBelow_scedObjective_on_scedBaseSet, xbar, ?_,
      WithTop.coe_lt_top _, fun j ↦ ?_⟩
    · refine S.mem_intrinsicInterior_scedBaseSet ?_ fun i ↦ ?_
      · simp [xbar, htotal, Fin.sum_univ_two]; norm_num
      · fin_cases i <;> simp [xbar, hgmin0, hgmin1, hgmax0, hgmax1] <;> norm_num
    · simp only [CoupledZonalSCED.coupledLHS, CoupledZonalSCED.coupledDir,
        CoupledZonalSCED.coupledRHS]
      cases S.coupledConstraintEquiv.symm j with
      | inl z =>
        rw [S.supportFun_ellipsoid_zoneExposure hL hρ z]
        fin_cases z <;> simp [xbar, hzgens0, hzgens1, hnorm0, hnorm1, ρ] <;> norm_num
      | inr s =>
        cases s with
        | inl z =>
          rcases z with ⟨z, hz⟩
          have hz0 : z = 0 := Finset.mem_singleton.1 hz
          subst hz0
          rw [S.supportFun_ellipsoid_zoneExposure hL hρ 0]
          simp [ZonalSCED.zonalNetExport, xbar, hzgens0, hzload0, hnorm0, htmax0, ρ]
          norm_num
        | inr z =>
          rcases z with ⟨z, hz⟩
          have hz0 : z = 0 := Finset.mem_singleton.1 hz
          subst hz0
          rw [S.supportFun_ellipsoid_zoneExposure hL hρ 0]
          simp [ZonalSCED.zonalNetExport, xbar, hzgens0, hzload0, hnorm0, htmax0, ρ]
          norm_num
  -- 2. Decoupled optimal value = 9
  have hdec_val : S.toZonalSCED.decoupledSCEDValue L ρ = (9 : EReal) := by
    rw [ZonalSCED.decoupledSCEDValue_def]
    let xDec : EuclideanSpace ℝ (Fin 4) := mkSCEDDecision ![4, 0] ![1, 1]
    have hxDec_feas : xDec ∈ S.toZonalSCED.decoupledSCEDFeasible L ρ := by
      refine ⟨⟨?_, fun i ↦ ?_⟩, fun z ↦ ?_⟩
      · simp [xDec, htotal, Fin.sum_univ_two]
      · fin_cases i <;> simp [xDec, hgmin0, hgmin1, hgmax0, hgmax1]; norm_num
      · fin_cases z <;> simp [xDec, hzgens0, hzgens1, hnorm0, hnorm1, ρ]
    have hxDec_obj : (S.scedObjective xDec).toEReal = (9 : EReal) := by
      rw [ZonalSCED.scedObjective_def, WithTop.toEReal_coe]
      change ((S.scedObjectiveReal xDec : ℝ) : EReal) = ((9 : ℝ) : EReal)
      congr 1
      simp [ZonalSCED.scedObjectiveReal_def, xDec, Fin.sum_univ_two, hecost0, hecost1,
        hrcost0, hrcost1]
      norm_num
    refine le_antisymm (sInf_le ⟨xDec, hxDec_feas, hxDec_obj⟩) (le_sInf ?_)
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [ZonalSCED.scedObjective_def, WithTop.toEReal_coe]
    change ((9 : ℝ) : EReal) ≤ (S.scedObjectiveReal x : EReal)
    rw [EReal.coe_le_coe_iff]
    obtain ⟨⟨hbal, hi⟩, hres⟩ := ZonalSCED.mem_decoupledSCEDFeasible_iff.1 hx
    have hg_sum : dispatchOf x 0 + dispatchOf x 1 = 4 := by
      simpa [htotal, Fin.sum_univ_two] using hbal
    have hr0 : 1 ≤ reserveOf x 0 := by
      simpa [hzgens0, hnorm0, ρ] using hres 0
    have hr1 : 1 ≤ reserveOf x 1 := by
      simpa [hzgens1, hnorm1, ρ] using hres 1
    have hg1 : 0 ≤ dispatchOf x 1 := by simpa [hgmin1] using (hi 1).1
    simp [ZonalSCED.scedObjectiveReal_def, Fin.sum_univ_two, hecost0, hecost1,
      hrcost0, hrcost1]
    linarith
  -- 3. Coupled optimal value = 15 and unique dual optimizer νStar = (2, 3, 3, 0)
  let νStar : Fin (2 + 2 * S.tightZones.card) → ℝ := fun j ↦
    match S.coupledConstraintEquiv.symm j with
    | Sum.inl 0 => 2
    | Sum.inl 1 => 3
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr _) => 0
  have hνStar_nonneg : ∀ j, 0 ≤ νStar j := fun j ↦ by
    simp only [νStar]
    cases S.coupledConstraintEquiv.symm j with
    | inl z => fin_cases z <;> norm_num
    | inr s => cases s <;> norm_num
  have hlag_eval : ∀ (ν : Fin (2 + 2 * S.tightZones.card) → ℝ)
      (x : EuclideanSpace ℝ (Fin (2 + 2))),
      x ∈ S.scedBaseSet →
      S.scedObjectiveReal x +
        (∑ j, ν j * (S.coupledLHS j x +
          Convex.supportFun (uncertaintySet (ellipsoidUnitSet L) ρ) (S.coupledDir j) -
          S.coupledRHS j)) =
      (16 + S.reserveDualOf ν 0 + S.reserveDualOf ν 1 -
          2 * S.transferUpperDualOf ν ⟨0, Finset.mem_singleton_self 0⟩) +
        (S.transferUpperDualOf ν ⟨0, Finset.mem_singleton_self 0⟩ -
          S.transferLowerDualOf ν ⟨0, Finset.mem_singleton_self 0⟩ - 3) * dispatchOf x 0 +
        (2 - S.reserveDualOf ν 0) * reserveOf x 0 +
        (3 - S.reserveDualOf ν 1) * reserveOf x 1 := by
    intro ν x hx
    have hg_sum : dispatchOf x 0 + dispatchOf x 1 = 4 := by
      simpa [htotal, Fin.sum_univ_two] using hx.1
    rw [← Equiv.sum_comp S.coupledConstraintEquiv
      (fun j ↦ ν j * (S.coupledLHS j x +
        Convex.supportFun (uncertaintySet (ellipsoidUnitSet L) ρ) (S.coupledDir j) -
        S.coupledRHS j))]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
    have h_tight_univ : (Finset.univ : Finset S.tightZones) =
        {⟨0, Finset.mem_singleton_self 0⟩} := by
      ext ⟨z, hz⟩
      have hz0 : z = 0 := Finset.mem_singleton.1 hz
      subst hz0; simp
    rw [h_tight_univ, Finset.sum_singleton, Finset.sum_singleton]
    simp only [ZonalSCED.scedObjectiveReal_def, Fin.sum_univ_two,
      CoupledZonalSCED.coupledLHS, CoupledZonalSCED.coupledDir, CoupledZonalSCED.coupledRHS,
      Equiv.symm_apply_apply, S.supportFun_ellipsoid_zoneExposure hL hρ,
      CoupledZonalSCED.reserveDualOf, CoupledZonalSCED.transferUpperDualOf,
      CoupledZonalSCED.transferLowerDualOf, ZonalSCED.zonalNetExport,
      hzgens0, hzgens1, hzload0, hnorm0, hnorm1, hecost0, hecost1, hrcost0, hrcost1,
      htmax0, ρ, Finset.sum_singleton]
    linarith
  have hdual_νStar : lagrangeDual S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir
      S.coupledRHS (ellipsoidUnitSet L) ρ νStar = (15 : EReal) := by
    rw [lagrangeDual_eq_iInf]
    have h_term : ∀ x ∈ S.scedBaseSet,
        ((S.scedObjective x).toEReal +
          ((∑ j, νStar j * (S.coupledLHS j x +
            Convex.supportFun (uncertaintySet (ellipsoidUnitSet L) ρ) (S.coupledDir j) -
            S.coupledRHS j) : ℝ) : EReal)) = (15 : EReal) := by
      intro x hx
      rw [ZonalSCED.scedObjective_def, WithTop.toEReal_coe, ← EReal.coe_add, hlag_eval νStar x hx]
      have hr0 : S.reserveDualOf νStar 0 = 2 := by
        simp [CoupledZonalSCED.reserveDualOf, νStar]
      have hr1 : S.reserveDualOf νStar 1 = 3 := by
        simp [CoupledZonalSCED.reserveDualOf, νStar]
      have htu : S.transferUpperDualOf νStar ⟨0, Finset.mem_singleton_self 0⟩ = 3 := by
        simp [CoupledZonalSCED.transferUpperDualOf, νStar]
      have htl : S.transferLowerDualOf νStar ⟨0, Finset.mem_singleton_self 0⟩ = 0 := by
        simp [CoupledZonalSCED.transferLowerDualOf, νStar]
      rw [hr0, hr1, htu, htl]
      norm_num
      rfl
    let xCoup : EuclideanSpace ℝ (Fin 4) := mkSCEDDecision ![2, 2] ![1, 1]
    have hxCoup_base : xCoup ∈ S.scedBaseSet := by
      refine ⟨by simp [xCoup, htotal, Fin.sum_univ_two]; norm_num, fun i ↦ ?_⟩
      fin_cases i <;> simp [xCoup, hgmin0, hgmin1, hgmax0, hgmax1] <;> norm_num
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ (h_term x hx).ge)
    exact (iInf₂_le xCoup hxCoup_base).trans_eq (h_term xCoup hxCoup_base)
  let xCoup : EuclideanSpace ℝ (Fin 4) := mkSCEDDecision ![2, 2] ![1, 1]
  have hxCoup_feas : xCoup ∈ S.coupledSCEDFeasible L ρ := by
    refine ⟨⟨⟨by simp [xCoup, htotal, Fin.sum_univ_two]; norm_num, fun i ↦ ?_⟩,
      fun z ↦ ?_⟩, fun z hz ↦ ?_⟩
    · fin_cases i <;> simp [xCoup, hgmin0, hgmin1, hgmax0, hgmax1] <;> norm_num
    · fin_cases z <;> simp [xCoup, hzgens0, hzgens1, hnorm0, hnorm1, ρ]
    · have hz0 : z = 0 := Finset.mem_singleton.1 hz
      subst hz0
      simp [ZonalSCED.zonalNetExport, xCoup, hzgens0, hzload0, hnorm0, htmax0, ρ]
      norm_num
  have hxCoup_obj : (S.scedObjective xCoup).toEReal = (15 : EReal) := by
    rw [ZonalSCED.scedObjective_def, WithTop.toEReal_coe]
    change ((S.scedObjectiveReal xCoup : ℝ) : EReal) = ((15 : ℝ) : EReal)
    congr 1
    simp [ZonalSCED.scedObjectiveReal_def, xCoup, Fin.sum_univ_two, hecost0, hecost1,
      hrcost0, hrcost1]
    norm_num
  have hcoup_val : S.coupledSCEDValue L ρ = (15 : EReal) := by
    have hweak := weak_duality S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir
      S.coupledRHS (ellipsoidUnitSet L) ρ νStar hνStar_nonneg
    rw [hdual_νStar, ← S.coupledSCEDValue_eq_robustValue hL hρ] at hweak
    have hupper : S.coupledSCEDValue L ρ ≤ (15 : EReal) := by
      rw [CoupledZonalSCED.coupledSCEDValue_def, ← hxCoup_obj]
      exact sInf_le ⟨xCoup, hxCoup_feas, rfl⟩
    exact le_antisymm hupper hweak
  have hνStar_opt : νStar ∈ dualOptimizerSet S.scedBaseSet S.scedObjective S.coupledLHS
      S.coupledDir S.coupledRHS (ellipsoidUnitSet L) ρ := by
    refine ⟨hνStar_nonneg, fun ν hν ↦ ?_⟩
    rw [hdual_νStar]
    have hw := weak_duality S.scedBaseSet S.scedObjective S.coupledLHS S.coupledDir
      S.coupledRHS (ellipsoidUnitSet L) ρ ν hν
    rwa [← S.coupledSCEDValue_eq_robustValue hL hρ, hcoup_val] at hw
  have huniq : Subsingleton (dualOptimizerSet S.scedBaseSet S.scedObjective S.coupledLHS
      S.coupledDir S.coupledRHS (ellipsoidUnitSet L) ρ) := by
    refine ⟨fun ⟨ν₁, hν₁⟩ ⟨ν₂, hν₂⟩ ↦ Subtype.ext ?_⟩
    have h_eq_star : ∀ ν ∈ dualOptimizerSet S.scedBaseSet S.scedObjective S.coupledLHS
        S.coupledDir S.coupledRHS (ellipsoidUnitSet L) ρ, ν = νStar := by
      intro ν hν
      have hge15 : (15 : EReal) ≤ lagrangeDual S.scedBaseSet S.scedObjective S.coupledLHS
          S.coupledDir S.coupledRHS (ellipsoidUnitSet L) ρ ν := by
        rw [← hdual_νStar]; exact hν.2 νStar hνStar_nonneg
      rw [lagrangeDual_eq_iInf] at hge15
      have h_pt : ∀ x ∈ S.scedBaseSet, (15 : ℝ) ≤
          (16 + S.reserveDualOf ν 0 + S.reserveDualOf ν 1 -
              2 * S.transferUpperDualOf ν ⟨0, Finset.mem_singleton_self 0⟩) +
            (S.transferUpperDualOf ν ⟨0, Finset.mem_singleton_self 0⟩ -
              S.transferLowerDualOf ν ⟨0, Finset.mem_singleton_self 0⟩ - 3) * dispatchOf x 0 +
            (2 - S.reserveDualOf ν 0) * reserveOf x 0 +
            (3 - S.reserveDualOf ν 1) * reserveOf x 1 := by
        intro x hx
        have hle := hge15.trans (iInf₂_le x hx)
        rw [ZonalSCED.scedObjective_def, WithTop.toEReal_coe, ← EReal.coe_add,
          hlag_eval ν x hx] at hle
        change ((15 : ℝ) : EReal) ≤ _ at hle
        exact EReal.coe_le_coe_iff.1 hle
      have hx_base : ∀ (g₀ r₀ r₁ : ℝ), 0 ≤ g₀ → g₀ ≤ 5 - r₀ → 0 ≤ r₀ →
          0 ≤ 4 - g₀ → 4 - g₀ ≤ 5 - r₁ → 0 ≤ r₁ →
          mkSCEDDecision ![g₀, 4 - g₀] ![r₀, r₁] ∈ S.scedBaseSet := by
        intro g₀ r₀ r₁ hg₀1 hg₀2 hr₀ hg₁1 hg₁2 hr₁
        refine ⟨by simp [htotal, Fin.sum_univ_two], fun i ↦ ?_⟩
        fin_cases i
        case «0» =>
          simp only [hgmin0, hgmax0, Fin.zero_eta, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
            dispatchOf_mkSCEDDecision, Matrix.cons_val_zero, reserveOf_mkSCEDDecision]
          exact ⟨hg₀1, hg₀2, hr₀⟩
        case «1» =>
          simp only [hgmin1, hgmax1, Fin.mk_one, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
            dispatchOf_mkSCEDDecision, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            reserveOf_mkSCEDDecision, tsub_le_iff_right]
          exact ⟨by linarith, by linarith, hr₁⟩
      have p_center := h_pt _ (hx_base 2 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      have p_r0_hi := h_pt _ (hx_base 2 2 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      have p_r0_lo := h_pt _ (hx_base 2 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      have p_r1_hi := h_pt _ (hx_base 2 1 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      have p_r1_lo := h_pt _ (hx_base 2 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      have p_g0_lo := h_pt _ (hx_base 1 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      have p_g0_hi := h_pt _ (hx_base 3 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      simp only [dispatchOf_mkSCEDDecision, reserveOf_mkSCEDDecision,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        at p_center p_r0_hi p_r0_lo p_r1_hi p_r1_lo p_g0_lo p_g0_hi
      have htl_nonneg : 0 ≤ S.transferLowerDualOf ν ⟨0, Finset.mem_singleton_self 0⟩ :=
        hν.1 _
      have htl_eq : S.transferLowerDualOf ν ⟨0, Finset.mem_singleton_self 0⟩ = 0 := by linarith
      have hr0_eq : S.reserveDualOf ν 0 = 2 := by linarith
      have hr1_eq : S.reserveDualOf ν 1 = 3 := by linarith
      have htu_eq : S.transferUpperDualOf ν ⟨0, Finset.mem_singleton_self 0⟩ = 3 := by linarith
      ext j
      obtain ⟨s, rfl⟩ := S.coupledConstraintEquiv.surjective j
      cases s with
      | inl z =>
        fin_cases z
        · exact hr0_eq.trans (by simp only [νStar, Equiv.symm_apply_apply])
        · exact hr1_eq.trans (by simp only [νStar, Equiv.symm_apply_apply])
      | inr s =>
        cases s with
        | inl z =>
          rcases z with ⟨z, hz⟩
          have hz0 : z = 0 := Finset.mem_singleton.1 hz
          subst hz0
          exact htu_eq.trans (by simp only [νStar, Equiv.symm_apply_apply])
        | inr z =>
          rcases z with ⟨z, hz⟩
          have hz0 : z = 0 := Finset.mem_singleton.1 hz
          subst hz0
          exact htl_eq.trans (by simp only [νStar, Equiv.symm_apply_apply])
    change ν₁ = ν₂; rw [h_eq_star ν₁ hν₁, h_eq_star ν₂ hν₂]
  have hw0 : combinedDualWeight S.tightZones (S.reserveDualOf νStar)
      (S.transferUpperDualOf νStar) (S.transferLowerDualOf νStar) 0 = 5 := by
    have hmem : (0 : Fin 2) ∈ S.tightZones := Finset.mem_singleton_self 0
    rw [combinedDualWeight_of_mem _ _ _ hmem]
    simp [CoupledZonalSCED.reserveDualOf, CoupledZonalSCED.transferUpperDualOf,
      CoupledZonalSCED.transferLowerDualOf, νStar]
    norm_num
  have hw1 : combinedDualWeight S.tightZones (S.reserveDualOf νStar)
      (S.transferUpperDualOf νStar) (S.transferLowerDualOf νStar) 1 = 3 := by
    have hnmem : (1 : Fin 2) ∉ S.tightZones := by simp [S, twoZoneCoupledSCED]
    rw [combinedDualWeight_of_notMem _ _ _ hnmem]
    simp [CoupledZonalSCED.reserveDualOf, νStar]
  exact ⟨hL, hρ, hslater, hdec_val, hcoup_val, νStar, hνStar_opt, huniq, hw0, hw1,
    S.hasFDerivAt_coupledSCEDValue_of_unique_dual hL hρ hslater hνStar_opt huniq⟩

end

end Papers.arxiv_2604_05167
