module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Jacopo Bonari, Max von
   Danwitz, Alexander Popp, "Rapid Identification of Moving Contaminant Sources Through
   Physics-Based Modelling", arXiv:2603.12969, https://arxiv.org/abs/2603.12969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous Advection-Diffusion Model and Space-Time Observation Operator

This module formalizes the continuous mathematical model for moving contaminant source
identification in `arXiv:2603.12969v1` under standard Lean axioms on genuine Euclidean and
Lebesgue function spaces (`EuclideanSpace ℝ (Fin d)` and `MeasureTheory.Lp ℝ 2`).

## Main declarations

* `Papers.arxiv_2603_12969.outflowBoundary`, `characteristicBoundary`, `inflowBoundary`,
  `neumannBoundary`: orientation-based partition of `frontier Ω` into outflow (`Γ_+`),
  characteristic (`Γ_0`), and inflow (`Γ_-`) subsets, together with a concrete two-dimensional unit
  square witness (`unitBox2D`) in which all three boundary components are simultaneously nonempty.
* `Papers.arxiv_2603_12969.IsValidSourceCurve`, `ansatzSourceLiteral`, `ansatzSource`,
  `ansatzSourceSmooth`, `campusSourceRadius`, `campusSourceThreshold`: admissible intensity-and-path
  parameter curves and contaminant source shape functions, establishing radial symmetry, center
  value, sphere threshold attainment, square-integrability, center identifiability, and the two
  compiled-formula discrepancies on the two-dimensional campus benchmark scale.
* `Papers.arxiv_2603_12969.IsSensorBump`, `exists_isSensorBump`, `spaceTimeMeasure`,
  `sensorKernel`, `spaceTimeObsCLM`, `misfitVec`, `adjointRhs`: smooth radially symmetric sensor
  averaging kernels, the bounded space-time observation operator
  `Lp ℝ 2 (spaceTimeMeasure T Ω) →L[ℝ] EuclideanSpace ℝ (Fin Nobs)` with Fubini representation and
  explicit operator-norm bound, and global `C^∞` / `L²` regularity of the adjoint right-hand side
  for arbitrary observation instants (including `t_obs = 0`).
* `Papers.arxiv_2603_12969.spatialDiv`, `IsDivergenceFree`, `forwardPdeOp`, `adjointPdeOp`,
  `IsForwardClassicalSolution`, `IsAdjointClassicalSolution`, `continuousDualField`,
  `greenSpatialFlux`: classical forward and adjoint advection-diffusion operators, the continuous
  candidate-location dual field, the divergence-free simplification `-div(q v) = -⟪v, ∇q⟫_ℝ`, the
  pointwise space-time Lagrange-Green identity, normal-flux vanishing on `frontier Ω`, and the
  temporal integration-by-parts identity on `[0, T]`.

## Source correspondence

* Section 2.1, boundary decomposition of `∂Ω` (`Γ_+`, `Γ_0`, `Γ_-`): `outflowBoundary`,
  `characteristicBoundary`, `inflowBoundary`, `neumannBoundary`,
  `outflowBoundary_union_characteristicBoundary_union_inflowBoundary`.
* Equation `\label{eq:forward_equation}`: `forwardPdeOp`, `IsForwardClassicalSolution`.
* Equation `\label{eq:ansatz}` and Section 3 (`r = 25`, `ε = 0.001`): `IsValidSourceCurve`,
  `ansatzSourceLiteral`, `ansatzSource`, `ansatzSourceSmooth`, `campusSourceRadius`,
  `campusSourceThreshold`.
* Section 2.1, sensor averaging and bounded observation operator `ℬ`: `IsSensorBump`,
  `exists_isSensorBump`, `spaceTimeMeasure`, `sensorKernel`, `spaceTimeObsCLM`,
  `spaceTimeObsCLM_apply`, `norm_spaceTimeObsCLM_le`, `misfitVec`, `adjointRhs`.
* Equation `\label{eq:adjoint_equation}` and Remark 1: `adjointPdeOp`,
  `IsAdjointClassicalSolution`, `contDiff_adjointRhs`, `memLp_adjointRhs`.
* Equation `\label{eq:dual}`: `continuousDualField`.

## Formalization Notes

* Equation `\label{eq:ansatz}` writes `min {0.5, exp(-ln(ε) ‖y - x_s‖₂² / r²)}` with threshold
  `ε = 0.001 ∈ (0, 1)` in Section 3. Because `-ln(ε) ≥ 0` whenever `0 < ε ≤ 1`, the exponential
  factor satisfies `exp(-ln(ε) ‖y - x_s‖₂² / r²) ≥ 1 > 0.5` everywhere, collapsing the literal
  formula `ansatzSourceLiteral` identically to `1 / 2` independent of `x_s` and `r`
  (`ansatzSourceLiteral_eq_half_of_le_one`, `campusDomain2D_literal_collapse_and_repaired_sep`).
  Replacing `-ln(ε)` by `+ln(ε)` yields the localized plateau-Gaussian `ansatzSource` taking value
  `1 / 2` at `x_s` and `ε` on the sphere `‖y - x_s‖ = r`.
* Section 2.1 describes the `min(0.5, ·)` shape function in `\label{eq:ansatz}` as smooth, whereas
  clipping at `1 / 2` creates a radial derivative jump on the sphere
  `‖y - x_s‖ = r √(ln(1/2) / ln(ε))`, proved non-differentiable in
  `not_differentiableAt_ansatzSource_campusKink`; the unclipped Gaussian `ansatzSourceSmooth` is
  `C^∞` (`contDiff_ansatzSourceSmooth`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_12969

open MeasureTheory Metric Set
open scoped Gradient InnerProductSpace Laplacian Topology

/-! ### 1. Boundary Decomposition of `∂Ω` -/

section BoundaryDecomposition

variable {d : ℕ}

/-- The outflow boundary `Γ_+ ⊆ ∂Ω`, consisting of frontier points where `⟪v x, nVec x⟫_ℝ > 0`. -/
def outflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier Ω | 0 < ⟪v x, nVec x⟫_ℝ}

theorem outflowBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    outflowBoundary Ω v nVec = {x ∈ frontier Ω | 0 < ⟪v x, nVec x⟫_ℝ} := by rfl

@[simp, grind =]
theorem mem_outflowBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ outflowBoundary Ω v nVec ↔ x ∈ frontier Ω ∧ 0 < ⟪v x, nVec x⟫_ℝ := by rfl

/-- The characteristic (tangential) boundary `Γ_0 ⊆ ∂Ω`, where `⟪v x, nVec x⟫_ℝ = 0`. -/
def characteristicBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier Ω | ⟪v x, nVec x⟫_ℝ = 0}

theorem characteristicBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    characteristicBoundary Ω v nVec = {x ∈ frontier Ω | ⟪v x, nVec x⟫_ℝ = 0} := by rfl

@[simp, grind =]
theorem mem_characteristicBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ characteristicBoundary Ω v nVec ↔ x ∈ frontier Ω ∧ ⟪v x, nVec x⟫_ℝ = 0 := by rfl

/-- The inflow boundary `Γ_- ⊆ ∂Ω`, consisting of frontier points where `⟪v x, nVec x⟫_ℝ < 0`. -/
def inflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier Ω | ⟪v x, nVec x⟫_ℝ < 0}

theorem inflowBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    inflowBoundary Ω v nVec = {x ∈ frontier Ω | ⟪v x, nVec x⟫_ℝ < 0} := by rfl

@[simp, grind =]
theorem mem_inflowBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ inflowBoundary Ω v nVec ↔ x ∈ frontier Ω ∧ ⟪v x, nVec x⟫_ℝ < 0 := by rfl

/-- The combined homogeneous-Neumann / Robin boundary `Γ_+ ∪ Γ_0 ⊆ ∂Ω`. -/
def neumannBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  outflowBoundary Ω v nVec ∪ characteristicBoundary Ω v nVec

theorem neumannBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    neumannBoundary Ω v nVec = outflowBoundary Ω v nVec ∪ characteristicBoundary Ω v nVec := by
  rfl

/-- Membership in `neumannBoundary` is equivalent to `x ∈ frontier Ω` and `0 ≤ ⟪v x, nVec x⟫_ℝ`. -/
@[simp, grind =]
theorem mem_neumannBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ neumannBoundary Ω v nVec ↔ x ∈ frontier Ω ∧ 0 ≤ ⟪v x, nVec x⟫_ℝ := by
  simp only [neumannBoundary, mem_union, mem_outflowBoundary_iff, mem_characteristicBoundary_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨hx, hpos⟩ | ⟨hx, hzero⟩)
    · exact ⟨hx, hpos.le⟩
    · exact ⟨hx, hzero.symm.le⟩
  · rintro ⟨hx, hnonneg⟩
    rcases hnonneg.lt_or_eq with hgt | heq
    · exact Or.inl ⟨hx, hgt⟩
    · exact Or.inr ⟨hx, heq.symm⟩

/-- Every point of `outflowBoundary` lies in `frontier Ω`. -/
theorem outflowBoundary_subset_frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    outflowBoundary Ω v nVec ⊆ frontier Ω := fun _ hx ↦ hx.1

/-- Every point of `characteristicBoundary` lies in `frontier Ω`. -/
theorem characteristicBoundary_subset_frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    characteristicBoundary Ω v nVec ⊆ frontier Ω := fun _ hx ↦ hx.1

/-- Every point of `inflowBoundary` lies in `frontier Ω`. -/
theorem inflowBoundary_subset_frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    inflowBoundary Ω v nVec ⊆ frontier Ω := fun _ hx ↦ hx.1

/-- Every point of `neumannBoundary` lies in `frontier Ω`. -/
theorem neumannBoundary_subset_frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    neumannBoundary Ω v nVec ⊆ frontier Ω :=
  union_subset (outflowBoundary_subset_frontier Ω v nVec)
    (characteristicBoundary_subset_frontier Ω v nVec)

/-- `outflowBoundary` and `characteristicBoundary` are disjoint. -/
theorem disjoint_outflowBoundary_characteristicBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Disjoint (outflowBoundary Ω v nVec) (characteristicBoundary Ω v nVec) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.ne' hx₂.2

/-- `outflowBoundary` and `inflowBoundary` are disjoint. -/
theorem disjoint_outflowBoundary_inflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Disjoint (outflowBoundary Ω v nVec) (inflowBoundary Ω v nVec) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ (hx₁.2.trans hx₂.2).false

/-- `characteristicBoundary` and `inflowBoundary` are disjoint. -/
theorem disjoint_characteristicBoundary_inflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Disjoint (characteristicBoundary Ω v nVec) (inflowBoundary Ω v nVec) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2.ne hx₁.2

/-- `neumannBoundary` and `inflowBoundary` are disjoint. -/
theorem disjoint_neumannBoundary_inflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Disjoint (neumannBoundary Ω v nVec) (inflowBoundary Ω v nVec) :=
  (disjoint_outflowBoundary_inflowBoundary Ω v nVec).union_left
    (disjoint_characteristicBoundary_inflowBoundary Ω v nVec)

/-- The outflow, characteristic, and inflow boundary subsets partition `frontier Ω`. -/
theorem outflowBoundary_union_characteristicBoundary_union_inflowBoundary
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    outflowBoundary Ω v nVec ∪ characteristicBoundary Ω v nVec ∪ inflowBoundary Ω v nVec =
      frontier Ω := by
  ext x
  simp only [mem_union, mem_outflowBoundary_iff, mem_characteristicBoundary_iff,
    mem_inflowBoundary_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · rcases lt_trichotomy 0 ⟪v x, nVec x⟫_ℝ with hpos | hzero | hneg
    · exact Or.inl (Or.inl ⟨hx, hpos⟩)
    · exact Or.inl (Or.inr ⟨hx, hzero.symm⟩)
    · exact Or.inr ⟨hx, hneg⟩

/-- Equivalently, `neumannBoundary Ω v nVec ∪ inflowBoundary Ω v nVec = frontier Ω`. -/
theorem neumannBoundary_union_inflowBoundary (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    neumannBoundary Ω v nVec ∪ inflowBoundary Ω v nVec = frontier Ω :=
  outflowBoundary_union_characteristicBoundary_union_inflowBoundary Ω v nVec

/-- Concrete two-dimensional open unit square `(0, 1) × (0, 1) ⊆ ℝ²`. -/
def unitBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}

theorem unitBox2D_def :
    unitBox2D = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := by rfl

@[simp, grind =]
theorem mem_unitBox2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitBox2D ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by rfl

/-- Constant rightward wind field `v(x) = (1, 0)` on `ℝ²`. -/
def unitBoxWind2D (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

@[simp, grind =]
theorem unitBoxWind2D_apply (x : EuclideanSpace ℝ (Fin 2)) : unitBoxWind2D x = !₂[1, 0] := by rfl

/-- Outward unit normal vector field on the faces of `unitBox2D`. -/
def unitBoxNormal2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 0 ≥ 1 then !₂[1, 0]
  else if x 0 ≤ 0 then !₂[-1, 0]
  else if x 1 ≥ 1 then !₂[0, 1]
  else !₂[0, -1]

theorem unitBoxNormal2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitBoxNormal2D x =
      if x 0 ≥ 1 then !₂[1, 0]
      else if x 0 ≤ 0 then !₂[-1, 0]
      else if x 1 ≥ 1 then !₂[0, 1]
      else !₂[0, -1] := by rfl

/-- `unitBox2D` is an open nonempty subset of `ℝ²`. -/
theorem isOpen_unitBox2D_and_nonempty : IsOpen unitBox2D ∧ unitBox2D.Nonempty := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine ⟨?_, ⟨!₂[1 / 2, 1 / 2], by simp [unitBox2D]; norm_num⟩⟩
  exact (isOpen_lt continuous_const h0).inter <|
    (isOpen_lt h0 continuous_const).inter <|
    (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

private lemma mem_frontier_unitBox2D_of_approx {p : EuclideanSpace ℝ (Fin 2)}
    (hnot : p ∉ unitBox2D) (hseq : ∀ ε > 0, ∃ y ∈ unitBox2D, ‖y - p‖ < ε) :
    p ∈ frontier unitBox2D := by
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hlt⟩ := hseq ε hε
    exact ⟨y, hy, by simpa [dist_eq_norm, norm_sub_rev] using hlt⟩
  · rwa [isOpen_unitBox2D_and_nonempty.1.interior_eq]

private lemma norm_sub_le_l1_fin2 (y p : EuclideanSpace ℝ (Fin 2)) :
    ‖y - p‖ ≤ |y 0 - p 0| + |y 1 - p 1| := by
  calc
    ‖y - p‖ = ‖!₂[y 0 - p 0, 0] + !₂[0, y 1 - p 1]‖ := by
      congr 1; ext i; fin_cases i <;> simp
    _ ≤ ‖(!₂[y 0 - p 0, 0] : EuclideanSpace ℝ (Fin 2))‖ +
          ‖(!₂[0, y 1 - p 1] : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
    _ = |y 0 - p 0| + |y 1 - p 1| := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- On the open unit square `unitBox2D` with constant wind `!₂[1, 0]`, all three boundary parts
`outflowBoundary`, `characteristicBoundary`, and `inflowBoundary` are simultaneously nonempty. -/
theorem unitBox2D_all_three_boundaries_nonempty :
    (outflowBoundary unitBox2D unitBoxWind2D unitBoxNormal2D).Nonempty ∧
      (characteristicBoundary unitBox2D unitBoxWind2D unitBoxNormal2D).Nonempty ∧
      (inflowBoundary unitBox2D unitBoxWind2D unitBoxNormal2D).Nonempty := by
  refine ⟨⟨!₂[1, 1 / 2], ?_⟩, ⟨!₂[1 / 2, 1], ?_⟩, ⟨!₂[0, 1 / 2], ?_⟩⟩
  · refine ⟨mem_frontier_unitBox2D_of_approx (by simp [unitBox2D]) fun ε hε ↦ ?_,
        by simp [unitBoxNormal2D]⟩
    let δ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδle : δ ≤ 1 / 2 := min_le_right _ _
    have hδlt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨!₂[1 - δ, 1 / 2], by simp only [mem_unitBox2D_iff]; norm_num; constructor <;> linarith,
      (norm_sub_le_l1_fin2 _ _).trans_lt ?_⟩
    have h0 : |(!₂[1 - δ, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 -
        (!₂[1, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0| = δ := by simp [abs_of_pos hδpos]
    have h1 : |(!₂[1 - δ, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 -
        (!₂[1, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1| = 0 := by simp
    linarith
  · refine ⟨mem_frontier_unitBox2D_of_approx (by simp [unitBox2D]) fun ε hε ↦ ?_, ?_⟩
    · let δ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδle : δ ≤ 1 / 2 := min_le_right _ _
      have hδlt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      refine ⟨!₂[1 / 2, 1 - δ],
        by simp only [mem_unitBox2D_iff]; norm_num; constructor <;> linarith,
        (norm_sub_le_l1_fin2 _ _).trans_lt ?_⟩
      have h0 : |(!₂[1 / 2, 1 - δ] : EuclideanSpace ℝ (Fin 2)) 0 -
          (!₂[1 / 2, 1] : EuclideanSpace ℝ (Fin 2)) 0| = 0 := by simp
      have h1 : |(!₂[1 / 2, 1 - δ] : EuclideanSpace ℝ (Fin 2)) 1 -
          (!₂[1 / 2, 1] : EuclideanSpace ℝ (Fin 2)) 1| = δ := by simp [abs_of_pos hδpos]
      linarith
    · have hn : unitBoxNormal2D !₂[1 / 2, 1] = !₂[0, 1] := by rw [unitBoxNormal2D_def]; norm_num
      rw [unitBoxWind2D_apply, hn, PiLp.inner_apply, Fin.sum_univ_two]
      simp
  · refine ⟨mem_frontier_unitBox2D_of_approx (by simp [unitBox2D]) fun ε hε ↦ ?_, ?_⟩
    · let δ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδle : δ ≤ 1 / 2 := min_le_right _ _
      have hδlt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      refine ⟨!₂[δ, 1 / 2], by simp only [mem_unitBox2D_iff]; norm_num; constructor <;> linarith,
        (norm_sub_le_l1_fin2 _ _).trans_lt ?_⟩
      have h0 : |(!₂[δ, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 -
          (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0| = δ := by simp [abs_of_pos hδpos]
      have h1 : |(!₂[δ, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 -
          (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1| = 0 := by simp
      linarith
    · have hn : unitBoxNormal2D !₂[0, 1 / 2] = !₂[-1, 0] := by rw [unitBoxNormal2D_def]; norm_num
      rw [unitBoxWind2D_apply, hn, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num

end BoundaryDecomposition

/-! ### 2. Parameter Curves and Contaminant Source Shape Functions -/

section SourceShapeFunctions

variable {d : ℕ}

/-- Admissibility predicate for a time-varying contaminant source curve
`γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)` on `[0, T]`, requiring nonnegative source intensity
`(γ t).1 ≥ 0` and spatial center `(γ t).2 ∈ Ω` for every `t ∈ [0, T]`. -/
def IsValidSourceCurve (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ Set.Icc 0 T, 0 ≤ (γ t).1 ∧ (γ t).2 ∈ Ω

theorem isValidSourceCurve_def (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) :
    IsValidSourceCurve T Ω γ = ∀ t ∈ Set.Icc 0 T, 0 ≤ (γ t).1 ∧ (γ t).2 ∈ Ω := by rfl

@[simp, grind =]
theorem isValidSourceCurve_iff {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)} :
    IsValidSourceCurve T Ω γ ↔ ∀ t ∈ Set.Icc 0 T, 0 ≤ (γ t).1 ∧ (γ t).2 ∈ Ω := by rfl

/-- Every nonempty domain `Ω` admits a valid constant source curve on `[0, T]`. -/
theorem isValidSourceCurve_const {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} {xs : EuclideanSpace ℝ (Fin d)} (hlam : 0 ≤ lam) (hxs : xs ∈ Ω) :
    IsValidSourceCurve T Ω (fun _ ↦ (lam, xs)) :=
  fun _ _ ↦ ⟨hlam, hxs⟩

/-- Literal contaminant source shape function
`min(1 / 2, exp(-ln(ε) ‖y - xs‖² / r²))` as printed in the source text. -/
def ansatzSourceLiteral (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (1 / 2) (Real.exp (-Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2))

theorem ansatzSourceLiteral_def (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSourceLiteral xs r ε y =
      min (1 / 2) (Real.exp (-Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2)) := by rfl

@[simp]
theorem ansatzSourceLiteral_apply (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSourceLiteral xs r ε y =
      min (1 / 2) (Real.exp (-Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2)) := by rfl

/-- Repaired localized plateau-Gaussian contaminant source shape function
`min(1 / 2, exp(ln(ε) ‖y - xs‖² / r²))` for threshold `0 < ε < 1`. -/
def ansatzSource (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (1 / 2) (Real.exp (Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2))

theorem ansatzSource_def (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSource xs r ε y =
      min (1 / 2) (Real.exp (Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2)) := by rfl

/-- Smooth unclipped Gaussian contaminant source shape function
`exp(ln(ε) ‖y - xs‖² / r²)`. -/
def ansatzSourceSmooth (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2)

theorem ansatzSourceSmooth_def (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSourceSmooth xs r ε y = Real.exp (Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2) := by rfl

@[simp]
theorem ansatzSourceSmooth_apply (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSourceSmooth xs r ε y = Real.exp (Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2) := by rfl

/-- `ansatzSource` is the pointwise minimum of `1 / 2` and `ansatzSourceSmooth`. -/
theorem ansatzSource_eq_min_ansatzSourceSmooth (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSource xs r ε y = min (1 / 2) (ansatzSourceSmooth xs r ε y) := by rfl

/-- Campus benchmark source radius `r = 25` (meters). -/
def campusSourceRadius : ℝ := 25

theorem campusSourceRadius_def : campusSourceRadius = 25 := by rfl

@[simp, grind =]
theorem campusSourceRadius_val : campusSourceRadius = 25 := by rfl

/-- Campus benchmark source threshold `ε = 1 / 1000`. -/
def campusSourceThreshold : ℝ := 1 / 1000

theorem campusSourceThreshold_def : campusSourceThreshold = 1 / 1000 := by rfl

@[simp, grind =]
theorem campusSourceThreshold_val : campusSourceThreshold = 1 / 1000 := by rfl

/-- Constant collapse of the literal formula: whenever `0 < ε` and `ε ≤ 1`,
`ansatzSourceLiteral xs r ε y = 1 / 2` for every `y`, independent of `xs` and `r`. -/
theorem ansatzSourceLiteral_eq_half_of_le_one (xs : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSourceLiteral xs r ε y = 1 / 2 := by
  rw [ansatzSourceLiteral_def, min_eq_left_iff]
  have hlog : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
  have hexp : (1 : ℝ) ≤ Real.exp (-Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2) :=
    Real.one_le_exp (by positivity)
  linarith

/-- Replacing `ε` by `ε⁻¹` in `ansatzSourceLiteral` recovers `ansatzSource`. -/
theorem ansatzSourceLiteral_inv_eq_ansatzSource (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSourceLiteral xs r ε⁻¹ y = ansatzSource xs r ε y := by
  rw [ansatzSourceLiteral_def, ansatzSource_def, Real.log_inv, neg_neg]

/-- Radial symmetry of `ansatzSource` around `xs`. -/
theorem ansatzSource_radial (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    {y z : EuclideanSpace ℝ (Fin d)} (hnorm : ‖y - xs‖ = ‖z - xs‖) :
    ansatzSource xs r ε y = ansatzSource xs r ε z := by
  simp only [ansatzSource_def, hnorm]

/-- Strict positivity `0 < ansatzSource xs r ε y`. -/
theorem ansatzSource_pos (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 < ansatzSource xs r ε y := by
  rw [ansatzSource_def, lt_min_iff]
  exact ⟨by norm_num, Real.exp_pos _⟩

/-- Nonnegativity `0 ≤ ansatzSource xs r ε y`. -/
theorem ansatzSource_nonneg (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ansatzSource xs r ε y :=
  (ansatzSource_pos xs r ε y).le

/-- Pointwise upper bound `ansatzSource xs r ε y ≤ 1 / 2`. -/
theorem ansatzSource_le_half (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ansatzSource xs r ε y ≤ 1 / 2 :=
  min_le_left _ _

/-- At the source center `y = xs`, `ansatzSource xs r ε xs = 1 / 2`. -/
@[simp]
theorem ansatzSource_self (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ) :
    ansatzSource xs r ε xs = 1 / 2 := by
  rw [ansatzSource_def, sub_self, norm_zero]
  norm_num

/-- On the sphere `‖y - xs‖ = r`, `ansatzSource xs r ε y = ε` whenever `0 < r`, `0 < ε`, and
`ε ≤ 1 / 2`. -/
theorem ansatzSource_eq_of_norm_sub_eq {xs y : EuclideanSpace ℝ (Fin d)} {r ε : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hy : ‖y - xs‖ = r) :
    ansatzSource xs r ε y = ε := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have harg : Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2 = Real.log ε := by
    rw [hy, mul_div_assoc, div_self hr2, mul_one]
  rw [ansatzSource_def, harg, Real.exp_log hε0, min_eq_right hε_half]

/-- Smoothness (`C^∞`) of the unclipped Gaussian `ansatzSourceSmooth`. -/
theorem contDiff_ansatzSourceSmooth (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ansatzSourceSmooth xs r ε) := by
  have hnorm2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xs‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hexp_arg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log ε * ‖y - xs‖ ^ 2 / r ^ 2) := by
    simpa [div_eq_mul_inv, mul_assoc] using (contDiff_const.mul hnorm2).mul contDiff_const
  exact Real.contDiff_exp.comp hexp_arg

/-- Continuity of `ansatzSource xs r ε`. -/
theorem continuous_ansatzSource (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ) :
    Continuous (ansatzSource xs r ε) :=
  continuous_const.min (contDiff_ansatzSourceSmooth xs r ε).continuous

/-- Square-integrability of `ansatzSource xs r ε` on any bounded domain `Ω`. -/
theorem memLp_ansatzSource (xs : EuclideanSpace ℝ (Fin d)) (r ε : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) :
    MemLp (ansatzSource xs r ε) 2 (volume.restrict Ω) := by
  have hfin : Fact (volume Ω < ⊤) := ⟨hΩ_bdd.measure_lt_top⟩
  refine memLp_of_bounded (a := 0) (b := 1 / 2) ?_
    (continuous_ansatzSource xs r ε).aestronglyMeasurable 2
  exact Filter.Eventually.of_forall fun y ↦
    ⟨ansatzSource_nonneg xs r ε y, ansatzSource_le_half xs r ε y⟩

/-- Center identifiability for `ansatzSource`: when `0 < r` and `0 < ε < 1 / 2`,
equality of the spatial profiles `ansatzSource xs₁ r ε` and `ansatzSource xs₂ r ε` uniquely
identifies `xs₁ = xs₂`. -/
theorem ansatzSource_injective_center {xs₁ xs₂ : EuclideanSpace ℝ (Fin d)}
    {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (heq : ∀ y, ansatzSource xs₁ r ε y = ansatzSource xs₂ r ε y) :
    xs₁ = xs₂ := by
  by_contra hne
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 (by linarith)
  have hnorm_pos : 0 < ‖xs₁ - xs₂‖ := norm_sub_pos_iff.mpr hne
  let u : EuclideanSpace ℝ (Fin d) := (‖xs₁ - xs₂‖⁻¹) • (xs₁ - xs₂)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  let y : EuclideanSpace ℝ (Fin d) := xs₁ + r • u
  have hy₁ : ‖y - xs₁‖ = r := by simp [y, norm_smul, abs_of_pos hr, hu_norm]
  have hy₂ : r < ‖y - xs₂‖ := by
    have hsub : y - xs₂ = (r + ‖xs₁ - xs₂‖) • u := by
      rw [show y - xs₂ = (xs₁ - xs₂) + r • u by simp [y]; abel]
      have hxs : xs₁ - xs₂ = ‖xs₁ - xs₂‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      conv_lhs => rw [hxs]
      rw [← add_smul, add_comm]
    rw [hsub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
      abs_of_pos (add_pos hr hnorm_pos)]
    linarith
  have hval₁ : ansatzSource xs₁ r ε y = ε :=
    ansatzSource_eq_of_norm_sub_eq hr hε0 hε_half.le hy₁
  have hquot : 1 < ‖y - xs₂‖ ^ 2 / r ^ 2 :=
    (one_lt_div (pow_pos hr 2)).mpr (sq_lt_sq' (by linarith) hy₂)
  have hexp_lt : Real.exp (Real.log ε * ‖y - xs₂‖ ^ 2 / r ^ 2) < ε := by
    calc
      Real.exp (Real.log ε * ‖y - xs₂‖ ^ 2 / r ^ 2) < Real.exp (Real.log ε) := by
        rw [Real.exp_lt_exp, mul_div_assoc]; nlinarith
      _ = ε := Real.exp_log hε0
  have hval₂ : ansatzSource xs₂ r ε y < ε :=
    (min_le_right _ _).trans_lt hexp_lt
  linarith [heq y]

/-- Bounded open two-dimensional benchmark ball `B(0, 100) ⊆ ℝ²` at campus scale. -/
def campusDomain2D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 100

theorem campusDomain2D_def : campusDomain2D = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 100 := by
  rfl

@[simp, grind =]
theorem mem_campusDomain2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ campusDomain2D ↔ ‖x‖ < 100 := by simp [campusDomain2D]

/-- First benchmark source center `(0, 0) ∈ campusDomain2D`. -/
def campusCenter1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

@[simp]
theorem campusCenter1_val : campusCenter1 = !₂[0, 0] := by rfl

/-- Second distinct benchmark source center `(30, 0) ∈ campusDomain2D`. -/
def campusCenter2 : EuclideanSpace ℝ (Fin 2) := !₂[30, 0]

@[simp]
theorem campusCenter2_val : campusCenter2 = !₂[30, 0] := by rfl

/-- Plateau-transition kink point `yKink = (r √(ln(1/2) / ln(ε)), 0)` around `campusCenter1`. -/
def campusKinkPoint : EuclideanSpace ℝ (Fin 2) :=
  !₂[campusSourceRadius * Real.sqrt (Real.log (1 / 2) / Real.log campusSourceThreshold), 0]

theorem campusKinkPoint_def :
    campusKinkPoint =
      !₂[campusSourceRadius *
          Real.sqrt (Real.log (1 / 2) / Real.log campusSourceThreshold), 0] := by rfl

/-- On the bounded open two-dimensional domain `campusDomain2D = B(0, 100)` with
`r = campusSourceRadius` (`25`) and `ε = campusSourceThreshold` (`1 / 1000`), the distinct centers
`campusCenter1 ≠ campusCenter2` in `campusDomain2D` collapse under `ansatzSourceLiteral` to the
same constant `1 / 2`, whereas `ansatzSource` distinguishes them. -/
theorem campusDomain2D_literal_collapse_and_repaired_sep :
    IsOpen campusDomain2D ∧
      Bornology.IsBounded campusDomain2D ∧
      campusCenter1 ∈ campusDomain2D ∧
      campusCenter2 ∈ campusDomain2D ∧
      campusCenter1 ≠ campusCenter2 ∧
      ansatzSourceLiteral campusCenter1 campusSourceRadius campusSourceThreshold =
        (fun _ ↦ (1 / 2 : ℝ)) ∧
      ansatzSourceLiteral campusCenter2 campusSourceRadius campusSourceThreshold =
        (fun _ ↦ (1 / 2 : ℝ)) ∧
      ansatzSource campusCenter1 campusSourceRadius campusSourceThreshold ≠
        ansatzSource campusCenter2 campusSourceRadius campusSourceThreshold := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [campusCenter1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [campusCenter2, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [campusCenter1, campusCenter2] at h0
  · funext y
    exact ansatzSourceLiteral_eq_half_of_le_one campusCenter1 campusSourceRadius
      (by norm_num [campusSourceThreshold]) (by norm_num [campusSourceThreshold]) y
  · funext y
    exact ansatzSourceLiteral_eq_half_of_le_one campusCenter2 campusSourceRadius
      (by norm_num [campusSourceThreshold]) (by norm_num [campusSourceThreshold]) y
  · intro hfun
    have heq := ansatzSource_injective_center (d := 2)
      (by norm_num [campusSourceRadius]) (by norm_num [campusSourceThreshold])
      (by norm_num [campusSourceThreshold]) (congrFun hfun)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num [campusCenter1, campusCenter2] at h0

/-- Non-differentiability of `ansatzSource campusCenter1 campusSourceRadius campusSourceThreshold`
at the plateau-transition point `campusKinkPoint ∈ campusDomain2D` on the sphere
`‖campusKinkPoint - campusCenter1‖ =
  campusSourceRadius * √(ln(1/2) / ln(campusSourceThreshold))`. -/
theorem not_differentiableAt_ansatzSource_campusKink :
    campusKinkPoint ∈ campusDomain2D ∧
      ‖campusKinkPoint - campusCenter1‖ =
        campusSourceRadius *
          Real.sqrt (Real.log (1 / 2) / Real.log campusSourceThreshold) ∧
      ¬ DifferentiableAt ℝ
          (ansatzSource campusCenter1 campusSourceRadius campusSourceThreshold)
          campusKinkPoint := by
  set r := campusSourceRadius
  set ε := campusSourceThreshold
  have hr_pos : 0 < r := by norm_num [r, campusSourceRadius]
  have hε_pos : 0 < ε := by norm_num [ε, campusSourceThreshold]
  have hlog_half_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_eps_lt : Real.log ε < Real.log (1 / 2 : ℝ) :=
    Real.log_lt_log hε_pos (by norm_num [ε, campusSourceThreshold])
  have hlog_eps_neg : Real.log ε < 0 := hlog_eps_lt.trans hlog_half_neg
  set q := Real.log (1 / 2) / Real.log ε
  have hq_pos : 0 < q := div_pos_of_neg_of_neg hlog_half_neg hlog_eps_neg
  have hq_lt_one : q < 1 := (div_lt_one_of_neg hlog_eps_neg).mpr hlog_eps_lt
  set s₀ := r * Real.sqrt q
  have hs₀_pos : 0 < s₀ := mul_pos hr_pos (Real.sqrt_pos.mpr hq_pos)
  have hs₀_lt_r : s₀ < r := by
    have hsqrt_lt : Real.sqrt q < 1 :=
      (Real.sqrt_lt_sqrt hq_pos.le hq_lt_one).trans_eq Real.sqrt_one
    nlinarith
  have hc1_zero : campusCenter1 = 0 := by ext i; fin_cases i <;> simp [campusCenter1]
  have hkink_norm : ‖campusKinkPoint‖ = s₀ := by
    rw [campusKinkPoint_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change √(‖s₀‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = s₀
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_of_nonneg hs₀_pos.le,
      Real.sqrt_sq hs₀_pos.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_campusDomain2D_iff, hkink_norm]
    have hr_val : r = 25 := rfl
    linarith
  · rw [hc1_zero, sub_zero, hkink_norm]
  · intro hdiff
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, 0]
    have hγ_diff : DifferentiableAt ℝ γ s₀ := by
      rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [γ]
    have hγ_s0 : γ s₀ = campusKinkPoint := rfl
    have hdiff_γs0 : DifferentiableAt ℝ (ansatzSource campusCenter1 r ε) (γ s₀) := by rwa [hγ_s0]
    have h1D_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ ansatzSource campusCenter1 r ε (γ t)) s₀ := hdiff_γs0.comp s₀ hγ_diff
    let g : ℝ → ℝ := fun t ↦ Real.exp (Real.log ε * t ^ 2 / r ^ 2)
    have h1D_eq : (fun t : ℝ ↦ ansatzSource campusCenter1 r ε (γ t)) =
        fun t ↦ min (1 / 2) (g t) := by
      funext t
      have hnorm_t : ‖γ t - campusCenter1‖ ^ 2 = t ^ 2 := by
        rw [hc1_zero, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        change √(‖t‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) ^ 2 = t ^ 2
        rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (sq_nonneg t)]
      rw [ansatzSource_def, hnorm_t]
    rw [h1D_eq] at h1D_diff
    have hs₀_sq : s₀ ^ 2 / r ^ 2 = q := by
      calc
        s₀ ^ 2 / r ^ 2 = (r ^ 2 * Real.sqrt q ^ 2) / r ^ 2 := by ring
        _ = Real.sqrt q ^ 2 := mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_pos.ne')
        _ = q := Real.sq_sqrt hq_pos.le
    have hg_s0 : g s₀ = 1 / 2 := by
      have harg : Real.log ε * s₀ ^ 2 / r ^ 2 = Real.log (1 / 2) := by
        rw [mul_div_assoc, hs₀_sq, mul_div_cancel₀ _ hlog_eps_neg.ne]
      simpa [g, harg] using Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)
    have hg_deriv : HasDerivAt g (g s₀ * (2 * Real.log ε * s₀ / r ^ 2)) s₀ := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ Real.log ε * t ^ 2 / r ^ 2)
          (2 * Real.log ε * s₀ / r ^ 2) s₀ := by
        have hc := (by simpa using hasDerivAt_pow 2 s₀ :
          HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s₀) s₀).const_mul (Real.log ε / r ^ 2)
        have hfn : (fun t : ℝ ↦ Real.log ε / r ^ 2 * t ^ 2) =
            fun t : ℝ ↦ Real.log ε * t ^ 2 / r ^ 2 := by funext t; ring
        have hval : Real.log ε / r ^ 2 * (2 * s₀) = 2 * Real.log ε * s₀ / r ^ 2 := by ring
        rwa [hfn, hval] at hc
      exact (Real.hasDerivAt_exp _).comp s₀ hpoly
    set f := fun t : ℝ ↦ min (1 / 2) (g t)
    have hf_left : HasDerivWithinAt f 0 (Set.Iic s₀) s₀ := by
      refine (hasDerivWithinAt_const s₀ (Set.Iic s₀) (1 / 2 : ℝ)).congr_of_eventuallyEq
        ?_ (by simp [f, hg_s0])
      have hmem : Set.Ioc 0 s₀ ∈ 𝓝[Set.Iic s₀] s₀ :=
        mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hs₀_pos, fun x hx ↦ ⟨hx.1, hx.2⟩⟩
      filter_upwards [hmem] with t ht
      rcases ht.2.eq_or_lt with rfl | hlt
      · simp [f, hg_s0]
      · have hdiv_lt : t ^ 2 / r ^ 2 < q := by
          rw [← hs₀_sq]
          exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith [ht.1]) hlt) (pow_pos hr_pos 2)
        have harg_gt : Real.log (1 / 2) < Real.log ε * t ^ 2 / r ^ 2 := by
          have h1 := mul_lt_mul_of_neg_left hdiv_lt hlog_eps_neg
          have h2 : Real.log ε * q = Real.log (1 / 2) := mul_div_cancel₀ _ hlog_eps_neg.ne
          simpa [mul_div_assoc, h2] using h1
        have hg_gt : 1 / 2 < g t := by
          calc
            (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2)) := (Real.exp_log (by norm_num)).symm
            _ < g t := Real.exp_lt_exp.mpr harg_gt
        exact min_eq_left hg_gt.le
    have hf_right : HasDerivWithinAt f (g s₀ * (2 * Real.log ε * s₀ / r ^ 2))
        (Set.Ici s₀) s₀ := by
      refine hg_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [f, hg_s0])
      refine Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : s₀ ≤ t) ↦ ?_
      have hdiv_le : q ≤ t ^ 2 / r ^ 2 := by
        rw [← hs₀_sq]
        exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) ht) (pow_pos hr_pos 2).le
      have harg_le : Real.log ε * t ^ 2 / r ^ 2 ≤ Real.log (1 / 2) := by
        have h1 := mul_le_mul_of_nonpos_left hdiv_le hlog_eps_neg.le
        have h2 : Real.log ε * q = Real.log (1 / 2) := mul_div_cancel₀ _ hlog_eps_neg.ne
        simpa [mul_div_assoc, h2] using h1
      have hg_le : g t ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr harg_le).trans_eq (Real.exp_log (by norm_num))
      exact min_eq_right hg_le
    have hderiv_zero : deriv f s₀ = 0 := by
      rw [← h1D_diff.derivWithin (uniqueDiffWithinAt_Iic s₀),
        hf_left.derivWithin (uniqueDiffWithinAt_Iic s₀)]
    have hderiv_neg : deriv f s₀ = g s₀ * (2 * Real.log ε * s₀ / r ^ 2) := by
      rw [← h1D_diff.derivWithin (uniqueDiffWithinAt_Ici s₀),
        hf_right.derivWithin (uniqueDiffWithinAt_Ici s₀)]
    have hslope_neg : g s₀ * (2 * Real.log ε * s₀ / r ^ 2) < 0 := by
      rw [hg_s0]
      have hquot_neg : 2 * Real.log ε * s₀ / r ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hs₀_pos) (pow_pos hr_pos 2)
      linarith
    linarith

end SourceShapeFunctions

/-! ### 3. Spatially-Averaged Sensor Bump and Bounded Space-Time Observation Operator -/

section SensorObservationOperator

/-- Predicate for a smooth, radially symmetric sensor bump function `η : E → ℝ` on a real inner
product space `E`: `η` is `C^∞`, radially symmetric, identically `1` on `B(0, σ)`, compactly
supported inside `B(0, 1)` (`tsupport η ⊆ B(0, 1)`), and `[0, 1]`-valued everywhere. -/
def IsSensorBump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (η : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ x y, ‖x‖ = ‖y‖ → η x = η y) ∧
    (∀ x ∈ Metric.ball (0 : E) σ, η x = 1) ∧
    tsupport η ⊆ Metric.ball (0 : E) 1 ∧
    ∀ x, η x ∈ Set.Icc (0 : ℝ) 1

theorem isSensorBump_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (η : E → ℝ) :
    IsSensorBump σ η = (ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x y, ‖x‖ = ‖y‖ → η x = η y) ∧
      (∀ x ∈ Metric.ball (0 : E) σ, η x = 1) ∧ tsupport η ⊆ Metric.ball (0 : E) 1 ∧
      ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem isSensorBump_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} {η : E → ℝ} :
    IsSensorBump σ η ↔ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x y, ‖x‖ = ‖y‖ → η x = η y) ∧
      (∀ x ∈ Metric.ball (0 : E) σ, η x = 1) ∧ tsupport η ⊆ Metric.ball (0 : E) 1 ∧
      ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Existence of a smooth radially symmetric sensor bump `IsSensorBump σ η` on any real inner
product space whenever `0 < σ` and `σ < 1`, constructed via `ContDiffBump` on `ℝ` composed with
the squared Euclidean norm (`rIn = σ ^ 2`, `rOut = ((σ + 1) / 2) ^ 2`). -/
theorem exists_isSensorBump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : ∃ η : E → ℝ, IsSensorBump σ η := by
  let rMid : ℝ := (σ + 1) / 2
  have hrMid_gt : σ < rMid := by dsimp [rMid]; linarith
  have hrMid_lt : rMid < 1 := by dsimp [rMid]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨σ ^ 2, rMid ^ 2, pow_pos hσ0 2,
    sq_lt_sq' (by linarith) hrMid_gt⟩
  refine ⟨fun x : E ↦ b (‖x‖ ^ 2), ?_, fun x y hxy ↦ by simp [hxy], ?_, ?_,
    fun x ↦ ⟨b.nonneg, b.le_one⟩⟩
  · have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) (b : ℝ → ℝ) := b.contDiff (n := ⊤)
    exact hb_smooth.comp ((contDiff_id (E := E)).norm_sq ℝ)
  · intro x hx
    rw [mem_ball_zero_iff] at hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg x]) hx.le
  · refine (closure_minimal ?_ Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hrMid_lt)
    intro x hx
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra hnot
    push Not at hnot
    have hsq : rMid ^ 2 ≤ dist (‖x‖ ^ 2) 0 := by
      rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith) hnot.le
    exact hx (b.zero_of_le_dist hsq)

section ObservationCLM

variable {d Nobs : ℕ}

/-- Space-time cylinder product measure `(volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)` on
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
def spaceTimeMeasure (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)

theorem spaceTimeMeasure_def (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    spaceTimeMeasure T Ω = (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω) := by rfl

/-- When `Bornology.IsBounded Ω`, `spaceTimeMeasure T Ω` is a finite measure. -/
theorem isFiniteMeasure_spaceTimeMeasure (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) : IsFiniteMeasure (spaceTimeMeasure T Ω) := by
  rw [spaceTimeMeasure_def]
  have hIoo_fact : Fact (volume (Set.Ioo (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hΩ_fact : Fact (volume Ω < ⊤) := ⟨hΩ_bdd.measure_lt_top⟩
  infer_instance

/-- Space-time shifted sensor kernel `η_i(t, y) = η(y - x_obs, t - t_obs)` on
`ℝ × EuclideanSpace ℝ (Fin d)`, using the joint Euclidean norm on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
def sensorKernel (η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (obsPt p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  η (WithLp.toLp 2 (p.2 - obsPt.2, p.1 - obsPt.1))

theorem sensorKernel_def (η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (obsPt p : ℝ × EuclideanSpace ℝ (Fin d)) :
    sensorKernel η obsPt p = η (WithLp.toLp 2 (p.2 - obsPt.2, p.1 - obsPt.1)) := by rfl

@[simp, grind =]
theorem sensorKernel_apply (η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (obsPt p : ℝ × EuclideanSpace ℝ (Fin d)) :
    sensorKernel η obsPt p = η (WithLp.toLp 2 (p.2 - obsPt.2, p.1 - obsPt.1)) := by rfl

/-- Smoothness (`C^∞`) of `sensorKernel η obsPt` whenever `ContDiff ℝ ⊤ η`. -/
theorem contDiff_sensorKernel {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (obsPt : ℝ × EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (sensorKernel η obsPt) :=
  hη.comp <| WithLp.contDiff_toLp.comp <|
    (contDiff_snd.sub contDiff_const).prodMk (contDiff_fst.sub contDiff_const)

/-- Continuity of `sensorKernel η obsPt` whenever `Continuous η`. -/
theorem continuous_sensorKernel {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hη : Continuous η) (obsPt : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous (sensorKernel η obsPt) :=
  hη.comp <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp <|
    (continuous_snd.sub continuous_const).prodMk (continuous_fst.sub continuous_const)

/-- Square-integrability `MemLp (sensorKernel η obsPt) 2 (spaceTimeMeasure T Ω)` on any bounded
measurable spatial domain `Ω` and time horizon `T` when `Continuous η`. -/
theorem memLp_sensorKernel (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obsPt : ℝ × EuclideanSpace ℝ (Fin d)) :
    MemLp (sensorKernel η obsPt) 2 (spaceTimeMeasure T Ω) := by
  let hfin := isFiniteMeasure_spaceTimeMeasure T hΩ_bdd
  have hK : IsCompact (Set.Icc (0 : ℝ) T ×ˢ closure Ω) :=
    isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  have hcont : Continuous (sensorKernel η obsPt) := continuous_sensorKernel hη obsPt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hm_prod : MeasurableSet (Set.Icc (0 : ℝ) T ×ˢ closure Ω) :=
    isClosed_Icc.measurableSet.prod isClosed_closure.measurableSet
  have hae_mem : ∀ᵐ p ∂spaceTimeMeasure T Ω, p ∈ Set.Icc (0 : ℝ) T ×ˢ closure Ω := by
    rw [spaceTimeMeasure_def, Measure.ae_prod_mem_iff_ae_ae_mem hm_prod]
    have hx : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω := by
      filter_upwards [ae_restrict_mem hΩ_meas] with x hx using subset_closure hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards [hx] with x hx_cl using ⟨⟨ht.1.le, ht.2.le⟩, hx_cl⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable C (hae_mem.mono fun p hp ↦ hC p hp)

/-- The `L²` representative of `sensorKernel η obsPt` in `Lp ℝ 2 (spaceTimeMeasure T Ω)`. -/
def sensorKernelLp (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obsPt : ℝ × EuclideanSpace ℝ (Fin d)) : Lp ℝ 2 (spaceTimeMeasure T Ω) :=
  (memLp_sensorKernel T hΩ_bdd hΩ_meas hη obsPt).toLp (sensorKernel η obsPt)

theorem sensorKernelLp_def (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obsPt : ℝ × EuclideanSpace ℝ (Fin d)) :
    sensorKernelLp T hΩ_bdd hΩ_meas hη obsPt =
      (memLp_sensorKernel T hΩ_bdd hΩ_meas hη obsPt).toLp (sensorKernel η obsPt) := by rfl

/-- Almost-everywhere equality between `sensorKernelLp` and `sensorKernel`. -/
theorem coeFn_sensorKernelLp (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obsPt : ℝ × EuclideanSpace ℝ (Fin d)) :
    (sensorKernelLp T hΩ_bdd hΩ_meas hη obsPt : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        spaceTimeMeasure T Ω] sensorKernel η obsPt :=
  MemLp.coeFn_toLp (memLp_sensorKernel T hΩ_bdd hΩ_meas hη obsPt)

/-- Genuine bounded linear space-time observation operator
`ℬ : Lp ℝ 2 (spaceTimeMeasure T Ω) →L[ℝ] EuclideanSpace ℝ (Fin Nobs)` mapping a concentration
state `u` to the vector of sensor averages `i ↦ ⟪sensorKernelLp ... (obs i), u⟫_ℝ`. -/
def spaceTimeObsCLM (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d)) :
    Lp ℝ 2 (spaceTimeMeasure T Ω) →L[ℝ] EuclideanSpace ℝ (Fin Nobs) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nobs ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)))

theorem spaceTimeObsCLM_def (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceTimeObsCLM T hΩ_bdd hΩ_meas hη obs =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nobs ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          innerSL ℝ (sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i))) := by rfl

/-- Coordinatewise `L²` inner-product characterization of `spaceTimeObsCLM`. -/
theorem spaceTimeObsCLM_apply_inner (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d))
    (u : Lp ℝ 2 (spaceTimeMeasure T Ω)) (i : Fin Nobs) :
    spaceTimeObsCLM T hΩ_bdd hΩ_meas hη obs u i =
      ⟪sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i), u⟫_ℝ := by rfl

/-- Iterated Fubini integral formula for the `i`-th coordinate of `spaceTimeObsCLM`:
`(spaceTimeObsCLM ... u) i = ∫ t in Ioo 0 T, ∫ y in Ω, u (t, y) * sensorKernel η (obs i) (t, y)`. -/
theorem spaceTimeObsCLM_apply (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d))
    (u : Lp ℝ 2 (spaceTimeMeasure T Ω)) (i : Fin Nobs) :
    spaceTimeObsCLM T hΩ_bdd hΩ_meas hη obs u i =
      ∫ t in Set.Ioo 0 T, ∫ y in Ω, u (t, y) * sensorKernel η (obs i) (t, y) := by
  let hfin := isFiniteMeasure_spaceTimeMeasure T hΩ_bdd
  have hIoo_fact : Fact (volume (Set.Ioo (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hΩ_fact : Fact (volume Ω < ⊤) := ⟨hΩ_bdd.measure_lt_top⟩
  let kLp := sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)
  let uFn : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := u
  have hint_inner : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪kLp p, u p⟫_ℝ)
      (spaceTimeMeasure T Ω) := L2.integrable_inner kLp u
  have hae : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪kLp p, u p⟫_ℝ) =ᵐ[spaceTimeMeasure T Ω]
      fun p ↦ uFn p * sensorKernel η (obs i) p := by
    filter_upwards [coeFn_sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)] with p hp
    simp [kLp, uFn, hp, mul_comm]
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      uFn p * sensorKernel η (obs i) p)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) := by
    rw [← spaceTimeMeasure_def]
    exact hint_inner.congr hae
  rw [spaceTimeObsCLM_apply_inner, L2.inner_def, integral_congr_ae hae]
  change ∫ p, uFn p * sensorKernel η (obs i) p ∂spaceTimeMeasure T Ω =
    ∫ t in Set.Ioo 0 T, ∫ y in Ω, uFn (t, y) * sensorKernel η (obs i) (t, y)
  rw [spaceTimeMeasure_def, MeasureTheory.integral_prod _ hint_prod]

/-- Explicit Hilbert-Schmidt operator-norm bound for `spaceTimeObsCLM`:
`‖spaceTimeObsCLM ...‖ ≤ √(∑ i, ‖sensorKernelLp ... (obs i)‖ ^ 2)`. -/
theorem norm_spaceTimeObsCLM_le (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖spaceTimeObsCLM T hΩ_bdd hΩ_meas hη obs‖ ≤
      Real.sqrt (∑ i : Fin Nobs, ‖sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  let K := Real.sqrt (∑ i : Fin Nobs, ‖sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)‖ ^ 2)
  have hsq : ‖spaceTimeObsCLM T hΩ_bdd hΩ_meas hη obs u‖ ^ 2 ≤ (K * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin Nobs,
        ‖spaceTimeObsCLM T hΩ_bdd hΩ_meas hη obs u i‖ ^ 2 ≤
          ‖sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)‖ ^ 2 * ‖u‖ ^ 2 := fun i ↦ by
      rw [spaceTimeObsCLM_apply_inner]
      have hcs : ‖⟪sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i), u⟫_ℝ‖ ≤
          ‖sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)‖ * ‖u‖ := norm_inner_le_norm _ _
      nlinarith [norm_nonneg (⟪sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i), u⟫_ℝ)]
    calc
      ∑ i : Fin Nobs, ‖spaceTimeObsCLM T hΩ_bdd hΩ_meas hη obs u i‖ ^ 2
          ≤ ∑ i : Fin Nobs, ‖sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)‖ ^ 2 * ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin Nobs, ‖sensorKernelLp T hΩ_bdd hΩ_meas hη (obs i)‖ ^ 2) * ‖u‖ ^ 2 := by
        rw [← Finset.sum_mul]
      _ = (K * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Noise-weighted observation misfit vector `y = (1 / σ ^ 2) • (obs - dMeas)` in `ℝ^{Nobs}`. -/
def misfitVec (σ : ℝ) (obsVal dMeas : EuclideanSpace ℝ (Fin Nobs)) :
    EuclideanSpace ℝ (Fin Nobs) := (1 / σ ^ 2) • (obsVal - dMeas)

theorem misfitVec_def (σ : ℝ) (obsVal dMeas : EuclideanSpace ℝ (Fin Nobs)) :
    misfitVec σ obsVal dMeas = (1 / σ ^ 2) • (obsVal - dMeas) := by rfl

@[simp, grind =]
theorem misfitVec_apply (σ : ℝ) (obsVal dMeas : EuclideanSpace ℝ (Fin Nobs)) (i : Fin Nobs) :
    misfitVec σ obsVal dMeas i = (1 / σ ^ 2) * (obsVal i - dMeas i) := by simp [misfitVec]

@[simp]
theorem misfitVec_self (σ : ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs)) :
    misfitVec σ dMeas dMeas = 0 := by simp [misfitVec]

/-- Smooth right-hand side `∑ i, yMisfit i * sensorKernel η (obs i) p` of the continuous adjoint
advection-diffusion problem. -/
def adjointRhs (yMisfit : EuclideanSpace ℝ (Fin Nobs))
    (η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin Nobs, yMisfit i * sensorKernel η (obs i) p

theorem adjointRhs_def (yMisfit : EuclideanSpace ℝ (Fin Nobs))
    (η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d)) :
    adjointRhs yMisfit η obs =
      fun p ↦ ∑ i : Fin Nobs, yMisfit i * sensorKernel η (obs i) p := by rfl

@[simp, grind =]
theorem adjointRhs_apply (yMisfit : EuclideanSpace ℝ (Fin Nobs))
    (η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    adjointRhs yMisfit η obs p = ∑ i : Fin Nobs, yMisfit i * sensorKernel η (obs i) p := by rfl

/-- Global `C^∞` smoothness of `adjointRhs yMisfit η obs` on all of
`ℝ × EuclideanSpace ℝ (Fin d)` for arbitrary observation instants `obs i` (including `t_obs = 0`,
requiring no delayed measurement window `T_0 > 0`) whenever `ContDiff ℝ ⊤ η`. -/
theorem contDiff_adjointRhs (yMisfit : EuclideanSpace ℝ (Fin Nobs))
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (adjointRhs yMisfit η obs) := by
  rw [adjointRhs_def]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_sensorKernel hη (obs i))

/-- Square-integrability `MemLp (adjointRhs yMisfit η obs) 2 (spaceTimeMeasure T Ω)` on any bounded
measurable spatial domain `Ω` and time horizon `T` when `Continuous η`, for arbitrary observation
points `obs i` (including `t_obs = 0`). -/
theorem memLp_adjointRhs (T : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs))
    {η : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hη : Continuous η)
    (obs : Fin Nobs → ℝ × EuclideanSpace ℝ (Fin d)) :
    MemLp (adjointRhs yMisfit η obs) 2 (spaceTimeMeasure T Ω) := by
  rw [adjointRhs_def]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_sensorKernel T hΩ_bdd hΩ_meas hη (obs i)).const_mul (yMisfit i)

end ObservationCLM

end SensorObservationOperator

/-! ### 4. Classical Forward & Adjoint Advection-Diffusion Operators and Lagrange-Green Duality -/

section AdvectionDiffusionDuality

variable {d : ℕ}

/-- Spatial divergence `div F(x) = tr(DF(x))` of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
def spatialDiv (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

theorem spatialDiv_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by rfl

/-- Linearity of `spatialDiv` under addition at points of differentiability. -/
theorem spatialDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (fun y ↦ F y + G y) x = spatialDiv F x + spatialDiv G x := by
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, fderiv_fun_add hF hG,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Linearity of `spatialDiv` under subtraction at points of differentiability. -/
theorem spatialDiv_sub {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (fun y ↦ F y - G y) x = spatialDiv F x - spatialDiv G x := by
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, fderiv_fun_sub hF hG,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- Scalar multiplication rule `spatialDiv (c • F) x = c * spatialDiv F x`. -/
theorem spatialDiv_const_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ c • F y) x = c * spatialDiv F x := by
  change spatialDiv (c • F) x = c * spatialDiv F x
  rw [spatialDiv_def, spatialDiv_def, fderiv_const_smul_field]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (c • (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
    c * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  rw [map_smul, smul_eq_mul]

/-- Leibniz product rule for `spatialDiv`:
`spatialDiv (χ • F) x = χ x * spatialDiv F x + ⟪F x, ∇ χ x⟫_ℝ`. -/
theorem spatialDiv_smul {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hχ : DifferentiableAt ℝ χ x) (hF : DifferentiableAt ℝ F x) :
    spatialDiv (fun y ↦ χ y • F y) x = χ x * spatialDiv F x + ⟪F x, ∇ χ x⟫_ℝ := by
  rw [spatialDiv_def, spatialDiv_def, TauCeti.trace_fderiv_smul hχ hF,
    inner_gradient_right, RCLike.conj_to_real]

/-- The spatial divergence of the gradient of a `C²` scalar function equals its Laplacian:
`spatialDiv (∇ f) x = Δ f x`. -/
theorem spatialDiv_gradient_eq_laplacian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (∇ f) x = Δ f x := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hgrad_diff : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  rw [spatialDiv_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf'_diff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    b.repr_apply_apply]
  have hinner_fn : (fun y ↦ ⟪b i, ∇ f y⟫_ℝ) = fun y ↦ fderiv ℝ f y (b i) := by
    funext y; rw [inner_gradient_right, RCLike.conj_to_real]
  have hd : HasFDerivAt (fun y ↦ ⟪b i, ∇ f y⟫_ℝ)
      ((innerSL ℝ (b i)).comp (fderiv ℝ (∇ f) x)) x :=
    (innerSL ℝ (b i)).hasFDerivAt.comp x hgrad_diff.hasFDerivAt
  have hd_eq : fderiv ℝ (fun y ↦ ⟪b i, ∇ f y⟫_ℝ) x (b i) = ⟪b i, fderiv ℝ (∇ f) x (b i)⟫_ℝ := by
    rw [hd.fderiv]; rfl
  rw [← hinner_fn, hd_eq]; rfl

/-- Predicate stating that a spatial wind velocity field `v` is divergence-free everywhere. -/
def IsDivergenceFree (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x, spatialDiv v x = 0

theorem isDivergenceFree_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsDivergenceFree v = ∀ x, spatialDiv v x = 0 := by rfl

@[simp, grind =]
theorem isDivergenceFree_iff {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsDivergenceFree v ↔ ∀ x, spatialDiv v x = 0 := by rfl

/-- Every constant wind vector field is divergence-free. -/
theorem isDivergenceFree_const (c : EuclideanSpace ℝ (Fin d)) :
    IsDivergenceFree (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := fun _ ↦ by simp [spatialDiv_def]

/-- Classical forward advection-diffusion differential operator
`(u_t - κ Δ u + v · ∇ u)(t, x)` at `p = (t, x) ∈ ℝ × EuclideanSpace ℝ (Fin d)`. -/
def forwardPdeOp (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t ↦ u (t, p.2)) p.1 - κ * Δ (fun x ↦ u (p.1, x)) p.2 +
    ⟪v p.2, ∇ (fun x ↦ u (p.1, x)) p.2⟫_ℝ

theorem forwardPdeOp_def (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    forwardPdeOp κ v u p =
      deriv (fun t ↦ u (t, p.2)) p.1 - κ * Δ (fun x ↦ u (p.1, x)) p.2 +
        ⟪v p.2, ∇ (fun x ↦ u (p.1, x)) p.2⟫_ℝ := by rfl

@[simp, grind =]
theorem forwardPdeOp_apply (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    forwardPdeOp κ v u (t, x) =
      deriv (fun s ↦ u (s, x)) t - κ * Δ (fun y ↦ u (t, y)) x +
        ⟪v x, ∇ (fun y ↦ u (t, y)) x⟫_ℝ := by rfl

/-- Classical adjoint advection-diffusion differential operator
`(-q_t - κ Δ q - div(q v))(t, x)` at `p = (t, x) ∈ ℝ × EuclideanSpace ℝ (Fin d)`. -/
def adjointPdeOp (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  -deriv (fun t ↦ q (t, p.2)) p.1 - κ * Δ (fun x ↦ q (p.1, x)) p.2 -
    spatialDiv (fun x ↦ q (p.1, x) • v x) p.2

theorem adjointPdeOp_def (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    adjointPdeOp κ v q p =
      -deriv (fun t ↦ q (t, p.2)) p.1 - κ * Δ (fun x ↦ q (p.1, x)) p.2 -
        spatialDiv (fun x ↦ q (p.1, x) • v x) p.2 := by rfl

@[simp, grind =]
theorem adjointPdeOp_apply (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointPdeOp κ v q (t, x) =
      -deriv (fun s ↦ q (s, x)) t - κ * Δ (fun y ↦ q (t, y)) x -
        spatialDiv (fun y ↦ q (t, y) • v y) x := by rfl

/-- Classical solution predicate for the parameter-dependent forward advection-diffusion problem on
`(0, T) × Ω`: interior PDE with moving-source forcing `γ_λ(t) S(γ_{x_s}(t), r, x)`, homogeneous
Neumann condition `κ ⟪∇u, n⟫ = 0` on `Γ_+ ∪ Γ_0`, homogeneous Dirichlet condition `u = 0` on
`Γ_-`, and zero initial condition `u(0, x) = 0` on `Ω`. -/
def IsForwardClassicalSolution (T κ r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, forwardPdeOp κ v u (t, x) = (γ t).1 * S (γ t).2 r x) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ neumannBoundary Ω v nVec,
      κ * ⟪∇ (fun y ↦ u (t, y)) x, nVec x⟫_ℝ = 0) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ inflowBoundary Ω v nVec, u (t, x) = 0) ∧
    ∀ x ∈ Ω, u (0, x) = 0

theorem isForwardClassicalSolution_def (T κ r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsForwardClassicalSolution T κ r Ω v nVec S γ u =
      ((∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, forwardPdeOp κ v u (t, x) = (γ t).1 * S (γ t).2 r x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ neumannBoundary Ω v nVec,
          κ * ⟪∇ (fun y ↦ u (t, y)) x, nVec x⟫_ℝ = 0) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ inflowBoundary Ω v nVec, u (t, x) = 0) ∧
        ∀ x ∈ Ω, u (0, x) = 0) := by rfl

@[simp, grind =]
theorem isForwardClassicalSolution_iff {T κ r : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsForwardClassicalSolution T κ r Ω v nVec S γ u ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, forwardPdeOp κ v u (t, x) = (γ t).1 * S (γ t).2 r x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ neumannBoundary Ω v nVec,
          κ * ⟪∇ (fun y ↦ u (t, y)) x, nVec x⟫_ℝ = 0) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ inflowBoundary Ω v nVec, u (t, x) = 0) ∧
        ∀ x ∈ Ω, u (0, x) = 0 := by rfl

/-- Classical solution predicate for the final-value adjoint advection-diffusion problem on
`(0, T) × Ω`: interior backward PDE with sensor-weighted misfit forcing `rhs`, homogeneous Robin
condition `⟪q v + κ ∇q, n⟫ = 0` on `Γ_+ ∪ Γ_0`, homogeneous Dirichlet condition `q = 0` on `Γ_-`,
and terminal condition `q(T, x) = 0` on `Ω`. -/
def IsAdjointClassicalSolution (T κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rhs q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, adjointPdeOp κ v q (t, x) = rhs (t, x)) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ neumannBoundary Ω v nVec,
      ⟪q (t, x) • v x + κ • ∇ (fun y ↦ q (t, y)) x, nVec x⟫_ℝ = 0) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ inflowBoundary Ω v nVec, q (t, x) = 0) ∧
    ∀ x ∈ Ω, q (T, x) = 0

theorem isAdjointClassicalSolution_def (T κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rhs q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdjointClassicalSolution T κ Ω v nVec rhs q =
      ((∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, adjointPdeOp κ v q (t, x) = rhs (t, x)) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ neumannBoundary Ω v nVec,
          ⟪q (t, x) • v x + κ • ∇ (fun y ↦ q (t, y)) x, nVec x⟫_ℝ = 0) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ inflowBoundary Ω v nVec, q (t, x) = 0) ∧
        ∀ x ∈ Ω, q (T, x) = 0) := by rfl

@[simp, grind =]
theorem isAdjointClassicalSolution_iff {T κ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {rhs q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdjointClassicalSolution T κ Ω v nVec rhs q ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, adjointPdeOp κ v q (t, x) = rhs (t, x)) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ neumannBoundary Ω v nVec,
          ⟪q (t, x) • v x + κ • ∇ (fun y ↦ q (t, y)) x, nVec x⟫_ℝ = 0) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ inflowBoundary Ω v nVec, q (t, x) = 0) ∧
        ∀ x ∈ Ω, q (T, x) = 0 := by rfl

/-- Zero-forcing / zero-state consistency witness for `IsForwardClassicalSolution` and
`IsAdjointClassicalSolution`. -/
theorem isForwardAndAdjointClassicalSolution_zero (T κ r : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : EuclideanSpace ℝ (Fin d)) :
    IsForwardClassicalSolution T κ r Ω v nVec S (fun _ ↦ (0, xs)) (fun _ ↦ 0) ∧
      IsAdjointClassicalSolution T κ Ω v nVec (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨⟨fun _ _ _ _ ↦ by simp [forwardPdeOp_apply], fun _ _ _ _ ↦ by simp,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
   ⟨fun _ _ _ _ ↦ by simp [adjointPdeOp_apply, spatialDiv_def], fun _ _ _ _ ↦ by simp,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Continuous candidate-location dual field
`φ_n(x) = - ∫ z in Ω, S x z * q (dt * n, z)` at discrete time step `n`. -/
def continuousDualField (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∫ z in Ω, S x z * q (dt * (n : ℝ), z)

theorem continuousDualField_def (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    continuousDualField S q Ω dt n x = -∫ z in Ω, S x z * q (dt * (n : ℝ), z) := by rfl

@[simp, grind =]
theorem continuousDualField_apply (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    continuousDualField S q Ω dt n x = -∫ z in Ω, S x z * q (dt * (n : ℝ), z) := by rfl

/-- When the wind field `v` is differentiable at `p.2` and divergence-free,
`spatialDiv (fun x ↦ q (p.1, x) • v x) p.2 = ⟪v p.2, ∇ (fun x ↦ q (p.1, x)) p.2⟫_ℝ`. -/
theorem spatialDiv_smul_eq_of_isDivergenceFree
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hv_diff : DifferentiableAt ℝ v p.2) (hq_diff : DifferentiableAt ℝ (fun x ↦ q (p.1, x)) p.2)
    (hv_div : IsDivergenceFree v) :
    spatialDiv (fun x ↦ q (p.1, x) • v x) p.2 = ⟪v p.2, ∇ (fun x ↦ q (p.1, x)) p.2⟫_ℝ := by
  rw [spatialDiv_smul hq_diff hv_diff, hv_div p.2, mul_zero, zero_add]

/-- When `v` is differentiable at `p.2` and divergence-free, the adjoint advection-diffusion
operator simplifies to `-q_t - κ Δq - ⟪v, ∇q⟫_ℝ`. -/
theorem adjointPdeOp_eq_of_isDivergenceFree (κ : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hv_diff : DifferentiableAt ℝ v p.2) (hq_diff : DifferentiableAt ℝ (fun x ↦ q (p.1, x)) p.2)
    (hv_div : IsDivergenceFree v) :
    adjointPdeOp κ v q p =
      -deriv (fun t ↦ q (t, p.2)) p.1 - κ * Δ (fun x ↦ q (p.1, x)) p.2 -
        ⟪v p.2, ∇ (fun x ↦ q (p.1, x)) p.2⟫_ℝ := by
  rw [adjointPdeOp_def, spatialDiv_smul_eq_of_isDivergenceFree hv_diff hq_diff hv_div]

/-- Spatial Lagrange-Green flux vector field
`J(t, x) = u(t, x) • (q(t, x) • v(x) + κ • ∇q(t, ·)(x)) - q(t, x) • (κ • ∇u(t, ·)(x))`. -/
def greenSpatialFlux (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u (t, x) • (q (t, x) • v x + κ • ∇ (fun y ↦ q (t, y)) x) -
    q (t, x) • (κ • ∇ (fun y ↦ u (t, y)) x)

theorem greenSpatialFlux_def (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    greenSpatialFlux κ v u q t x =
      u (t, x) • (q (t, x) • v x + κ • ∇ (fun y ↦ q (t, y)) x) -
        q (t, x) • (κ • ∇ (fun y ↦ u (t, y)) x) := by rfl

@[simp, grind =]
theorem greenSpatialFlux_apply (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    greenSpatialFlux κ v u q t x =
      u (t, x) • (q (t, x) • v x + κ • ∇ (fun y ↦ q (t, y)) x) -
        q (t, x) • (κ • ∇ (fun y ↦ u (t, y)) x) := by rfl

/-- Pointwise space-time Lagrange-Green identity for the forward and adjoint advection-diffusion
operators (valid without assuming `v` is divergence-free because `adjointPdeOp` is in conservative
form `-div(q v)`):
`forwardPdeOp κ v u (t, x) * q (t, x) - u (t, x) * adjointPdeOp κ v q (t, x) =
  deriv (fun s ↦ u (s, x) * q (s, x)) t + spatialDiv (greenSpatialFlux κ v u q t) x`. -/
theorem forwardPdeOp_mul_sub_mul_adjointPdeOp (κ : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu_space : ContDiff ℝ 2 (fun y ↦ u (t, y)))
    (hq_space : ContDiff ℝ 2 (fun y ↦ q (t, y)))
    (hu_time : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hq_time : DifferentiableAt ℝ (fun s ↦ q (s, x)) t)
    (hv_diff : DifferentiableAt ℝ v x) :
    forwardPdeOp κ v u (t, x) * q (t, x) - u (t, x) * adjointPdeOp κ v q (t, x) =
      deriv (fun s ↦ u (s, x) * q (s, x)) t +
        spatialDiv (greenSpatialFlux κ v u q t) x := by
  set uf : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u (t, y)
  set qf : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ q (t, y)
  have huf_diff : DifferentiableAt ℝ uf x := hu_space.differentiable (by norm_num) x
  have hqf_diff : DifferentiableAt ℝ qf x := hq_space.differentiable (by norm_num) x
  have hgrad_u_diff : DifferentiableAt ℝ (∇ uf) x :=
    (hu_space.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hgrad_q_diff : DifferentiableAt ℝ (∇ qf) x :=
    (hq_space.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hqv_diff : DifferentiableAt ℝ (fun y ↦ qf y • v y) x := hqf_diff.smul hv_diff
  have ht_prod : deriv (fun s ↦ u (s, x) * q (s, x)) t =
      deriv (fun s ↦ u (s, x)) t * q (t, x) + u (t, x) * deriv (fun s ↦ q (s, x)) t :=
    deriv_mul hu_time hq_time
  have hflux_eq : greenSpatialFlux κ v u q t =
      fun y ↦ uf y • (qf y • v y) + κ • (uf y • ∇ qf y - qf y • ∇ uf y) := by
    funext y
    simp only [greenSpatialFlux_apply, uf, qf, smul_add, smul_sub]
    rw [smul_comm (uf y) κ (∇ qf y), smul_comm (qf y) κ (∇ uf y)]
    abel
  have hdiv_adv : spatialDiv (fun y ↦ uf y • (qf y • v y)) x =
      uf x * spatialDiv (fun y ↦ qf y • v y) x + qf x * ⟪v x, ∇ uf x⟫_ℝ := by
    rw [spatialDiv_smul huf_diff hqv_diff, real_inner_smul_left]
  have hdiv_diff1 : spatialDiv (fun y ↦ uf y • ∇ qf y) x =
      uf x * Δ qf x + ⟪∇ qf x, ∇ uf x⟫_ℝ := by
    rw [spatialDiv_smul huf_diff hgrad_q_diff, spatialDiv_gradient_eq_laplacian hq_space x]
  have hdiv_diff2 : spatialDiv (fun y ↦ qf y • ∇ uf y) x =
      qf x * Δ uf x + ⟪∇ uf x, ∇ qf x⟫_ℝ := by
    rw [spatialDiv_smul hqf_diff hgrad_u_diff, spatialDiv_gradient_eq_laplacian hu_space x]
  have hd_u_qv : DifferentiableAt ℝ (fun y ↦ uf y • (qf y • v y)) x := huf_diff.smul hqv_diff
  have hd_uq : DifferentiableAt ℝ (fun y ↦ uf y • ∇ qf y) x := huf_diff.smul hgrad_q_diff
  have hd_qu : DifferentiableAt ℝ (fun y ↦ qf y • ∇ uf y) x := hqf_diff.smul hgrad_u_diff
  have hd_diff : DifferentiableAt ℝ (fun y ↦ κ • (uf y • ∇ qf y - qf y • ∇ uf y)) x :=
    (hd_uq.sub hd_qu).const_smul κ
  have hdiv_flux : spatialDiv (greenSpatialFlux κ v u q t) x =
      uf x * spatialDiv (fun y ↦ qf y • v y) x + qf x * ⟪v x, ∇ uf x⟫_ℝ +
        κ * (uf x * Δ qf x - qf x * Δ uf x) := by
    rw [hflux_eq, spatialDiv_add hd_u_qv hd_diff, hdiv_adv, spatialDiv_const_smul,
      spatialDiv_sub hd_uq hd_qu, hdiv_diff1, hdiv_diff2, real_inner_comm (∇ qf x) (∇ uf x)]
    ring
  rw [forwardPdeOp_apply, adjointPdeOp_apply, ht_prod, hdiv_flux]
  dsimp [uf, qf]
  ring

/-- Normal-flux vanishing on `frontier Ω`: at every frontier point `x ∈ frontier Ω` and time `t`,
if `u` satisfies the forward boundary conditions (`u (t, x) = 0` on `inflowBoundary` and
`κ * ⟪∇ (u (t, ·)) x, nVec x⟫_ℝ = 0` on `neumannBoundary`) and `q` satisfies the adjoint boundary
conditions (`q (t, x) = 0` on `inflowBoundary` and
`⟪q (t, x) • v x + κ • ∇ (q (t, ·)) x, nVec x⟫_ℝ = 0` on `neumannBoundary`), then the outward
normal component `⟪greenSpatialFlux κ v u q t x, nVec x⟫_ℝ` vanishes. -/
theorem greenSpatialFlux_inner_normal_eq_zero (κ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier Ω)
    (hu_neu : x ∈ neumannBoundary Ω v nVec → κ * ⟪∇ (fun y ↦ u (t, y)) x, nVec x⟫_ℝ = 0)
    (hu_in : x ∈ inflowBoundary Ω v nVec → u (t, x) = 0)
    (hq_neu : x ∈ neumannBoundary Ω v nVec →
      ⟪q (t, x) • v x + κ • ∇ (fun y ↦ q (t, y)) x, nVec x⟫_ℝ = 0)
    (hq_in : x ∈ inflowBoundary Ω v nVec → q (t, x) = 0) :
    ⟪greenSpatialFlux κ v u q t x, nVec x⟫_ℝ = 0 := by
  have hpart : x ∈ neumannBoundary Ω v nVec ∪ inflowBoundary Ω v nVec := by
    rwa [neumannBoundary_union_inflowBoundary]
  rw [greenSpatialFlux_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  rcases hpart with hx_neu | hx_in
  · rw [hq_neu hx_neu, hu_neu hx_neu]; ring
  · rw [hu_in hx_in, hq_in hx_in]; ring

/-- Corollary of `greenSpatialFlux_inner_normal_eq_zero` directly for solutions satisfying
`IsForwardClassicalSolution` and `IsAdjointClassicalSolution` at `t ∈ Ioo 0 T` and
`x ∈ frontier Ω`. -/
theorem greenSpatialFlux_inner_normal_eq_zero_of_solutions {T κ r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d)}
    {rhs u q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsForwardClassicalSolution T κ r Ω v nVec S γ u)
    (hq : IsAdjointClassicalSolution T κ Ω v nVec rhs q)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    ⟪greenSpatialFlux κ v u q t x, nVec x⟫_ℝ = 0 :=
  greenSpatialFlux_inner_normal_eq_zero κ hx
    (hu.2.1 t ht x) (hu.2.2.1 t ht x) (hq.2.1 t ht x) (hq.2.2.1 t ht x)

/-- Temporal integration-by-parts identity on `[0, T]`: if `0 ≤ T`, `u(·, x)` and `q(·, x)` are
`C¹` on `[0, T]`, `u(0, x) = 0`, and `q(T, x) = 0`, then
`∫ t in (0)..T, deriv (fun s ↦ u (s, x) * q (s, x)) t = 0`. -/
theorem intervalIntegral_deriv_mul_eq_zero {T : ℝ} (hT : 0 ≤ T)
    {u q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu_c1 : ContDiffOn ℝ 1 (fun s ↦ u (s, x)) (Set.Icc 0 T))
    (hq_c1 : ContDiffOn ℝ 1 (fun s ↦ q (s, x)) (Set.Icc 0 T))
    (hu0 : u (0, x) = 0) (hqT : q (T, x) = 0) :
    ∫ t in (0 : ℝ)..T, deriv (fun s ↦ u (s, x) * q (s, x)) t = 0 := by
  rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc (hu_c1.mul hq_c1) hT]
  simp [hu0, hqT]

end AdvectionDiffusionDuality

end Papers.arxiv_2603_12969
