module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Elbau, Noemi Naujoks, "Invertibility
   of the Fourier diffraction relation in raster scan diffraction tomography", arXiv:2602.17344,
   https://arxiv.org/abs/2602.17344, DOI: https://doi.org/10.1088/1361-6420/aea594. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Shared Definitions for the Fourier Diffraction Relation

Core geometric, analytic, and graph-theoretic definitions for the raster scan Fourier
diffraction problem (`arXiv:2602.17344`) in arbitrary dimension `d ≥ 2`: open half-spaces,
hemispheres, Householder reflections, the symmetric/asymmetric subsets `Σ₁`, `Σ₂` of the
illumination hemisphere, Fourier coverage regions `𝒴₁`, `𝒴₂`, the inhomogeneous and homogeneous
diffraction systems, the Gaussian Herglotz example, complex gradients and orthogonal projections,
coupling sets `F_y` and `C_{y, λ}`, the two-dimensional coupling graph, and uniqueness on `𝒴₁`.

## Main declarations

* `Euc`, `stdLastBasis`: Euclidean ambient space and the `d`-th standard basis vector `e_d`.
* `openHalfSpace`, `hemisphere`, `householderReflect`: open half-space `Ω_v`, hemisphere `S_v`,
  and Householder reflection `H_v`.
* `sigmaOne`, `sigmaTwo`, `sigmaTwoNbhd`: partition `S_ω = Σ₁ ⊔ Σ₂` and radial neighborhood
  `Σ_{2,χ}`.
* `regionYOne`, `regionYTwo`: Fourier coverage regions `𝒴₁` and `𝒴₂`.
* `IsRadialOnSigmaTwo`, `NonvanishingOnSigmaTwoNbhd`, `IsReciprocalOnSigmaTwo`, `IsInhomSolution`,
  `IsHomSolution`: radial coefficient conditions and the inhomogeneous/homogeneous Fourier
  diffraction systems.
* `gaussianHerglotz`, `bOfHerglotz`: Gaussian beam Herglotz density and normalized ratio
  coefficient `b`.
* `piProj`, `piProj_eq_starProjection_orthogonal`, `complexOfRealVec`, `complexGrad`: orthogonal
  projection `π_σ` onto `σ^⊥` and complex gradient `∇b`.
* `couplingSet`, `levelCoupling`, `segmentLambda`, `segmentLine`: coupling sets `F_y`, `C_{y,λ}`,
  and line segment `L_y`.
* `couplingGraph`, `badSetS`, `nondegYTwo`, `tildeY`: two-dimensional coupling graph,
  non-degenerate vertices `𝒴₂'`, and recoverable complement `tildeY`.
* `eq_zero_on_regionYOne_of_isHomSolution`: vanishing of every homogeneous solution on `𝒴₁`.

## Source correspondence

`problem.tex`, `coupling.tex`, `uniqueness.tex`:
* `\label{def:H}`, `\label{def:Somega}`, `\label{eq:I}`:
  `openHalfSpace`, `hemisphere`, `householderReflect`.
* `\label{def:Sigma}`, `\label{eq:Y1_Y2}`, `\label{eq:SigmaNeigh}`, `\label{eq:defb}`:
  `sigmaOne`, `sigmaTwo`, `regionYOne`, `regionYTwo`, `sigmaTwoNbhd`, `bOfHerglotz`.
* `\label{eq:supp_a}`, `\label{eq:sys_eq0}`, `\label{eq:sys_eq}`, `\label{eq:projection}`:
  `gaussianHerglotz_ne_zero_iff`, `IsInhomSolution`,
  `forall_isInhomSolution_eq_iff_forall_isHomSolution_eq_zero`, `IsHomSolution`, `piProj`.
* `\label{lem:uqS1}`: `eq_zero_on_regionYOne_of_isHomSolution`.
* `\label{def:Fy}`, `\label{def:C}`, `\label{def:graph}`, `\label{def:nondegY2}`,
  `\label{eq:tildeY}`:
  `couplingSet`, `levelCoupling`, `couplingGraph`, `badSetS`, `nondegYTwo`, `tildeY`.

-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology Pointwise

namespace Papers.arxiv_2602_17344

/-- Ambient `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Standard basis direction `e_d`, half-spaces, hemispheres, and reflections -/

/-- The `d`-th standard basis vector `e_d` in `ℝ^d` (and `0` when `d = 0`). -/
noncomputable def stdLastBasis (d : ℕ) : Euc d :=
  if h : 0 < d then EuclideanSpace.single ⟨d - 1, Nat.sub_lt h Nat.zero_lt_one⟩ (1 : ℝ) else 0

theorem stdLastBasis_def (d : ℕ) :
    stdLastBasis d =
      if h : 0 < d then EuclideanSpace.single ⟨d - 1, Nat.sub_lt h Nat.zero_lt_one⟩ (1 : ℝ)
      else 0 :=
  rfl

theorem stdLastBasis_of_pos {d : ℕ} (hd : 0 < d) :
    stdLastBasis d = EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ (1 : ℝ) := by
  simp [stdLastBasis_def, hd]

@[simp]
theorem stdLastBasis_succ (n : ℕ) :
    stdLastBasis (n + 1) = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  simp [stdLastBasis, Fin.last]

@[simp]
theorem norm_stdLastBasis {d : ℕ} (hd : 0 < d) : ‖stdLastBasis d‖ = 1 := by
  rw [stdLastBasis_of_pos hd]
  simp [PiLp.norm_single]

theorem stdLastBasis_ne_zero {d : ℕ} (hd : 0 < d) : stdLastBasis d ≠ 0 := by
  intro h
  have hn := norm_stdLastBasis hd
  rw [h, norm_zero] at hn
  norm_num at hn

theorem inner_stdLastBasis_left {d : ℕ} (hd : 0 < d) (x : Euc d) :
    ⟪stdLastBasis d, x⟫_ℝ = x ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
  rw [stdLastBasis_of_pos hd, EuclideanSpace.inner_single_left]
  simp

theorem inner_stdLastBasis_right {d : ℕ} (hd : 0 < d) (x : Euc d) :
    ⟪x, stdLastBasis d⟫_ℝ = x ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
  rw [real_inner_comm, inner_stdLastBasis_left hd]

/-- Open half-space `Ω_v = {x ∈ ℝ^d | ⟪x, v⟫ > 0}`. -/
def openHalfSpace {d : ℕ} (v : Euc d) : Set (Euc d) :=
  {x | 0 < ⟪x, v⟫_ℝ}

theorem openHalfSpace_def {d : ℕ} (v : Euc d) :
    openHalfSpace v = {x | 0 < ⟪x, v⟫_ℝ} :=
  rfl

theorem mem_openHalfSpace {d : ℕ} {v x : Euc d} :
    x ∈ openHalfSpace v ↔ 0 < ⟪x, v⟫_ℝ :=
  Iff.rfl

theorem isOpen_openHalfSpace {d : ℕ} (v : Euc d) : IsOpen (openHalfSpace v) :=
  isOpen_lt continuous_const (continuous_id.inner continuous_const)

theorem neg_mem_openHalfSpace_iff {d : ℕ} {v x : Euc d} :
    -x ∈ openHalfSpace v ↔ x ∈ openHalfSpace (-v) := by
  simp [mem_openHalfSpace, inner_neg_left, inner_neg_right]

/-- Hemisphere `S_v = 𝕊^{d-1}_{k₀} ∩ Ω_v` of radius `k₀` in direction `v`. -/
noncomputable def hemisphere {d : ℕ} (k₀ : ℝ) (v : Euc d) : Set (Euc d) :=
  Metric.sphere 0 k₀ ∩ openHalfSpace v

theorem hemisphere_def {d : ℕ} (k₀ : ℝ) (v : Euc d) :
    hemisphere k₀ v = Metric.sphere 0 k₀ ∩ openHalfSpace v :=
  rfl

theorem mem_hemisphere {d : ℕ} {k₀ : ℝ} {v x : Euc d} :
    x ∈ hemisphere k₀ v ↔ ‖x‖ = k₀ ∧ 0 < ⟪x, v⟫_ℝ := by
  simp [hemisphere_def, mem_openHalfSpace]

theorem norm_eq_of_mem_hemisphere {d : ℕ} {k₀ : ℝ} {v x : Euc d} (hx : x ∈ hemisphere k₀ v) :
    ‖x‖ = k₀ :=
  (mem_hemisphere.1 hx).1

theorem inner_pos_of_mem_hemisphere {d : ℕ} {k₀ : ℝ} {v x : Euc d} (hx : x ∈ hemisphere k₀ v) :
    0 < ⟪x, v⟫_ℝ :=
  (mem_hemisphere.1 hx).2

theorem ne_zero_of_mem_hemisphere {d : ℕ} {k₀ : ℝ} {v x : Euc d} (hx : x ∈ hemisphere k₀ v) :
    x ≠ 0 := by
  intro h0
  have hpos := inner_pos_of_mem_hemisphere hx
  rw [h0, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

theorem neg_mem_hemisphere_iff {d : ℕ} {k₀ : ℝ} {v x : Euc d} :
    -x ∈ hemisphere k₀ v ↔ x ∈ hemisphere k₀ (-v) := by
  simp [mem_hemisphere, norm_neg, inner_neg_left, inner_neg_right]

/-- Householder transform `H_v x = x - 2 ⟪x, v⟫ v`. When `‖v‖ = 1`, this is orthogonal reflection
across `v^⊥`. -/
noncomputable def householderReflect {d : ℕ} (v x : Euc d) : Euc d :=
  x - (2 * ⟪x, v⟫_ℝ) • v

theorem householderReflect_def {d : ℕ} (v x : Euc d) :
    householderReflect v x = x - (2 * ⟪x, v⟫_ℝ) • v :=
  rfl

theorem householderReflect_eq_reflection {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1) (x : Euc d) :
    householderReflect v x = (ℝ ∙ v)ᗮ.reflection x := by
  rw [householderReflect_def, TauCeti.reflection_orthogonal_singleton_apply hv, real_inner_comm]

@[simp]
theorem householderReflect_zero_right {d : ℕ} (v : Euc d) :
    householderReflect v 0 = 0 := by
  simp [householderReflect_def]

@[simp]
theorem householderReflect_neg {d : ℕ} (v x : Euc d) :
    householderReflect v (-x) = -householderReflect v x := by
  simp only [householderReflect_def, inner_neg_left, mul_neg, neg_smul, sub_neg_eq_add]
  abel

theorem householderReflect_add {d : ℕ} (v x y : Euc d) :
    householderReflect v (x + y) = householderReflect v x + householderReflect v y := by
  simp only [householderReflect_def, inner_add_left, mul_add, add_smul]
  abel

theorem householderReflect_sub {d : ℕ} (v x y : Euc d) :
    householderReflect v (x - y) = householderReflect v x - householderReflect v y := by
  simp only [householderReflect_def, inner_sub_left, mul_sub, sub_smul]
  abel

theorem householderReflect_smul {d : ℕ} (v : Euc d) (c : ℝ) (x : Euc d) :
    householderReflect v (c • x) = c • householderReflect v x := by
  simp only [householderReflect_def, real_inner_smul_left, smul_sub, smul_smul]
  ring_nf

@[simp]
theorem householderReflect_householderReflect {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1) (x : Euc d) :
    householderReflect v (householderReflect v x) = x := by
  simp [householderReflect_eq_reflection hv]

@[simp]
theorem inner_householderReflect_self {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1) (x : Euc d) :
    ⟪householderReflect v x, v⟫_ℝ = -⟪x, v⟫_ℝ := by
  rw [householderReflect_eq_reflection hv, real_inner_comm,
    TauCeti.inner_reflection_orthogonal_singleton, real_inner_comm]

theorem inner_householderReflect_left {d : ℕ} {v : Euc d} (x y : Euc d) :
    ⟪householderReflect v x, y⟫_ℝ = ⟪x, householderReflect v y⟫_ℝ := by
  rw [householderReflect_def, householderReflect_def, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v y]
  ring

theorem inner_householderReflect_map {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1) (x y : Euc d) :
    ⟪householderReflect v x, householderReflect v y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [householderReflect_eq_reflection hv, LinearIsometryEquiv.inner_map_map]

@[simp]
theorem norm_householderReflect {d : ℕ} {v : Euc d} (hv : ‖v‖ = 1) (x : Euc d) :
    ‖householderReflect v x‖ = ‖x‖ := by
  rw [householderReflect_eq_reflection hv]
  exact ((ℝ ∙ v)ᗮ.reflection).norm_map x

theorem householderReflect_eq_self_iff {d : ℕ} {v x : Euc d} (hv : v ≠ 0) :
    householderReflect v x = x ↔ ⟪x, v⟫_ℝ = 0 := by
  rw [householderReflect_def, sub_eq_self, smul_eq_zero, mul_eq_zero]
  simp [hv]

theorem continuous_householderReflect {d : ℕ} (v : Euc d) : Continuous (householderReflect v) := by
  change Continuous fun x : Euc d ↦ x - (2 * ⟪x, v⟫_ℝ) • v
  fun_prop

theorem contDiff_householderReflect {d : ℕ} {n : WithTop ℕ∞} (v : Euc d) :
    ContDiff ℝ n (householderReflect v) := by
  change ContDiff ℝ n fun x : Euc d ↦ x - (2 * ⟪x, v⟫_ℝ) • v
  exact contDiff_id.sub ((contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_const)).smul
    contDiff_const)

theorem mem_hemisphere_householderReflect_iff {d : ℕ} {k₀ : ℝ} {ω ν σ : Euc d} (hν : ‖ν‖ = 1) :
    householderReflect ν σ ∈ hemisphere k₀ ω ↔
      ‖σ‖ = k₀ ∧ 0 < ⟪σ, householderReflect ν ω⟫_ℝ := by
  simp [mem_hemisphere, norm_householderReflect hν, inner_householderReflect_left]

/-! ### Partition `S_ω = Σ₁ ⊔ Σ₂`, Fourier regions `𝒴₁`, `𝒴₂`, and radial neighborhood `Σ_{2,χ}` -/

/-- The uncoupled part `Σ₁ = {σ ∈ S_ω | H_ν σ ∉ S_ω}` of the illumination hemisphere. -/
noncomputable def sigmaOne {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) : Set (Euc d) :=
  {σ ∈ hemisphere k₀ ω | householderReflect ν σ ∉ hemisphere k₀ ω}

theorem sigmaOne_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    sigmaOne k₀ ω ν = {σ ∈ hemisphere k₀ ω | householderReflect ν σ ∉ hemisphere k₀ ω} :=
  rfl

theorem mem_sigmaOne {d : ℕ} {k₀ : ℝ} {ω ν σ : Euc d} :
    σ ∈ sigmaOne k₀ ω ν ↔ σ ∈ hemisphere k₀ ω ∧ householderReflect ν σ ∉ hemisphere k₀ ω :=
  Iff.rfl

/-- The coupled part `Σ₂ = {σ ∈ S_ω | H_ν σ ∈ S_ω}` of the illumination hemisphere. -/
noncomputable def sigmaTwo {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) : Set (Euc d) :=
  {σ ∈ hemisphere k₀ ω | householderReflect ν σ ∈ hemisphere k₀ ω}

theorem sigmaTwo_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    sigmaTwo k₀ ω ν = {σ ∈ hemisphere k₀ ω | householderReflect ν σ ∈ hemisphere k₀ ω} :=
  rfl

theorem mem_sigmaTwo {d : ℕ} {k₀ : ℝ} {ω ν σ : Euc d} :
    σ ∈ sigmaTwo k₀ ω ν ↔ σ ∈ hemisphere k₀ ω ∧ householderReflect ν σ ∈ hemisphere k₀ ω :=
  Iff.rfl

theorem sigmaOne_subset_hemisphere {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    sigmaOne k₀ ω ν ⊆ hemisphere k₀ ω :=
  fun _ h ↦ h.1

theorem sigmaTwo_subset_hemisphere {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    sigmaTwo k₀ ω ν ⊆ hemisphere k₀ ω :=
  fun _ h ↦ h.1

theorem sigmaOne_union_sigmaTwo {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    sigmaOne k₀ ω ν ∪ sigmaTwo k₀ ω ν = hemisphere k₀ ω := by
  ext σ
  simp only [Set.mem_union, mem_sigmaOne, mem_sigmaTwo]
  tauto

theorem disjoint_sigmaOne_sigmaTwo {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    Disjoint (sigmaOne k₀ ω ν) (sigmaTwo k₀ ω ν) := by
  rw [Set.disjoint_left]
  intro σ h1 h2
  exact h1.2 h2.2

theorem householderReflect_mem_sigmaTwo_iff {d : ℕ} {k₀ : ℝ} {ω ν σ : Euc d} (hν : ‖ν‖ = 1) :
    householderReflect ν σ ∈ sigmaTwo k₀ ω ν ↔ σ ∈ sigmaTwo k₀ ω ν := by
  simp only [mem_sigmaTwo, householderReflect_householderReflect hν]
  exact and_comm

theorem sigmaTwo_eq_inter_openHalfSpace {d : ℕ} {k₀ : ℝ} {ω ν : Euc d} (hν : ‖ν‖ = 1) :
    sigmaTwo k₀ ω ν =
      Metric.sphere 0 k₀ ∩ openHalfSpace ω ∩ openHalfSpace (householderReflect ν ω) := by
  ext σ
  simp only [mem_sigmaTwo, mem_hemisphere, mem_hemisphere_householderReflect_iff hν,
    Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_openHalfSpace]
  tauto

/-- Fourier region `𝒴₁ = {η - σ | η ∈ S_{e_d}, σ ∈ Σ₁}` of directly determined coefficients. -/
noncomputable def regionYOne {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) : Set (Euc d) :=
  {y | ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaOne k₀ ω ν, y = η - σ}

theorem regionYOne_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    regionYOne k₀ ω ν =
      {y | ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaOne k₀ ω ν, y = η - σ} :=
  rfl

theorem mem_regionYOne {d : ℕ} {k₀ : ℝ} {ω ν y : Euc d} :
    y ∈ regionYOne k₀ ω ν ↔
      ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaOne k₀ ω ν, y = η - σ :=
  Iff.rfl

/-- Fourier region `𝒴₂ = {η - σ | η ∈ S_{e_d}, σ ∈ Σ₂}` of coupled coefficients. -/
noncomputable def regionYTwo {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) : Set (Euc d) :=
  {y | ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaTwo k₀ ω ν, y = η - σ}

theorem regionYTwo_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) :
    regionYTwo k₀ ω ν =
      {y | ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaTwo k₀ ω ν, y = η - σ} :=
  rfl

theorem mem_regionYTwo {d : ℕ} {k₀ : ℝ} {ω ν y : Euc d} :
    y ∈ regionYTwo k₀ ω ν ↔
      ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaTwo k₀ ω ν, y = η - σ :=
  Iff.rfl

theorem norm_le_of_mem_regionYTwo {d : ℕ} {k₀ : ℝ} {ω ν y : Euc d}
    (hy : y ∈ regionYTwo k₀ ω ν) : ‖y‖ ≤ 2 * k₀ := by
  obtain ⟨η, hη, σ, hσ, rfl⟩ := mem_regionYTwo.1 hy
  calc
    ‖η - σ‖ ≤ ‖η‖ + ‖σ‖ := norm_sub_le η σ
    _ = 2 * k₀ := by
      rw [norm_eq_of_mem_hemisphere hη,
        norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)]
      ring

/-- Open radial thickening `Σ_{2,χ} = {c • σ | σ ∈ Σ₂, c ∈ (1 - χ, 1 + χ)}` of `Σ₂`. -/
noncomputable def sigmaTwoNbhd {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (χ : ℝ) : Set (Euc d) :=
  {x | ∃ σ ∈ sigmaTwo k₀ ω ν, ∃ c ∈ Set.Ioo (1 - χ) (1 + χ), x = c • σ}

theorem sigmaTwoNbhd_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (χ : ℝ) :
    sigmaTwoNbhd k₀ ω ν χ =
      {x | ∃ σ ∈ sigmaTwo k₀ ω ν, ∃ c ∈ Set.Ioo (1 - χ) (1 + χ), x = c • σ} :=
  rfl

theorem mem_sigmaTwoNbhd {d : ℕ} {k₀ : ℝ} {ω ν : Euc d} {χ : ℝ} {x : Euc d} :
    x ∈ sigmaTwoNbhd k₀ ω ν χ ↔
      ∃ σ ∈ sigmaTwo k₀ ω ν, ∃ c ∈ Set.Ioo (1 - χ) (1 + χ), x = c • σ :=
  Iff.rfl

theorem smul_mem_sigmaTwoNbhd {d : ℕ} {k₀ : ℝ} {ω ν σ : Euc d} {χ c : ℝ}
    (hσ : σ ∈ sigmaTwo k₀ ω ν) (hc : c ∈ Set.Ioo (1 - χ) (1 + χ)) :
    c • σ ∈ sigmaTwoNbhd k₀ ω ν χ :=
  ⟨σ, hσ, c, hc, rfl⟩

theorem subset_sigmaTwoNbhd {d : ℕ} {k₀ : ℝ} {ω ν : Euc d} {χ : ℝ} (hχ : 0 < χ) :
    sigmaTwo k₀ ω ν ⊆ sigmaTwoNbhd k₀ ω ν χ :=
  fun σ hσ ↦ ⟨σ, hσ, 1, ⟨by linarith, by linarith⟩, (one_smul ℝ σ).symm⟩

theorem isOpen_sigmaTwoNbhd {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν : Euc d} (hν : ‖ν‖ = 1)
    {χ : ℝ} (hχ₁ : χ < 1) :
    IsOpen (sigmaTwoNbhd k₀ ω ν χ) := by
  have hset : sigmaTwoNbhd k₀ ω ν χ =
      {x | ‖x‖ ∈ Set.Ioo ((1 - χ) * k₀) ((1 + χ) * k₀)} ∩
        openHalfSpace ω ∩ openHalfSpace (householderReflect ν ω) := by
    ext x
    constructor
    · rintro ⟨σ, hσ, c, hc, rfl⟩
      have hσ_eq := (sigmaTwo_eq_inter_openHalfSpace hν).subset hσ
      have hσn : ‖σ‖ = k₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hσ_eq.1.1
      have hc0 : 0 < c := by linarith [hc.1]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hc0.le, hσn]
        exact ⟨mul_lt_mul_of_pos_right hc.1 hk₀, mul_lt_mul_of_pos_right hc.2 hk₀⟩
      · simpa [mem_openHalfSpace, inner_smul_left] using mul_pos hc0 hσ_eq.1.2
      · simpa [mem_openHalfSpace, inner_smul_left] using mul_pos hc0 hσ_eq.2
    · rintro ⟨⟨hxnorm, hxω⟩, hxHω⟩
      have hx_pos : 0 < ‖x‖ := by
        have h1 : 0 < (1 - χ) * k₀ := mul_pos (sub_pos.2 hχ₁) hk₀
        linarith [hxnorm.1]
      refine ⟨(k₀ / ‖x‖) • x, ?_, ‖x‖ / k₀, ⟨?_, ?_⟩, ?_⟩
      · rw [sigmaTwo_eq_inter_openHalfSpace hν]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [norm_smul, Real.norm_of_nonneg (div_pos hk₀ hx_pos).le, hx_pos.ne']
        · simpa [mem_openHalfSpace, inner_smul_left] using mul_pos (div_pos hk₀ hx_pos) hxω
        · simpa [mem_openHalfSpace, inner_smul_left] using mul_pos (div_pos hk₀ hx_pos) hxHω
      · exact (lt_div_iff₀ hk₀).2 hxnorm.1
      · exact (div_lt_iff₀ hk₀).2 hxnorm.2
      · have hcoeff : ‖x‖ / k₀ * (k₀ / ‖x‖) = 1 := by field_simp [hk₀.ne', hx_pos.ne']
        rw [smul_smul, hcoeff, one_smul]
  rw [hset]
  refine ((isOpen_Ioo.preimage continuous_norm).inter (isOpen_openHalfSpace ω)).inter
    (isOpen_openHalfSpace _)

/-! ### Coefficient predicates, Herglotz ratio, and homogeneous system -/

/-- `b` is radially constant on `Σ_{2,χ}`: `b (c • σ) = b σ` for `σ ∈ Σ₂` and
`c ∈ (1 - χ, 1 + χ)`. -/
def IsRadialOnSigmaTwo {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (χ : ℝ) (b : Euc d → ℂ) : Prop :=
  ∀ σ ∈ sigmaTwo k₀ ω ν, ∀ c ∈ Set.Ioo (1 - χ) (1 + χ), b (c • σ) = b σ

theorem isRadialOnSigmaTwo_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (χ : ℝ) (b : Euc d → ℂ) :
    IsRadialOnSigmaTwo k₀ ω ν χ b ↔
      ∀ σ ∈ sigmaTwo k₀ ω ν, ∀ c ∈ Set.Ioo (1 - χ) (1 + χ), b (c • σ) = b σ :=
  Iff.rfl

/-- `b` vanishes nowhere on `Σ_{2,χ}`. -/
def NonvanishingOnSigmaTwoNbhd {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (χ : ℝ) (b : Euc d → ℂ) : Prop :=
  ∀ x ∈ sigmaTwoNbhd k₀ ω ν χ, b x ≠ 0

theorem nonvanishingOnSigmaTwoNbhd_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (χ : ℝ) (b : Euc d → ℂ) :
    NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b ↔ ∀ x ∈ sigmaTwoNbhd k₀ ω ν χ, b x ≠ 0 :=
  Iff.rfl

theorem ne_zero_of_nonvanishing {d : ℕ} {k₀ : ℝ} {ω ν σ : Euc d} {χ : ℝ} {b : Euc d → ℂ}
    (hb : NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b) (hχ : 0 < χ) (hσ : σ ∈ sigmaTwo k₀ ω ν) :
    b σ ≠ 0 :=
  hb σ (subset_sigmaTwoNbhd hχ hσ)

/-- Reciprocity `b τ * b (H_ν τ) = 1` on `Σ₂` (satisfied whenever `b = a / (a ∘ H_ν)`). -/
def IsReciprocalOnSigmaTwo {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (b : Euc d → ℂ) : Prop :=
  ∀ τ ∈ sigmaTwo k₀ ω ν, b τ * b (householderReflect ν τ) = 1

theorem isReciprocalOnSigmaTwo_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (b : Euc d → ℂ) :
    IsReciprocalOnSigmaTwo k₀ ω ν b ↔
      ∀ τ ∈ sigmaTwo k₀ ω ν, b τ * b (householderReflect ν τ) = 1 :=
  Iff.rfl

theorem fderiv_apply_self_eq_zero_of_isRadialOnSigmaTwo {d : ℕ} {k₀ : ℝ} {ω ν σ : Euc d}
    {χ : ℝ} {b : Euc d → ℂ} (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b) (hχ : 0 < χ)
    (hσ : σ ∈ sigmaTwo k₀ ω ν) (hdiff : DifferentiableAt ℝ b σ) :
    fderiv ℝ b σ σ = 0 := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ b ((1 + t) • σ)) (fderiv ℝ b σ σ) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ (1 + t) • σ) σ 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t : ℝ)) 1 0 := (hasDerivAt_id 0).const_add 1
      simpa using h1.smul_const σ
    have hdiff' : HasFDerivAt b (fderiv ℝ b σ) ((1 + (0 : ℝ)) • σ) := by
      simpa using hdiff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 hdiff' hsmul
  have heq : (fun t : ℝ ↦ b ((1 + t) • σ)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ b σ := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.2 hχ, hχ⟩ : (0 : ℝ) ∈ Set.Ioo (-χ) χ)]
      with t ht
    exact hb_rad σ hσ (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hcomp.unique ((hasDerivAt_const 0 (b σ)).congr_of_eventuallyEq heq)

/-- Gaussian beam Herglotz density `a(s) = exp(-A ‖s - ⟪s, ω⟫ ω‖²)` on `⟪s, ω⟫ > 0` and `0`
elsewhere. -/
noncomputable def gaussianHerglotz {d : ℕ} (ω : Euc d) (A : ℝ) (s : Euc d) : ℂ :=
  if 0 < ⟪s, ω⟫_ℝ then (Complex.exp (-(A * ‖s - ⟪s, ω⟫_ℝ • ω‖ ^ 2 : ℝ)) : ℂ) else 0

theorem gaussianHerglotz_def {d : ℕ} (ω : Euc d) (A : ℝ) (s : Euc d) :
    gaussianHerglotz ω A s =
      if 0 < ⟪s, ω⟫_ℝ then (Complex.exp (-(A * ‖s - ⟪s, ω⟫_ℝ • ω‖ ^ 2 : ℝ)) : ℂ) else 0 :=
  rfl

theorem gaussianHerglotz_apply_of_pos {d : ℕ} {ω s : Euc d} (A : ℝ) (hs : 0 < ⟪s, ω⟫_ℝ) :
    gaussianHerglotz ω A s = (Complex.exp (-(A * ‖s - ⟪s, ω⟫_ℝ • ω‖ ^ 2 : ℝ)) : ℂ) :=
  by simp [gaussianHerglotz_def, hs]

theorem gaussianHerglotz_apply_of_nonpos {d : ℕ} {ω s : Euc d} (A : ℝ) (hs : ⟪s, ω⟫_ℝ ≤ 0) :
    gaussianHerglotz ω A s = 0 :=
  by simp [gaussianHerglotz_def, not_lt.2 hs]

/-- The Gaussian Herglotz density `gaussianHerglotz ω A s` is nonzero if and only if
`⟪s, ω⟫ > 0` (`\label{eq:supp_a}`). -/
theorem gaussianHerglotz_ne_zero_iff {d : ℕ} (ω : Euc d) (A : ℝ) (s : Euc d) :
    gaussianHerglotz ω A s ≠ 0 ↔ 0 < ⟪s, ω⟫_ℝ := by
  by_cases hs : 0 < ⟪s, ω⟫_ℝ
  · simp [gaussianHerglotz_apply_of_pos, hs, Complex.exp_ne_zero]
  · simp [gaussianHerglotz_apply_of_nonpos A (not_lt.1 hs), hs]

/-- Radially extended coefficient ratio `b(c σ) = a(σ) / a(H_ν σ)` induced by a Herglotz density
`a`. -/
noncomputable def bOfHerglotz {d : ℕ} (k₀ : ℝ) (a : Euc d → ℂ) (ν x : Euc d) : ℂ :=
  let σ := (k₀ / ‖x‖) • x
  a σ / a (householderReflect ν σ)

theorem bOfHerglotz_def {d : ℕ} (k₀ : ℝ) (a : Euc d → ℂ) (ν x : Euc d) :
    bOfHerglotz k₀ a ν x =
      let σ := (k₀ / ‖x‖) • x
      a σ / a (householderReflect ν σ) :=
  rfl

/-- Evaluation of `bOfHerglotz` on positive radial multiples `c • σ` of a sphere point `σ`. -/
theorem bOfHerglotz_smul_eq {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀) (a : Euc d → ℂ) (ν : Euc d)
    {σ : Euc d} (hσ : ‖σ‖ = k₀) {c : ℝ} (hc : 0 < c) :
    bOfHerglotz k₀ a ν (c • σ) = a σ / a (householderReflect ν σ) := by
  have hnorm : ‖c • σ‖ = c * k₀ := by rw [norm_smul, Real.norm_of_nonneg hc.le, hσ]
  have hproj : (k₀ / ‖c • σ‖) • (c • σ) = σ := by
    have hcoeff : k₀ / (c * k₀) * c = 1 := by field_simp [hk₀.ne', hc.ne']
    rw [hnorm, smul_smul, hcoeff, one_smul]
  rw [bOfHerglotz_def]
  dsimp only
  rw [hproj]

/-- `bOfHerglotz k₀ a ν` is radially constant on `Σ_{2,χ}` whenever `0 < k₀` and `χ < 1`. -/
theorem isRadialOnSigmaTwo_bOfHerglotz {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀) (a : Euc d → ℂ)
    (ω ν : Euc d) {χ : ℝ} (hχ : χ < 1) :
    IsRadialOnSigmaTwo k₀ ω ν χ (bOfHerglotz k₀ a ν) := by
  intro σ hσ c hc
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hc0 : 0 < c := by linarith [hc.1, hχ]
  rw [bOfHerglotz_smul_eq hk₀ a ν hσn hc0]
  simpa using (bOfHerglotz_smul_eq hk₀ a ν hσn one_pos).symm

/-- `bOfHerglotz k₀ a ν` vanishes nowhere on `Σ_{2,χ}` when `a` vanishes nowhere on `S_ω`. -/
theorem nonvanishingOnSigmaTwoNbhd_bOfHerglotz {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {a : Euc d → ℂ} {ω ν : Euc d} (ha : ∀ s ∈ hemisphere k₀ ω, a s ≠ 0) {χ : ℝ} (hχ : χ < 1) :
    NonvanishingOnSigmaTwoNbhd k₀ ω ν χ (bOfHerglotz k₀ a ν) := by
  rintro x ⟨σ, hσ, c, hc, rfl⟩
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hc0 : 0 < c := by linarith [hc.1, hχ]
  rw [bOfHerglotz_smul_eq hk₀ a ν hσn hc0]
  exact div_ne_zero (ha σ hσ.1) (ha (householderReflect ν σ) hσ.2)

/-- `bOfHerglotz k₀ a ν` satisfies `b(τ) b(H_ν τ) = 1` on `Σ₂` when `‖ν‖ = 1` and `a ≠ 0` on
`S_ω`. -/
theorem isReciprocalOnSigmaTwo_bOfHerglotz {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀) {a : Euc d → ℂ}
    {ω ν : Euc d} (hν : ‖ν‖ = 1) (ha : ∀ s ∈ hemisphere k₀ ω, a s ≠ 0) :
    IsReciprocalOnSigmaTwo k₀ ω ν (bOfHerglotz k₀ a ν) := by
  intro τ hτ
  have hτn : ‖τ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hτ)
  have hHτn : ‖householderReflect ν τ‖ = k₀ := by rw [norm_householderReflect hν, hτn]
  have h1 : bOfHerglotz k₀ a ν τ = a τ / a (householderReflect ν τ) := by
    simpa using bOfHerglotz_smul_eq hk₀ a ν hτn one_pos (c := 1)
  have h2 : bOfHerglotz k₀ a ν (householderReflect ν τ) =
      a (householderReflect ν τ) / a τ := by
    simpa [householderReflect_householderReflect hν] using
      bOfHerglotz_smul_eq hk₀ a ν hHτn one_pos (c := 1)
  have h1ne : a τ ≠ 0 := ha τ hτ.1
  have h2ne : a (householderReflect ν τ) ≠ 0 := ha (householderReflect ν τ) hτ.2
  rw [h1, h2]
  field_simp [h1ne, h2ne]

/-- Inhomogeneous Fourier diffraction system (`\label{eq:sys_eq0}`):
`mHat (η, σ) = a(σ) φ(η - σ)` on `Σ₁` and
`mHat (η, σ) = a(σ) φ(η - σ) + a(H_ν σ) φ(η - H_ν σ)` on `Σ₂` for all `η ∈ S_{e_d}`. -/
def IsInhomSolution {d : ℕ} (k₀ : ℝ) (ω ν : Euc d)
    (a : Euc d → ℂ) (mHat : Euc d × Euc d → ℂ) (φ : Euc d → ℂ) : Prop :=
  (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaOne k₀ ω ν,
    mHat (η, σ) = a σ * φ (η - σ)) ∧
    (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaTwo k₀ ω ν,
      mHat (η, σ) =
        a σ * φ (η - σ) + a (householderReflect ν σ) * φ (η - householderReflect ν σ))

theorem isInhomSolution_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d)
    (a : Euc d → ℂ) (mHat : Euc d × Euc d → ℂ) (φ : Euc d → ℂ) :
    IsInhomSolution k₀ ω ν a mHat φ ↔
      (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaOne k₀ ω ν,
        mHat (η, σ) = a σ * φ (η - σ)) ∧
        (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaTwo k₀ ω ν,
          mHat (η, σ) =
            a σ * φ (η - σ) + a (householderReflect ν σ) * φ (η - householderReflect ν σ)) :=
  Iff.rfl

/-- Homogeneous Fourier diffraction system `g(η - σ) = 0` on `Σ₁` and
`b(σ) g(η - σ) + g(η - H_ν σ) = 0` on `Σ₂` for all `η ∈ S_{e_d}` (`\label{eq:sys_eq}`). -/
def IsHomSolution {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (b g : Euc d → ℂ) : Prop :=
  (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaOne k₀ ω ν, g (η - σ) = 0) ∧
    (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaTwo k₀ ω ν,
      b σ * g (η - σ) + g (η - householderReflect ν σ) = 0)

theorem isHomSolution_def {d : ℕ} (k₀ : ℝ) (ω ν : Euc d) (b g : Euc d → ℂ) :
    IsHomSolution k₀ ω ν b g ↔
      (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaOne k₀ ω ν, g (η - σ) = 0) ∧
        (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaTwo k₀ ω ν,
          b σ * g (η - σ) + g (η - householderReflect ν σ) = 0) :=
  Iff.rfl

/-- When `a` vanishes nowhere on `S_ω`, the difference `φ₁ - φ₂` of any two solutions of the
inhomogeneous diffraction system solves the homogeneous system for `bOfHerglotz k₀ a ν`. -/
theorem isHomSolution_sub_of_isInhomSolution {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} {a : Euc d → ℂ} (ha : ∀ s ∈ hemisphere k₀ ω, a s ≠ 0)
    {mHat : Euc d × Euc d → ℂ} {φ₁ φ₂ : Euc d → ℂ}
    (hφ₁ : IsInhomSolution k₀ ω ν a mHat φ₁) (hφ₂ : IsInhomSolution k₀ ω ν a mHat φ₂) :
    IsHomSolution k₀ ω ν (bOfHerglotz k₀ a ν) (φ₁ - φ₂) := by
  refine ⟨fun η hη σ hσ ↦ ?_, fun η hη σ hσ ↦ ?_⟩
  · have heq : a σ * (φ₁ (η - σ) - φ₂ (η - σ)) = 0 := by
      linear_combination (hφ₁.1 η hη σ hσ).symm + hφ₂.1 η hη σ hσ
    exact (mul_eq_zero.1 heq).resolve_left (ha σ hσ.1)
  · have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
    have hb : bOfHerglotz k₀ a ν σ = a σ / a (householderReflect ν σ) := by
      simpa using bOfHerglotz_smul_eq hk₀ a ν hσn one_pos (c := 1)
    have haH : a (householderReflect ν σ) ≠ 0 := ha _ hσ.2
    have heq : a σ * (φ₁ (η - σ) - φ₂ (η - σ)) +
        a (householderReflect ν σ) *
          (φ₁ (η - householderReflect ν σ) - φ₂ (η - householderReflect ν σ)) = 0 := by
      linear_combination (hφ₁.2 η hη σ hσ).symm + hφ₂.2 η hη σ hσ
    change bOfHerglotz k₀ a ν σ * (φ₁ (η - σ) - φ₂ (η - σ)) +
      (φ₁ (η - householderReflect ν σ) - φ₂ (η - householderReflect ν σ)) = 0
    rw [hb]
    apply mul_left_cancel₀ haH
    rw [mul_zero]
    calc a (householderReflect ν σ) *
          (a σ / a (householderReflect ν σ) * (φ₁ (η - σ) - φ₂ (η - σ)) +
            (φ₁ (η - householderReflect ν σ) - φ₂ (η - householderReflect ν σ)))
        = a σ * (φ₁ (η - σ) - φ₂ (η - σ)) +
            a (householderReflect ν σ) *
              (φ₁ (η - householderReflect ν σ) - φ₂ (η - householderReflect ν σ)) := by
            field_simp [haH]
      _ = 0 := heq

/-- Adding a homogeneous solution `g` for `bOfHerglotz k₀ a ν` to a solution `φ` of the
inhomogeneous diffraction system produces another solution for the same data `mHat`. -/
theorem isInhomSolution_add_of_isHomSolution {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} {a : Euc d → ℂ} (ha : ∀ s ∈ hemisphere k₀ ω, a s ≠ 0)
    {mHat : Euc d × Euc d → ℂ} {φ g : Euc d → ℂ}
    (hφ : IsInhomSolution k₀ ω ν a mHat φ)
    (hg : IsHomSolution k₀ ω ν (bOfHerglotz k₀ a ν) g) :
    IsInhomSolution k₀ ω ν a mHat (φ + g) := by
  refine ⟨fun η hη σ hσ ↦ ?_, fun η hη σ hσ ↦ ?_⟩
  · simp [Pi.add_apply, hφ.1 η hη σ hσ, hg.1 η hη σ hσ]
  · have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
    have hb : bOfHerglotz k₀ a ν σ = a σ / a (householderReflect ν σ) := by
      simpa using bOfHerglotz_smul_eq hk₀ a ν hσn one_pos (c := 1)
    have haH : a (householderReflect ν σ) ≠ 0 := ha _ hσ.2
    have hg_eq := hg.2 η hη σ hσ
    rw [hb] at hg_eq
    have hg_lin : a σ * g (η - σ) +
        a (householderReflect ν σ) * g (η - householderReflect ν σ) = 0 := by
      calc a σ * g (η - σ) + a (householderReflect ν σ) * g (η - householderReflect ν σ)
          = a (householderReflect ν σ) *
              (a σ / a (householderReflect ν σ) * g (η - σ) +
                g (η - householderReflect ν σ)) := by field_simp [haH]
        _ = 0 := by rw [hg_eq, mul_zero]
    simp only [Pi.add_apply]
    linear_combination hφ.2 η hη σ hσ - hg_lin

/-- Equivalence between pointwise uniqueness of consistent inhomogeneous diffraction data at `y`
and vanishing `g y = 0` of every homogeneous solution (`problem.tex:130-135`). -/
theorem forall_isInhomSolution_eq_iff_forall_isHomSolution_eq_zero {d : ℕ} {k₀ : ℝ}
    (hk₀ : 0 < k₀) {ω ν : Euc d} {a : Euc d → ℂ} (ha : ∀ s ∈ hemisphere k₀ ω, a s ≠ 0)
    {mHat : Euc d × Euc d → ℂ} (hcons : ∃ φ₀, IsInhomSolution k₀ ω ν a mHat φ₀) (y : Euc d) :
    (∀ φ₁ φ₂, IsInhomSolution k₀ ω ν a mHat φ₁ → IsInhomSolution k₀ ω ν a mHat φ₂ →
      φ₁ y = φ₂ y) ↔
      ∀ g, IsHomSolution k₀ ω ν (bOfHerglotz k₀ a ν) g → g y = 0 := by
  obtain ⟨φ₀, hφ₀⟩ := hcons
  constructor
  · intro huniq g hg
    have heq := huniq (φ₀ + g) φ₀ (isInhomSolution_add_of_isHomSolution hk₀ ha hφ₀ hg) hφ₀
    simpa [Pi.add_apply] using heq
  · intro hhom φ₁ φ₂ hφ₁ hφ₂
    have h0 := hhom (φ₁ - φ₂) (isHomSolution_sub_of_isInhomSolution hk₀ ha hφ₁ hφ₂)
    exact sub_eq_zero.1 h0

/-- Every homogeneous solution `g` vanishes identically on `𝒴₁` (`\label{lem:uqS1}`). -/
theorem eq_zero_on_regionYOne_of_isHomSolution {d : ℕ} {k₀ : ℝ} {ω ν : Euc d} {b g : Euc d → ℂ}
    (hg : IsHomSolution k₀ ω ν b g) : ∀ y ∈ regionYOne k₀ ω ν, g y = 0 := by
  rintro y ⟨η, hη, σ, hσ, rfl⟩
  exact hg.1 η hη σ hσ

/-! ### Orthogonal projection `π_σ` and complex gradient `∇b` -/

/-- Orthogonal projection `π_σ x = x - (⟪x, σ⟫ / ‖σ‖²) σ` onto `σ^⊥`. -/
noncomputable def piProj {d : ℕ} (σ x : Euc d) : Euc d :=
  x - (⟪x, σ⟫_ℝ / ‖σ‖ ^ 2) • σ

theorem piProj_def {d : ℕ} (σ x : Euc d) :
    piProj σ x = x - (⟪x, σ⟫_ℝ / ‖σ‖ ^ 2) • σ :=
  rfl

/-- `piProj σ` agrees with Mathlib's orthogonal projection `(ℝ ∙ σ)ᗮ.starProjection` onto `σ^⊥`. -/
theorem piProj_eq_starProjection_orthogonal {d : ℕ} (σ x : Euc d) :
    piProj σ x = ((ℝ ∙ σ : Submodule ℝ (Euc d))ᗮ.starProjection x : Euc d) := by
  simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    real_inner_comm σ x, piProj_def]

@[simp]
theorem piProj_self {d : ℕ} (σ : Euc d) : piProj σ σ = 0 := by
  by_cases hσ : σ = 0
  · simp [piProj_def, hσ]
  · rw [piProj_def, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hσ)),
      one_smul, sub_self]

@[simp]
theorem inner_piProj_self {d : ℕ} (σ x : Euc d) : ⟪piProj σ x, σ⟫_ℝ = 0 := by
  by_cases hσ : σ = 0
  · simp [hσ]
  · rw [piProj_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hσ)), sub_self]

theorem inner_self_piProj {d : ℕ} (σ x : Euc d) : ⟪σ, piProj σ x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_piProj_self]

theorem piProj_eq_self_of_inner_eq_zero {d : ℕ} {σ x : Euc d} (hx : ⟪x, σ⟫_ℝ = 0) :
    piProj σ x = x := by
  simp [piProj_def, hx]

theorem piProj_eq_sub_smul {d : ℕ} (σ x : Euc d) :
    ∃ r : ℝ, piProj σ x = x - r • σ :=
  ⟨⟪x, σ⟫_ℝ / ‖σ‖ ^ 2, rfl⟩

/-- Canonical `ℝ`-linear isometric inclusion of `ℝ^d` into `ℂ^d`. -/
noncomputable def complexOfRealVec (d : ℕ) : Euc d →L[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i ↦ (x i : ℂ))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]
  cont := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℂ)) (continuous_pi fun i ↦ ?_)
    exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))

theorem complexOfRealVec_apply {d : ℕ} (x : Euc d) (i : Fin d) :
    complexOfRealVec d x i = (x i : ℂ) :=
  rfl

theorem complexOfRealVec_injective (d : ℕ) : Function.Injective (complexOfRealVec d) := by
  intro x y h
  ext i
  exact Complex.ofReal_injective (congrArg (fun v ↦ v i) h)

/-- Complex gradient `∇b(x) = ∇(Re b)(x) + i ∇(Im b)(x)` in `ℂ^d`. -/
noncomputable def complexGrad {d : ℕ} (b : Euc d → ℂ) (x : Euc d) : EuclideanSpace ℂ (Fin d) :=
  complexOfRealVec d (gradient (fun y ↦ (b y).re) x) +
    Complex.I • complexOfRealVec d (gradient (fun y ↦ (b y).im) x)

theorem complexGrad_def {d : ℕ} (b : Euc d → ℂ) (x : Euc d) :
    complexGrad b x =
      complexOfRealVec d (gradient (fun y ↦ (b y).re) x) +
        Complex.I • complexOfRealVec d (gradient (fun y ↦ (b y).im) x) :=
  rfl

theorem complexGrad_apply {d : ℕ} (b : Euc d → ℂ) (x : Euc d) (i : Fin d) :
    complexGrad b x i =
      (gradient (fun y ↦ (b y).re) x i : ℂ) +
        Complex.I * (gradient (fun y ↦ (b y).im) x i : ℂ) := by
  simp [complexGrad_def, complexOfRealVec_apply]

theorem complexGrad_mem_span_iff {d : ℕ} (b : Euc d → ℂ) (x w : Euc d) :
    complexGrad b x ∈ Submodule.span ℂ {complexOfRealVec d w} ↔
      gradient (fun y ↦ (b y).re) x ∈ ℝ ∙ w ∧ gradient (fun y ↦ (b y).im) x ∈ ℝ ∙ w := by
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    have hcoord (i : Fin d) :
        (gradient (fun y ↦ (b y).re) x i : ℂ) +
            Complex.I * (gradient (fun y ↦ (b y).im) x i : ℂ) =
          z * (w i : ℂ) := by
      have hi := congrArg (fun v ↦ v i) hz
      simpa [complexGrad_apply, complexOfRealVec_apply] using hi.symm
    refine ⟨⟨z.re, ?_⟩, ⟨z.im, ?_⟩⟩ <;> ext i <;> have hi := hcoord i
    · simpa [Complex.re_add_im] using congrArg Complex.re hi.symm
    · simpa [Complex.re_add_im] using congrArg Complex.im hi.symm
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    refine ⟨(a : ℂ) + Complex.I * (c : ℂ), ?_⟩
    ext i
    have hai := congrArg (fun v : Euc d ↦ v i) ha
    have hci := congrArg (fun v : Euc d ↦ v i) hc
    simp only [PiLp.smul_apply, smul_eq_mul] at hai hci ⊢
    rw [complexGrad_apply, complexOfRealVec_apply, ← hai, ← hci]
    push_cast
    ring

theorem fderiv_apply_eq_complexGrad_inner {d : ℕ} {b : Euc d → ℂ} {x : Euc d}
    (hb : DifferentiableAt ℝ b x) (v : Euc d) :
    fderiv ℝ b x v =
      (⟪gradient (fun y ↦ (b y).re) x, v⟫_ℝ : ℂ) +
        Complex.I * (⟪gradient (fun y ↦ (b y).im) x, v⟫_ℝ : ℂ) := by
  have hre : DifferentiableAt ℝ (fun y ↦ (b y).re) x :=
    Complex.reCLM.differentiableAt.comp x hb
  have him : DifferentiableAt ℝ (fun y ↦ (b y).im) x :=
    Complex.imCLM.differentiableAt.comp x hb
  have h1 : HasFDerivAt (fun y ↦ ((b y).re : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (b y).re) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hre.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ Complex.I * ((b y).im : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (b y).im) x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x him.hasFDerivAt).const_smul Complex.I
  have hrec : HasFDerivAt b
      ((Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (b y).re) x)) +
        Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (b y).im) x))) x := by
    refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hrec.fderiv]
  simp [inner_gradient_left]

theorem differentiableAt_re_and_im_of_complex {d : ℕ} {b : Euc d → ℂ} {x : Euc d}
    (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y ↦ (b y).re) x ∧ DifferentiableAt ℝ (fun y ↦ (b y).im) x :=
  ⟨Complex.reCLM.differentiableAt.comp x hb, Complex.imCLM.differentiableAt.comp x hb⟩

theorem gradient_re_im_inner_eq_zero_of_fderiv {d : ℕ} {b : Euc d → ℂ} {x v : Euc d}
    (hb : DifferentiableAt ℝ b x) (hv : fderiv ℝ b x v = 0) :
    ⟪gradient (fun y ↦ (b y).re) x, v⟫_ℝ = 0 ∧
      ⟪gradient (fun y ↦ (b y).im) x, v⟫_ℝ = 0 := by
  have heq := fderiv_apply_eq_complexGrad_inner hb v
  rw [hv] at heq
  exact ⟨by simpa using congrArg Complex.re heq.symm,
    by simpa using congrArg Complex.im heq.symm⟩

/-! ### Coupling sets, level sets, and the two-dimensional graph -/

/-- Coupling set `F_y = {η - H_ν σ | η ∈ S_{e_d}, σ ∈ Σ₂, y = η - σ}` of a point `y ∈ ℝ^d`. -/
noncomputable def couplingSet {d : ℕ} (k₀ : ℝ) (ω ν y : Euc d) : Set (Euc d) :=
  {z | ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaTwo k₀ ω ν,
    y = η - σ ∧ z = η - householderReflect ν σ}

theorem couplingSet_def {d : ℕ} (k₀ : ℝ) (ω ν y : Euc d) :
    couplingSet k₀ ω ν y =
      {z | ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaTwo k₀ ω ν,
        y = η - σ ∧ z = η - householderReflect ν σ} :=
  rfl

theorem mem_couplingSet {d : ℕ} {k₀ : ℝ} {ω ν y z : Euc d} :
    z ∈ couplingSet k₀ ω ν y ↔
      ∃ η ∈ hemisphere k₀ (stdLastBasis d), ∃ σ ∈ sigmaTwo k₀ ω ν,
        y = η - σ ∧ z = η - householderReflect ν σ :=
  Iff.rfl

theorem nonempty_couplingSet_iff {d : ℕ} (k₀ : ℝ) (ω ν y : Euc d) :
    (couplingSet k₀ ω ν y).Nonempty ↔ y ∈ regionYTwo k₀ ω ν := by
  constructor
  · rintro ⟨z, η, hη, σ, hσ, rfl, rfl⟩
    exact ⟨η, hη, σ, hσ, rfl⟩
  · rintro ⟨η, hη, σ, hσ, rfl⟩
    exact ⟨η - householderReflect ν σ, η, hη, σ, hσ, rfl, rfl⟩

/-- Level coupling set `C_{y,λ} = {σ ∈ Σ₂ ∩ (S_{e_d} - y) | ⟪σ, ν⟫ = λ}`. -/
noncomputable def levelCoupling {d : ℕ} (k₀ : ℝ) (ω ν y : Euc d) (lam : ℝ) : Set (Euc d) :=
  {σ ∈ sigmaTwo k₀ ω ν ∩ ((fun s ↦ s - y) '' hemisphere k₀ (stdLastBasis d)) |
    ⟪σ, ν⟫_ℝ = lam}

theorem levelCoupling_def {d : ℕ} (k₀ : ℝ) (ω ν y : Euc d) (lam : ℝ) :
    levelCoupling k₀ ω ν y lam =
      {σ ∈ sigmaTwo k₀ ω ν ∩ ((fun s ↦ s - y) '' hemisphere k₀ (stdLastBasis d)) |
        ⟪σ, ν⟫_ℝ = lam} :=
  rfl

theorem mem_levelCoupling {d : ℕ} {k₀ : ℝ} {ω ν y σ : Euc d} {lam : ℝ} :
    σ ∈ levelCoupling k₀ ω ν y lam ↔
      σ ∈ sigmaTwo k₀ ω ν ∧ σ + y ∈ hemisphere k₀ (stdLastBasis d) ∧ ⟪σ, ν⟫_ℝ = lam := by
  simp only [levelCoupling_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image,
    sub_eq_iff_eq_add]
  constructor
  · rintro ⟨⟨hσ, ⟨η, hη, rfl⟩⟩, hlam⟩
    exact ⟨hσ, hη, hlam⟩
  · rintro ⟨hσ, hη, hlam⟩
    exact ⟨⟨hσ, ⟨σ + y, hη, rfl⟩⟩, hlam⟩

/-- Parameter interval `Λ_y = {⟪σ, ν⟫ | σ ∈ 𝕊^{d-1}_{k₀} ∩ (𝕊^{d-1}_{k₀} - y)}`. -/
noncomputable def segmentLambda {d : ℕ} (k₀ : ℝ) (ν y : Euc d) : Set ℝ :=
  {lam | ∃ σ ∈ Metric.sphere (0 : Euc d) k₀ ∩ ((fun s ↦ s - y) '' Metric.sphere (0 : Euc d) k₀),
    ⟪σ, ν⟫_ℝ = lam}

theorem segmentLambda_def {d : ℕ} (k₀ : ℝ) (ν y : Euc d) :
    segmentLambda k₀ ν y =
      {lam | ∃ σ ∈ Metric.sphere (0 : Euc d) k₀ ∩ ((fun s ↦ s - y) '' Metric.sphere (0 : Euc d) k₀),
        ⟪σ, ν⟫_ℝ = lam} :=
  rfl

theorem mem_segmentLambda {d : ℕ} {k₀ : ℝ} {ν y : Euc d} {lam : ℝ} :
    lam ∈ segmentLambda k₀ ν y ↔
      ∃ σ : Euc d, ‖σ‖ = k₀ ∧ ‖σ + y‖ = k₀ ∧ ⟪σ, ν⟫_ℝ = lam := by
  simp only [segmentLambda_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_sphere,
    dist_zero_right, Set.mem_image, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨σ, ⟨hσ, η, hη, rfl⟩, hlam⟩
    exact ⟨σ, hσ, hη, hlam⟩
  · rintro ⟨σ, hσ, hsum, hlam⟩
    exact ⟨σ, ⟨hσ, σ + y, hsum, rfl⟩, hlam⟩

/-- Line segment `L_y = {y + 2λν | λ ∈ Λ_y}` containing `F_y`. -/
noncomputable def segmentLine {d : ℕ} (k₀ : ℝ) (ν y : Euc d) : Set (Euc d) :=
  {z | ∃ lam ∈ segmentLambda k₀ ν y, z = y + (2 * lam) • ν}

theorem segmentLine_def {d : ℕ} (k₀ : ℝ) (ν y : Euc d) :
    segmentLine k₀ ν y = {z | ∃ lam ∈ segmentLambda k₀ ν y, z = y + (2 * lam) • ν} :=
  rfl

theorem mem_segmentLine {d : ℕ} {k₀ : ℝ} {ν y z : Euc d} :
    z ∈ segmentLine k₀ ν y ↔ ∃ lam ∈ segmentLambda k₀ ν y, z = y + (2 * lam) • ν :=
  Iff.rfl

/-- Coupling graph on `regionYTwo k₀ ω ν`: distinct vertices `y ≠ z` are adjacent when an
equation of the homogeneous system couples `g(y)` and `g(z)`. -/
noncomputable def couplingGraph (k₀ : ℝ) (ω ν : Euc 2) : SimpleGraph (regionYTwo k₀ ω ν) where
  Adj u v := u.1 ≠ v.1 ∧ (v.1 ∈ couplingSet k₀ ω ν u.1 ∨ u.1 ∈ couplingSet k₀ ω ν v.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem couplingGraph_adj_iff_symm (k₀ : ℝ) (ω ν : Euc 2) (u v : regionYTwo k₀ ω ν) :
    (couplingGraph k₀ ω ν).Adj u v ↔
      u.1 ≠ v.1 ∧ (v.1 ∈ couplingSet k₀ ω ν u.1 ∨ u.1 ∈ couplingSet k₀ ω ν v.1) :=
  Iff.rfl

/-- Degenerate set `S` of points `η - σ` (`η ∈ S_{e₂}, σ ∈ Σ₂`) where `η ∈ ν^⊥` or `σ ∈ ν^⊥`. -/
noncomputable def badSetS (k₀ : ℝ) (ω ν : Euc 2) : Set (Euc 2) :=
  {y | ∃ η ∈ hemisphere k₀ (stdLastBasis 2), ∃ σ ∈ sigmaTwo k₀ ω ν,
    y = η - σ ∧ (⟪η, ν⟫_ℝ = 0 ∨ ⟪σ, ν⟫_ℝ = 0)}

theorem badSetS_def (k₀ : ℝ) (ω ν : Euc 2) :
    badSetS k₀ ω ν =
      {y | ∃ η ∈ hemisphere k₀ (stdLastBasis 2), ∃ σ ∈ sigmaTwo k₀ ω ν,
        y = η - σ ∧ (⟪η, ν⟫_ℝ = 0 ∨ ⟪σ, ν⟫_ℝ = 0)} :=
  rfl

theorem mem_badSetS {k₀ : ℝ} {ω ν y : Euc 2} :
    y ∈ badSetS k₀ ω ν ↔
      ∃ η ∈ hemisphere k₀ (stdLastBasis 2), ∃ σ ∈ sigmaTwo k₀ ω ν,
        y = η - σ ∧ (⟪η, ν⟫_ℝ = 0 ∨ ⟪σ, ν⟫_ℝ = 0) :=
  Iff.rfl

/-- Non-degenerate vertex set `𝒴₂' = (𝒴₂ ∩ ℬ²_{2k₀}) \ (S ∪ ν^⊥ ∪ ℝν)`. -/
noncomputable def nondegYTwo (k₀ : ℝ) (ω ν : Euc 2) : Set (Euc 2) :=
  (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \
    (badSetS k₀ ω ν ∪ {x | ⟪x, ν⟫_ℝ = 0} ∪ (ℝ ∙ ν : Set (Euc 2)))

theorem nondegYTwo_def (k₀ : ℝ) (ω ν : Euc 2) :
    nondegYTwo k₀ ω ν =
      (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \
        (badSetS k₀ ω ν ∪ {x | ⟪x, ν⟫_ℝ = 0} ∪ (ℝ ∙ ν : Set (Euc 2))) :=
  rfl

theorem mem_nondegYTwo {k₀ : ℝ} {ω ν y : Euc 2} :
    y ∈ nondegYTwo k₀ ω ν ↔
      y ∈ regionYTwo k₀ ω ν ∧ ‖y‖ < 2 * k₀ ∧ y ∉ badSetS k₀ ω ν ∧
        ⟪y, ν⟫_ℝ ≠ 0 ∧ y ∉ (ℝ ∙ ν : Set (Euc 2)) := by
  simp only [nondegYTwo_def, Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
    Set.mem_union, Set.mem_ofPred_eq, not_or]
  tauto

theorem nondegYTwo_subset_regionYTwo (k₀ : ℝ) (ω ν : Euc 2) :
    nondegYTwo k₀ ω ν ⊆ regionYTwo k₀ ω ν :=
  fun _ hy ↦ (mem_nondegYTwo.1 hy).1

/-- Additional uniquely recoverable subset
`tildeY = {η - H_ν σ | η ∈ (-Σ₁) ∩ S_{e₂}, σ ∈ Σ₂ ∩ S_{-e₂}, H_ν σ ∉ S_{-e₂}}`. -/
noncomputable def tildeY (k₀ : ℝ) (ω ν : Euc 2) : Set (Euc 2) :=
  {y | ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
    ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
      householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
        y = η - householderReflect ν σ}

theorem tildeY_def (k₀ : ℝ) (ω ν : Euc 2) :
    tildeY k₀ ω ν =
      {y | ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
        ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
          householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
            y = η - householderReflect ν σ} :=
  rfl

theorem mem_tildeY {k₀ : ℝ} {ω ν y : Euc 2} :
    y ∈ tildeY k₀ ω ν ↔
      ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
        ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
          householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
            y = η - householderReflect ν σ :=
  Iff.rfl

end Papers.arxiv_2602_17344

end
