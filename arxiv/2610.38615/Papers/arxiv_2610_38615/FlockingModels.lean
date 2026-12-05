module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Kurita, Hiroshi Kori, "Diagnosing
   parameter unidentifiability in stochastic dynamics with an application to flocking models",
   arXiv:2610.38615 (v1), https://arxiv.org/abs/2610.38615. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Planar Flocking Models, Voronoi Neighborhoods, and Parameter Regularity

This module formalizes the planar agent kinematics, Voronoi-tessellation neighbor graphs, five
social interaction rules, two orientational stochastic differential equation (SDE) frameworks,
ten coupled flocking model variants, parameter regularity properties, and benchmark parameter
configurations from `main_arxiv.tex`.

## Main declarations

- **Planar agent kinematics**: `headingVec`, `velocityVec`, `perpUnitVec`, `bearingAngle`, and
  `unitVec`, together with unit-norm, orthogonality, $\pi/2$-rotation, and bearing-sine
  identities (`norm_headingVec`, `norm_perpUnitVec`, `inner_headingVec_perpUnitVec`,
  `perpUnitVec_eq_headingVec_add`, `norm_velocityVec_of_pos`, `norm_mul_sin_bearingAngle`,
  `sin_bearingAngle_of_ne_zero`).
- **Voronoi neighborhoods**: `voronoiNeighbors`, defined via nonempty intersection of closed
  Voronoi cells (`Metric.voronoiCell`), with irreflexivity, symmetry, Delaunay-pair equivalence
  for injective configurations (`mem_voronoiNeighbors_iff_isDelaunayPair`), nonemptiness for
  $N \ge 2$ injective agents (`voronoiNeighbors_nonempty_of_injective`), two-agent explicit
  neighborhoods (`voronoiNeighbors_two`), and three-agent complete neighborhoods for non-collinear
  configurations (`voronoiNeighbors_three_of_not_collinear`).
- **Social interaction rules and dynamical frameworks**: `neighborMeanPos`, `neighborMeanVel`,
  the five social interaction terms `socNull`, `socKV`, `socG2012`, `socKR2021`, and `socTK2020`,
  the overdamped framework (`overdampedDrift`, `overdampedDiffusion`) and inertial framework
  (`inertialDrift`, `inertialDiffusion`), and all ten model variants (`overdampedNullDrift`,
  `overdampedKVDrift`, `overdampedG2012Drift`, `overdampedKR2021Drift`, `overdampedTK2020Drift`,
  `inertialNullDrift`, `inertialKVDrift`, `inertialG2012Drift`, `inertialKR2021Drift`,
  `inertialTK2020Drift`, and their corresponding diffusion coefficients).
- **Regularity and ground-truth parameters**: `positiveOrthantFlocking`, proofs of $C^2$
  smoothness with respect to parameters on `positiveOrthantFlocking` and strict positivity of
  diffusion for all ten models, experimental time-step and horizon constants (`dtExperiment`,
  `stepsExperiment`, `burnInStepsExperiment`, `trajectoriesExperiment`), and ground-truth
  parameter vectors for all ten models.

## Source correspondence

- `main_arxiv.tex`:
  - Section 2.2 (Eq. (3), Eq. (4)): `overdampedDrift`, `overdampedDiffusion`, `inertialDrift`,
    `inertialDiffusion`, and the ten model variants.
  - Section 2.2, Table 1 (`\label{tab:summary_of_modules}`): `headingVec`, `velocityVec`,
    `perpUnitVec`, `bearingAngle`, `unitVec`, `voronoiNeighbors`, `neighborMeanPos`,
    `neighborMeanVel`, `socNull`, `socKV`, `socG2012`, `socKR2021`, `socTK2020`.
  - Section 2.2, Table 2 (`\label{tab:setting_01_1_parameters}`) and Section 4.1:
    `dtExperiment`, `stepsExperiment`, `burnInStepsExperiment`, `trajectoriesExperiment`, and
    the ten ground-truth parameter vectors `overdampedNullParams` through `inertialTK2020Params`.
  - Section 3.2, Condition 1(ii)--(iv): `positiveOrthantFlocking`, `isOpen_positiveOrthantFlocking`,
    and the $C^2$ regularity and strict diffusion positivity theorems for all ten models.
  - Section 4.3 (Eq. (13)): `socTK2020_two`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2610_38615

noncomputable section

/-! ### Planar Agent Kinematics -/

private lemma euclidean2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma euclidean2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Unit heading vector $(\cos\theta, \sin\theta) \in \mathbb{R}^2$ for angle $\theta$. -/
def headingVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Real.cos θ else Real.sin θ)

/-- Definitional equality for `headingVec`. -/
lemma headingVec_def (θ : ℝ) :
    headingVec θ = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Real.cos θ else Real.sin θ) :=
  rfl

/-- First coordinate of `headingVec θ`. -/
@[simp, grind =] lemma headingVec_zero (θ : ℝ) : headingVec θ 0 = Real.cos θ := rfl

/-- Second coordinate of `headingVec θ`. -/
@[simp, grind =] lemma headingVec_one (θ : ℝ) : headingVec θ 1 = Real.sin θ := rfl

/-- Planar velocity vector $v_0 (\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
def velocityVec (v₀ θ : ℝ) : EuclideanSpace ℝ (Fin 2) := v₀ • headingVec θ

/-- Definitional equality for `velocityVec`. -/
lemma velocityVec_def (v₀ θ : ℝ) : velocityVec v₀ θ = v₀ • headingVec θ := rfl

/-- First coordinate of `velocityVec v₀ θ`. -/
@[simp, grind =] lemma velocityVec_zero (v₀ θ : ℝ) : velocityVec v₀ θ 0 = v₀ * Real.cos θ := rfl

/-- Second coordinate of `velocityVec v₀ θ`. -/
@[simp, grind =] lemma velocityVec_one (v₀ θ : ℝ) : velocityVec v₀ θ 1 = v₀ * Real.sin θ := rfl

/-- Unit vector $(-\sin\theta, \cos\theta) \in \mathbb{R}^2$ obtained by rotating `headingVec θ`
anticlockwise by $\pi/2$. -/
def perpUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -Real.sin θ else Real.cos θ)

/-- Definitional equality for `perpUnitVec`. -/
lemma perpUnitVec_def (θ : ℝ) :
    perpUnitVec θ = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -Real.sin θ else Real.cos θ) :=
  rfl

/-- First coordinate of `perpUnitVec θ`. -/
@[simp, grind =] lemma perpUnitVec_zero (θ : ℝ) : perpUnitVec θ 0 = -Real.sin θ := rfl

/-- Second coordinate of `perpUnitVec θ`. -/
@[simp, grind =] lemma perpUnitVec_one (θ : ℝ) : perpUnitVec θ 1 = Real.cos θ := rfl

/-- Every heading vector `headingVec θ` has Euclidean norm $1$. -/
theorem norm_headingVec (θ : ℝ) : ‖headingVec θ‖ = 1 := by
  have hsq : ‖headingVec θ‖ ^ 2 = 1 ^ 2 := by
    rw [euclidean2_norm_sq, headingVec_zero, headingVec_one]
    linarith [Real.sin_sq_add_cos_sq θ]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Every normal vector `perpUnitVec θ` has Euclidean norm $1$. -/
theorem norm_perpUnitVec (θ : ℝ) : ‖perpUnitVec θ‖ = 1 := by
  have hsq : ‖perpUnitVec θ‖ ^ 2 = 1 ^ 2 := by
    rw [euclidean2_norm_sq, perpUnitVec_zero, perpUnitVec_one]
    linarith [Real.sin_sq_add_cos_sq θ]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `headingVec θ` and `perpUnitVec θ` are orthogonal in $\mathbb{R}^2$. -/
theorem inner_headingVec_perpUnitVec (θ : ℝ) : inner ℝ (headingVec θ) (perpUnitVec θ) = 0 := by
  rw [euclidean2_inner, headingVec_zero, headingVec_one, perpUnitVec_zero, perpUnitVec_one]; ring

/-- `perpUnitVec θ` coincides with `headingVec (θ + π / 2)`. -/
theorem perpUnitVec_eq_headingVec_add (θ : ℝ) : perpUnitVec θ = headingVec (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- For positive speed $v_0 > 0$, `velocityVec v₀ θ` has Euclidean norm $v_0$. -/
theorem norm_velocityVec_of_pos {v₀ : ℝ} (hv₀ : 0 < v₀) (θ : ℝ) : ‖velocityVec v₀ θ‖ = v₀ := by
  rw [velocityVec_def, norm_smul, Real.norm_of_nonneg hv₀.le, norm_headingVec, mul_one]

/-- Normalization of a planar vector $\boldsymbol{u} \in \mathbb{R}^2$ (totalized to $0$ at
$\boldsymbol{u} = 0$). -/
def unitVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u

/-- Definitional equality for `unitVec`. -/
lemma unitVec_def (u : EuclideanSpace ℝ (Fin 2)) : unitVec u = ‖u‖⁻¹ • u := rfl

/-- Evaluation of `unitVec` at a coordinate index. -/
@[simp, grind =]
lemma unitVec_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : unitVec u i = ‖u‖⁻¹ * u i := rfl

/-- Normalization of any nonzero vector has Euclidean norm $1$. -/
theorem norm_unitVec_of_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) : ‖unitVec u‖ = 1 := by
  rw [unitVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- `unitVec` commutes with negation on $\mathbb{R}^2$. -/
theorem unitVec_neg (u : EuclideanSpace ℝ (Fin 2)) : unitVec (-u) = -unitVec u := by
  rw [unitVec_def, unitVec_def, norm_neg, smul_neg]

/-- Positive scalar multiples leave `unitVec` invariant. -/
theorem unitVec_smul_of_pos {c : ℝ} (hc : 0 < c) (u : EuclideanSpace ℝ (Fin 2)) :
    unitVec (c • u) = unitVec u := by
  rw [unitVec_def, unitVec_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- For $v_0 > 0$, normalizing `velocityVec v₀ θ` yields `headingVec θ`. -/
theorem unitVec_velocityVec_of_pos {v₀ : ℝ} (hv₀ : 0 < v₀) (θ : ℝ) :
    unitVec (velocityVec v₀ θ) = headingVec θ := by
  rw [velocityVec_def, unitVec_smul_of_pos hv₀, unitVec_def, norm_headingVec, inv_one, one_smul]

/-- Bearing angle $\phi_{ij} = \mathrm{arg}(\Delta x_0 + i\,\Delta x_1) - \theta$ of a relative
displacement $\Delta\boldsymbol{x} \in \mathbb{R}^2$ relative to heading $\theta$. -/
def bearingAngle (dx : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  Complex.arg (⟨dx 0, dx 1⟩ : ℂ) - θ

/-- Definitional equality for `bearingAngle`. -/
lemma bearingAngle_def (dx : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    bearingAngle dx θ = Complex.arg (⟨dx 0, dx 1⟩ : ℂ) - θ := rfl

/-- Identity
$\lVert\Delta\boldsymbol{x}\rVert \sin(\mathrm{bearingAngle}(\Delta\boldsymbol{x}, \theta)) =
\langle \Delta\boldsymbol{x}, \boldsymbol{e}^\perp(\theta)\rangle$ valid for all
$\Delta\boldsymbol{x} \in \mathbb{R}^2$ (including $\Delta\boldsymbol{x} = 0$). -/
theorem norm_mul_sin_bearingAngle (dx : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ‖dx‖ * Real.sin (bearingAngle dx θ) = inner ℝ dx (perpUnitVec θ) := by
  let z : ℂ := ⟨dx 0, dx 1⟩
  have hznorm : ‖z‖ = ‖dx‖ := by
    have hsq : ‖z‖ ^ 2 = ‖dx‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, euclidean2_norm_sq]; simp [z, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [bearingAngle_def, Real.sin_sub, mul_sub, ← hznorm, ← mul_assoc, Complex.norm_mul_sin_arg z,
    ← mul_assoc, Complex.norm_mul_cos_arg z, euclidean2_inner, perpUnitVec_zero, perpUnitVec_one]
  simp only [z]; ring

/-- For any nonzero displacement $\Delta\boldsymbol{x} \ne 0$, the sine of the bearing angle
equals $\langle \lVert\Delta\boldsymbol{x}\rVert^{-1}\Delta\boldsymbol{x},
\boldsymbol{e}^\perp(\theta)\rangle$. -/
theorem sin_bearingAngle_of_ne_zero {dx : EuclideanSpace ℝ (Fin 2)} (hdx : dx ≠ 0) (θ : ℝ) :
    Real.sin (bearingAngle dx θ) = inner ℝ (‖dx‖⁻¹ • dx) (perpUnitVec θ) := by
  have hnorm : ‖dx‖ ≠ 0 := norm_ne_zero_iff.mpr hdx
  calc
    Real.sin (bearingAngle dx θ) = ‖dx‖⁻¹ * (‖dx‖ * Real.sin (bearingAngle dx θ)) := by
      field_simp
    _ = ‖dx‖⁻¹ * inner ℝ dx (perpUnitVec θ) := by rw [norm_mul_sin_bearingAngle]
    _ = inner ℝ (‖dx‖⁻¹ • dx) (perpUnitVec θ) := (real_inner_smul_left dx (perpUnitVec θ) _).symm

/-- Rewriting `sin_bearingAngle_of_ne_zero` in terms of `unitVec`. -/
theorem sin_bearingAngle_eq_inner_unitVec {dx : EuclideanSpace ℝ (Fin 2)} (hdx : dx ≠ 0) (θ : ℝ) :
    Real.sin (bearingAngle dx θ) = inner ℝ (unitVec dx) (perpUnitVec θ) :=
  sin_bearingAngle_of_ne_zero hdx θ

/-! ### Voronoi Neighborhoods -/

/-- The finite set $\mathcal{N}_i(\boldsymbol{x})$ of Voronoi neighbors of agent $i$: all agents
$j \ne i$ whose closed Voronoi cells relative to $\mathrm{range}(\boldsymbol{x})$ have nonempty
intersection. -/
def voronoiNeighbors {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦
    j ≠ i ∧
      (Metric.voronoiCell (Set.range x) (x i) ∩ Metric.voronoiCell (Set.range x) (x j)).Nonempty

/-- Definitional equality for `voronoiNeighbors`. -/
lemma voronoiNeighbors_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    voronoiNeighbors x i = by
      classical
      exact Finset.univ.filter fun j ↦
        j ≠ i ∧
          (Metric.voronoiCell (Set.range x) (x i) ∩
            Metric.voronoiCell (Set.range x) (x j)).Nonempty :=
  rfl

/-- Membership characterization for `voronoiNeighbors`. -/
@[simp, grind =]
lemma mem_voronoiNeighbors_iff {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    j ∈ voronoiNeighbors x i ↔
      j ≠ i ∧
        (Metric.voronoiCell (Set.range x) (x i) ∩
          Metric.voronoiCell (Set.range x) (x j)).Nonempty := by
  classical
  simp [voronoiNeighbors]

/-- No agent is a Voronoi neighbor of itself. -/
theorem not_mem_voronoiNeighbors_self {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    i ∉ voronoiNeighbors x i := by simp

/-- The Voronoi neighbor relation is symmetric. -/
theorem mem_voronoiNeighbors_symm {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    j ∈ voronoiNeighbors x i ↔ i ∈ voronoiNeighbors x j := by
  simp only [mem_voronoiNeighbors_iff, ne_comm, Set.inter_comm]

/-- For injective position configurations, $j \in \mathcal{N}_i(\boldsymbol{x})$ holds if and
only if $(\boldsymbol{x}_i, \boldsymbol{x}_j)$ is a Delaunay site pair of
$\mathrm{range}(\boldsymbol{x})$. -/
theorem mem_voronoiNeighbors_iff_isDelaunayPair {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hx : Function.Injective x) (i j : Fin N) :
    j ∈ voronoiNeighbors x i ↔ Metric.IsDelaunayPair (Set.range x) (x i) (x j) := by
  rw [mem_voronoiNeighbors_iff, Metric.isDelaunayPair_iff]
  simp only [Set.mem_range_self, true_and, hx.ne_iff, ne_comm]

private lemma midpoint_mem_voronoiCell_of_nearest {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    {i j : Fin N} (hmin : ∀ k : Fin N, k ≠ i → dist (x i) (x j) ≤ dist (x i) (x k)) :
    (2 : ℝ)⁻¹ • (x i + x j) ∈
      Metric.voronoiCell (Set.range x) (x i) ∩ Metric.voronoiCell (Set.range x) (x j) := by
  let m : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (x i + x j)
  have hm_sub_i : m - x i = (2 : ℝ)⁻¹ • (x j - x i) := by simp only [m]; module
  have hm_sub_j : m - x j = -((2 : ℝ)⁻¹ • (x j - x i)) := by simp only [m]; module
  have hdi : dist m (x i) = 2⁻¹ * dist (x i) (x j) := by
    rw [dist_eq_norm, hm_sub_i, norm_smul, Real.norm_of_nonneg (by positivity), dist_comm,
      dist_eq_norm]
  have hdj : dist m (x j) = 2⁻¹ * dist (x i) (x j) := by
    rw [dist_eq_norm, hm_sub_j, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      dist_comm, dist_eq_norm]
  have hcell : ∀ z ∈ Set.range x, dist m (x i) ≤ dist m z := by
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · subst hki; exact le_rfl
    · have hk := hmin k hki
      have htri : dist (x i) (x k) ≤ dist (x i) m + dist m (x k) := dist_triangle _ _ _
      rw [dist_comm (x i) m, hdi] at htri; linarith
  refine ⟨Metric.mem_voronoiCell_iff.mpr hcell, Metric.mem_voronoiCell_iff.mpr ?_⟩
  intro z hz; rw [hdj, ← hdi]; exact hcell z hz

/-- Every agent in an injective planar configuration of size $N \ge 2$ has at least one Voronoi
neighbor. -/
theorem voronoiNeighbors_nonempty_of_injective {N : ℕ} (hN : 2 ≤ N)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) (i : Fin N) :
    (voronoiNeighbors x i).Nonempty := by
  have hS : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨j, hjS, hmin⟩ :=
    Finset.exists_min_image (Finset.univ.erase i) (fun k ↦ dist (x i) (x k)) hS
  have hji : j ≠ i := (Finset.mem_erase.mp hjS).1
  refine ⟨j, (mem_voronoiNeighbors_iff_isDelaunayPair hx i j).mpr ?_⟩
  rw [Metric.isDelaunayPair_iff]
  refine ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hx.ne hji.symm, (2 : ℝ)⁻¹ • (x i + x j), ?_⟩
  exact midpoint_mem_voronoiCell_of_nearest x fun k hki ↦
    hmin k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)

/-- For two distinct agents in $\mathbb{R}^2$, each agent is the unique Voronoi neighbor of the
other. -/
theorem voronoiNeighbors_two {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ x 1) :
    voronoiNeighbors x 0 = {1} ∧ voronoiNeighbors x 1 = {0} := by
  have hxinj : Function.Injective x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hx | exact absurd hab.symm hx
  have h01 : Metric.IsDelaunayPair (Set.range x) (x 0) (x 1) := by
    rw [Metric.isDelaunayPair_iff]
    refine ⟨⟨0, rfl⟩, ⟨1, rfl⟩, hx, (2 : ℝ)⁻¹ • (x 0 + x 1), ?_⟩
    refine midpoint_mem_voronoiCell_of_nearest x fun k hk0 ↦ ?_
    fin_cases k
    · exact absurd rfl hk0
    · exact le_rfl
  constructor
  · ext j
    rw [mem_voronoiNeighbors_iff_isDelaunayPair hxinj, Finset.mem_singleton]
    fin_cases j
    · exact iff_of_false (Metric.not_isDelaunayPair_self _ _) (by decide)
    · exact iff_of_true h01 rfl
  · ext j
    rw [mem_voronoiNeighbors_iff_isDelaunayPair hxinj, Finset.mem_singleton]
    fin_cases j
    · exact iff_of_true h01.symm rfl
    · exact iff_of_false (Metric.not_isDelaunayPair_self _ _) (by decide)

private lemma det_ne_zero_of_not_collinear {x : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ (Set.range x)) :
    (x 1 - x 0) 0 * (x 2 - x 0) 1 - (x 1 - x 0) 1 * (x 2 - x 0) 0 ≠ 0 := by
  intro hdet; apply hnc
  rw [collinear_iff_of_mem (⟨0, rfl⟩ : x 0 ∈ Set.range x)]
  let u : EuclideanSpace ℝ (Fin 2) := x 1 - x 0
  let v : EuclideanSpace ℝ (Fin 2) := x 2 - x 0
  have huv : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp hdet
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · have hu_zero : u = 0 := by ext c; fin_cases c <;> simp [hu0, hu1]
      have hx10 : x 1 = x 0 := sub_eq_zero.mp hu_zero
      refine ⟨v, ?_⟩; rintro _ ⟨k, rfl⟩; fin_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hx10]⟩
      · exact ⟨1, by simp [v]⟩
    · refine ⟨u, ?_⟩
      have hv_eq : v = (v 1 / u 1) • u := by
        ext c; fin_cases c
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
          field_simp [hu1]; linarith [huv]
        · simp [div_mul_cancel₀ _ hu1]
      rintro _ ⟨k, rfl⟩; fin_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [u]⟩
      · exact ⟨v 1 / u 1, by rw [← hv_eq]; simp [v]⟩
  · refine ⟨u, ?_⟩
    have hv_eq : v = (v 0 / u 0) • u := by
      ext c; fin_cases c
      · simp [div_mul_cancel₀ _ hu0]
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        field_simp [hu0]; linarith [huv]
    rintro _ ⟨k, rfl⟩; fin_cases k
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [u]⟩
    · exact ⟨v 0 / u 0, by rw [← hv_eq]; simp [v]⟩

/-- For three non-collinear agents in $\mathbb{R}^2$, their closed Voronoi cells meet at the
circumcenter of the triangle, so every agent has the other two agents as Voronoi neighbors. -/
theorem voronoiNeighbors_three_of_not_collinear {x : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ (Set.range x)) (i : Fin 3) :
    voronoiNeighbors x i = Finset.univ.erase i := by
  let u : EuclideanSpace ℝ (Fin 2) := x 1 - x 0
  let v : EuclideanSpace ℝ (Fin 2) := x 2 - x 0
  let det : ℝ := u 0 * v 1 - u 1 * v 0
  have hdet : det ≠ 0 := det_ne_zero_of_not_collinear hnc
  let w : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun idx : Fin 2 ↦
      if idx = 0 then (v 1 * ‖u‖ ^ 2 - u 1 * ‖v‖ ^ 2) / (2 * det)
      else (u 0 * ‖v‖ ^ 2 - v 0 * ‖u‖ ^ 2) / (2 * det))
  let c : EuclideanSpace ℝ (Fin 2) := w + x 0
  have hc0 : c - x 0 = w := add_sub_cancel_right w (x 0)
  have hc1 : c - x 1 = w - u := by simp only [c, u]; module
  have hc2 : c - x 2 = w - v := by simp only [c, v]; module
  have hw0 : w 0 = (v 1 * (u 0 ^ 2 + u 1 ^ 2) - u 1 * (v 0 ^ 2 + v 1 ^ 2)) / (2 * det) := by
    simp only [w, euclidean2_norm_sq]; rfl
  have hw1 : w 1 = (u 0 * (v 0 ^ 2 + v 1 ^ 2) - v 0 * (u 0 ^ 2 + u 1 ^ 2)) / (2 * det) := by
    simp only [w, euclidean2_norm_sq]; rfl
  have hden : 2 * det ≠ 0 := mul_ne_zero two_ne_zero hdet
  have huw : u 0 * w 0 + u 1 * w 1 = (u 0 ^ 2 + u 1 ^ 2) / 2 := by
    rw [hw0, hw1, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_div_iff hden two_ne_zero]
    dsimp [det]; ring
  have hvw : v 0 * w 0 + v 1 * w 1 = (v 0 ^ 2 + v 1 ^ 2) / 2 := by
    rw [hw0, hw1, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_div_iff hden two_ne_zero]
    dsimp [det]; ring
  have hwu : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [euclidean2_norm_sq, euclidean2_norm_sq]; simp only [PiLp.sub_apply]; linarith [huw]
  have hwv : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [euclidean2_norm_sq, euclidean2_norm_sq]; simp only [PiLp.sub_apply]; linarith [hvw]
  have hd1 : dist c (x 1) = dist c (x 0) := by
    rw [dist_eq_norm, dist_eq_norm, hc1, hc0]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hwu
  have hd2 : dist c (x 2) = dist c (x 0) := by
    rw [dist_eq_norm, dist_eq_norm, hc2, hc0]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hwv
  have hd_all : ∀ k : Fin 3, dist c (x k) = dist c (x 0) := by
    intro k; fin_cases k
    · rfl
    · exact hd1
    · exact hd2
  have hmem_cell : ∀ k : Fin 3, c ∈ Metric.voronoiCell (Set.range x) (x k) := by
    intro k; rw [Metric.mem_voronoiCell_iff]; rintro _ ⟨m, rfl⟩; rw [hd_all k, hd_all m]
  ext j
  rw [mem_voronoiNeighbors_iff, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]
  exact ⟨fun h ↦ h.1, fun hji ↦ ⟨hji, c, hmem_cell i, hmem_cell j⟩⟩

/-! ### Neighbor Averages and Social Interaction Rules -/

section FlockingModels

variable {N : ℕ}

/-- Mean position $\bar{\boldsymbol{x}}_i = \frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i}
\boldsymbol{x}_j$ of the Voronoi neighbors of agent $i$. -/
def neighborMeanPos (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  ((voronoiNeighbors x i).card : ℝ)⁻¹ • ∑ j ∈ voronoiNeighbors x i, x j

/-- Definitional equality for `neighborMeanPos`. -/
lemma neighborMeanPos_def (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    neighborMeanPos x i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ • ∑ j ∈ voronoiNeighbors x i, x j := rfl

/-- Mean velocity $\bar{\boldsymbol{v}}_i = \frac{1}{|\mathcal{N}_i|} \sum_{j \in \mathcal{N}_i}
v_0 \boldsymbol{e}(\theta_j)$ of the Voronoi neighbors of agent $i$. -/
def neighborMeanVel (v₀ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  ((voronoiNeighbors x i).card : ℝ)⁻¹ • ∑ j ∈ voronoiNeighbors x i, velocityVec v₀ (θ j)

/-- Definitional equality for `neighborMeanVel`. -/
lemma neighborMeanVel_def (v₀ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (i : Fin N) :
    neighborMeanVel v₀ x θ i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ • ∑ j ∈ voronoiNeighbors x i, velocityVec v₀ (θ j) :=
  rfl

/-- For two distinct agents, `neighborMeanPos x 0` equals `x 1`. -/
lemma neighborMeanPos_two {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ x 1) :
    neighborMeanPos x 0 = x 1 := by
  rw [neighborMeanPos_def, (voronoiNeighbors_two hx).1]; simp

/-- For two distinct agents, `neighborMeanVel v₀ x θ 0` equals `velocityVec v₀ (θ 1)`. -/
lemma neighborMeanVel_two (v₀ : ℝ) {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ x 1)
    (θ : Fin 2 → ℝ) :
    neighborMeanVel v₀ x θ 0 = velocityVec v₀ (θ 1) := by
  rw [neighborMeanVel_def, (voronoiNeighbors_two hx).1]; simp

/-- Null social interaction baseline $\omega_i^{\mathrm{soc}} = 0$ ($d_{\mathrm{soc}} = 0$). -/
def socNull (_x : Fin N → EuclideanSpace ℝ (Fin 2))
    (_θ : Fin N → ℝ) (_p : EuclideanSpace ℝ (Fin 0)) (_i : Fin N) : ℝ := 0

/-- Unfolding lemma for `socNull`. -/
@[simp, grind =]
lemma socNull_def (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 0)) (i : Fin N) :
    socNull x θ p i = 0 := rfl

/-- Kuramoto--Vicsek (KV) alignment interaction ($d_{\mathrm{soc}} = 1$,
$p_0 = k^{\mathrm{alg}}$). -/
def socKV (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 1)) (i : Fin N) : ℝ :=
  ((voronoiNeighbors x i).card : ℝ)⁻¹ *
    ∑ j ∈ voronoiNeighbors x i, p 0 * Real.sin (θ j - θ i)

/-- Unfolding lemma for `socKV`. -/
@[simp, grind =]
lemma socKV_def (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 1)) (i : Fin N) :
    socKV x θ p i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors x i, p 0 * Real.sin (θ j - θ i) := rfl

/-- Gautrais et al. (G2012) social interaction ($d_{\mathrm{soc}} = 2$,
$p_0 = k^{\mathrm{alg}}$, $p_1 = \tilde{k}^{\mathrm{pos}}$). -/
def socG2012 (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) : ℝ :=
  ((voronoiNeighbors x i).card : ℝ)⁻¹ *
    ∑ j ∈ voronoiNeighbors x i,
      (p 0 * Real.sin (θ j - θ i) +
        p 1 * (‖x j - x i‖ * Real.sin (bearingAngle (x j - x i) (θ i))))

/-- Unfolding lemma for `socG2012`. -/
@[simp, grind =]
lemma socG2012_def (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    socG2012 x θ p i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors x i,
          (p 0 * Real.sin (θ j - θ i) +
            p 1 * (‖x j - x i‖ * Real.sin (bearingAngle (x j - x i) (θ i)))) := rfl

/-- Inner-product representation of `socG2012` using `norm_mul_sin_bearingAngle`. -/
theorem socG2012_eq_inner (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    socG2012 x θ p i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors x i,
          (p 0 * Real.sin (θ j - θ i) + p 1 * inner ℝ (x j - x i) (perpUnitVec (θ i))) := by
  simp only [socG2012_def, norm_mul_sin_bearingAngle]

/-- Klamser--Romanczuk (KR2021) social interaction ($d_{\mathrm{soc}} = 4$,
$p_0 = k^{\mathrm{alg}}$, $p_1 = \hat{k}^{\mathrm{pos}}$, $p_2 = m$, $p_3 = d^{\mathrm{eq}}$). -/
def socKR2021 (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) : ℝ :=
  ((voronoiNeighbors x i).card : ℝ)⁻¹ *
    ∑ j ∈ voronoiNeighbors x i,
      (p 0 * Real.sin (θ j - θ i) +
        p 1 * Real.tanh (p 2 * (‖x j - x i‖ - p 3)) *
          Real.sin (bearingAngle (x j - x i) (θ i)))

/-- Unfolding lemma for `socKR2021`. -/
@[simp, grind =]
lemma socKR2021_def (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    socKR2021 x θ p i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors x i,
          (p 0 * Real.sin (θ j - θ i) +
            p 1 * Real.tanh (p 2 * (‖x j - x i‖ - p 3)) *
              Real.sin (bearingAngle (x j - x i) (θ i))) := rfl

/-- When all Voronoi neighbors of agent $i$ lie at $\lVert\boldsymbol{x}_j - \boldsymbol{x}_i\rVert
= d^{\mathrm{eq}}$, `socKR2021` reduces to Kuramoto--Vicsek alignment with strength $p_0$. -/
theorem socKR2021_eq_kv_of_eq_dist (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N)
    (heq : ∀ j ∈ voronoiNeighbors x i, ‖x j - x i‖ = p 3) :
    socKR2021 x θ p i =
      ((voronoiNeighbors x i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors x i, p 0 * Real.sin (θ j - θ i) := by
  rw [socKR2021_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [heq j hj, sub_self, mul_zero, Real.tanh_zero, mul_zero, zero_mul, add_zero]

/-- Takahashi--Komeyama (TK2020) three-zone social interaction ($d_{\mathrm{soc}} = 3$,
$p_0 = k^{\mathrm{sep}}$, $p_1 = k^{\mathrm{coh}}$, $p_2 = k^{\mathrm{alg}}$). -/
def socTK2020 (v₀ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) : ℝ :=
  inner ℝ
    (-(((voronoiNeighbors x i).card : ℝ)⁻¹ •
        ∑ j ∈ voronoiNeighbors x i, p 0 • unitVec (x j - x i)) +
      p 1 • unitVec (neighborMeanPos x i - x i) +
      p 2 • unitVec (neighborMeanVel v₀ x θ i - velocityVec v₀ (θ i)))
    (perpUnitVec (θ i))

/-- Unfolding lemma for `socTK2020`. -/
@[simp, grind =]
lemma socTK2020_def (v₀ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    socTK2020 v₀ x θ p i =
      inner ℝ
        (-(((voronoiNeighbors x i).card : ℝ)⁻¹ •
            ∑ j ∈ voronoiNeighbors x i, p 0 • unitVec (x j - x i)) +
          p 1 • unitVec (neighborMeanPos x i - x i) +
          p 2 • unitVec (neighborMeanVel v₀ x θ i - velocityVec v₀ (θ i)))
        (perpUnitVec (θ i)) := rfl

/-- For any positive speed $v_0 > 0$, `socTK2020 v₀` is independent of $v_0$. -/
theorem socTK2020_eq_of_pos_speed {v₀ : ℝ} (hv₀ : 0 < v₀)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    socTK2020 v₀ x θ p i = socTK2020 1 x θ p i := by
  have hvel : neighborMeanVel v₀ x θ i - velocityVec v₀ (θ i) =
      v₀ • (neighborMeanVel 1 x θ i - velocityVec 1 (θ i)) := by
    simp only [neighborMeanVel_def, velocityVec_def, smul_sub, Finset.smul_sum, one_smul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  simp only [socTK2020_def, hvel, unitVec_smul_of_pos hv₀]

/-- Two-agent reduction of `socTK2020`: for $N = 2$ distinct agents, $k^{\mathrm{sep}} = p_0$ and
$k^{\mathrm{coh}} = p_1$ enter solely through their difference $p_1 - p_0$. -/
theorem socTK2020_two (v₀ : ℝ) {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ x 1)
    (θ : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    socTK2020 v₀ x θ p 0 =
      inner ℝ
        ((p 1 - p 0) • unitVec (x 1 - x 0) +
          p 2 • unitVec (velocityVec v₀ (θ 1) - velocityVec v₀ (θ 0)))
        (perpUnitVec (θ 0)) := by
  rw [socTK2020_def, neighborMeanPos_two hx, neighborMeanVel_two v₀ hx θ,
    (voronoiNeighbors_two hx).1]
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
  congr 1; module

/-! ### Auxiliary State Packing, Dynamical Frameworks, and Ten Model Variants -/

/-- Unpacks $\boldsymbol{Y} \in \mathbb{R}^{2N}$ into $N$ planar agent positions. -/
def unpackPos (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun c : Fin 2 ↦
    if c = 0 then Y ⟨2 * i.val, by omega⟩ else Y ⟨2 * i.val + 1, by omega⟩)

/-- Definitional equality for `unpackPos`. -/
lemma unpackPos_def (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    unpackPos Y i = WithLp.toLp 2 (fun c : Fin 2 ↦
      if c = 0 then Y ⟨2 * i.val, by omega⟩ else Y ⟨2 * i.val + 1, by omega⟩) := rfl

/-- Packs $N$ planar agent positions into $\boldsymbol{Y} \in \mathbb{R}^{2N}$. -/
def packPos (x : Fin N → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 (fun k : Fin (2 * N) ↦ x ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)

/-- Definitional equality for `packPos`. -/
lemma packPos_def (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    packPos x = WithLp.toLp 2 (fun k : Fin (2 * N) ↦
      x ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩) := rfl

/-- Left inverse property `unpackPos (packPos x) = x`. -/
@[simp] lemma unpackPos_packPos (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    unpackPos (packPos x) = x := by
  ext i c; fin_cases c <;> simp [unpackPos_def, packPos_def, Nat.mul_add_div]

/-- Right inverse property `packPos (unpackPos Y) = Y`. -/
@[simp] lemma packPos_unpackPos (Y : EuclideanSpace ℝ (Fin (2 * N))) :
    packPos (unpackPos Y) = Y := by
  ext k; simp only [packPos_def, unpackPos_def]
  rcases (by omega : k.val % 2 = 0 ∨ k.val % 2 = 1) with h0 | h1
  · have hfin : (⟨k.val % 2, by omega⟩ : Fin 2) = 0 := Fin.ext h0
    have hidx : (⟨2 * (k.val / 2), by omega⟩ : Fin (2 * N)) = k := by ext; dsimp; omega
    simp [hfin, hidx]
  · have hfin : (⟨k.val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext h1
    have hidx : (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin (2 * N)) = k := by ext; dsimp; omega
    simp [hfin, hidx]

/-- Unpacks planar positions from the $3N$-dimensional inertial auxiliary vector. -/
def unpackInertialPos (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun c : Fin 2 ↦
    if c = 0 then Y ⟨2 * i.val, by omega⟩ else Y ⟨2 * i.val + 1, by omega⟩)

/-- Definitional equality for `unpackInertialPos`. -/
lemma unpackInertialPos_def (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    unpackInertialPos Y i = WithLp.toLp 2 (fun c : Fin 2 ↦
      if c = 0 then Y ⟨2 * i.val, by omega⟩ else Y ⟨2 * i.val + 1, by omega⟩) := rfl

/-- Unpacks heading angles from the $3N$-dimensional inertial auxiliary vector. -/
def unpackInertialTheta (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) : ℝ :=
  Y ⟨2 * N + i.val, by omega⟩

/-- Definitional equality for `unpackInertialTheta`. -/
lemma unpackInertialTheta_def (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    unpackInertialTheta Y i = Y ⟨2 * N + i.val, by omega⟩ := rfl

/-- Packs positions and heading angles into $\boldsymbol{Y} \in \mathbb{R}^{3N}$. -/
def packInertialAux (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (3 * N)) :=
  WithLp.toLp 2 (fun k : Fin (3 * N) ↦
    if h : k.val < 2 * N then x ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
    else θ ⟨k.val - 2 * N, by omega⟩)

/-- Definitional equality for `packInertialAux`. -/
lemma packInertialAux_def (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) :
    packInertialAux x θ = WithLp.toLp 2 (fun k : Fin (3 * N) ↦
      if h : k.val < 2 * N then x ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
      else θ ⟨k.val - 2 * N, by omega⟩) := rfl

/-- Position extraction from `packInertialAux x θ`. -/
@[simp] lemma unpackInertialPos_packInertialAux (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) : unpackInertialPos (packInertialAux x θ) = x := by
  ext i c
  have hlt0 : 2 * i.val < 2 * N := by omega
  have hlt1 : 2 * i.val + 1 < 2 * N := by omega
  fin_cases c <;> simp [unpackInertialPos_def, packInertialAux_def, hlt0, hlt1, Nat.mul_add_div]

/-- Heading extraction from `packInertialAux x θ`. -/
@[simp] lemma unpackInertialTheta_packInertialAux (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) : unpackInertialTheta (packInertialAux x θ) = θ := by
  ext i; have hge : ¬ (2 * N + i.val < 2 * N) := by omega
  simp [unpackInertialTheta_def, packInertialAux_def, hge]

/-- Extracts the trailing $d_{\mathrm{soc}}$ social interaction parameters after $k$ parameters. -/
def tailParams (k : ℕ) {d_soc : ℕ} (p : EuclideanSpace ℝ (Fin (k + d_soc))) :
    EuclideanSpace ℝ (Fin d_soc) :=
  WithLp.toLp 2 (fun j : Fin d_soc ↦ p ⟨k + j.val, by omega⟩)

/-- Definitional equality for `tailParams`. -/
lemma tailParams_def (k : ℕ) {d_soc : ℕ} (p : EuclideanSpace ℝ (Fin (k + d_soc))) :
    tailParams k p = WithLp.toLp 2 (fun j : Fin d_soc ↦ p ⟨k + j.val, by omega⟩) := rfl

/-- Coordinate evaluation of `tailParams`. -/
@[simp, grind =] lemma tailParams_apply (k : ℕ) {d_soc : ℕ}
    (p : EuclideanSpace ℝ (Fin (k + d_soc))) (j : Fin d_soc) :
    tailParams k p j = p ⟨k + j.val, by omega⟩ := rfl

/-- Overdamped orientational drift $a_i(\boldsymbol{\theta}, \boldsymbol{x}, \boldsymbol{p}) =
\omega_i^{\mathrm{soc}}(\boldsymbol{x}, \boldsymbol{\theta}, \boldsymbol{p}_{\mathrm{soc}})$. -/
def overdampedDrift {d_soc : ℕ}
    (ω_soc : (Fin N → EuclideanSpace ℝ (Fin 2)) → (Fin N → ℝ) →
      EuclideanSpace ℝ (Fin d_soc) → Fin N → ℝ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin (1 + d_soc))) (i : Fin N) : ℝ :=
  ω_soc (unpackPos Y) (WithLp.ofLp X) (tailParams 1 p) i

/-- Definitional equality for `overdampedDrift`. -/
lemma overdampedDrift_def {d_soc : ℕ}
    (ω_soc : (Fin N → EuclideanSpace ℝ (Fin 2)) → (Fin N → ℝ) →
      EuclideanSpace ℝ (Fin d_soc) → Fin N → ℝ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin (1 + d_soc))) (i : Fin N) :
    overdampedDrift ω_soc X Y p i =
      ω_soc (unpackPos Y) (WithLp.ofLp X) (tailParams 1 p) i := rfl

/-- Overdamped orientational diffusion $\sigma_i = p_0 = \sigma_\theta$. -/
def overdampedDiffusion {d_soc : ℕ} (_X : EuclideanSpace ℝ (Fin N))
    (_Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin (1 + d_soc))) (_i : Fin N) :
    ℝ :=
  p ⟨0, by omega⟩

/-- Definitional equality for `overdampedDiffusion`. -/
lemma overdampedDiffusion_def {d_soc : ℕ} (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin (1 + d_soc))) (i : Fin N) :
    overdampedDiffusion X Y p i = p ⟨0, by omega⟩ := rfl

/-- Inertial orientational drift $a_i(\boldsymbol{\omega}, (\boldsymbol{x}, \boldsymbol{\theta}),
\boldsymbol{p}) = -(\omega_i - \omega_i^{\mathrm{soc}}) / \tau$. -/
def inertialDrift {d_soc : ℕ}
    (ω_soc : (Fin N → EuclideanSpace ℝ (Fin 2)) → (Fin N → ℝ) →
      EuclideanSpace ℝ (Fin d_soc) → Fin N → ℝ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin (2 + d_soc))) (i : Fin N) : ℝ :=
  -((X i - ω_soc (unpackInertialPos Y) (unpackInertialTheta Y) (tailParams 2 p) i) /
    p ⟨1, by omega⟩)

/-- Definitional equality for `inertialDrift`. -/
lemma inertialDrift_def {d_soc : ℕ}
    (ω_soc : (Fin N → EuclideanSpace ℝ (Fin 2)) → (Fin N → ℝ) →
      EuclideanSpace ℝ (Fin d_soc) → Fin N → ℝ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin (2 + d_soc))) (i : Fin N) :
    inertialDrift ω_soc X Y p i =
      -((X i - ω_soc (unpackInertialPos Y) (unpackInertialTheta Y) (tailParams 2 p) i) /
        p ⟨1, by omega⟩) := rfl

/-- Inertial orientational diffusion $\sigma_i = p_0 = \sigma_\omega$. -/
def inertialDiffusion {d_soc : ℕ} (_X : EuclideanSpace ℝ (Fin N))
    (_Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin (2 + d_soc))) (_i : Fin N) :
    ℝ :=
  p ⟨0, by omega⟩

/-- Definitional equality for `inertialDiffusion`. -/
lemma inertialDiffusion_def {d_soc : ℕ} (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin (2 + d_soc))) (i : Fin N) :
    inertialDiffusion X Y p i = p ⟨0, by omega⟩ := rfl

/-- Drift of the Overdamped-Null model ($d_p = 1$, $p_0 = \sigma_\theta$). -/
def overdampedNullDrift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 1)) (i : Fin N) : ℝ := overdampedDrift socNull X Y p i

/-- Diffusion of the Overdamped-Null model ($d_p = 1$, $p_0 = \sigma_\theta$). -/
def overdampedNullDiffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 1)) (i : Fin N) : ℝ :=
  overdampedDiffusion (d_soc := 0) X Y p i

/-- Drift of the Overdamped-KV model ($d_p = 2$, $p_0 = \sigma_\theta$,
$p_1 = k^{\mathrm{alg}}$). -/
def overdampedKVDrift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) : ℝ := overdampedDrift socKV X Y p i

/-- Diffusion of the Overdamped-KV model ($d_p = 2$, $p_0 = \sigma_\theta$). -/
def overdampedKVDiffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) : ℝ :=
  overdampedDiffusion (d_soc := 1) X Y p i

/-- Drift of the Overdamped-G2012 model ($d_p = 3$, $p_0 = \sigma_\theta$,
$p_1 = k^{\mathrm{alg}}$, $p_2 = \tilde{k}^{\mathrm{pos}}$). -/
def overdampedG2012Drift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) : ℝ := overdampedDrift socG2012 X Y p i

/-- Diffusion of the Overdamped-G2012 model ($d_p = 3$, $p_0 = \sigma_\theta$). -/
def overdampedG2012Diffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) : ℝ :=
  overdampedDiffusion (d_soc := 2) X Y p i

/-- Drift of the Overdamped-KR2021 model ($d_p = 5$, $p_0 = \sigma_\theta$,
$p_1 = k^{\mathrm{alg}}$, $p_2 = \hat{k}^{\mathrm{pos}}$, $p_3 = m$, $p_4 = d^{\mathrm{eq}}$). -/
def overdampedKR2021Drift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) : ℝ := overdampedDrift socKR2021 X Y p i

/-- Diffusion of the Overdamped-KR2021 model ($d_p = 5$, $p_0 = \sigma_\theta$). -/
def overdampedKR2021Diffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) : ℝ :=
  overdampedDiffusion (d_soc := 4) X Y p i

/-- Drift of the Overdamped-TK2020 model ($d_p = 4$, $p_0 = \sigma_\theta$,
$p_1 = k^{\mathrm{sep}}$, $p_2 = k^{\mathrm{coh}}$, $p_3 = k^{\mathrm{alg}}$). -/
def overdampedTK2020Drift (v₀ : ℝ) (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) : ℝ :=
  overdampedDrift (socTK2020 v₀) X Y p i

/-- Diffusion of the Overdamped-TK2020 model ($d_p = 4$, $p_0 = \sigma_\theta$). -/
def overdampedTK2020Diffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) : ℝ :=
  overdampedDiffusion (d_soc := 3) X Y p i

/-- Drift of the Inertial-Null model ($d_p = 2$, $p_0 = \sigma_\omega$, $p_1 = \tau$). -/
def inertialNullDrift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) : ℝ := inertialDrift socNull X Y p i

/-- Diffusion of the Inertial-Null model ($d_p = 2$, $p_0 = \sigma_\omega$). -/
def inertialNullDiffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) : ℝ :=
  inertialDiffusion (d_soc := 0) X Y p i

/-- Drift of the Inertial-KV model ($d_p = 3$, $p_0 = \sigma_\omega$, $p_1 = \tau$,
$p_2 = k^{\mathrm{alg}}$). -/
def inertialKVDrift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) : ℝ := inertialDrift socKV X Y p i

/-- Diffusion of the Inertial-KV model ($d_p = 3$, $p_0 = \sigma_\omega$). -/
def inertialKVDiffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) : ℝ :=
  inertialDiffusion (d_soc := 1) X Y p i

/-- Drift of the Inertial-G2012 model ($d_p = 4$, $p_0 = \sigma_\omega$, $p_1 = \tau$,
$p_2 = k^{\mathrm{alg}}$, $p_3 = \tilde{k}^{\mathrm{pos}}$). -/
def inertialG2012Drift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) : ℝ := inertialDrift socG2012 X Y p i

/-- Diffusion of the Inertial-G2012 model ($d_p = 4$, $p_0 = \sigma_\omega$). -/
def inertialG2012Diffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) : ℝ :=
  inertialDiffusion (d_soc := 2) X Y p i

/-- Drift of the Inertial-KR2021 model ($d_p = 6$, $p_0 = \sigma_\omega$, $p_1 = \tau$,
$p_2 = k^{\mathrm{alg}}$, $p_3 = \hat{k}^{\mathrm{pos}}$, $p_4 = m$, $p_5 = d^{\mathrm{eq}}$). -/
def inertialKR2021Drift (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 6)) (i : Fin N) : ℝ := inertialDrift socKR2021 X Y p i

/-- Diffusion of the Inertial-KR2021 model ($d_p = 6$, $p_0 = \sigma_\omega$). -/
def inertialKR2021Diffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 6)) (i : Fin N) : ℝ :=
  inertialDiffusion (d_soc := 4) X Y p i

/-- Drift of the Inertial-TK2020 model ($d_p = 5$, $p_0 = \sigma_\omega$, $p_1 = \tau$,
$p_2 = k^{\mathrm{sep}}$, $p_3 = k^{\mathrm{coh}}$, $p_4 = k^{\mathrm{alg}}$). -/
def inertialTK2020Drift (v₀ : ℝ) (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) : ℝ :=
  inertialDrift (socTK2020 v₀) X Y p i

/-- Diffusion of the Inertial-TK2020 model ($d_p = 5$, $p_0 = \sigma_\omega$). -/
def inertialTK2020Diffusion (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) : ℝ :=
  inertialDiffusion (d_soc := 3) X Y p i

/-- Unfolding lemma for `overdampedNullDrift`. -/
@[simp, grind =] lemma overdampedNullDrift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 1)) (i : Fin N) :
    overdampedNullDrift X Y p i = 0 := rfl

/-- Unfolding lemma for `overdampedNullDiffusion`. -/
@[simp, grind =] lemma overdampedNullDiffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 1)) (i : Fin N) :
    overdampedNullDiffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `overdampedKVDrift`. -/
@[simp, grind =] lemma overdampedKVDrift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    overdampedKVDrift X Y p i =
      ((voronoiNeighbors (unpackPos Y) i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors (unpackPos Y) i, p 1 * Real.sin (X j - X i) := rfl

/-- Unfolding lemma for `overdampedKVDiffusion`. -/
@[simp, grind =] lemma overdampedKVDiffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    overdampedKVDiffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `overdampedG2012Drift`. -/
@[simp, grind =] lemma overdampedG2012Drift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    overdampedG2012Drift X Y p i =
      ((voronoiNeighbors (unpackPos Y) i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors (unpackPos Y) i,
          (p 1 * Real.sin (X j - X i) +
            p 2 * (‖unpackPos Y j - unpackPos Y i‖ *
              Real.sin (bearingAngle (unpackPos Y j - unpackPos Y i) (X i)))) := rfl

/-- Unfolding lemma for `overdampedG2012Diffusion`. -/
@[simp, grind =] lemma overdampedG2012Diffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    overdampedG2012Diffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `overdampedKR2021Drift`. -/
@[simp, grind =] lemma overdampedKR2021Drift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) :
    overdampedKR2021Drift X Y p i =
      ((voronoiNeighbors (unpackPos Y) i).card : ℝ)⁻¹ *
        ∑ j ∈ voronoiNeighbors (unpackPos Y) i,
          (p 1 * Real.sin (X j - X i) +
            p 2 * Real.tanh (p 3 * (‖unpackPos Y j - unpackPos Y i‖ - p 4)) *
              Real.sin (bearingAngle (unpackPos Y j - unpackPos Y i) (X i))) := rfl

/-- Unfolding lemma for `overdampedKR2021Diffusion`. -/
@[simp, grind =] lemma overdampedKR2021Diffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) :
    overdampedKR2021Diffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `overdampedTK2020Drift`. -/
@[simp, grind =] lemma overdampedTK2020Drift_apply (v₀ : ℝ) (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    overdampedTK2020Drift v₀ X Y p i =
      inner ℝ
        (-(((voronoiNeighbors (unpackPos Y) i).card : ℝ)⁻¹ •
            ∑ j ∈ voronoiNeighbors (unpackPos Y) i,
              p 1 • unitVec (unpackPos Y j - unpackPos Y i)) +
          p 2 • unitVec (neighborMeanPos (unpackPos Y) i - unpackPos Y i) +
          p 3 • unitVec (neighborMeanVel v₀ (unpackPos Y) (WithLp.ofLp X) i -
            velocityVec v₀ (X i)))
        (perpUnitVec (X i)) := rfl

/-- Unfolding lemma for `overdampedTK2020Diffusion`. -/
@[simp, grind =] lemma overdampedTK2020Diffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    overdampedTK2020Diffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `inertialNullDrift`. -/
@[simp, grind =] lemma inertialNullDrift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    inertialNullDrift X Y p i = -(X i / p 1) := by simp [inertialNullDrift, inertialDrift_def]

/-- Unfolding lemma for `inertialNullDiffusion`. -/
@[simp, grind =] lemma inertialNullDiffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    inertialNullDiffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `inertialKVDrift`. -/
@[simp, grind =] lemma inertialKVDrift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    inertialKVDrift X Y p i =
      -((X i - ((voronoiNeighbors (unpackInertialPos Y) i).card : ℝ)⁻¹ *
          ∑ j ∈ voronoiNeighbors (unpackInertialPos Y) i,
            p 2 * Real.sin (unpackInertialTheta Y j - unpackInertialTheta Y i)) / p 1) := rfl

/-- Unfolding lemma for `inertialKVDiffusion`. -/
@[simp, grind =] lemma inertialKVDiffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    inertialKVDiffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `inertialG2012Drift`. -/
@[simp, grind =] lemma inertialG2012Drift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    inertialG2012Drift X Y p i =
      -((X i - ((voronoiNeighbors (unpackInertialPos Y) i).card : ℝ)⁻¹ *
          ∑ j ∈ voronoiNeighbors (unpackInertialPos Y) i,
            (p 2 * Real.sin (unpackInertialTheta Y j - unpackInertialTheta Y i) +
              p 3 * (‖unpackInertialPos Y j - unpackInertialPos Y i‖ *
                Real.sin (bearingAngle (unpackInertialPos Y j - unpackInertialPos Y i)
                  (unpackInertialTheta Y i))))) / p 1) := rfl

/-- Unfolding lemma for `inertialG2012Diffusion`. -/
@[simp, grind =] lemma inertialG2012Diffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    inertialG2012Diffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `inertialKR2021Drift`. -/
@[simp, grind =] lemma inertialKR2021Drift_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 6)) (i : Fin N) :
    inertialKR2021Drift X Y p i =
      -((X i - ((voronoiNeighbors (unpackInertialPos Y) i).card : ℝ)⁻¹ *
          ∑ j ∈ voronoiNeighbors (unpackInertialPos Y) i,
            (p 2 * Real.sin (unpackInertialTheta Y j - unpackInertialTheta Y i) +
              p 3 * Real.tanh (p 4 * (‖unpackInertialPos Y j - unpackInertialPos Y i‖ - p 5)) *
                Real.sin (bearingAngle (unpackInertialPos Y j - unpackInertialPos Y i)
                  (unpackInertialTheta Y i)))) / p 1) := rfl

/-- Unfolding lemma for `inertialKR2021Diffusion`. -/
@[simp, grind =] lemma inertialKR2021Diffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 6)) (i : Fin N) :
    inertialKR2021Diffusion X Y p i = p 0 := rfl

/-- Unfolding lemma for `inertialTK2020Drift`. -/
@[simp, grind =] lemma inertialTK2020Drift_apply (v₀ : ℝ) (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) :
    inertialTK2020Drift v₀ X Y p i =
      -((X i - inner ℝ
          (-(((voronoiNeighbors (unpackInertialPos Y) i).card : ℝ)⁻¹ •
              ∑ j ∈ voronoiNeighbors (unpackInertialPos Y) i,
                p 2 • unitVec (unpackInertialPos Y j - unpackInertialPos Y i)) +
            p 3 • unitVec (neighborMeanPos (unpackInertialPos Y) i - unpackInertialPos Y i) +
            p 4 • unitVec (neighborMeanVel v₀ (unpackInertialPos Y) (unpackInertialTheta Y) i -
              velocityVec v₀ (unpackInertialTheta Y i)))
          (perpUnitVec (unpackInertialTheta Y i))) / p 1) := rfl

/-- Unfolding lemma for `inertialTK2020Diffusion`. -/
@[simp, grind =] lemma inertialTK2020Diffusion_apply (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 5)) (i : Fin N) :
    inertialTK2020Diffusion X Y p i = p 0 := rfl

/-! ### Parameter Domain, $C^2$ Regularity, and Diffusion Positivity -/

/-- Open positive orthant $\mathbb{R}_{>0}^{d_p} = \{\boldsymbol{p} \in \mathbb{R}^{d_p} :
\forall k,\; 0 < p_k\}$ serving as the admissible parameter space for all flocking models. -/
def positiveOrthantFlocking (d_p : ℕ) : Set (EuclideanSpace ℝ (Fin d_p)) := {p | ∀ k, 0 < p k}

/-- Definitional equality for `positiveOrthantFlocking`. -/
lemma positiveOrthantFlocking_def (d_p : ℕ) :
    positiveOrthantFlocking d_p = {p | ∀ k, 0 < p k} := rfl

/-- Membership characterization for `positiveOrthantFlocking`. -/
@[simp, grind =] lemma mem_positiveOrthantFlocking_iff {d_p : ℕ}
    {p : EuclideanSpace ℝ (Fin d_p)} :
    p ∈ positiveOrthantFlocking d_p ↔ ∀ k, 0 < p k := Iff.rfl

private def coordLinearMap {m : ℕ} (idx : Fin m) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ where
  toFun p := p idx
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma contDiff_coord {m : ℕ} (idx : Fin m) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin m) ↦ p idx) :=
  (coordLinearMap idx).toContinuousLinearMap.contDiff

private def tailParamsLinearMap (k d_soc : ℕ) :
    EuclideanSpace ℝ (Fin (k + d_soc)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_soc) where
  toFun p := tailParams k p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma contDiff_tailParams (k d_soc : ℕ) :
    ContDiff ℝ 2 (tailParams k : EuclideanSpace ℝ (Fin (k + d_soc)) →
      EuclideanSpace ℝ (Fin d_soc)) :=
  (tailParamsLinearMap k d_soc).toContinuousLinearMap.contDiff

/-- `positiveOrthantFlocking d_p` is an open subset of $\mathbb{R}^{d_p}$. -/
theorem isOpen_positiveOrthantFlocking (d_p : ℕ) : IsOpen (positiveOrthantFlocking d_p) := by
  have heq : positiveOrthantFlocking d_p =
      ⋂ k : Fin d_p, (fun p : EuclideanSpace ℝ (Fin d_p) ↦ p k) ⁻¹' Set.Ioi 0 := by
    ext p; simp [positiveOrthantFlocking_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage (contDiff_coord k).continuous

private lemma contDiff_tanh : ContDiff ℝ 2 Real.tanh := by
  have heq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]; exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'

private lemma contDiff_socNull (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 0) ↦ socNull x θ p i) := contDiff_const

private lemma contDiff_socKV (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) ↦ socKV x θ p i) := by
  simp only [socKV_def]
  exact contDiff_const.mul (ContDiff.sum fun j _ ↦ (contDiff_coord 0).mul contDiff_const)

private lemma contDiff_socG2012 (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ socG2012 x θ p i) := by
  simp only [socG2012_def]
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  exact ((contDiff_coord 0).mul contDiff_const).add ((contDiff_coord 1).mul contDiff_const)

private lemma contDiff_socKR2021 (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) ↦ socKR2021 x θ p i) := by
  simp only [socKR2021_def]
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  have harg : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) ↦ p 2 * (‖x j - x i‖ - p 3)) :=
    (contDiff_coord 2).mul (contDiff_const.sub (contDiff_coord 3))
  exact ((contDiff_coord 0).mul contDiff_const).add
    (((contDiff_coord 1).mul (contDiff_tanh.comp harg)).mul contDiff_const)

private lemma contDiff_socTK2020 (v₀ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) ↦ socTK2020 v₀ x θ p i) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ socTK2020 v₀ x θ p i) =
      fun p ↦
        p 0 * -(((voronoiNeighbors x i).card : ℝ)⁻¹ *
          ∑ j ∈ voronoiNeighbors x i, inner ℝ (unitVec (x j - x i)) (perpUnitVec (θ i))) +
        p 1 * inner ℝ (unitVec (neighborMeanPos x i - x i)) (perpUnitVec (θ i)) +
        p 2 * inner ℝ (unitVec (neighborMeanVel v₀ x θ i - velocityVec v₀ (θ i)))
          (perpUnitVec (θ i)) := by
    ext p
    simp only [socTK2020_def, inner_add_left, inner_neg_left, real_inner_smul_left,
      sum_inner, ← Finset.mul_sum]
    ring
  rw [heq]
  exact (((contDiff_coord 0).mul contDiff_const).add ((contDiff_coord 1).mul contDiff_const)).add
    ((contDiff_coord 2).mul contDiff_const)

private lemma contDiffOn_overdampedDrift {d_soc : ℕ}
    {ω_soc : (Fin N → EuclideanSpace ℝ (Fin 2)) → (Fin N → ℝ) →
      EuclideanSpace ℝ (Fin d_soc) → Fin N → ℝ}
    (hω : ∀ x θ i, ContDiff ℝ 2 (fun p_soc ↦ ω_soc x θ p_soc i))
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedDrift ω_soc X Y p i)
      (positiveOrthantFlocking (1 + d_soc)) :=
  ((hω (unpackPos Y) (WithLp.ofLp X) i).comp (contDiff_tailParams 1 d_soc)).contDiffOn

private lemma contDiffOn_overdampedDiffusion (d_soc : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (1 + d_soc)) ↦ overdampedDiffusion X Y p i)
      (positiveOrthantFlocking (1 + d_soc)) :=
  (contDiff_coord ⟨0, by omega⟩).contDiffOn

private lemma overdampedDiffusion_pos (d_soc : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (2 * N)))
    {p : EuclideanSpace ℝ (Fin (1 + d_soc))} (hp : p ∈ positiveOrthantFlocking (1 + d_soc))
    (i : Fin N) : 0 < overdampedDiffusion X Y p i := hp ⟨0, by omega⟩

private lemma contDiffOn_inertialDrift {d_soc : ℕ}
    {ω_soc : (Fin N → EuclideanSpace ℝ (Fin 2)) → (Fin N → ℝ) →
      EuclideanSpace ℝ (Fin d_soc) → Fin N → ℝ}
    (hω : ∀ x θ i, ContDiff ℝ 2 (fun p_soc ↦ ω_soc x θ p_soc i))
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialDrift ω_soc X Y p i)
      (positiveOrthantFlocking (2 + d_soc)) := by
  have hnum : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (2 + d_soc)) ↦
        X i - ω_soc (unpackInertialPos Y) (unpackInertialTheta Y) (tailParams 2 p) i)
      (positiveOrthantFlocking (2 + d_soc)) :=
    (contDiff_const.sub ((hω (unpackInertialPos Y) (unpackInertialTheta Y) i).comp
      (contDiff_tailParams 2 d_soc))).contDiffOn
  have hden : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (2 + d_soc)) ↦ p ⟨1, by omega⟩)
      (positiveOrthantFlocking (2 + d_soc)) :=
    (contDiff_coord ⟨1, by omega⟩).contDiffOn
  exact (hnum.div hden fun p hp ↦ (hp ⟨1, by omega⟩).ne').neg

private lemma contDiffOn_inertialDiffusion (d_soc : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (2 + d_soc)) ↦ inertialDiffusion X Y p i)
      (positiveOrthantFlocking (2 + d_soc)) :=
  (contDiff_coord ⟨0, by omega⟩).contDiffOn

private lemma inertialDiffusion_pos (d_soc : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) (Y : EuclideanSpace ℝ (Fin (3 * N)))
    {p : EuclideanSpace ℝ (Fin (2 + d_soc))} (hp : p ∈ positiveOrthantFlocking (2 + d_soc))
    (i : Fin N) : 0 < inertialDiffusion X Y p i := hp ⟨0, by omega⟩

/-- $C^2$ parameter regularity of `overdampedNullDrift` on `positiveOrthantFlocking 1`. -/
theorem contDiffOn_overdampedNullDrift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedNullDrift X Y p i) (positiveOrthantFlocking 1) :=
  contDiffOn_overdampedDrift contDiff_socNull X Y i

/-- $C^2$ parameter regularity of `overdampedNullDiffusion` on `positiveOrthantFlocking 1`. -/
theorem contDiffOn_overdampedNullDiffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedNullDiffusion X Y p i) (positiveOrthantFlocking 1) :=
  contDiffOn_overdampedDiffusion 0 X Y i

/-- Strict positivity of `overdampedNullDiffusion` on `positiveOrthantFlocking 1`. -/
theorem overdampedNullDiffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) {p : EuclideanSpace ℝ (Fin 1)}
    (hp : p ∈ positiveOrthantFlocking 1) (i : Fin N) : 0 < overdampedNullDiffusion X Y p i :=
  overdampedDiffusion_pos 0 X Y hp i

/-- $C^2$ parameter regularity of `overdampedKVDrift` on `positiveOrthantFlocking 2`. -/
theorem contDiffOn_overdampedKVDrift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedKVDrift X Y p i) (positiveOrthantFlocking 2) :=
  contDiffOn_overdampedDrift contDiff_socKV X Y i

/-- $C^2$ parameter regularity of `overdampedKVDiffusion` on `positiveOrthantFlocking 2`. -/
theorem contDiffOn_overdampedKVDiffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedKVDiffusion X Y p i) (positiveOrthantFlocking 2) :=
  contDiffOn_overdampedDiffusion 1 X Y i

/-- Strict positivity of `overdampedKVDiffusion` on `positiveOrthantFlocking 2`. -/
theorem overdampedKVDiffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ positiveOrthantFlocking 2) (i : Fin N) : 0 < overdampedKVDiffusion X Y p i :=
  overdampedDiffusion_pos 1 X Y hp i

/-- $C^2$ parameter regularity of `overdampedG2012Drift` on `positiveOrthantFlocking 3`. -/
theorem contDiffOn_overdampedG2012Drift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedG2012Drift X Y p i) (positiveOrthantFlocking 3) :=
  contDiffOn_overdampedDrift contDiff_socG2012 X Y i

/-- $C^2$ parameter regularity of `overdampedG2012Diffusion` on `positiveOrthantFlocking 3`. -/
theorem contDiffOn_overdampedG2012Diffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedG2012Diffusion X Y p i) (positiveOrthantFlocking 3) :=
  contDiffOn_overdampedDiffusion 2 X Y i

/-- Strict positivity of `overdampedG2012Diffusion` on `positiveOrthantFlocking 3`. -/
theorem overdampedG2012Diffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ positiveOrthantFlocking 3) (i : Fin N) : 0 < overdampedG2012Diffusion X Y p i :=
  overdampedDiffusion_pos 2 X Y hp i

/-- $C^2$ parameter regularity of `overdampedKR2021Drift` on `positiveOrthantFlocking 5`. -/
theorem contDiffOn_overdampedKR2021Drift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedKR2021Drift X Y p i) (positiveOrthantFlocking 5) :=
  contDiffOn_overdampedDrift contDiff_socKR2021 X Y i

/-- $C^2$ parameter regularity of `overdampedKR2021Diffusion` on `positiveOrthantFlocking 5`. -/
theorem contDiffOn_overdampedKR2021Diffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedKR2021Diffusion X Y p i) (positiveOrthantFlocking 5) :=
  contDiffOn_overdampedDiffusion 4 X Y i

/-- Strict positivity of `overdampedKR2021Diffusion` on `positiveOrthantFlocking 5`. -/
theorem overdampedKR2021Diffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ positiveOrthantFlocking 5) (i : Fin N) : 0 < overdampedKR2021Diffusion X Y p i :=
  overdampedDiffusion_pos 4 X Y hp i

/-- $C^2$ parameter regularity of `overdampedTK2020Drift` on `positiveOrthantFlocking 4`. -/
theorem contDiffOn_overdampedTK2020Drift (v₀ : ℝ) (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedTK2020Drift v₀ X Y p i) (positiveOrthantFlocking 4) :=
  contDiffOn_overdampedDrift (contDiff_socTK2020 v₀) X Y i

/-- $C^2$ parameter regularity of `overdampedTK2020Diffusion` on `positiveOrthantFlocking 4`. -/
theorem contDiffOn_overdampedTK2020Diffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ overdampedTK2020Diffusion X Y p i) (positiveOrthantFlocking 4) :=
  contDiffOn_overdampedDiffusion 3 X Y i

/-- Strict positivity of `overdampedTK2020Diffusion` on `positiveOrthantFlocking 4`. -/
theorem overdampedTK2020Diffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (2 * N))) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ positiveOrthantFlocking 4) (i : Fin N) : 0 < overdampedTK2020Diffusion X Y p i :=
  overdampedDiffusion_pos 3 X Y hp i

/-- $C^2$ parameter regularity of `inertialNullDrift` on `positiveOrthantFlocking 2`. -/
theorem contDiffOn_inertialNullDrift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialNullDrift X Y p i) (positiveOrthantFlocking 2) :=
  contDiffOn_inertialDrift contDiff_socNull X Y i

/-- $C^2$ parameter regularity of `inertialNullDiffusion` on `positiveOrthantFlocking 2`. -/
theorem contDiffOn_inertialNullDiffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialNullDiffusion X Y p i) (positiveOrthantFlocking 2) :=
  contDiffOn_inertialDiffusion 0 X Y i

/-- Strict positivity of `inertialNullDiffusion` on `positiveOrthantFlocking 2`. -/
theorem inertialNullDiffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ positiveOrthantFlocking 2) (i : Fin N) : 0 < inertialNullDiffusion X Y p i :=
  inertialDiffusion_pos 0 X Y hp i

/-- $C^2$ parameter regularity of `inertialKVDrift` on `positiveOrthantFlocking 3`. -/
theorem contDiffOn_inertialKVDrift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialKVDrift X Y p i) (positiveOrthantFlocking 3) :=
  contDiffOn_inertialDrift contDiff_socKV X Y i

/-- $C^2$ parameter regularity of `inertialKVDiffusion` on `positiveOrthantFlocking 3`. -/
theorem contDiffOn_inertialKVDiffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialKVDiffusion X Y p i) (positiveOrthantFlocking 3) :=
  contDiffOn_inertialDiffusion 1 X Y i

/-- Strict positivity of `inertialKVDiffusion` on `positiveOrthantFlocking 3`. -/
theorem inertialKVDiffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ positiveOrthantFlocking 3) (i : Fin N) : 0 < inertialKVDiffusion X Y p i :=
  inertialDiffusion_pos 1 X Y hp i

/-- $C^2$ parameter regularity of `inertialG2012Drift` on `positiveOrthantFlocking 4`. -/
theorem contDiffOn_inertialG2012Drift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialG2012Drift X Y p i) (positiveOrthantFlocking 4) :=
  contDiffOn_inertialDrift contDiff_socG2012 X Y i

/-- $C^2$ parameter regularity of `inertialG2012Diffusion` on `positiveOrthantFlocking 4`. -/
theorem contDiffOn_inertialG2012Diffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialG2012Diffusion X Y p i) (positiveOrthantFlocking 4) :=
  contDiffOn_inertialDiffusion 2 X Y i

/-- Strict positivity of `inertialG2012Diffusion` on `positiveOrthantFlocking 4`. -/
theorem inertialG2012Diffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ positiveOrthantFlocking 4) (i : Fin N) : 0 < inertialG2012Diffusion X Y p i :=
  inertialDiffusion_pos 2 X Y hp i

/-- $C^2$ parameter regularity of `inertialKR2021Drift` on `positiveOrthantFlocking 6`. -/
theorem contDiffOn_inertialKR2021Drift (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialKR2021Drift X Y p i) (positiveOrthantFlocking 6) :=
  contDiffOn_inertialDrift contDiff_socKR2021 X Y i

/-- $C^2$ parameter regularity of `inertialKR2021Diffusion` on `positiveOrthantFlocking 6`. -/
theorem contDiffOn_inertialKR2021Diffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialKR2021Diffusion X Y p i) (positiveOrthantFlocking 6) :=
  contDiffOn_inertialDiffusion 4 X Y i

/-- Strict positivity of `inertialKR2021Diffusion` on `positiveOrthantFlocking 6`. -/
theorem inertialKR2021Diffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) {p : EuclideanSpace ℝ (Fin 6)}
    (hp : p ∈ positiveOrthantFlocking 6) (i : Fin N) : 0 < inertialKR2021Diffusion X Y p i :=
  inertialDiffusion_pos 4 X Y hp i

/-- $C^2$ parameter regularity of `inertialTK2020Drift` on `positiveOrthantFlocking 5`. -/
theorem contDiffOn_inertialTK2020Drift (v₀ : ℝ) (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialTK2020Drift v₀ X Y p i) (positiveOrthantFlocking 5) :=
  contDiffOn_inertialDrift (contDiff_socTK2020 v₀) X Y i

/-- $C^2$ parameter regularity of `inertialTK2020Diffusion` on `positiveOrthantFlocking 5`. -/
theorem contDiffOn_inertialTK2020Diffusion (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ inertialTK2020Diffusion X Y p i) (positiveOrthantFlocking 5) :=
  contDiffOn_inertialDiffusion 3 X Y i

/-- Strict positivity of `inertialTK2020Diffusion` on `positiveOrthantFlocking 5`. -/
theorem inertialTK2020Diffusion_pos (X : EuclideanSpace ℝ (Fin N))
    (Y : EuclideanSpace ℝ (Fin (3 * N))) {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ positiveOrthantFlocking 5) (i : Fin N) : 0 < inertialTK2020Diffusion X Y p i :=
  inertialDiffusion_pos 3 X Y hp i

end FlockingModels

/-! ### Experimental Configuration and Ground-Truth Parameters -/

/-- Euler--Maruyama integration and QMLE sampling time step $\Delta t = 1/24\,\mathrm{s}$
(corresponding to a $24\,\mathrm{Hz}$ frame rate). -/
def dtExperiment : ℝ := 1 / 24

/-- Number of retained time steps $T = 7200$ ($5\,\mathrm{min}$ at $24\,\mathrm{Hz}$). -/
def stepsExperiment : ℕ := 7200

/-- Number of discarded burn-in steps $T_{\mathrm{burn}} = 2880$ ($2\,\mathrm{min}$ at
$24\,\mathrm{Hz}$). -/
def burnInStepsExperiment : ℕ := 2880

/-- Number of independent synthetic trajectories generated per model variant. -/
def trajectoriesExperiment : ℕ := 50

/-- Positivity of `dtExperiment`. -/
lemma dtExperiment_pos : 0 < dtExperiment := by rw [dtExperiment]; norm_num

/-- Positivity of `stepsExperiment`. -/
lemma stepsExperiment_pos : 0 < stepsExperiment := by decide

/-- Ground-truth parameter vector $(\sigma_\theta) = (0.5)$ for the Overdamped-Null model. -/
def overdampedNullParams : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0.5]

/-- Ground-truth parameter vector $(\sigma_\theta, k^{\mathrm{alg}}) = (0.5, 2.0)$ for the
Overdamped-KV model. -/
def overdampedKVParams : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 2.0]

/-- Ground-truth parameter vector $(\sigma_\theta, k^{\mathrm{alg}}, \tilde{k}^{\mathrm{pos}}) =
(0.5, 1.0, 1.0)$ for the Overdamped-G2012 model. -/
def overdampedG2012Params : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.5, 1.0, 1.0]

/-- Ground-truth parameter vector $(\sigma_\theta, k^{\mathrm{alg}}, \hat{k}^{\mathrm{pos}}, m,
d^{\mathrm{eq}}) = (0.5, 1.0, 1.0, 1.0, 0.02)$ for the Overdamped-KR2021 model. -/
def overdampedKR2021Params : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0.5, 1.0, 1.0, 1.0, 0.02]

/-- Ground-truth parameter vector $(\sigma_\theta, k^{\mathrm{sep}}, k^{\mathrm{coh}},
k^{\mathrm{alg}}) = (0.5, 0.4, 0.5, 0.2)$ for the Overdamped-TK2020 model. -/
def overdampedTK2020Params : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0.5, 0.4, 0.5, 0.2]

/-- Ground-truth parameter vector $(\sigma_\omega, \tau) = (0.5, 0.1)$ for the Inertial-Null
model. -/
def inertialNullParams : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 0.1]

/-- Ground-truth parameter vector $(\sigma_\omega, \tau, k^{\mathrm{alg}}) = (0.5, 0.1, 2.0)$ for
the Inertial-KV model. -/
def inertialKVParams : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.5, 0.1, 2.0]

/-- Ground-truth parameter vector $(\sigma_\omega, \tau, k^{\mathrm{alg}},
\tilde{k}^{\mathrm{pos}}) = (0.5, 0.1, 1.0, 1.0)$ for the Inertial-G2012 model. -/
def inertialG2012Params : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0.5, 0.1, 1.0, 1.0]

/-- Ground-truth parameter vector $(\sigma_\omega, \tau, k^{\mathrm{alg}},
\hat{k}^{\mathrm{pos}}, m, d^{\mathrm{eq}}) = (0.5, 0.1, 1.0, 1.0, 1.0, 0.02)$ for the
Inertial-KR2021 model. -/
def inertialKR2021Params : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0.5, 0.1, 1.0, 1.0, 1.0, 0.02]

/-- Ground-truth parameter vector $(\sigma_\omega, \tau, k^{\mathrm{sep}}, k^{\mathrm{coh}},
k^{\mathrm{alg}}) = (0.5, 0.1, 0.4, 0.5, 0.2)$ for the Inertial-TK2020 model. -/
def inertialTK2020Params : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0.5, 0.1, 0.4, 0.5, 0.2]

/-- All coordinates of `overdampedNullParams` are strictly positive. -/
theorem overdampedNullParams_mem_positiveOrthantFlocking :
    overdampedNullParams ∈ positiveOrthantFlocking 1 := by
  intro k; fin_cases k; norm_num [overdampedNullParams]

/-- All coordinates of `overdampedKVParams` are strictly positive. -/
theorem overdampedKVParams_mem_positiveOrthantFlocking :
    overdampedKVParams ∈ positiveOrthantFlocking 2 := by
  intro k; fin_cases k <;> norm_num [overdampedKVParams]

/-- All coordinates of `overdampedG2012Params` are strictly positive. -/
theorem overdampedG2012Params_mem_positiveOrthantFlocking :
    overdampedG2012Params ∈ positiveOrthantFlocking 3 := by
  intro k; fin_cases k <;> norm_num [overdampedG2012Params]

/-- All coordinates of `overdampedKR2021Params` are strictly positive. -/
theorem overdampedKR2021Params_mem_positiveOrthantFlocking :
    overdampedKR2021Params ∈ positiveOrthantFlocking 5 := by
  intro k; fin_cases k <;> norm_num [overdampedKR2021Params]

/-- All coordinates of `overdampedTK2020Params` are strictly positive. -/
theorem overdampedTK2020Params_mem_positiveOrthantFlocking :
    overdampedTK2020Params ∈ positiveOrthantFlocking 4 := by
  intro k; fin_cases k <;> norm_num [overdampedTK2020Params]

/-- All coordinates of `inertialNullParams` are strictly positive. -/
theorem inertialNullParams_mem_positiveOrthantFlocking :
    inertialNullParams ∈ positiveOrthantFlocking 2 := by
  intro k; fin_cases k <;> norm_num [inertialNullParams]

/-- All coordinates of `inertialKVParams` are strictly positive. -/
theorem inertialKVParams_mem_positiveOrthantFlocking :
    inertialKVParams ∈ positiveOrthantFlocking 3 := by
  intro k; fin_cases k <;> norm_num [inertialKVParams]

/-- All coordinates of `inertialG2012Params` are strictly positive. -/
theorem inertialG2012Params_mem_positiveOrthantFlocking :
    inertialG2012Params ∈ positiveOrthantFlocking 4 := by
  intro k; fin_cases k <;> norm_num [inertialG2012Params]

/-- All coordinates of `inertialKR2021Params` are strictly positive. -/
theorem inertialKR2021Params_mem_positiveOrthantFlocking :
    inertialKR2021Params ∈ positiveOrthantFlocking 6 := by
  intro k; fin_cases k <;> norm_num [inertialKR2021Params]

/-- All coordinates of `inertialTK2020Params` are strictly positive. -/
theorem inertialTK2020Params_mem_positiveOrthantFlocking :
    inertialTK2020Params ∈ positiveOrthantFlocking 5 := by
  intro k; fin_cases k <;> norm_num [inertialTK2020Params]

end

end Papers.arxiv_2610_38615

end
