module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.InterpolationError
public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.ErrorIndicator
public import Papers.arxiv_2601_11308.PoissonProblem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Space-Time FD Reconstruction and A-Priori Convergence for the 2D Wave Equation

Formalizes the space-time acoustic wave initial-boundary value problem, finite-difference grid and
coarse cuboid `Q_r` Lagrange reconstruction, and non-natural space-time `H^1` a-priori convergence
estimate from `arXiv:2601.11308` (§3.2 `L244-302`):

## Source correspondence

1. **Space-time cylinder and 2D wave IBVP** (`ex_article.tex` §3.2, `eq:Wave_1D:problem`,
   `L244-258`): `waveSpaceTimeDomain T = (0, 1)^2 × (0, T)` (`d = 3`), wave operator
   `waveOperator = ∂_t^2 - Δ_x`, initial-boundary value problem predicate `IsWaveSolution`, and
   exact analytical standing-wave solution `waveStandingSol` (`sin(π x₁) sin(π x₂) cos(√2 π t)`).
2. **Space-time FD grid, coarse cuboid mesh, and `Q_r` reconstruction** (`ex_article.tex` §3.2,
   `eq:Wave:FDM_estimate`, `L258-276`): spatial/temporal steps `waveSpatialStep`, `waveTimeStep`,
   grid nodes `waveGridPoint`, cuboid elements `waveMeshCell` (`Q_{ij}^n`), meshsize
   `waveMeshSize = max (r / (N_x + 1)) (r T / (N_t + 1))`, CFL aspect-ratio equivalence
   `hasBoundedAspectRatio_waveMesh_iff`, and degree-`r` Lagrange interpolant `waveFDInterpFun` /
   `waveFDInterp`.
3. **Non-natural space-time energy norm and convergence bounds** (`ex_article.tex` §3.2,
   Proposition `thm:convergence_bounds_wave`, `eq:a_priori_wave`, `L277-302`):
   `waveNonNaturalNorm`, exact spatial/temporal decomposition
   `waveNonNaturalNorm_sq_eq_spatial_add_temporal`, Ciarlet interpolation bound
   `exists_wave_exactInterp_h1_bound`, nodal perturbation bound `exists_wave_nodalPerturb_h1_bound`,
   and combined `O(h^r)` convergence `wave_convergence_bounds` / `wave_convergence_bounds_of_cfl`.

## Formalization Notes

Proposition `thm:convergence_bounds_wave` explicitly requires bounded space-time mesh aspect ratio
(such as CFL-coupled refinement) and full-grid nodal accuracy `0 ≤ i, j ≤ N_x + 1`,
`0 ≤ n ≤ N_t + 1` (see `Errata.lean` and `README.md#formalization-notes`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal BigOperators ContDiff RealInnerProductSpace

namespace Papers.arxiv_2601_11308

/-! ### 1. Space-Time Domain, 2D Wave IBVP, and Standing-Wave Solution -/

/-- Space-time open cylinder `Ω = (0, 1)^2 × (0, T) ⊆ ℝ^3` (`d = 3`). -/
abbrev waveSpaceTimeDomain (T : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  FiniteElement.openBox (0 : Fin 3 → ℝ) ![1, 1, T]

theorem waveSpaceTimeDomain_def (T : ℝ) :
    waveSpaceTimeDomain T = FiniteElement.openBox (0 : Fin 3 → ℝ) ![1, 1, T] := by rfl

/-- Spatial coordinate projection `(x₁, x₂, t) ↦ (x₁, x₂)` as a continuous linear map
`ℝ^3 →L[ℝ] ℝ^2`. -/
def waveSpatialProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

@[simp]
theorem waveSpatialProj_zero (z : EuclideanSpace ℝ (Fin 3)) :
    waveSpatialProj z 0 = z 0 := by rfl

@[simp]
theorem waveSpatialProj_one (z : EuclideanSpace ℝ (Fin 3)) :
    waveSpatialProj z 1 = z 1 := by rfl

theorem norm_waveSpatialProj_sq (z : EuclideanSpace ℝ (Fin 3)) :
    ‖waveSpatialProj z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_fin3_sq_eq_spatial_add_temporal (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ^ 2 = ‖waveSpatialProj z‖ ^ 2 + ‖z 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)),
    norm_waveSpatialProj_sq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Space-time embedding `(x, t) ↦ (x₁, x₂, t) ∈ ℝ^3` for `x ∈ ℝ^2` and `t ∈ ℝ`. -/
def waveSpaceTimePoint (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, t]

@[simp]
theorem waveSpaceTimePoint_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveSpaceTimePoint x t 0 = x 0 := by rfl

@[simp]
theorem waveSpaceTimePoint_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveSpaceTimePoint x t 1 = x 1 := by rfl

@[simp]
theorem waveSpaceTimePoint_two (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveSpaceTimePoint x t 2 = t := by rfl

@[simp]
theorem waveSpatialProj_waveSpaceTimePoint (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveSpatialProj (waveSpaceTimePoint x t) = x := by
  ext k; fin_cases k <;> rfl

theorem mem_waveSpaceTimeDomain_iff {T : ℝ} {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ waveSpaceTimeDomain T ↔
      (0 < z 0 ∧ z 0 < 1) ∧ (0 < z 1 ∧ z 1 < 1) ∧ (0 < z 2 ∧ z 2 < T) := by
  rw [waveSpaceTimeDomain_def, FiniteElement.mem_openBox_iff]
  simp [Fin.forall_fin_succ, and_assoc]

theorem waveSpaceTimeDomain_side_lt {T : ℝ} (hT : 0 < T) :
    ∀ k : Fin 3, (0 : Fin 3 → ℝ) k < (![1, 1, T] : Fin 3 → ℝ) k := by
  intro k; fin_cases k <;> simp [hT]

theorem mem_closure_waveSpaceTimeDomain_iff {T : ℝ} (hT : 0 < T)
    {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ closure (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) ↔
      (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1) ∧ (0 ≤ z 2 ∧ z 2 ≤ T) := by
  rw [waveSpaceTimeDomain_def, FiniteElement.closure_openBox (waveSpaceTimeDomain_side_lt hT)]
  simp [Fin.forall_fin_succ, and_assoc]

theorem volume_waveSpaceTimeDomain {T : ℝ} (hT : 0 ≤ T) :
    volume (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) = ENNReal.ofReal T := by
  have hle : ∀ k : Fin 3, (0 : Fin 3 → ℝ) k ≤ (![1, 1, T] : Fin 3 → ℝ) k := by
    intro k; fin_cases k <;> simp [hT]
  rw [waveSpaceTimeDomain_def, FiniteElement.volume_openBox_of_le hle, Fin.prod_univ_three]
  simp

/-- Standard basis vector `e_k` in `EuclideanSpace ℝ (Fin 3)`. -/
def waveBasisVec3D (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Pi.single k (1 : ℝ))

@[simp]
theorem waveBasisVec3D_apply (k j : Fin 3) :
    waveBasisVec3D k j = Pi.single (M := fun _ : Fin 3 ↦ ℝ) k (1 : ℝ) j := by rfl

/-- Pointwise coordinate formula `(gradient w z) k = fderiv ℝ w z (waveBasisVec3D k)` on `ℝ^3`. -/
theorem gradient_fin3_apply (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    gradient w z k = fderiv ℝ w z (waveBasisVec3D k) := by
  have h1 : ⟪gradient w z, waveBasisVec3D k⟫ = fderiv ℝ w z (waveBasisVec3D k) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h2 : ⟪gradient w z, waveBasisVec3D k⟫ = gradient w z k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases k <;> simp [waveBasisVec3D]
  exact h2.symm.trans h1

/-- Classical temporal first derivative `∂_t u(z)` along coordinate `2` in `ℝ^3`. -/
def waveTimeDeriv (u : EuclideanSpace ℝ (Fin 3) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ u z (waveBasisVec3D 2)

@[simp]
theorem waveTimeDeriv_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    waveTimeDeriv u z = fderiv ℝ u z (waveBasisVec3D 2) := by rfl

/-- Classical temporal second derivative `∂_t^2 u(z)` along coordinate `2` in `ℝ^3`. -/
def waveTimeSecondDeriv (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec3D 2)) z (waveBasisVec3D 2)

@[simp]
theorem waveTimeSecondDeriv_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    waveTimeSecondDeriv u z =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec3D 2)) z (waveBasisVec3D 2) := by rfl

/-- Spatial Laplacian `Δ_x u(z) = ∂_{x₁}^2 u(z) + ∂_{x₂}^2 u(z)` on space-time functions. -/
def waveSpatialLaplacian (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec3D 0)) z (waveBasisVec3D 0) +
    fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec3D 1)) z (waveBasisVec3D 1)

@[simp]
theorem waveSpatialLaplacian_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    waveSpatialLaplacian u z =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec3D 0)) z (waveBasisVec3D 0) +
        fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec3D 1)) z (waveBasisVec3D 1) := by rfl

/-- Constant-speed acoustic wave d'Alembertian `(∂_t^2 - Δ_x) u(z)` on `ℝ^3`. -/
def waveOperator (u : EuclideanSpace ℝ (Fin 3) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  waveTimeSecondDeriv u z - waveSpatialLaplacian u z

@[simp]
theorem waveOperator_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    waveOperator u z = waveTimeSecondDeriv u z - waveSpatialLaplacian u z := by rfl

/-- Classical solution predicate for the two-dimensional homogeneous-Dirichlet acoustic wave
initial-boundary value problem on `Ω = (0, 1)^2 × (0, T)` (`T > 0`):
`∂_t^2 u - Δ_x u = 0` in `Ω`, `u = 0` on `∂((0, 1)^2) × [0, T]`, `u(·, 0) = f` on `(0, 1)^2`,
and `∂_t u(·, 0) = g` on `(0, 1)^2`, guarded by `C^0(closure Ω) ∩ C^2(Ω)` regularity and
differentiability on the initial slice `(0, 1)^2 × {0}`. -/
def IsWaveSolution (T : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T ∧
    ContinuousOn u (closure (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    ContDiffOn ℝ 2 u (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (∀ x ∈ unitSquare, DifferentiableAt ℝ u (waveSpaceTimePoint x 0)) ∧
    (∀ z ∈ waveSpaceTimeDomain T, waveOperator u z = 0) ∧
    (∀ x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ t ∈ Set.Icc (0 : ℝ) T, u (waveSpaceTimePoint x t) = 0) ∧
    (∀ x ∈ unitSquare, u (waveSpaceTimePoint x 0) = f x) ∧
    (∀ x ∈ unitSquare, waveTimeDeriv u (waveSpaceTimePoint x 0) = g x)

@[simp]
theorem isWaveSolution_iff {T : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsWaveSolution T u f g ↔
      0 < T ∧
        ContinuousOn u (closure (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        ContDiffOn ℝ 2 u (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) ∧
        (∀ x ∈ unitSquare, DifferentiableAt ℝ u (waveSpaceTimePoint x 0)) ∧
        (∀ z ∈ waveSpaceTimeDomain T, waveOperator u z = 0) ∧
        (∀ x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
          ∀ t ∈ Set.Icc (0 : ℝ) T, u (waveSpaceTimePoint x t) = 0) ∧
        (∀ x ∈ unitSquare, u (waveSpaceTimePoint x 0) = f x) ∧
        (∀ x ∈ unitSquare, waveTimeDeriv u (waveSpaceTimePoint x 0) = g x) := by rfl

/-- Exact standing-wave solution `u(x₁, x₂, t) = sin(π x₁) sin(π x₂) cos(√2 π t)` of the 2D wave
equation on `(0, 1)^2 × (0, T)`. -/
def waveStandingSol (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) * Real.cos (√2 * Real.pi * z 2)

@[simp]
theorem waveStandingSol_apply (z : EuclideanSpace ℝ (Fin 3)) :
    waveStandingSol z =
      Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) * Real.cos (√2 * Real.pi * z 2) := by
  rfl

/-- Initial displacement `f(x₁, x₂) = sin(π x₁) sin(π x₂)` for `waveStandingSol`. -/
def waveStandingInitPos (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

@[simp]
theorem waveStandingInitPos_apply (x : EuclideanSpace ℝ (Fin 2)) :
    waveStandingInitPos x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by rfl

theorem contDiff_waveStandingSol : ContDiff ℝ (⊤ : ℕ∞) waveStandingSol := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have heq : waveStandingSol =
      fun z ↦ Real.sin (Real.pi * p0 z) * Real.sin (Real.pi * p1 z) *
        Real.cos (√2 * Real.pi * p2 z) := by
    ext z; simp [waveStandingSol_apply, p0, p1, p2]
  rw [heq]; fun_prop

theorem hasFDerivAt_waveStandingSol (z : EuclideanSpace ℝ (Fin 3)) :
    let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun k ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
    HasFDerivAt waveStandingSol
      ((Real.pi * Real.cos (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
          Real.cos (√2 * Real.pi * z 2)) • p 0 +
       (Real.pi * Real.sin (Real.pi * z 0) * Real.cos (Real.pi * z 1) *
          Real.cos (√2 * Real.pi * z 2)) • p 1 +
       (-(√2 * Real.pi * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
          Real.sin (√2 * Real.pi * z 2))) • p 2) z := by
  intro p
  have hs0 : HasFDerivAt (fun y ↦ Real.sin (Real.pi * p 0 y))
      (Real.cos (Real.pi * p 0 z) • (Real.pi • p 0)) z :=
    ((p 0).hasFDerivAt.const_mul Real.pi).sin
  have hs1 : HasFDerivAt (fun y ↦ Real.sin (Real.pi * p 1 y))
      (Real.cos (Real.pi * p 1 z) • (Real.pi • p 1)) z :=
    ((p 1).hasFDerivAt.const_mul Real.pi).sin
  have hc2 : HasFDerivAt (fun y ↦ Real.cos (√2 * Real.pi * p 2 y))
      (-Real.sin (√2 * Real.pi * p 2 z) • ((√2 * Real.pi) • p 2)) z :=
    ((p 2).hasFDerivAt.const_mul (√2 * Real.pi)).cos
  have hprod := (hs0.mul hs1).mul hc2
  have heq : ((fun y ↦ Real.sin (Real.pi * p 0 y)) * (fun y ↦ Real.sin (Real.pi * p 1 y)) *
      (fun y ↦ Real.cos (√2 * Real.pi * p 2 y))) = waveStandingSol := by
    ext y; simp [waveStandingSol_apply, p]
  rw [heq] at hprod
  refine hprod.congr_fderiv ?_
  ext w; simp [p]; ring

theorem waveOperator_waveStandingSol (z : EuclideanSpace ℝ (Fin 3)) :
    waveOperator waveStandingSol z = 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun k ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
  have hd0 : (fun y ↦ fderiv ℝ waveStandingSol y (waveBasisVec3D 0)) =
      fun y ↦ Real.pi * Real.cos (Real.pi * p 0 y) * Real.sin (Real.pi * p 1 y) *
        Real.cos (√2 * Real.pi * p 2 y) := by
    ext y; rw [(hasFDerivAt_waveStandingSol y).fderiv]; simp [p, waveBasisVec3D]
  have hd1 : (fun y ↦ fderiv ℝ waveStandingSol y (waveBasisVec3D 1)) =
      fun y ↦ Real.pi * Real.sin (Real.pi * p 0 y) * Real.cos (Real.pi * p 1 y) *
        Real.cos (√2 * Real.pi * p 2 y) := by
    ext y; rw [(hasFDerivAt_waveStandingSol y).fderiv]; simp [p, waveBasisVec3D]
  have hd2 : (fun y ↦ fderiv ℝ waveStandingSol y (waveBasisVec3D 2)) =
      fun y ↦ -(√2 * Real.pi) * Real.sin (Real.pi * p 0 y) * Real.sin (Real.pi * p 1 y) *
        Real.sin (√2 * Real.pi * p 2 y) := by
    ext y; rw [(hasFDerivAt_waveStandingSol y).fderiv]; simp [p, waveBasisVec3D]
  have hs0 : HasFDerivAt (fun y ↦ Real.sin (Real.pi * p 0 y))
      (Real.cos (Real.pi * p 0 z) • (Real.pi • p 0)) z :=
    ((p 0).hasFDerivAt.const_mul Real.pi).sin
  have hc0 : HasFDerivAt (fun y ↦ Real.cos (Real.pi * p 0 y))
      (-Real.sin (Real.pi * p 0 z) • (Real.pi • p 0)) z :=
    ((p 0).hasFDerivAt.const_mul Real.pi).cos
  have hs1 : HasFDerivAt (fun y ↦ Real.sin (Real.pi * p 1 y))
      (Real.cos (Real.pi * p 1 z) • (Real.pi • p 1)) z :=
    ((p 1).hasFDerivAt.const_mul Real.pi).sin
  have hc1 : HasFDerivAt (fun y ↦ Real.cos (Real.pi * p 1 y))
      (-Real.sin (Real.pi * p 1 z) • (Real.pi • p 1)) z :=
    ((p 1).hasFDerivAt.const_mul Real.pi).cos
  have hs2 : HasFDerivAt (fun y ↦ Real.sin (√2 * Real.pi * p 2 y))
      (Real.cos (√2 * Real.pi * p 2 z) • ((√2 * Real.pi) • p 2)) z :=
    ((p 2).hasFDerivAt.const_mul (√2 * Real.pi)).sin
  have hc2 : HasFDerivAt (fun y ↦ Real.cos (√2 * Real.pi * p 2 y))
      (-Real.sin (√2 * Real.pi * p 2 z) • ((√2 * Real.pi) • p 2)) z :=
    ((p 2).hasFDerivAt.const_mul (√2 * Real.pi)).cos
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdd0 : fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol y (waveBasisVec3D 0)) z
      (waveBasisVec3D 0) = -(Real.pi ^ 2) * waveStandingSol z := by
    rw [hd0]
    have hf := (((hc0.const_mul Real.pi).mul hs1).mul hc2)
    have hfn : (fun y ↦ Real.pi * Real.cos (Real.pi * p 0 y) * Real.sin (Real.pi * p 1 y) *
        Real.cos (√2 * Real.pi * p 2 y)) =
      ((fun y ↦ Real.pi * Real.cos (Real.pi * p 0 y)) *
        (fun y ↦ Real.sin (Real.pi * p 1 y)) *
        (fun y ↦ Real.cos (√2 * Real.pi * p 2 y))) := rfl
    rw [hfn, hf.fderiv]; simp [p, waveBasisVec3D, waveStandingSol_apply]; ring
  have hdd1 : fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol y (waveBasisVec3D 1)) z
      (waveBasisVec3D 1) = -(Real.pi ^ 2) * waveStandingSol z := by
    rw [hd1]
    have hf := (((hs0.const_mul Real.pi).mul hc1).mul hc2)
    have hfn : (fun y ↦ Real.pi * Real.sin (Real.pi * p 0 y) * Real.cos (Real.pi * p 1 y) *
        Real.cos (√2 * Real.pi * p 2 y)) =
      ((fun y ↦ Real.pi * Real.sin (Real.pi * p 0 y)) *
        (fun y ↦ Real.cos (Real.pi * p 1 y)) *
        (fun y ↦ Real.cos (√2 * Real.pi * p 2 y))) := rfl
    rw [hfn, hf.fderiv]; simp [p, waveBasisVec3D, waveStandingSol_apply]; ring
  have hdd2 : fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol y (waveBasisVec3D 2)) z
      (waveBasisVec3D 2) = -(2 * Real.pi ^ 2) * waveStandingSol z := by
    rw [hd2]
    have hf := (((hs0.const_mul (-(√2 * Real.pi))).mul hs1).mul hs2)
    have hfn : (fun y ↦ -(√2 * Real.pi) * Real.sin (Real.pi * p 0 y) *
        Real.sin (Real.pi * p 1 y) * Real.sin (√2 * Real.pi * p 2 y)) =
      ((fun y ↦ -(√2 * Real.pi) * Real.sin (Real.pi * p 0 y)) *
        (fun y ↦ Real.sin (Real.pi * p 1 y)) *
        (fun y ↦ Real.sin (√2 * Real.pi * p 2 y))) := rfl
    rw [hfn, hf.fderiv]; simp [p, waveBasisVec3D, waveStandingSol_apply]
    linear_combination (Real.pi ^ 2 * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
      Real.cos (√2 * Real.pi * z 2)) * hsq2
  rw [waveOperator_apply, waveTimeSecondDeriv_apply, waveSpatialLaplacian_apply,
    hdd0, hdd1, hdd2]; ring

/-- `waveStandingSol` solves the homogeneous-Dirichlet 2D wave IBVP on `(0, 1)^2 × (0, T)` for
every `T > 0`, with initial displacement `waveStandingInitPos` and zero initial velocity. -/
theorem isWaveSolution_waveStandingSol {T : ℝ} (hT : 0 < T) :
    IsWaveSolution T waveStandingSol waveStandingInitPos 0 := by
  rw [isWaveSolution_iff]
  refine ⟨hT, contDiff_waveStandingSol.continuous.continuousOn,
    (contDiff_waveStandingSol.of_le (by simp)).contDiffOn,
    fun x _ ↦ contDiff_waveStandingSol.differentiable (by simp) _,
    fun z _ ↦ waveOperator_waveStandingSol z,
    fun x hx t _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [mem_frontier_unitSquare_iff, Fin.forall_fin_two, Fin.forall_fin_two] at hx
    obtain ⟨⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩⟩, hnot⟩ := hx
    have hbdy : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
      by_contra h; push Not at h
      exact hnot ⟨⟨lt_of_le_of_ne h0_lo h.1.symm, lt_of_le_of_ne h0_hi h.2.1⟩,
        ⟨lt_of_le_of_ne h1_lo h.2.2.1.symm, lt_of_le_of_ne h1_hi h.2.2.2⟩⟩
    rw [waveStandingSol_apply]
    rcases hbdy with h | h | h | h <;> simp [h]
  · simp [waveStandingSol_apply]
  · rw [waveTimeDeriv_apply, (hasFDerivAt_waveStandingSol (waveSpaceTimePoint x 0)).fderiv]
    simp [waveBasisVec3D]

/-- Canonical Sobolev `W^{m, 2}((0, 1)^2 × (0, T))` element associated with `waveStandingSol`. -/
def waveStandingWkp (T : ℝ) (m : ℕ) : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 m :=
  FiniteElement.smoothToWkp (waveSpaceTimeDomain T)
    (FiniteElement.isBounded_openBox (0 : Fin 3 → ℝ) ![1, 1, T]) m
    waveStandingSol contDiff_waveStandingSol

theorem value_waveStandingWkp_ae (T : ℝ) (m : ℕ) :
    (TauCeti.Wkp.value m (waveStandingWkp T m) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))]
        waveStandingSol :=
  FiniteElement.value_smoothToWkp_ae (waveSpaceTimeDomain T)
    (FiniteElement.isBounded_openBox (0 : Fin 3 → ℝ) ![1, 1, T]) m
    waveStandingSol contDiff_waveStandingSol

/-! ### 2. Space-Time FD Grid, Coarse Cuboid Mesh, and `Q_r` Reconstruction -/

/-- Spatial finite-difference grid step `Δx = 1 / (N_x + 1)` on `[0, 1]^2`. -/
def waveSpatialStep (N_x : ℕ) : ℝ := 1 / ((N_x : ℝ) + 1)

@[simp]
theorem waveSpatialStep_apply (N_x : ℕ) : waveSpatialStep N_x = 1 / ((N_x : ℝ) + 1) := by rfl

theorem waveSpatialStep_pos (N_x : ℕ) : 0 < waveSpatialStep N_x := by
  rw [waveSpatialStep_apply]; positivity

/-- Temporal finite-difference step `Δt = T / (N_t + 1)` on `[0, T]`. -/
def waveTimeStep (T : ℝ) (N_t : ℕ) : ℝ := T / ((N_t : ℝ) + 1)

@[simp]
theorem waveTimeStep_apply (T : ℝ) (N_t : ℕ) :
    waveTimeStep T N_t = T / ((N_t : ℝ) + 1) := by rfl

theorem waveTimeStep_pos {T : ℝ} (hT : 0 < T) (N_t : ℕ) : 0 < waveTimeStep T N_t := by
  rw [waveTimeStep_apply]; positivity

/-- Uniform space-time finite-difference grid point `(x_{1,i}, x_{2,j}, t^n)` in `ℝ^3`. -/
def waveGridPoint (N_x N_t : ℕ) (T : ℝ) (i j n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(i : ℝ) / ((N_x : ℝ) + 1), (j : ℝ) / ((N_x : ℝ) + 1), (n : ℝ) * T / ((N_t : ℝ) + 1)]

@[simp]
theorem waveGridPoint_zero (N_x N_t : ℕ) (T : ℝ) (i j n : ℕ) :
    waveGridPoint N_x N_t T i j n 0 = (i : ℝ) / ((N_x : ℝ) + 1) := by rfl

@[simp]
theorem waveGridPoint_one (N_x N_t : ℕ) (T : ℝ) (i j n : ℕ) :
    waveGridPoint N_x N_t T i j n 1 = (j : ℝ) / ((N_x : ℝ) + 1) := by rfl

@[simp]
theorem waveGridPoint_two (N_x N_t : ℕ) (T : ℝ) (i j n : ℕ) :
    waveGridPoint N_x N_t T i j n 2 = (n : ℝ) * T / ((N_t : ℝ) + 1) := by rfl

theorem waveGridPoint_mem_closure {N_x N_t i j n : ℕ} {T : ℝ} (hT : 0 < T)
    (hi : i ≤ N_x + 1) (hj : j ≤ N_x + 1) (hn : n ≤ N_t + 1) :
    waveGridPoint N_x N_t T i j n ∈
      closure (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mem_closure_waveSpaceTimeDomain_iff hT]
  have hdx : 0 < (N_x : ℝ) + 1 := by positivity
  have hdt : 0 < (N_t : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) ≤ (N_x : ℝ) + 1 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ (N_x : ℝ) + 1 := by exact_mod_cast hj
  have hn' : (n : ℝ) ≤ (N_t : ℝ) + 1 := by exact_mod_cast hn
  refine ⟨⟨by rw [waveGridPoint_zero]; positivity,
      by rw [waveGridPoint_zero]; exact (div_le_one hdx).mpr hi'⟩,
    ⟨by rw [waveGridPoint_one]; positivity,
      by rw [waveGridPoint_one]; exact (div_le_one hdx).mpr hj'⟩,
    ⟨by rw [waveGridPoint_two]; positivity, ?_⟩⟩
  rw [waveGridPoint_two, div_le_iff₀ hdt]; nlinarith

/-- Coarse space-time interpolant mesh parameter `h = max (r / (N_x + 1)) (r T / (N_t + 1))`. -/
def waveMeshSize (N_x N_t r : ℕ) (T : ℝ) : ℝ :=
  max ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1))

@[simp]
theorem waveMeshSize_apply (N_x N_t r : ℕ) (T : ℝ) :
    waveMeshSize N_x N_t r T =
      max ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) := by rfl

theorem waveMeshSize_pos (N_x N_t : ℕ) {r : ℕ} (hr : 1 ≤ r) (T : ℝ) :
    0 < waveMeshSize N_x N_t r T := by
  rw [waveMeshSize_apply]
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem waveSpatialStep_le_waveMeshSize_div (N_x N_t : ℕ) {r : ℕ} (hr : 1 ≤ r) (T : ℝ) :
    waveSpatialStep N_x ≤ waveMeshSize N_x N_t r T / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [waveSpatialStep_apply, waveMeshSize_apply, le_div_iff₀ hr_pos]
  calc 1 / ((N_x : ℝ) + 1) * (r : ℝ)
      = (r : ℝ) / ((N_x : ℝ) + 1) := by ring
    _ ≤ max ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) := le_max_left _ _

theorem waveTimeStep_le_waveMeshSize_div (N_x N_t : ℕ) {r : ℕ} (hr : 1 ≤ r) (T : ℝ) :
    waveTimeStep T N_t ≤ waveMeshSize N_x N_t r T / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [waveTimeStep_apply, waveMeshSize_apply, le_div_iff₀ hr_pos]
  calc T / ((N_t : ℝ) + 1) * (r : ℝ)
      = (r : ℝ) * T / ((N_t : ℝ) + 1) := by ring
    _ ≤ max ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) := le_max_right _ _

/-- Space-time cell multi-index `(i, j, n)` in `CartesianCellIdx ![K_x, K_x, K_t]`. -/
def waveCellIdx (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    FiniteElement.CartesianCellIdx ![K_x, K_x, K_t] :=
  fun k ↦ match k with
  | 0 => i
  | 1 => j
  | 2 => n

@[simp]
theorem waveCellIdx_zero (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    waveCellIdx K_x K_t i j n 0 = i := by rfl

@[simp]
theorem waveCellIdx_one (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    waveCellIdx K_x K_t i j n 1 = j := by rfl

@[simp]
theorem waveCellIdx_two (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    waveCellIdx K_x K_t i j n 2 = n := by rfl

/-- Coarse space-time cuboid element `Q_{ij}^n ⊆ (0, 1)^2 × (0, T)`. -/
def waveMeshCell (T : ℝ) (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    Opens (EuclideanSpace ℝ (Fin 3)) :=
  FiniteElement.meshCell (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] (waveCellIdx K_x K_t i j n)

theorem waveMeshCell_def (T : ℝ) (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    waveMeshCell T K_x K_t i j n =
      FiniteElement.meshCell (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t]
        (waveCellIdx K_x K_t i j n) := by rfl

theorem waveMeshCell_le {T : ℝ} (hT : 0 < T) (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    waveMeshCell T K_x K_t i j n ≤ waveSpaceTimeDomain T := by
  rw [waveMeshCell_def, waveSpaceTimeDomain_def]
  exact FiniteElement.meshCell_le (waveSpaceTimeDomain_side_lt hT) (waveCellIdx K_x K_t i j n)

theorem mem_waveMeshCell_iff {N_x N_t K_x K_t r : ℕ} {T : ℝ} (hr : 1 ≤ r)
    (hdiv_x : N_x + 1 = r * K_x) (hdiv_t : N_t + 1 = r * K_t)
    (i j : Fin K_x) (n : Fin K_t) {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ waveMeshCell T K_x K_t i j n ↔
      (waveGridPoint N_x N_t T (r * i.1) (r * j.1) (r * n.1) 0 < z 0 ∧
        z 0 < waveGridPoint N_x N_t T (r * (i.1 + 1)) (r * (j.1 + 1)) (r * (n.1 + 1)) 0) ∧
      (waveGridPoint N_x N_t T (r * i.1) (r * j.1) (r * n.1) 1 < z 1 ∧
        z 1 < waveGridPoint N_x N_t T (r * (i.1 + 1)) (r * (j.1 + 1)) (r * (n.1 + 1)) 1) ∧
      (waveGridPoint N_x N_t T (r * i.1) (r * j.1) (r * n.1) 2 < z 2 ∧
        z 2 < waveGridPoint N_x N_t T (r * (i.1 + 1)) (r * (j.1 + 1)) (r * (n.1 + 1)) 2) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNx : (N_x : ℝ) + 1 = (r : ℝ) * (K_x : ℝ) := by exact_mod_cast hdiv_x
  have hNt : (N_t : ℝ) + 1 = (r : ℝ) * (K_t : ℝ) := by exact_mod_cast hdiv_t
  have hknot_x : ∀ m : ℕ, (m : ℝ) / (K_x : ℝ) = ((r * m : ℕ) : ℝ) / ((N_x : ℝ) + 1) := fun m ↦ by
    rw [hNx, Nat.cast_mul, mul_div_mul_left _ _ hr0]
  have hknot_t : ∀ m : ℕ,
      (m : ℝ) / (K_t : ℝ) * T = ((r * m : ℕ) : ℝ) * T / ((N_t : ℝ) + 1) := fun m ↦ by
    rw [div_mul_eq_mul_div, hNt, Nat.cast_mul, mul_assoc, mul_div_mul_left _ _ hr0]
  rw [waveMeshCell_def, FiniteElement.mem_meshCell_iff]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    FiniteElement.cellLower_apply, FiniteElement.cellUpper_apply,
    FiniteElement.coarseKnot1D_apply, Pi.zero_apply, sub_zero, mul_one, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_castSucc, Fin.val_succ,
    waveGridPoint_zero, waveGridPoint_one, waveGridPoint_two, waveCellIdx, hknot_x, hknot_t,
    and_assoc]
  rfl

theorem cartesianMeshSize_eq_waveMeshSize {N_x N_t K_x K_t r : ℕ} {T : ℝ}
    (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) (hr : 1 ≤ r)
    (hdiv_x : N_x + 1 = r * K_x) (hdiv_t : N_t + 1 = r * K_t) :
    FiniteElement.cartesianMeshSize (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] =
      waveMeshSize N_x N_t r T := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKx0 : (K_x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKt0 : (K_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNx : (N_x : ℝ) + 1 = (r : ℝ) * (K_x : ℝ) := by exact_mod_cast hdiv_x
  have hNt : (N_t : ℝ) + 1 = (r : ℝ) * (K_t : ℝ) := by exact_mod_cast hdiv_t
  have hx_eq : ((K_x : ℝ))⁻¹ = (r : ℝ) / ((N_x : ℝ) + 1) := by rw [hNx]; field_simp [hr0, hKx0]
  have ht_eq : T / (K_t : ℝ) = (r : ℝ) * T / ((N_t : ℝ) + 1) := by
    rw [hNt]; field_simp [hr0, hKt0]
  rw [FiniteElement.cartesianMeshSize_def, FiniteElement.boxMeshSize_def, waveMeshSize_apply]
  split_ifs with hne
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k
      · exact (by simp [hx_eq] : _ = (r : ℝ) / ((N_x : ℝ) + 1)).trans_le (le_max_left _ _)
      · exact (by simp [hx_eq] : _ = (r : ℝ) / ((N_x : ℝ) + 1)).trans_le (le_max_left _ _)
      · exact (by simp [ht_eq] : _ = (r : ℝ) * T / ((N_t : ℝ) + 1)).trans_le (le_max_right _ _)
    · refine max_le ?_ ?_
      · exact le_trans (by simp [hx_eq])
          (Finset.le_sup' (fun k : Fin 3 ↦ ((![1, 1, T] : Fin 3 → ℝ) k - 0) /
            ((![K_x, K_x, K_t] : Fin 3 → ℕ) k : ℝ) - 0) (Finset.mem_univ 0))
      · exact le_trans (by simp [ht_eq])
          (Finset.le_sup' (fun k : Fin 3 ↦ ((![1, 1, T] : Fin 3 → ℝ) k - 0) /
            ((![K_x, K_x, K_t] : Fin 3 → ℕ) k : ℝ) - 0) (Finset.mem_univ 2))
  · exact absurd ⟨0, Finset.mem_univ 0⟩ hne

/-- Equivalence between `FiniteElement.HasBoundedAspectRatio` on the space-time cuboid mesh and the
explicit CFL coupling `h ≤ γ * min (r / (N_x + 1)) (r * T / (N_t + 1))`. -/
theorem hasBoundedAspectRatio_waveMesh_iff {N_x N_t K_x K_t r : ℕ} {T γ : ℝ}
    (hT : 0 < T) (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) (hr : 1 ≤ r)
    (hdiv_x : N_x + 1 = r * K_x) (hdiv_t : N_t + 1 = r * K_t) :
    FiniteElement.HasBoundedAspectRatio (fun _ : Fin 3 ↦ 0)
        (fun k : Fin 3 ↦ ((![1, 1, T] : Fin 3 → ℝ) k - 0) /
          ((![K_x, K_x, K_t] : Fin 3 → ℕ) k : ℝ)) γ ↔
      0 < γ ∧
        waveMeshSize N_x N_t r T ≤
          γ * min ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKx_pos : (0 : ℝ) < (K_x : ℝ) := by exact_mod_cast hKx
  have hKt_pos : (0 : ℝ) < (K_t : ℝ) := by exact_mod_cast hKt
  have hNx : (N_x : ℝ) + 1 = (r : ℝ) * (K_x : ℝ) := by exact_mod_cast hdiv_x
  have hNt : (N_t : ℝ) + 1 = (r : ℝ) * (K_t : ℝ) := by exact_mod_cast hdiv_t
  have hx_eq : 1 / (K_x : ℝ) = (r : ℝ) / ((N_x : ℝ) + 1) := by
    rw [hNx]; field_simp [hr0, hKx_pos.ne']
  have ht_eq : T / (K_t : ℝ) = (r : ℝ) * T / ((N_t : ℝ) + 1) := by
    rw [hNt]; field_simp [hr0, hKt_pos.ne']
  have hzero : (fun _ : Fin 3 ↦ (0 : ℝ)) = (0 : Fin 3 → ℝ) := rfl
  rw [FiniteElement.hasBoundedAspectRatio_iff, ← FiniteElement.cartesianMeshSize_def, hzero,
    cartesianMeshSize_eq_waveMeshSize hKx hKt hr hdiv_x hdiv_t]
  have hpos : ∀ i : Fin 3,
      (0 : ℝ) < ((![1, 1, T] : Fin 3 → ℝ) i - 0) / ((![K_x, K_x, K_t] : Fin 3 → ℕ) i : ℝ) := by
    intro i; fin_cases i
    · exact div_pos (by simp) hKx_pos
    · exact div_pos (by simp) hKx_pos
    · exact div_pos (by simpa using hT) hKt_pos
  refine ⟨fun ⟨hγ, _, hbd⟩ ↦ ⟨hγ, ?_⟩, fun ⟨hγ, hbd⟩ ↦ ⟨hγ, hpos, fun i ↦ ?_⟩⟩
  · rw [mul_min_of_nonneg _ _ hγ.le, le_min_iff]
    exact ⟨by simpa [hx_eq] using hbd 0, by simpa [ht_eq] using hbd 2⟩
  · rw [mul_min_of_nonneg _ _ hγ.le, le_min_iff] at hbd
    fin_cases i
    · simpa [hx_eq] using hbd.1
    · simpa [hx_eq] using hbd.1
    · simpa [ht_eq] using hbd.2

/-- Exact node coincidence between global `Q_r` Lagrange nodes on the `K_x × K_x × K_t` mesh and
uniform space-time FD grid points `(x_{1,i}, x_{2,j}, t^n)`. -/
theorem cartesianNode_eq_waveGridPoint {N_x N_t K_x K_t r : ℕ} (T : ℝ)
    (hdiv_x : N_x + 1 = r * K_x) (hdiv_t : N_t + 1 = r * K_t)
    (ν : FiniteElement.CartesianNodeIdx ![K_x, K_x, K_t] r) :
    FiniteElement.cartesianNode (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r ν =
      waveGridPoint N_x N_t T (ν 0).1 (ν 1).1 (ν 2).1 := by
  have hNx : ((r * K_x : ℕ) : ℝ) = (N_x : ℝ) + 1 := by exact_mod_cast hdiv_x.symm
  have hNt : ((r * K_t : ℕ) : ℝ) = (N_t : ℝ) + 1 := by exact_mod_cast hdiv_t.symm
  ext k; fin_cases k
  · rw [FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply]; simp [hNx]
  · rw [FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply]; simp [hNx]
  · rw [FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply]
    simp [hNt, div_mul_eq_mul_div]

/-- Pointwise tensor-product degree-`r` Lagrange reconstruction `u_h(x₁, x₂, t)` of space-time FD
grid values `u_fd` on the `K_x × K_x × K_t` interpolant mesh. -/
def waveFDInterpFun (T : ℝ) (K_x K_t r : ℕ) (u_fd : ℕ → ℕ → ℕ → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  FiniteElement.tensorLagrangeFun (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
    (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1) z

@[simp]
theorem waveFDInterpFun_apply (T : ℝ) (K_x K_t r : ℕ) (u_fd : ℕ → ℕ → ℕ → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    waveFDInterpFun T K_x K_t r u_fd z =
      FiniteElement.tensorLagrangeFun (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
        (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1) z := by rfl

/-- Equivalence between `(Fin K_x × Fin K_x × Fin K_t)` and `CartesianCellIdx ![K_x, K_x, K_t]`. -/
def fin3CellEquiv (K_x K_t : ℕ) :
    (Fin K_x × Fin K_x × Fin K_t) ≃ FiniteElement.CartesianCellIdx ![K_x, K_x, K_t] where
  toFun p := waveCellIdx K_x K_t p.1 p.2.1 p.2.2
  invFun α := (α 0, α 1, α 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv α := by ext k; fin_cases k <;> rfl

@[simp]
theorem fin3CellEquiv_apply (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) :
    fin3CellEquiv K_x K_t (i, j, n) = waveCellIdx K_x K_t i j n := by rfl

private def fin3NodeEquiv (K_x K_t r : ℕ) :
    (Fin (r * K_x + 1) × Fin (r * K_x + 1) × Fin (r * K_t + 1)) ≃
      FiniteElement.CartesianNodeIdx ![K_x, K_x, K_t] r where
  toFun p k := match k with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  invFun ν := (ν 0, ν 1, ν 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv ν := by ext k; fin_cases k <;> rfl

theorem waveFDInterpFun_eq_triple_sum (T : ℝ) (K_x K_t r : ℕ) (u_fd : ℕ → ℕ → ℕ → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    waveFDInterpFun T K_x K_t r u_fd z =
      ∑ i : Fin (r * K_x + 1), ∑ j : Fin (r * K_x + 1), ∑ n : Fin (r * K_t + 1),
        u_fd i.1 j.1 n.1 *
          FiniteElement.globalLagrange1D 0 1 K_x r i (z 0) *
          FiniteElement.globalLagrange1D 0 1 K_x r j (z 1) *
          FiniteElement.globalLagrange1D 0 T K_t r n (z 2) := by
  rw [waveFDInterpFun_apply, FiniteElement.tensorLagrangeFun_apply,
    ← Equiv.sum_comp (fin3NodeEquiv K_x K_t r), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [FiniteElement.tensorLagrangeBasis_apply, Fin.prod_univ_three]
  dsimp [fin3NodeEquiv]; ring

theorem waveFDInterpFun_gridPoint {N_x N_t K_x K_t r : ℕ} {T : ℝ}
    (hT : 0 < T) (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) (hr : 1 ≤ r)
    (hdiv_x : N_x + 1 = r * K_x) (hdiv_t : N_t + 1 = r * K_t)
    (u_fd : ℕ → ℕ → ℕ → ℝ)
    (i j : Fin (r * K_x + 1)) (n : Fin (r * K_t + 1)) :
    waveFDInterpFun T K_x K_t r u_fd (waveGridPoint N_x N_t T i.1 j.1 n.1) =
      u_fd i.1 j.1 n.1 := by
  let μ : FiniteElement.CartesianNodeIdx ![K_x, K_x, K_t] r :=
    fin3NodeEquiv K_x K_t r (i, j, n)
  have hM : ∀ k : Fin 3, 1 ≤ (![K_x, K_x, K_t] : Fin 3 → ℕ) k := by
    intro k; fin_cases k <;> assumption
  have hpt : waveGridPoint N_x N_t T i.1 j.1 n.1 =
      FiniteElement.cartesianNode (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r μ :=
    (cartesianNode_eq_waveGridPoint T hdiv_x hdiv_t μ).symm
  rw [hpt, waveFDInterpFun_apply,
    FiniteElement.tensorLagrangeFun_cartesianNode (waveSpaceTimeDomain_side_lt hT) hM hr]
  rfl

/-- Sobolev `W^{1, 2}((0, 1)^2 × (0, T))` element `u_h` obtained by degree-`r` tensor-product
Lagrange interpolation of space-time FD grid values `u_fd`. -/
def waveFDInterp {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t)
    (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℕ → ℝ) :
    TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1 :=
  FiniteElement.tensorLagrangeToWkp (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
    (waveSpaceTimeDomain_side_lt hT)
    (fun k ↦ by fin_cases k <;> assumption) hr
    (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1)

theorem waveFDInterp_def {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t)
    (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℕ → ℝ) :
    waveFDInterp hT K_x K_t r hKx hKt hr u_fd =
      FiniteElement.tensorLagrangeToWkp (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
        (waveSpaceTimeDomain_side_lt hT)
        (fun k ↦ by fin_cases k <;> assumption) hr
        (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1) := by rfl

theorem value_waveFDInterp_ae {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 1 ≤ K_x)
    (hKt : 1 ≤ K_t) (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℕ → ℝ) :
    (TauCeti.Wkp.value 1 (waveFDInterp hT K_x K_t r hKx hKt hr u_fd) :
        EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))]
        waveFDInterpFun T K_x K_t r u_fd := by
  rw [waveFDInterp_def]
  exact FiniteElement.value_tensorLagrangeToWkp_ae (waveSpaceTimeDomain_side_lt hT)
    (fun k ↦ by fin_cases k <;> assumption) hr _

/-- Exact `Q_r` Lagrange interpolant `I_h^r u_fn ∈ W^{1, 2}((0, 1)^2 × (0, T))` of a continuous
space-time function `u_fn`. -/
def waveExactInterp {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t)
    (hr : 1 ≤ r) (u_fn : EuclideanSpace ℝ (Fin 3) → ℝ) :
    TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1 :=
  FiniteElement.tensorLagrangeToWkp (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
    (waveSpaceTimeDomain_side_lt hT)
    (fun k ↦ by fin_cases k <;> assumption) hr
    (fun ν ↦ u_fn (FiniteElement.cartesianNode (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r ν))

theorem waveExactInterp_def {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 1 ≤ K_x)
    (hKt : 1 ≤ K_t) (hr : 1 ≤ r) (u_fn : EuclideanSpace ℝ (Fin 3) → ℝ) :
    waveExactInterp hT K_x K_t r hKx hKt hr u_fn =
      FiniteElement.tensorLagrangeToWkp (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
        (waveSpaceTimeDomain_side_lt hT)
        (fun k ↦ by fin_cases k <;> assumption) hr
        (fun ν ↦ u_fn
          (FiniteElement.cartesianNode (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r ν)) := by
  rfl

/-! ### 3. Non-Natural Space-Time Norm and Convergence Bounds -/

/-- Global non-natural space-time `H^1` seminorm `|||e||| = ‖∇_{x,t} e‖_{L^2(Ω)}` on
`Ω = (0, 1)^2 × (0, T)`. -/
def waveNonNaturalNorm {T : ℝ} (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) : ℝ :=
  ‖TauCeti.Wkp.iteratedGradient 0 e‖

theorem waveNonNaturalNorm_def {T : ℝ} (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    waveNonNaturalNorm e = ‖TauCeti.Wkp.iteratedGradient 0 e‖ := by rfl

@[simp]
theorem waveNonNaturalNorm_nonneg {T : ℝ}
    (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    0 ≤ waveNonNaturalNorm e := by
  rw [waveNonNaturalNorm_def]; exact norm_nonneg _

theorem waveNonNaturalNorm_eq_sobolevSeminorm {T : ℝ}
    (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    waveNonNaturalNorm e = FiniteElement.sobolevSeminorm (waveSpaceTimeDomain T) 1 1 le_rfl e := by
  rw [waveNonNaturalNorm_def,
    FiniteElement.sobolevSeminorm_succ_order (waveSpaceTimeDomain T) 0 1 le_rfl e,
    FiniteElement.lowerOrderN_self]

theorem waveNonNaturalNorm_sub_eq_gradientErrorNorm {T : ℝ}
    (u v : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    waveNonNaturalNorm (u - v) =
      FiniteElement.gradientErrorNorm (waveSpaceTimeDomain T) u v := by
  rw [waveNonNaturalNorm_eq_sobolevSeminorm, FiniteElement.gradientErrorNorm_def]

/-- Composition of an `L^2` `ℝ^3`-valued field with `waveSpatialProj` remains in `L^2`. -/
lemma memLp_waveSpatialProj_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin 3)} (hf : MemLp f 2 μ) :
    MemLp (fun z ↦ waveSpatialProj (f z)) 2 μ :=
  waveSpatialProj.comp_memLp' hf

/-- Composition of an `L^2` `ℝ^3`-valued field with the temporal coordinate `2` remains in
`L^2`. -/
lemma memLp_temporalCoord_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin 3)} (hf : MemLp f 2 μ) :
    MemLp (fun z ↦ f z 2) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).comp_memLp' hf

/-- Squared spatial gradient `L^2(Ω)` norm `‖∇_x e‖_{L^2(Ω)}^2` (coordinates `0, 1`). -/
def waveSpatialGradNormSq {T : ℝ} (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) : ℝ :=
  ∫ z in (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))),
    ‖waveSpatialProj (TauCeti.Wkp.iteratedGradient 0 e z)‖ ^ 2

theorem waveSpatialGradNormSq_def {T : ℝ}
    (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    waveSpatialGradNormSq e =
      ∫ z in (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))),
        ‖waveSpatialProj (TauCeti.Wkp.iteratedGradient 0 e z)‖ ^ 2 := by rfl

@[simp]
theorem waveSpatialGradNormSq_nonneg {T : ℝ}
    (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    0 ≤ waveSpatialGradNormSq e := by
  rw [waveSpatialGradNormSq_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Squared temporal derivative `L^2(Ω)` norm `‖∂_t e‖_{L^2(Ω)}^2` (coordinate `2`). -/
def waveTemporalDerivNormSq {T : ℝ} (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) : ℝ :=
  ∫ z in (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))),
    ‖TauCeti.Wkp.iteratedGradient 0 e z 2‖ ^ 2

theorem waveTemporalDerivNormSq_def {T : ℝ}
    (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    waveTemporalDerivNormSq e =
      ∫ z in (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))),
        ‖TauCeti.Wkp.iteratedGradient 0 e z 2‖ ^ 2 := by rfl

@[simp]
theorem waveTemporalDerivNormSq_nonneg {T : ℝ}
    (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    0 ≤ waveTemporalDerivNormSq e := by
  rw [waveTemporalDerivNormSq_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact space-time orthogonal splitting
`|||e|||^2 = ‖∇_x e‖_{L^2(Ω)}^2 + ‖∂_t e‖_{L^2(Ω)}^2`. -/
theorem waveNonNaturalNorm_sq_eq_spatial_add_temporal {T : ℝ}
    (e : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1) :
    waveNonNaturalNorm e ^ 2 = waveSpatialGradNormSq e + waveTemporalDerivNormSq e := by
  let g := TauCeti.Wkp.iteratedGradient 0 e
  have hint_x : Integrable (fun z ↦ ‖waveSpatialProj (g z)‖ ^ 2)
      (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (memLp_waveSpatialProj_comp (Lp.memLp g)).integrable_norm_pow two_ne_zero
  have hint_t : Integrable (fun z ↦ ‖g z 2‖ ^ 2)
      (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (memLp_temporalCoord_comp (Lp.memLp g)).integrable_norm_pow two_ne_zero
  rw [waveNonNaturalNorm_def, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g,
    waveSpatialGradNormSq_def, waveTemporalDerivNormSq_def, ← integral_add hint_x hint_t]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    norm_fin3_sq_eq_spatial_add_temporal (g z))

/-- Ciarlet space-time `Q_r` Lagrange interpolation estimate on shape-regular space-time meshes:
`|||u - I_h^r u||| ≤ C_interp * h^r * |u|_{H^{r+1}(Ω)}`. -/
theorem exists_wave_exactInterp_h1_bound {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ C_interp > 0, ∀ {T : ℝ} (hT : 0 < T) {N_x N_t K_x K_t : ℕ}
      (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t),
      N_x + 1 = r * K_x → N_t + 1 = r * K_t →
      FiniteElement.HasBoundedAspectRatio (fun _ : Fin 3 ↦ 0)
        (fun k : Fin 3 ↦ ((![1, 1, T] : Fin 3 → ℝ) k - 0) /
          ((![K_x, K_x, K_t] : Fin 3 → ℕ) k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 (r + 1))
        (u_fn : EuclideanSpace ℝ (Fin 3) → ℝ),
        ContinuousOn u_fn
          (closure (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) →
        (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin 3) → ℝ)
          =ᵐ[volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))] u_fn →
        waveNonNaturalNorm
            (FiniteElement.lowerOrderN (waveSpaceTimeDomain T) (Nat.le_add_left 1 r) u -
              waveExactInterp hT K_x K_t r hKx hKt hr u_fn) ≤
          C_interp * (waveMeshSize N_x N_t r T) ^ r *
            FiniteElement.sobolevSeminorm (waveSpaceTimeDomain T) (r + 1) (r + 1) le_rfl u := by
  obtain ⟨C_interp, hC_interp, herr⟩ :=
    FiniteElement.exists_tensorLagrangeInterp_h1_error_const (d := 3) (r := r) (by decide) hr
      (by omega) hγ
  refine ⟨C_interp, hC_interp,
    fun {T} hT {N_x N_t K_x K_t} hKx hKt hdiv_x hdiv_t hbar u u_fn hu_cont hu_ae ↦ ?_⟩
  rw [waveNonNaturalNorm_eq_sobolevSeminorm, waveExactInterp_def,
    ← cartesianMeshSize_eq_waveMeshSize hKx hKt hr hdiv_x hdiv_t]
  exact herr (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] (waveSpaceTimeDomain_side_lt hT)
    (fun k ↦ by fin_cases k <;> assumption) hbar u u_fn hu_cont hu_ae

/-- Space-time inverse inequality and `L^2(Ω)` nodal stability bound
`|||I_h^r u - u_h||| ≤ C_sub * h⁻¹ * √T * δ` across all FD grid nodes. -/
theorem exists_wave_nodalPerturb_h1_bound {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ C_sub > 0, ∀ {T : ℝ} (hT : 0 < T) {N_x N_t K_x K_t : ℕ}
      (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t),
      N_x + 1 = r * K_x → N_t + 1 = r * K_t →
      FiniteElement.HasBoundedAspectRatio (fun _ : Fin 3 ↦ 0)
        (fun k : Fin 3 ↦ ((![1, 1, T] : Fin 3 → ℝ) k - 0) /
          ((![K_x, K_x, K_t] : Fin 3 → ℕ) k : ℝ)) γ →
      ∀ (u_fn : EuclideanSpace ℝ (Fin 3) → ℝ) (u_fd : ℕ → ℕ → ℕ → ℝ) {δ : ℝ},
        (∀ i ≤ N_x + 1, ∀ j ≤ N_x + 1, ∀ n ≤ N_t + 1,
          |u_fd i j n - u_fn (waveGridPoint N_x N_t T i j n)| ≤ δ) →
        waveNonNaturalNorm
            (waveExactInterp hT K_x K_t r hKx hKt hr u_fn -
              waveFDInterp hT K_x K_t r hKx hKt hr u_fd) ≤
          C_sub * (waveMeshSize N_x N_t r T)⁻¹ * √T * δ := by
  obtain ⟨C_sub, hC_sub, hsub⟩ :=
    FiniteElement.exists_tensorLagrangeInterp_sub_h1_const (d := 3) (r := r) (by decide) hr hγ
  refine ⟨C_sub, hC_sub,
    fun {T} hT {N_x N_t K_x K_t} hKx hKt hdiv_x hdiv_t hbar u_fn u_fd {δ} hδ ↦ ?_⟩
  have hnodal : ∀ ν : FiniteElement.CartesianNodeIdx ![K_x, K_x, K_t] r,
      |u_fd (ν 0).1 (ν 1).1 (ν 2).1 -
        u_fn (FiniteElement.cartesianNode (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r ν)| ≤
        δ := fun ν ↦ by
    have h0 : (ν 0).1 < r * K_x + 1 := (ν 0).2
    have h1 : (ν 1).1 < r * K_x + 1 := (ν 1).2
    have h2 : (ν 2).1 < r * K_t + 1 := (ν 2).2
    rw [cartesianNode_eq_waveGridPoint T hdiv_x hdiv_t ν]
    exact hδ (ν 0).1 (by omega) (ν 1).1 (by omega) (ν 2).1 (by omega)
  have hvolT :
      (∏ k : Fin 3, ((![1, 1, T] : Fin 3 → ℝ) k - (0 : Fin 3 → ℝ) k)) ^ ((1 : ℝ) / 2) = √T := by
    rw [Fin.prod_univ_three, ← Real.sqrt_eq_rpow]; simp
  have hbd := hsub (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] (waveSpaceTimeDomain_side_lt hT)
    (fun k ↦ by fin_cases k <;> assumption) hbar u_fn
    (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1) hnodal
  rw [hvolT, cartesianMeshSize_eq_waveMeshSize hKx hKt hr hdiv_x hdiv_t] at hbd
  rwa [waveNonNaturalNorm_eq_sobolevSeminorm, waveExactInterp_def, waveFDInterp_def]

/-- Space-time a-priori convergence bound for the degree-`r` Lagrange reconstruction `u_h` of an
order-`(r + 1)` finite-difference solution `u_fd` on shape-regular space-time meshes:
`|||u - u_h||| ≤ C * h^r` with `C > 0` independent of `N_x`, `N_t`, `K_x`, `K_t`, `h`, and
`u_fd`. -/
theorem wave_convergence_bounds {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ)
    (u : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 (r + 1))
    (u_fn : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hu_cont : ContinuousOn u_fn (closure (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))))
    (hu_ae : (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))] u_fn)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C > 0, ∀ {N_x N_t K_x K_t : ℕ} (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t),
      N_x + 1 = r * K_x → N_t + 1 = r * K_t →
      FiniteElement.HasBoundedAspectRatio (fun _ : Fin 3 ↦ 0)
        (fun k : Fin 3 ↦ ((![1, 1, T] : Fin 3 → ℝ) k - 0) /
          ((![K_x, K_x, K_t] : Fin 3 → ℕ) k : ℝ)) γ →
      ∀ (u_fd : ℕ → ℕ → ℕ → ℝ),
        (∀ i ≤ N_x + 1, ∀ j ≤ N_x + 1, ∀ n ≤ N_t + 1,
          |u_fd i j n - u_fn (waveGridPoint N_x N_t T i j n)| ≤
            C₁ * (waveSpatialStep N_x) ^ (r + 1) + C₂ * (waveTimeStep T N_t) ^ (r + 1)) →
        waveNonNaturalNorm
            (FiniteElement.lowerOrderN (waveSpaceTimeDomain T) (Nat.le_add_left 1 r) u -
              waveFDInterp hT K_x K_t r hKx hKt hr u_fd) ≤
          C * (waveMeshSize N_x N_t r T) ^ r := by
  obtain ⟨C_interp, hC_interp, h1⟩ := exists_wave_exactInterp_h1_bound hr hγ
  obtain ⟨C_sub, hC_sub, h2⟩ := exists_wave_nodalPerturb_h1_bound hr hγ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrtT_pos : 0 < √T := Real.sqrt_pos.mpr hT
  have hsem_nn :
      0 ≤ FiniteElement.sobolevSeminorm (waveSpaceTimeDomain T) (r + 1) (r + 1) le_rfl u :=
    FiniteElement.sobolevSeminorm_nonneg _ _ _ _ _
  let C₃ : ℝ := C_sub * √T * (C₁ + C₂) / (r : ℝ) ^ (r + 1)
  have hC₃_pos : 0 < C₃ := by positivity
  let C : ℝ :=
    C_interp * FiniteElement.sobolevSeminorm (waveSpaceTimeDomain T) (r + 1) (r + 1) le_rfl u + C₃
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg hC_interp.le hsem_nn) hC₃_pos
  refine ⟨C, hC_pos, fun {N_x N_t K_x K_t} hKx hKt hdiv_x hdiv_t hbar u_fd hfd ↦ ?_⟩
  let h := waveMeshSize N_x N_t r T
  have hh_pos : 0 < h := waveMeshSize_pos N_x N_t hr T
  have hdx_le : (waveSpatialStep N_x) ^ (r + 1) ≤ (h / (r : ℝ)) ^ (r + 1) :=
    pow_le_pow_left₀ (waveSpatialStep_pos N_x).le
      (waveSpatialStep_le_waveMeshSize_div N_x N_t hr T) (r + 1)
  have hdt_le : (waveTimeStep T N_t) ^ (r + 1) ≤ (h / (r : ℝ)) ^ (r + 1) :=
    pow_le_pow_left₀ (waveTimeStep_pos hT N_t).le
      (waveTimeStep_le_waveMeshSize_div N_x N_t hr T) (r + 1)
  have hδ_le : C₁ * (waveSpatialStep N_x) ^ (r + 1) + C₂ * (waveTimeStep T N_t) ^ (r + 1) ≤
      (C₁ + C₂) * (h / (r : ℝ)) ^ (r + 1) := by
    calc C₁ * (waveSpatialStep N_x) ^ (r + 1) + C₂ * (waveTimeStep T N_t) ^ (r + 1)
        ≤ C₁ * (h / (r : ℝ)) ^ (r + 1) + C₂ * (h / (r : ℝ)) ^ (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hdx_le hC₁.le)
            (mul_le_mul_of_nonneg_left hdt_le hC₂.le)
      _ = (C₁ + C₂) * (h / (r : ℝ)) ^ (r + 1) := by ring
  have hterm1 := h1 hT hKx hKt hdiv_x hdiv_t hbar u u_fn hu_cont hu_ae
  have hterm2 := h2 hT hKx hKt hdiv_x hdiv_t hbar u_fn u_fd hfd
  have hterm2' : waveNonNaturalNorm
      (waveExactInterp hT K_x K_t r hKx hKt hr u_fn -
        waveFDInterp hT K_x K_t r hKx hKt hr u_fd) ≤ C₃ * h ^ r := by
    refine hterm2.trans ?_
    have hfac_nn : 0 ≤ C_sub * h⁻¹ * √T :=
      mul_nonneg (mul_nonneg hC_sub.le (inv_nonneg.mpr hh_pos.le)) hrtT_pos.le
    calc C_sub * h⁻¹ * √T *
          (C₁ * (waveSpatialStep N_x) ^ (r + 1) + C₂ * (waveTimeStep T N_t) ^ (r + 1))
        ≤ C_sub * h⁻¹ * √T * ((C₁ + C₂) * (h / (r : ℝ)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left hδ_le hfac_nn
      _ = C₃ * h ^ r := by
          rw [div_pow, pow_succ h r]; dsimp [C₃]; field_simp [hh_pos.ne', hr_pos.ne']
  rw [waveNonNaturalNorm_sub_eq_gradientErrorNorm] at hterm1 hterm2' ⊢
  calc FiniteElement.gradientErrorNorm (waveSpaceTimeDomain T)
        (FiniteElement.lowerOrderN (waveSpaceTimeDomain T) (Nat.le_add_left 1 r) u)
        (waveFDInterp hT K_x K_t r hKx hKt hr u_fd)
      ≤ FiniteElement.gradientErrorNorm (waveSpaceTimeDomain T)
          (FiniteElement.lowerOrderN (waveSpaceTimeDomain T) (Nat.le_add_left 1 r) u)
          (waveExactInterp hT K_x K_t r hKx hKt hr u_fn) +
        FiniteElement.gradientErrorNorm (waveSpaceTimeDomain T)
          (waveExactInterp hT K_x K_t r hKx hKt hr u_fn)
          (waveFDInterp hT K_x K_t r hKx hKt hr u_fd) :=
        FiniteElement.gradientErrorNorm_le_add _ _ _ _
    _ ≤ C_interp * h ^ r *
          FiniteElement.sobolevSeminorm (waveSpaceTimeDomain T) (r + 1) (r + 1) le_rfl u +
        C₃ * h ^ r := add_le_add hterm1 hterm2'
    _ = C * h ^ r := by dsimp [C]; ring

/-- Explicit CFL-ratio formulation of `wave_convergence_bounds`: under
`h ≤ γ * min (r / (N_x + 1)) (r T / (N_t + 1))` and `IsWaveSolution T u_fn f g`, the interpolated
FD error satisfies `|||u - u_h||| ≤ C * h^r`. -/
theorem wave_convergence_bounds_of_cfl {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : 1 ≤ r)
    {γ : ℝ} (hγ : 1 ≤ γ)
    (u : TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 (r + 1))
    (u_fn : EuclideanSpace ℝ (Fin 3) → ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hpde : IsWaveSolution T u_fn f g)
    (hu_ae : (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))] u_fn)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C > 0, ∀ {N_x N_t K_x K_t : ℕ} (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t),
      N_x + 1 = r * K_x → N_t + 1 = r * K_t →
      waveMeshSize N_x N_t r T ≤
        γ * min ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) →
      ∀ (u_fd : ℕ → ℕ → ℕ → ℝ),
        (∀ i ≤ N_x + 1, ∀ j ≤ N_x + 1, ∀ n ≤ N_t + 1,
          |u_fd i j n - u_fn (waveGridPoint N_x N_t T i j n)| ≤
            C₁ * (waveSpatialStep N_x) ^ (r + 1) + C₂ * (waveTimeStep T N_t) ^ (r + 1)) →
        waveNonNaturalNorm
            (FiniteElement.lowerOrderN (waveSpaceTimeDomain T) (Nat.le_add_left 1 r) u -
              waveFDInterp hT K_x K_t r hKx hKt hr u_fd) ≤
          C * (waveMeshSize N_x N_t r T) ^ r := by
  obtain ⟨_, hu_cont, _⟩ := isWaveSolution_iff.mp hpde
  obtain ⟨C, hC, hconv⟩ := wave_convergence_bounds hT hr hγ u u_fn hu_cont hu_ae hC₁ hC₂
  refine ⟨C, hC, fun hKx hKt hdiv_x hdiv_t hcfl u_fd hfd ↦
    hconv hKx hKt hdiv_x hdiv_t ?_ u_fd hfd⟩
  exact (hasBoundedAspectRatio_waveMesh_iff hT hKx hKt hr hdiv_x hdiv_t).mpr
    ⟨lt_of_lt_of_le zero_lt_one hγ, hcfl⟩

end Papers.arxiv_2601_11308
end
