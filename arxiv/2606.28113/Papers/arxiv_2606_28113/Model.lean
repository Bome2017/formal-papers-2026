module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Nondimensionalized Landau–Lifshitz–Gilbert Micromagnetics Model (`arXiv:2606.28113` §2)

Formalization of the nondimensionalized Landau–Lifshitz–Gilbert (LLG) governing equations,
free-energy functionals, effective magnetic field, homogeneous Neumann boundary conditions, and
pointwise unit-sphere conservation and energy-dissipation alignment laws from Section 2 of
Yingxi Miao and Changjian Xie,
*Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics Simulations*
(`arXiv:2606.28113v1`).

## Main declarations

- **Vector norms & calculus**: `Papers.arxiv_2606_28113.vec3NormSq`,
  `Papers.arxiv_2606_28113.vec3Norm`,
  `Papers.arxiv_2606_28113.vec3NormSq_eq_euclideanNorm_sq`,
  `Papers.arxiv_2606_28113.vec3Norm_eq_euclideanNorm`,
  `Papers.arxiv_2606_28113.hasDerivAt_vec3NormSq`.
- **Spatial operators & free-energy functionals**:
  `Papers.arxiv_2606_28113.spatialGradNormSq`, `Papers.arxiv_2606_28113.spatialLaplacian`,
  `Papers.arxiv_2606_28113.lift1D`, `Papers.arxiv_2606_28113.spatialGradNormSq_lift1D`,
  `Papers.arxiv_2606_28113.spatialLaplacian_lift1D`,
  `Papers.arxiv_2606_28113.freeEnergy`, `Papers.arxiv_2606_28113.variationalFreeEnergy`,
  `Papers.arxiv_2606_28113.two_mul_variationalFreeEnergy_eq`,
  `Papers.arxiv_2606_28113.effectiveField`, `Papers.arxiv_2606_28113.effectiveField1D`,
  `Papers.arxiv_2606_28113.variationalFreeEnergy1D`, `Papers.arxiv_2606_28113.unitCube`,
  `Papers.arxiv_2606_28113.variationalFreeEnergy_unitCube_one_eq`.
- **LLG governing equation & boundary conditions**:
  `Papers.arxiv_2606_28113.llgRhs`, `Papers.arxiv_2606_28113.IsLLGSolution`,
  `Papers.arxiv_2606_28113.IsForcedLLGSolution`,
  `Papers.arxiv_2606_28113.HasHomogeneousNeumannBC`,
  `Papers.arxiv_2606_28113.HasUnitCubeNeumannBC`.
- **Structural conservation & alignment laws**:
  `Papers.arxiv_2606_28113.llgRhs_dot_self_eq_zero`,
  `Papers.arxiv_2606_28113.llg_hasDerivAt_norm_sq_eq_zero`,
  `Papers.arxiv_2606_28113.llg_norm_sq_const`,
  `Papers.arxiv_2606_28113.llg_unit_sphere_preserved`,
  `Papers.arxiv_2606_28113.llgRhs_dot_h_eff`,
  `Papers.arxiv_2606_28113.llgRhs_dot_h_eff_nonneg`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`, Section 2
(, `lines 171–198`):
- Free energy & effective field (`lines 178–187`): `freeEnergy`, `variationalFreeEnergy`,
  `effectiveField`.
- LLG equation (`\eqref{c1-large}`, `lines 175–177`): `llgRhs`, `IsLLGSolution`,
  `IsForcedLLGSolution`.
- Homogeneous Neumann boundary condition (`\eqref{boundary-large}`, `lines 191–195`):
  `HasHomogeneousNeumannBC`, `HasUnitCubeNeumannBC`.
- Norm-preserving property (`line 197`): `llgRhs_dot_self_eq_zero`, `llg_norm_sq_const`,
  `llg_unit_sphere_preserved`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Topology Interval

namespace Papers.arxiv_2606_28113

/-! ### 1. Three-dimensional vector norms and calculus helpers -/

section VectorNorms

/-- Squared Euclidean norm `v ⬝ᵥ v` of a magnetization vector `v : Fin 3 → ℝ`. -/
def vec3NormSq (v : Fin 3 → ℝ) : ℝ := v ⬝ᵥ v

theorem vec3NormSq_def (v : Fin 3 → ℝ) : vec3NormSq v = v ⬝ᵥ v := rfl

/-- Coordinate sum expansion of `vec3NormSq`. -/
theorem vec3NormSq_eq_sum (v : Fin 3 → ℝ) :
    vec3NormSq v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [vec3NormSq_def, dotProduct, Fin.sum_univ_three]; ring

@[simp] theorem vec3NormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ vec3NormSq v := by
  rw [vec3NormSq_eq_sum]; positivity
@[simp] theorem vec3NormSq_zero : vec3NormSq 0 = 0 := by simp [vec3NormSq_def]
@[simp] theorem vec3NormSq_neg (v : Fin 3 → ℝ) : vec3NormSq (-v) = vec3NormSq v := by
  simp [vec3NormSq_def]
@[simp] theorem vec3NormSq_smul (c : ℝ) (v : Fin 3 → ℝ) :
    vec3NormSq (c • v) = c ^ 2 * vec3NormSq v := by
  simp only [vec3NormSq_eq_sum, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem vec3NormSq_eq_zero (v : Fin 3 → ℝ) : vec3NormSq v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact vec3NormSq_zero⟩
  rw [vec3NormSq_eq_sum] at h
  have h0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i; fin_cases i <;> exact sq_eq_zero_iff.mp (by assumption)

/-- Euclidean norm `Real.sqrt (v ⬝ᵥ v)` of a vector `v : Fin 3 → ℝ`. -/
noncomputable def vec3Norm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

theorem vec3Norm_def (v : Fin 3 → ℝ) : vec3Norm v = Real.sqrt (v ⬝ᵥ v) := rfl
theorem vec3Norm_eq_sqrt_vec3NormSq (v : Fin 3 → ℝ) : vec3Norm v = Real.sqrt (vec3NormSq v) := rfl

@[simp] theorem vec3Norm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vec3Norm v := Real.sqrt_nonneg _
@[simp] theorem vec3Norm_zero : vec3Norm 0 = 0 := by simp [vec3Norm_def]
@[simp] theorem vec3Norm_neg (v : Fin 3 → ℝ) : vec3Norm (-v) = vec3Norm v := by simp [vec3Norm_def]
@[simp] theorem vec3Norm_sq (v : Fin 3 → ℝ) : vec3Norm v ^ 2 = vec3NormSq v := by
  rw [vec3Norm_eq_sqrt_vec3NormSq, Real.sq_sqrt (vec3NormSq_nonneg v)]
@[simp] theorem vec3Norm_eq_zero (v : Fin 3 → ℝ) : vec3Norm v = 0 ↔ v = 0 := by
  rw [vec3Norm_eq_sqrt_vec3NormSq, Real.sqrt_eq_zero (vec3NormSq_nonneg v), vec3NormSq_eq_zero]

/-- Characterization of unit vectors in `Fin 3 → ℝ`. -/
theorem vec3Norm_eq_one_iff (v : Fin 3 → ℝ) : vec3Norm v = 1 ↔ vec3NormSq v = 1 := by
  rw [vec3Norm_eq_sqrt_vec3NormSq]
  constructor
  · intro h
    calc vec3NormSq v = Real.sqrt (vec3NormSq v) ^ 2 := (Real.sq_sqrt (vec3NormSq_nonneg v)).symm
      _ = 1 := by rw [h, one_pow]
  · intro h; rw [h, Real.sqrt_one]

/-- Equivalence between `vec3NormSq v` and the squared `EuclideanSpace ℝ (Fin 3)` norm. -/
theorem vec3NormSq_eq_euclideanNorm_sq (v : Fin 3 → ℝ) :
    vec3NormSq v = ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm v‖ ^ 2 := by
  rw [WithLp.equiv_symm_apply, EuclideanSpace.real_norm_sq_eq, vec3NormSq_eq_sum,
    Fin.sum_univ_three]

/-- Equivalence between `vec3Norm v` and the `EuclideanSpace ℝ (Fin 3)` norm. -/
theorem vec3Norm_eq_euclideanNorm (v : Fin 3 → ℝ) :
    vec3Norm v = ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm v‖ := by
  rw [vec3Norm_eq_sqrt_vec3NormSq, vec3NormSq_eq_euclideanNorm_sq]
  simp

private lemma hasDerivAt_proj_apply {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_dotProduct {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have h0 := (hasDerivAt_proj_apply hu 0).mul (hasDerivAt_proj_apply hv 0)
  have h1 := (hasDerivAt_proj_apply hu 1).mul (hasDerivAt_proj_apply hv 1)
  have h2 := (hasDerivAt_proj_apply hu 2).mul (hasDerivAt_proj_apply hv 2)
  simp only [dotProduct, Fin.sum_univ_three]
  convert (h0.add h1).add h2 using 1
  ring

/-- Time derivative of `vec3NormSq (f s)` along a differentiable curve `f : ℝ → Fin 3 → ℝ`. -/
theorem hasDerivAt_vec3NormSq {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ vec3NormSq (f s)) (2 * (f t ⬝ᵥ f')) t := by
  have hdot := hasDerivAt_dotProduct hf hf
  have hval : f' ⬝ᵥ f t + f t ⬝ᵥ f' = 2 * (f t ⬝ᵥ f') := by
    rw [dotProduct_comm f' (f t), two_mul]
  simpa only [vec3NormSq_def, hval] using hdot

end VectorNorms

/-! ### 2. Spatial differential operators, energy functionals, and effective field -/

section SpatialOperators

/-- Frobenius squared norm of the spatial gradient `∑ i : Fin d, |∂_i m(x)|^2`. -/
noncomputable def spatialGradNormSq {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, vec3NormSq (fderiv ℝ m x (EuclideanSpace.single i 1))

theorem spatialGradNormSq_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradNormSq m x = ∑ i : Fin d, vec3NormSq (fderiv ℝ m x (EuclideanSpace.single i 1)) :=
  rfl

@[simp]
theorem spatialGradNormSq_nonneg {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ spatialGradNormSq m x :=
  Finset.sum_nonneg fun _ _ ↦ vec3NormSq_nonneg _

/-- Componentwise spatial Laplacian `∑ i : Fin d, ∂_i² m(x)`. -/
noncomputable def spatialLaplacian {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y ↦ fderiv ℝ m y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

theorem spatialLaplacian_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian m x = ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ m y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
  rfl

@[simp]
theorem spatialGradNormSq_const {d : ℕ} (c : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradNormSq (fun _ ↦ c) x = 0 := by
  simp [spatialGradNormSq_def, fderiv_const_apply]

@[simp]
theorem spatialLaplacian_const {d : ℕ} (c : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian (fun _ ↦ c) x = 0 := by
  simp [spatialLaplacian_def, fderiv_const_apply]

/-- Lift a 1D spatial field `u : ℝ → Fin 3 → ℝ` to `EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ`. -/
def lift1D (u : ℝ → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ := u (x 0)

theorem lift1D_def (u : ℝ → Fin 3 → ℝ) : lift1D u = fun x ↦ u (x 0) := rfl

@[simp] theorem lift1D_apply (u : ℝ → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    lift1D u x = u (x 0) := rfl

@[simp] theorem lift1D_zero : lift1D (0 : ℝ → Fin 3 → ℝ) = 0 := rfl

private noncomputable def coord0Proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private noncomputable def coord0Lift : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))

private lemma coord0Lift_coord0Proj (x : EuclideanSpace ℝ (Fin 1)) :
    coord0Lift (coord0Proj x) = x := by
  ext i; fin_cases i; simp [coord0Proj, coord0Lift]

/-- Differentiability of `lift1D u` at `x` is equivalent to differentiability of `u` at `x 0`. -/
theorem differentiableAt_lift1D_iff (u : ℝ → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (lift1D u) x ↔ DifferentiableAt ℝ u (x 0) := by
  constructor
  · intro h
    have hcomp : u = lift1D u ∘ coord0Lift := by ext r j; simp [lift1D_apply, coord0Lift]
    rw [hcomp]
    have hx : coord0Lift (x 0) = x := coord0Lift_coord0Proj x
    exact (hx ▸ h).comp (x 0) coord0Lift.differentiableAt
  · intro h
    exact h.comp x coord0Proj.differentiableAt

/-- Directional Fréchet derivative of `lift1D u` along `e₀` equals the 1D derivative of `u`. -/
theorem fderiv_lift1D_single_zero (u : ℝ → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (lift1D u) x (EuclideanSpace.single 0 1) = deriv u (x 0) := by
  by_cases hu : DifferentiableAt ℝ u (x 0)
  · have hder : HasFDerivAt (lift1D u)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u (x 0))).comp coord0Proj) x :=
      hu.hasDerivAt.hasFDerivAt.comp x coord0Proj.hasFDerivAt
    rw [hder.fderiv]
    simp [coord0Proj]
  · have hnot : ¬ DifferentiableAt ℝ (lift1D u) x := by rwa [differentiableAt_lift1D_iff]
    rw [fderiv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hu]
    simp

/-- Specialization of `spatialGradNormSq` to a 1D field lifted to `EuclideanSpace ℝ (Fin 1)`. -/
theorem spatialGradNormSq_lift1D (u : ℝ → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    spatialGradNormSq (lift1D u) x = vec3NormSq (deriv u (x 0)) := by
  rw [spatialGradNormSq_def, Fin.sum_univ_one, fderiv_lift1D_single_zero]

/-- Specialization of `spatialLaplacian` to a 1D field lifted to `EuclideanSpace ℝ (Fin 1)`. -/
theorem spatialLaplacian_lift1D (u : ℝ → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    spatialLaplacian (lift1D u) x = iteratedDeriv 2 u (x 0) := by
  rw [spatialLaplacian_def, Fin.sum_univ_one]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (lift1D u) y (EuclideanSpace.single 0 1)) = lift1D (deriv u) := by
    ext y i; rw [fderiv_lift1D_single_zero, lift1D_apply]
  rw [hfun, fderiv_lift1D_single_zero, iteratedDeriv_succ, iteratedDeriv_one]

/-- The nondimensionalized micromagnetic free energy functional `E[m]` on `Ω`. -/
noncomputable def freeEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε Q : ℝ)
    (h_s h_e m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : ℝ :=
  ε * (∫ x in Ω, spatialGradNormSq m x) +
    Q * (∫ x in Ω, (m x 1) ^ 2 + (m x 2) ^ 2) -
    (∫ x in Ω, h_s x ⬝ᵥ m x) - (∫ x in Ω, h_e x ⬝ᵥ m x)

theorem freeEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε Q : ℝ)
    (h_s h_e m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    freeEnergy Ω ε Q h_s h_e m =
      ε * (∫ x in Ω, spatialGradNormSq m x) +
        Q * (∫ x in Ω, (m x 1) ^ 2 + (m x 2) ^ 2) -
        (∫ x in Ω, h_s x ⬝ᵥ m x) - (∫ x in Ω, h_e x ⬝ᵥ m x) := rfl

/-- Variational free energy with `1/2` normalization on the quadratic exchange and anisotropy
terms so that `effectiveField = - δ E_var / δ m`. -/
noncomputable def variationalFreeEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε Q : ℝ)
    (h_s h_e m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : ℝ :=
  (ε / 2) * (∫ x in Ω, spatialGradNormSq m x) +
    (Q / 2) * (∫ x in Ω, (m x 1) ^ 2 + (m x 2) ^ 2) -
    (∫ x in Ω, h_s x ⬝ᵥ m x) - (∫ x in Ω, h_e x ⬝ᵥ m x)

theorem variationalFreeEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε Q : ℝ)
    (h_s h_e m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    variationalFreeEnergy Ω ε Q h_s h_e m =
      (ε / 2) * (∫ x in Ω, spatialGradNormSq m x) +
        (Q / 2) * (∫ x in Ω, (m x 1) ^ 2 + (m x 2) ^ 2) -
        (∫ x in Ω, h_s x ⬝ᵥ m x) - (∫ x in Ω, h_e x ⬝ᵥ m x) := rfl

/-- Relation between `2 * variationalFreeEnergy` and `freeEnergy`. -/
theorem two_mul_variationalFreeEnergy_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε Q : ℝ)
    (h_s h_e m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    2 * variationalFreeEnergy Ω ε Q h_s h_e m =
      freeEnergy Ω ε Q h_s h_e m - (∫ x in Ω, h_s x ⬝ᵥ m x) - (∫ x in Ω, h_e x ⬝ᵥ m x) := by
  rw [variationalFreeEnergy_def, freeEnergy_def]; ring

/-- Nondimensionalized effective magnetic field
`h_eff = ε Δ m - Q (m_2 e_2 + m_3 e_3) + h_s + h_e`. -/
noncomputable def effectiveField {d : ℕ} (ε Q : ℝ)
    (h_s h_e m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  ε • spatialLaplacian m x - Q • ![0, m x 1, m x 2] + h_s x + h_e x

theorem effectiveField_def {d : ℕ} (ε Q : ℝ)
    (h_s h_e m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    effectiveField ε Q h_s h_e m x =
      ε • spatialLaplacian m x - Q • ![0, m x 1, m x 2] + h_s x + h_e x := rfl

/-- 1D specialization of `effectiveField`. -/
noncomputable def effectiveField1D (ε Q : ℝ) (h_s h_e u : ℝ → Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  ε • iteratedDeriv 2 u x - Q • ![0, u x 1, u x 2] + h_s x + h_e x

theorem effectiveField1D_def (ε Q : ℝ) (h_s h_e u : ℝ → Fin 3 → ℝ) (x : ℝ) :
    effectiveField1D ε Q h_s h_e u x =
      ε • iteratedDeriv 2 u x - Q • ![0, u x 1, u x 2] + h_s x + h_e x := rfl

theorem effectiveField_lift1D (ε Q : ℝ) (h_s h_e u : ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    effectiveField ε Q (lift1D h_s) (lift1D h_e) (lift1D u) x =
      effectiveField1D ε Q h_s h_e u (x 0) := by
  simp [effectiveField_def, effectiveField1D_def, spatialLaplacian_lift1D]

/-- 1D variational free energy on `[0, 1]`. -/
noncomputable def variationalFreeEnergy1D (ε Q : ℝ) (h_s h_e u : ℝ → Fin 3 → ℝ) : ℝ :=
  (ε / 2) * (∫ x in (0 : ℝ)..1, vec3NormSq (deriv u x)) +
    (Q / 2) * (∫ x in (0 : ℝ)..1, (u x 1) ^ 2 + (u x 2) ^ 2) -
    (∫ x in (0 : ℝ)..1, h_s x ⬝ᵥ u x) - (∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ u x)

theorem variationalFreeEnergy1D_def (ε Q : ℝ) (h_s h_e u : ℝ → Fin 3 → ℝ) :
    variationalFreeEnergy1D ε Q h_s h_e u =
      (ε / 2) * (∫ x in (0 : ℝ)..1, vec3NormSq (deriv u x)) +
        (Q / 2) * (∫ x in (0 : ℝ)..1, (u x 1) ^ 2 + (u x 2) ^ 2) -
        (∫ x in (0 : ℝ)..1, h_s x ⬝ᵥ u x) - (∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ u x) := rfl

/-- The `d`-dimensional unit cube `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp] theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

private lemma setIntegral_unitCube_one_lift (F : ℝ → ℝ) :
    ∫ x in unitCube 1, F (x 0) = ∫ t in (0 : ℝ)..1, F t := by
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e2 : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := e1.symm.trans e2
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he_zero : ∀ r : ℝ, (e r) 0 = r := fun _ ↦ rfl
  have hpre : e ⁻¹' unitCube 1 = Set.Icc (0 : ℝ) 1 := by
    ext r; simp [mem_unitCube, he_zero]
  rw [← he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun x ↦ F (x 0)) (unitCube 1),
    hpre]
  simp_rw [he_zero]
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- `variationalFreeEnergy` on `unitCube 1` for a lifted 1D field equals
`variationalFreeEnergy1D`. -/
theorem variationalFreeEnergy_unitCube_one_eq (ε Q : ℝ) (h_s h_e u : ℝ → Fin 3 → ℝ) :
    variationalFreeEnergy (unitCube 1) ε Q (lift1D h_s) (lift1D h_e) (lift1D u) =
      variationalFreeEnergy1D ε Q h_s h_e u := by
  rw [variationalFreeEnergy_def, variationalFreeEnergy1D_def]
  have h1 : (∫ x in unitCube 1, spatialGradNormSq (lift1D u) x) =
      ∫ t in (0 : ℝ)..1, vec3NormSq (deriv u t) := by
    simpa only [spatialGradNormSq_lift1D] using
      setIntegral_unitCube_one_lift (fun t ↦ vec3NormSq (deriv u t))
  have h2 := setIntegral_unitCube_one_lift (fun t ↦ (u t 1) ^ 2 + (u t 2) ^ 2)
  have h3 := setIntegral_unitCube_one_lift (fun t ↦ h_s t ⬝ᵥ u t)
  have h4 := setIntegral_unitCube_one_lift (fun t ↦ h_e t ⬝ᵥ u t)
  simp only [lift1D_apply]
  rw [h1, h2, h3, h4]

end SpatialOperators

/-! ### 3. LLG equation and boundary conditions -/

section LLGAndBoundary

/-- Right-hand side of the nondimensionalized Landau–Lifshitz–Gilbert equation:
`-(m × h_eff) - α (m × (m × h_eff))`. -/
def llgRhs (α : ℝ) (m h_eff : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(m ⨯₃ h_eff) - α • (m ⨯₃ (m ⨯₃ h_eff))

theorem llgRhs_def (α : ℝ) (m h_eff : Fin 3 → ℝ) :
    llgRhs α m h_eff = -(m ⨯₃ h_eff) - α • (m ⨯₃ (m ⨯₃ h_eff)) := rfl

/-- Classical pointwise solution predicate for the LLG equation on `Ω` over time set `T`. -/
def IsLLGSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : Set ℝ) (α : ℝ)
    (h_eff m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ m s x) (llgRhs α (m t x) (h_eff t x)) t

theorem isLLGSolution_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : Set ℝ) (α : ℝ)
    (h_eff m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsLLGSolution Ω T α h_eff m ↔
      ∀ t ∈ T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ m s x) (llgRhs α (m t x) (h_eff t x)) t := Iff.rfl

/-- Forced LLG solution predicate `∂_t m = -(m × h_eff) - α m × (m × h_eff) + f_e`. -/
def IsForcedLLGSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : Set ℝ) (α : ℝ)
    (h_eff f_e m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ m s x) (llgRhs α (m t x) (h_eff t x) + f_e t x) t

theorem isForcedLLGSolution_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : Set ℝ)
    (α : ℝ) (h_eff f_e m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsForcedLLGSolution Ω T α h_eff f_e m ↔
      ∀ t ∈ T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ m s x) (llgRhs α (m t x) (h_eff t x) + f_e t x) t :=
  Iff.rfl

/-- Unforced LLG solutions coincide with forced LLG solutions with zero forcing. -/
theorem isLLGSolution_iff_isForcedLLGSolution_zero {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : Set ℝ) (α : ℝ)
    (h_eff m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsLLGSolution Ω T α h_eff m ↔ IsForcedLLGSolution Ω T α h_eff 0 m := by
  simp [isLLGSolution_iff, isForcedLLGSolution_iff]

/-- Homogeneous Neumann boundary condition `∂m/∂ν = 0` on `frontier Ω` with normal field
`outwardNormal`, requiring boundary differentiability so `fderiv ℝ m x` is not totalized to `0`. -/
def HasHomogeneousNeumannBC {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (outwardNormal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, DifferentiableAt ℝ m x ∧ fderiv ℝ m x (outwardNormal x) = 0

theorem hasHomogeneousNeumannBC_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (outwardNormal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    HasHomogeneousNeumannBC Ω outwardNormal m ↔
      ∀ x ∈ frontier Ω, DifferentiableAt ℝ m x ∧ fderiv ℝ m x (outwardNormal x) = 0 := Iff.rfl

/-- Homogeneous Neumann boundary condition on the faces `x i = 0` and `x i = 1` of the
unit cube `[0, 1]^d`, requiring boundary differentiability at every face point. -/
def HasUnitCubeNeumannBC {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ unitCube d, ∀ i : Fin d, x i = 0 ∨ x i = 1 →
    DifferentiableAt ℝ m x ∧ fderiv ℝ m x (EuclideanSpace.single i 1) = 0

theorem hasUnitCubeNeumannBC_iff {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    HasUnitCubeNeumannBC m ↔
      ∀ x ∈ unitCube d, ∀ i : Fin d, x i = 0 ∨ x i = 1 →
        DifferentiableAt ℝ m x ∧ fderiv ℝ m x (EuclideanSpace.single i 1) = 0 := Iff.rfl

/-- Equivalence of `HasUnitCubeNeumannBC (lift1D u)` with endpoint differentiability and
`deriv u 0 = 0 ∧ deriv u 1 = 0`. -/
theorem hasUnitCubeNeumannBC_lift1D_iff (u : ℝ → Fin 3 → ℝ) :
    HasUnitCubeNeumannBC (lift1D u) ↔
      DifferentiableAt ℝ u 0 ∧ DifferentiableAt ℝ u 1 ∧ deriv u 0 = 0 ∧ deriv u 1 = 0 := by
  constructor
  · intro h
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitCube 1 := fun i ↦ by simp
    have h1_mem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ unitCube 1 := fun i ↦ by
      fin_cases i; simp
    obtain ⟨hd0, hv0⟩ := h 0 h0_mem 0 (Or.inl (by simp))
    obtain ⟨hd1, hv1⟩ := h (EuclideanSpace.single 0 1) h1_mem 0 (Or.inr (by simp))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using (differentiableAt_lift1D_iff u 0).mp hd0
    · simpa using (differentiableAt_lift1D_iff u (EuclideanSpace.single 0 1)).mp hd1
    · simpa [fderiv_lift1D_single_zero] using hv0
    · simpa [fderiv_lift1D_single_zero] using hv1
  · rintro ⟨hd0, hd1, hv0, hv1⟩ x _ i hi
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine ⟨?_, ?_⟩
    · rw [differentiableAt_lift1D_iff]
      rcases hi with hx | hx
      · rwa [hx]
      · rwa [hx]
    · rw [fderiv_lift1D_single_zero]
      rcases hi with hx | hx <;> simp [hx, hv0, hv1]

/-- Equivalence of `HasHomogeneousNeumannBC` on `unitCube 1` with endpoint differentiability and
`deriv u 0 = 0 ∧ deriv u 1 = 0`. -/
theorem hasHomogeneousNeumannBC_unitCube_one_iff (u : ℝ → Fin 3 → ℝ) :
    HasHomogeneousNeumannBC (unitCube 1)
        (fun x ↦ if x 0 = 0 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1)
        (lift1D u) ↔
      DifferentiableAt ℝ u 0 ∧ DifferentiableAt ℝ u 1 ∧ deriv u 0 = 0 ∧ deriv u 1 = 0 := by
  have hfront : frontier (unitCube 1) = {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0 ∨ x 0 = 1} := by
    let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      (PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)).trans (Homeomorph.funUnique (Fin 1) ℝ)
    have hpre : unitCube 1 = e ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [mem_unitCube, Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun hx ↦ hx 0, fun hx i ↦ Subsingleton.elim i 0 ▸ hx⟩
    rw [hpre, ← e.preimage_frontier, frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    rfl
  constructor
  · intro h
    obtain ⟨hd0, hv0⟩ := h 0 (by rw [hfront]; simp)
    obtain ⟨hd1, hv1⟩ := h (EuclideanSpace.single 0 1) (by rw [hfront]; simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using (differentiableAt_lift1D_iff u 0).mp hd0
    · simpa using (differentiableAt_lift1D_iff u (EuclideanSpace.single 0 1)).mp hd1
    · simpa [fderiv_lift1D_single_zero] using hv0
    · simpa [fderiv_lift1D_single_zero] using hv1
  · rintro ⟨hd0, hd1, hv0, hv1⟩ x hx
    rw [hfront] at hx
    refine ⟨?_, ?_⟩
    · rw [differentiableAt_lift1D_iff]
      rcases hx with hx | hx
      · rwa [hx]
      · rwa [hx]
    · rcases hx with hx | hx <;> simp [hx, fderiv_lift1D_single_zero, hv0, hv1]

end LLGAndBoundary

/-! ### 4. Structural conservation and dissipation laws -/

section StructuralLaws

/-- Orthogonality of the LLG vector field to the magnetization: `m ⬝ᵥ llgRhs α m h_eff = 0`. -/
theorem llgRhs_dot_self_eq_zero (α : ℝ) (m h_eff : Fin 3 → ℝ) :
    m ⬝ᵥ llgRhs α m h_eff = 0 := by
  rw [llgRhs_def, dotProduct_sub, dotProduct_neg, dotProduct_smul,
    dot_self_cross, dot_self_cross, neg_zero, smul_zero, sub_zero]

/-- Pointwise time-derivative of `vec3NormSq (m s x)` vanishes along any LLG velocity. -/
theorem llg_hasDerivAt_norm_sq_eq_zero {d : ℕ} {α : ℝ}
    {h_eff m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hm : HasDerivAt (fun s ↦ m s x) (llgRhs α (m t x) (h_eff t x)) t) :
    HasDerivAt (fun s ↦ vec3NormSq (m s x)) 0 t := by
  have h := hasDerivAt_vec3NormSq hm
  rwa [llgRhs_dot_self_eq_zero, mul_zero] at h

/-- Pointwise conservation of squared magnetization magnitude on any convex time domain `T`. -/
theorem llg_norm_sq_const {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : Set ℝ}
    (hT : Convex ℝ T) {α : ℝ} {h_eff m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hsol : IsLLGSolution Ω T α h_eff m) :
    ∀ x ∈ Ω, ∀ t ∈ T, ∀ t₀ ∈ T, vec3NormSq (m t x) = vec3NormSq (m t₀ x) := by
  intro x hx t ht t₀ ht₀
  have hzero : ∀ s ∈ T, HasFDerivWithinAt (fun r ↦ vec3NormSq (m r x))
      (0 : ℝ →L[ℝ] ℝ) T s := fun s hs ↦ by
    have hds : HasFDerivWithinAt (fun r ↦ vec3NormSq (m r x))
        (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) T s :=
      (llg_hasDerivAt_norm_sq_eq_zero (hsol s hs x hx)).hasFDerivAt.hasFDerivWithinAt
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hds
  have hbound : ∀ s ∈ T, ‖(0 : ℝ →L[ℝ] ℝ)‖ ≤ 0 := fun _ _ ↦ by simp
  have hle := hT.norm_image_sub_le_of_norm_hasFDerivWithin_le hzero hbound ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Unit-sphere invariance: if `|m(t₀, x)| = 1` then `|m(t, x)| = 1` for all `t ∈ T`. -/
theorem llg_unit_sphere_preserved {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : Set ℝ}
    (hT : Convex ℝ T) {α : ℝ} {h_eff m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hsol : IsLLGSolution Ω T α h_eff m) :
    ∀ x ∈ Ω, ∀ t ∈ T, ∀ t₀ ∈ T, vec3Norm (m t₀ x) = 1 → vec3Norm (m t x) = 1 := by
  intro x hx t ht t₀ ht₀ hnorm
  rw [vec3Norm_eq_one_iff] at hnorm ⊢
  rw [llg_norm_sq_const hT hsol x hx t ht t₀ ht₀, hnorm]

/-- Energy-dissipation alignment identity:
`llgRhs α m h_eff ⬝ᵥ h_eff = α * vec3NormSq (m ⨯₃ h_eff)`. -/
theorem llgRhs_dot_h_eff (α : ℝ) (m h_eff : Fin 3 → ℝ) :
    llgRhs α m h_eff ⬝ᵥ h_eff = α * vec3NormSq (m ⨯₃ h_eff) := by
  rw [llgRhs_def, sub_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have h1 : (m ⨯₃ h_eff) ⬝ᵥ h_eff = 0 := by rw [dotProduct_comm, dot_cross_self]
  have h2 : (m ⨯₃ (m ⨯₃ h_eff)) ⬝ᵥ h_eff = -vec3NormSq (m ⨯₃ h_eff) := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← cross_anticomm m h_eff, dotProduct_neg, vec3NormSq_def]
  rw [h1, h2]
  ring

/-- Nonnegativity of `llgRhs α m h_eff ⬝ᵥ h_eff` for nonnegative damping `0 ≤ α`. -/
theorem llgRhs_dot_h_eff_nonneg {α : ℝ} (hα : 0 ≤ α) (m h_eff : Fin 3 → ℝ) :
    0 ≤ llgRhs α m h_eff ⬝ᵥ h_eff := by
  rw [llgRhs_dot_h_eff]
  exact mul_nonneg hα (vec3NormSq_nonneg _)

end StructuralLaws

end Papers.arxiv_2606_28113
