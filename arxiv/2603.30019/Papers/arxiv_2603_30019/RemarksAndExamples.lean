module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Reich, "A McKean-Pontrygin
   maximum principle for entropic-regularized optimal transport", arXiv:2603.30019,
   https://arxiv.org/abs/2603.30019v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30019.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral

/-!
# Generalized SDEs, Vector-Potential Regularization, and Gaussian IPF Examples

This module formalizes the remaining specializations, remarks, and examples in Sections 1--2
of Sebastian Reich, *"A McKean--Pontrygin maximum principle for entropic-regularized optimal
transport"* (`arXiv:2603.30019`, lines 50--67 and 200--235).

## Main declarations

- `generalControlledDrift`, `underdampedLangevinDrift`, `underdampedLangevinControlMatrix`,
  `underdampedLangevinDiffusion`: general drift-control SDE (equation (4)) and controlled
  underdamped Langevin block operators (equation (5)) with degenerate positive semidefinite
  diffusion.
- `spatialJacobian`, `vectorPotentialHamiltonian`, `adjointMatchingPenalty`, and
  `barotropicFluidHamiltonian`: Remark 1 vector-valued potential formulation
  (equations (24)--(26)), proving that `Ψ = ∇_x ψ` recovers the scalar Hamiltonian, that
  stationarity wrt `Ψ` gives `β_t + Σ ∇_x log ρ_t = 0`, and that adding the quadratic penalty
  `(γ / 2) ∫ ‖P - Ψ(X)‖² dρ₀` leaves all first variations unchanged on `P = Ψ(X)`.
- `stdNormalDensity`, `ipfStepOnePotential`, `ipfPotentialSeq`,
  `spatialGrad_ipfStepOnePotential_eq`, and `spatialGrad_ipfPotentialSeq_fixedPoint`: Example 1
  iterative proportional fitting (Sinkhorn) sequence for a standard Gaussian target `N(0, I)`
  (equations (27)--(28)).

## Source correspondence

- Equations (4)--(5): `generalControlledDrift`, `underdampedLangevinDrift`,
  `underdampedLangevinControlMatrix`, `underdampedLangevinDiffusion`.
- Remark 1, equations (24)--(26): `vectorPotentialHamiltonian`, `adjointMatchingPenalty`,
  `hasDerivAt_vectorPotentialHamiltonian_Psi`,
  `adjointMatchingPenalty_hasDerivAt_zero_on_manifold`, `barotropicFluidHamiltonian`.
- Example 1, equations (27)--(28): `stdNormalDensity`, `ipfStepOnePotential`,
  `spatialGrad_ipfStepOnePotential_eq`, `ipfPotentialSeq`, `ipfPotentialSeq_succ`,
  `spatialGrad_ipfPotentialSeq_fixedPoint`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2603_30019

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped InnerProductSpace Gradient BigOperators

section GeneralizedSDEAndLangevin

/-- General controlled drift `b(x) + G u` for `b : ℝ^{d_x} → ℝ^{d_x}` and
`G ∈ ℝ^{d_x × d_u}` (equation (4)). -/
noncomputable def generalControlledDrift {dx du : ℕ}
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : Matrix (Fin dx) (Fin du) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin dx) :=
  b x + WithLp.toLp 2 (G *ᵥ u.ofLp)

/-- Controlled underdamped Langevin drift `b(q, v) = (v, 0)` on `ℝ^d × ℝ^d` (equation (5)). -/
noncomputable def underdampedLangevinDrift (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  WithLp.toLp 2 (Fin.addCases (fun i : Fin d ↦ x (Fin.natAdd d i)) (fun _ : Fin d ↦ 0))

/-- Underdamped Langevin control input matrix `G = (0; I) ∈ ℝ^{(d+d) × d}` (equation (5)). -/
def underdampedLangevinControlMatrix (d : ℕ) : Matrix (Fin (d + d)) (Fin d) ℝ :=
  Matrix.of fun (r : Fin (d + d)) (j : Fin d) ↦
    Fin.addCases (fun _ : Fin d ↦ (0 : ℝ)) (fun i : Fin d ↦ if i = j then 1 else 0) r

/-- Underdamped Langevin diffusion matrix `Σ = diag(0, σ̃ I) ∈ ℝ^{(d+d) × (d+d)}`
(equation (5)). -/
def underdampedLangevinDiffusion (d : ℕ) (σ : ℝ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.of fun r c : Fin (d + d) ↦
    Fin.addCases
      (fun _ : Fin d ↦ (0 : ℝ))
      (fun i : Fin d ↦
        Fin.addCases (fun _ : Fin d ↦ (0 : ℝ)) (fun j : Fin d ↦ if i = j then σ else 0) c)
      r

theorem underdampedLangevin_drift_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + d))) :
    (∀ i : Fin d, underdampedLangevinDrift d x (Fin.castAdd d i) = x (Fin.natAdd d i)) ∧
    (∀ i : Fin d, underdampedLangevinDrift d x (Fin.natAdd d i) = 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [underdampedLangevinDrift, PiLp.toLp_apply, Fin.addCases_left]
  · simp only [underdampedLangevinDrift, PiLp.toLp_apply, Fin.addCases_right]

theorem underdampedLangevin_control_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + d))) (u : EuclideanSpace ℝ (Fin d)) :
    let drift := generalControlledDrift (underdampedLangevinDrift d)
      (underdampedLangevinControlMatrix d) x u
    (∀ i : Fin d, drift (Fin.castAdd d i) = x (Fin.natAdd d i)) ∧
    (∀ i : Fin d, drift (Fin.natAdd d i) = u i) := by
  intro drift
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [drift, generalControlledDrift, underdampedLangevinDrift,
      underdampedLangevinControlMatrix, PiLp.add_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.addCases_left, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [drift, generalControlledDrift, underdampedLangevinDrift,
      underdampedLangevinControlMatrix, PiLp.add_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.addCases_right, zero_add, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp

theorem underdampedLangevin_diffusion_isSymm (d : ℕ) (σ : ℝ) :
    (underdampedLangevinDiffusion d σ).IsSymm := by
  ext r c
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r <;>
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c <;>
    simp only [underdampedLangevinDiffusion, Matrix.transpose_apply, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right, eq_comm]

theorem underdampedLangevin_diffusion_quadForm (d : ℕ) (σ : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + d))) :
    inner ℝ w (matVec (underdampedLangevinDiffusion d σ) w) =
      σ * ∑ j : Fin d, (w (Fin.natAdd d j)) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply,
    Fin.sum_univ_add, underdampedLangevinDiffusion, Matrix.of_apply,
    Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

theorem underdampedLangevin_diffusion_nonneg (d : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (w : EuclideanSpace ℝ (Fin (d + d))) :
    0 ≤ inner ℝ w (matVec (underdampedLangevinDiffusion d σ) w) := by
  rw [underdampedLangevin_diffusion_quadForm]
  exact mul_nonneg hσ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

end GeneralizedSDEAndLangevin

section VectorPotentialRemark

variable {d : ℕ}

/-- Spatial Jacobian matrix `(D_x Ψ(x))_{i, j} = ∂_{x_j} Ψ_i(x)` of a vector field
`Ψ : ℝ^d → ℝ^d`. -/
noncomputable def spatialJacobian
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦ fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single j 1)

theorem spatialJacobian_def
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialJacobian Ψ x =
      Matrix.of fun i j : Fin d ↦ fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single j 1) := by
  unfold spatialJacobian
  rfl

@[simp]
theorem spatialJacobian_apply
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    spatialJacobian Ψ x i j = fderiv ℝ (fun y ↦ Ψ y i) x (EuclideanSpace.single j 1) := by
  simp [spatialJacobian_def]

/-- When `Ψ = ∇_x ψ` for a twice-differentiable scalar function `ψ`, its spatial Jacobian
coincides with the spatial Hessian `D_x² ψ`. -/
theorem spatialJacobian_spatialGrad_eq_spatialHessian
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    spatialJacobian (spatialGrad ψ) x = spatialHessian ψ x := by
  ext i j
  rw [spatialJacobian_apply, spatialHessian_apply]
  have hfun : (fun y ↦ spatialGrad ψ y i) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ ψ := by
    ext y
    exact spatialGrad_apply ψ y i
  have heval :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x hψ.hasFDerivAt
  rw [hfun, heval.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private noncomputable def coordCLM' (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i ∘L
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private noncomputable def matVecCLM' (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
    (Matrix.toLin' A).toContinuousLinearMap ∘L
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private theorem matVecCLM'_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecCLM' A v = matVec A v := by
  ext i
  simp [matVecCLM', matVec_apply, Matrix.mulVec, dotProduct]

private theorem matVec_smul_right' (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVec A (c • v) = c • matVec A v := by
  ext i
  simp only [matVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem continuous_finset_sum' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasCompactSupport_of_eq_zero {α β : Type*} [TopologicalSpace α] [R1Space α] [Zero β]
    {f : α → β} {K : Set α} (hK : IsCompact K) (hsupp : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
  by_contra hxK
  exact hx (hsupp x hxK)

private theorem spatialJacobian_add
    {Ψ Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hΨ : DifferentiableAt ℝ Ψ x) (hΦ : DifferentiableAt ℝ Φ x) :
    spatialJacobian (fun y ↦ Ψ y + Φ y) x = spatialJacobian Ψ x + spatialJacobian Φ x := by
  ext i j
  simp only [spatialJacobian_apply, Matrix.add_apply]
  have h1 : DifferentiableAt ℝ (fun y ↦ Ψ y i) x := (coordCLM' d i).differentiableAt.comp x hΨ
  have h2 : DifferentiableAt ℝ (fun y ↦ Φ y i) x := (coordCLM' d i).differentiableAt.comp x hΦ
  have hsum : (fun y ↦ (Ψ y + Φ y) i) = (fun y ↦ Ψ y i) + fun y ↦ Φ y i := rfl
  rw [hsum, fderiv_add h1 h2, add_apply]

private theorem spatialJacobian_smul
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hΦ : DifferentiableAt ℝ Φ x) :
    spatialJacobian (fun y ↦ c • Φ y) x = c • spatialJacobian Φ x := by
  ext i j
  simp only [spatialJacobian_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℝ (fun y ↦ Φ y i) x := (coordCLM' d i).differentiableAt.comp x hΦ
  have hsm : (fun y ↦ (c • Φ y) i) = c • fun y ↦ Φ y i := rfl
  rw [hsm, fderiv_const_smul h1, smul_apply, smul_eq_mul]

/-- Modified Hamiltonian with vector-valued potential `Ψ : ℝ^d → ℝ^d`
(Remark 1, equation (24)):
`ℋ(X, P, U, β, Ψ) = ∫ (⟨P, U⟩ + Σ : D_x Ψ(X) - (1 / 2) ‖U‖_R² + ⟨β, P - Ψ(X)⟩) dρ₀`. -/
noncomputable def vectorPotentialHamiltonian
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U β Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ a, (inner ℝ (P a) (U a) + frobeniusInner S (spatialJacobian Ψ (X a)) -
    (1 / 2 : ℝ) * weightedNormSq R (U a) +
    inner ℝ (β (X a)) (P a - Ψ (X a))) ∂ρ₀

theorem vectorPotentialHamiltonian_def
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U β Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vectorPotentialHamiltonian R S ρ₀ X P U β Ψ =
      ∫ a, (inner ℝ (P a) (U a) + frobeniusInner S (spatialJacobian Ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - Ψ (X a))) ∂ρ₀ := by
  unfold vectorPotentialHamiltonian
  rfl

/-- Specializing `Ψ = ∇_x ψ` in `vectorPotentialHamiltonian` recovers the scalar-potential
Hamiltonian `hamiltonian` (equations (10) and (24)). -/
theorem vectorPotentialHamiltonian_spatialGrad_eq
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ x, DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    vectorPotentialHamiltonian R S ρ₀ X P U β (spatialGrad ψ) =
      hamiltonian R S ρ₀ X P U β ψ := by
  rw [vectorPotentialHamiltonian_def, hamiltonian_def]
  simp_rw [fun x ↦ spatialJacobian_spatialGrad_eq_spatialHessian (hψ x)]

/-- Integration-by-parts identity for the Jacobian trace `∫ Σ : D_x Φ(X(a)) dρ₀(a)` against a
positive `C¹` pushforward density `ρ`:
`∫ Σ : D_x Φ(X(a)) dρ₀(a) = -∫ ⟨Σ ∇_x ρ(x), Φ(x)⟩ dx = -∫ ⟨ρ(x) Σ ∇_x log ρ(x), Φ(x)⟩ dx`. -/
theorem integral_frobenius_jacobian_eq
    {S : Matrix (Fin d) (Fin d) ℝ}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {X Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : AEMeasurable X ρ₀)
    (hlaw : HasPushforwardLaw X ρ₀ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_cs : HasCompactSupport Φ) :
    (∫ a, frobeniusInner S (spatialJacobian Φ (X a)) ∂ρ₀) =
      -∫ x, inner ℝ (ρ x • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)) (Φ x) := by
  have hcont_jac : Continuous (fun x ↦ frobeniusInner S (spatialJacobian Φ x)) := by
    have heq : (fun x ↦ frobeniusInner S (spatialJacobian Φ x)) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          S i j * fderiv ℝ (fun y ↦ Φ y i) x (EuclideanSpace.single j 1) := by
      ext x
      simp only [frobeniusInner_apply, spatialJacobian_apply]
    rw [heq]
    refine continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_finset_sum' Finset.univ fun j _ ↦ ?_
    refine continuous_const.mul ?_
    have hci : ContDiff ℝ 1 (fun y ↦ Φ y i) := (coordCLM' d i).contDiff.comp hΦ
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      (hci.continuous_fderiv one_ne_zero)
  have hcoe : (fun x ↦ ENNReal.ofReal (ρ x)) = fun x ↦ (Real.toNNReal (ρ x) : ENNReal) := rfl
  rw [hlaw.integral_comp hX hcont_jac.aestronglyMeasurable, hcoe,
    integral_withDensity_eq_integral_smul hρ.continuous.measurable.real_toNNReal]
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 fun j : Fin d ↦ ∑ i : Fin d, ρ x * S i j * Φ x i
  have hw_cd : ContDiff ℝ 1 w := by
    have heq : w = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun x (j : Fin d) ↦ ∑ i : Fin d, ρ x * S i j * Φ x i := rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
    refine ContDiff.sum fun i _ ↦ ?_
    have hci : ContDiff ℝ 1 (fun x ↦ Φ x i) := (coordCLM' d i).contDiff.comp hΦ
    exact (hρ.mul contDiff_const).mul hci
  have hw_cs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact hΦ_cs fun x hx ↦ ?_
    by_contra hnot
    have hΦ0 : Φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    ext j
    simp [w, hΦ0]
  have hdiv_w : ∀ x, spatialDiv w x =
      inner ℝ (matVec S (spatialGrad ρ x)) (Φ x) +
        ρ x * frobeniusInner S (spatialJacobian Φ x) := by
    intro x
    simp only [spatialDiv_def, w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      matVec_apply, spatialGrad_apply, frobeniusInner_apply, spatialJacobian_apply]
    have hterm : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ ∑ i : Fin d, ρ y * S i j * Φ y i) x (EuclideanSpace.single j 1) =
          ∑ i : Fin d, (fderiv ℝ ρ x (EuclideanSpace.single j 1) * S i j * Φ x i +
            ρ x * S i j * fderiv ℝ (fun y ↦ Φ y i) x (EuclideanSpace.single j 1)) := by
      intro j
      have hd_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℝ (fun y ↦ ρ y * S i j * Φ y i) x := fun i _ ↦
        ((hρ.differentiable one_ne_zero x).mul (differentiableAt_const _)).mul
          ((coordCLM' d i).differentiableAt.comp x (hΦ.differentiable one_ne_zero x))
      rw [fderiv_fun_sum hd_i, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : DifferentiableAt ℝ (fun y ↦ ρ y * S i j) x :=
        (hρ.differentiable one_ne_zero x).mul (differentiableAt_const _)
      have h2 : DifferentiableAt ℝ (fun y ↦ Φ y i) x :=
        (coordCLM' d i).differentiableAt.comp x (hΦ.differentiable one_ne_zero x)
      change fderiv ℝ ((fun y ↦ ρ y * S i j) * fun y ↦ Φ y i) x (EuclideanSpace.single j 1) = _
      rw [fderiv_mul h1 h2, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_mul_const (hρ.differentiable one_ne_zero x), smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiv_zero : ∫ x, spatialDiv w x = 0 := by
    let f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun x i ↦ w x i
    have hf : ContDiff ℝ 1 f := contDiff_pi.mpr fun i ↦ (coordCLM' d i).contDiff.comp hw_cd
    have hfc : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact hw_cs fun x hx ↦ ?_
      by_contra hnot
      have hw0 : w x = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hx
      funext i
      simp [f, hw0]
    have hdiv := (TauCeti.PDE.integral_divergence_euclideanSpace_eq_zero hf hfc).2
    have heq : (fun x ↦ spatialDiv w x) =
        fun x ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) := by
      ext x
      rw [spatialDiv_def]
    rw [heq]
    exact hdiv
  have hgradρ_cont : Continuous (fun x ↦ matVec S (spatialGrad ρ x)) := by
    have hpi : Continuous (fun y (i : Fin d) ↦ fderiv ℝ ρ y (EuclideanSpace.single i 1)) := by
      rw [continuous_pi_iff]
      intro i
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        ((hρ.fderiv_right (m := 0) (by norm_num)).continuous)
    have hg_cont : Continuous (spatialGrad ρ) := by
      have heq : spatialGrad ρ = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
          fun y (i : Fin d) ↦ fderiv ℝ ρ y (EuclideanSpace.single i 1) := by
        ext y i
        exact spatialGrad_apply ρ y i
      rw [heq]
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpi
    have hfun : (fun x ↦ matVec S (spatialGrad ρ x)) = matVecCLM' S ∘ spatialGrad ρ :=
      funext fun x ↦ (matVecCLM'_apply S (spatialGrad ρ x)).symm
    rw [hfun]
    exact (matVecCLM' S).continuous.comp hg_cont
  have hint1 : Integrable (fun x ↦ inner ℝ (matVec S (spatialGrad ρ x)) (Φ x)) :=
    (hgradρ_cont.inner hΦ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero hΦ_cs fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hint2 : Integrable (fun x ↦ ρ x * frobeniusInner S (spatialJacobian Φ x)) :=
    (hρ.continuous.mul hcont_jac).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero hΦ_cs fun x hx ↦ by
        have hev : Φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        have h0 : ∀ i j, fderiv ℝ (fun y ↦ Φ y i) x (EuclideanSpace.single j 1) = 0 := by
          intro i j
          have hi : (fun y ↦ Φ y i) =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [hy]
          simp [hi.fderiv_eq]
        simp [h0])
  simp_rw [hdiv_w] at hdiv_zero
  rw [integral_add hint1 hint2] at hdiv_zero
  have hlog_eq : (fun x ↦ inner ℝ (ρ x • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)) (Φ x)) =
      fun x ↦ inner ℝ (matVec S (spatialGrad ρ x)) (Φ x) := by
    ext x
    rw [← matVec_smul_right', smul_spatialGrad_log (hρ.differentiable one_ne_zero x) (hpos x)]
  have hsmul_eq :
      (∫ x, Real.toNNReal (ρ x) • frobeniusInner S (spatialJacobian Φ x)) =
      ∫ x, ρ x * frobeniusInner S (spatialJacobian Φ x) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change max (ρ x) 0 * frobeniusInner S (spatialJacobian Φ x) = _
    rw [max_eq_left (hpos x).le]
  rw [hlog_eq, hsmul_eq]
  linarith

/-- Directional derivative of `vectorPotentialHamiltonian` with respect to the vector-valued
potential `Ψ` along smooth compactly supported variations `δΨ` (Remark 1, equation (25)). -/
theorem hasDerivAt_vectorPotentialHamiltonian_Psi
    {R S : Matrix (Fin d) (Fin d) ℝ}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {X P U β Ψ δΨ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : AEMeasurable X ρ₀)
    (hlaw : HasPushforwardLaw X ρ₀ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    (hβ : Continuous β)
    (hΨ : ContDiff ℝ 1 Ψ) (hδΨ : ContDiff ℝ 1 δΨ) (hδΨ_cs : HasCompactSupport δΨ)
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialJacobian Ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - Ψ (X a))) ρ₀)
    (hint₁ : Integrable (fun a ↦
      frobeniusInner S (spatialJacobian δΨ (X a)) - inner ℝ (β (X a)) (δΨ (X a))) ρ₀) :
    HasDerivAt
      (fun ε : ℝ ↦ vectorPotentialHamiltonian R S ρ₀ X P U β (fun x ↦ Ψ x + ε • δΨ x))
      (-∫ x, inner ℝ (ρ x • (β x + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)))
        (δΨ x)) 0 := by
  have hexp : ∀ ε : ℝ,
      vectorPotentialHamiltonian R S ρ₀ X P U β (fun x ↦ Ψ x + ε • δΨ x) =
        vectorPotentialHamiltonian R S ρ₀ X P U β Ψ +
          ε * ∫ a, (frobeniusInner S (spatialJacobian δΨ (X a)) -
            inner ℝ (β (X a)) (δΨ (X a))) ∂ρ₀ := by
    intro ε
    rw [vectorPotentialHamiltonian_def, vectorPotentialHamiltonian_def, ← integral_const_mul,
      ← integral_add hint₀ (hint₁.const_mul ε)]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [spatialJacobian_add (Φ := fun y ↦ ε • δΨ y) (hΨ.differentiable one_ne_zero _)
        ((hδΨ.differentiable one_ne_zero _).const_smul ε),
      spatialJacobian_smul ε (hδΨ.differentiable one_ne_zero _),
      frobeniusInner_add_right, frobeniusInner_smul_right]
    simp only [inner_sub_right, inner_add_right, inner_smul_right]
    ring
  have hibp : (∫ a, (frobeniusInner S (spatialJacobian δΨ (X a)) -
      inner ℝ (β (X a)) (δΨ (X a))) ∂ρ₀) =
      -∫ x, inner ℝ (ρ x • (β x + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)))
        (δΨ x) := by
    have hint_j : Integrable (fun a ↦ frobeniusInner S (spatialJacobian δΨ (X a))) ρ₀ := by
      have hcont_j : Continuous (fun x ↦ frobeniusInner S (spatialJacobian δΨ x)) := by
        have heq : (fun x ↦ frobeniusInner S (spatialJacobian δΨ x)) =
            fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
              S i j * fderiv ℝ (fun y ↦ δΨ y i) x (EuclideanSpace.single j 1) := by
          ext x
          simp only [frobeniusInner_apply, spatialJacobian_apply]
        rw [heq]
        refine continuous_finset_sum' Finset.univ fun i _ ↦
          continuous_finset_sum' Finset.univ fun j _ ↦ ?_
        refine continuous_const.mul ?_
        have hci : ContDiff ℝ 1 (fun y ↦ δΨ y i) := (coordCLM' d i).contDiff.comp hδΨ
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
          (hci.continuous_fderiv one_ne_zero)
      have hint_w : Integrable (fun x ↦ frobeniusInner S (spatialJacobian δΨ x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) := by
        rw [integrable_withDensity_iff hρ.continuous.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (hpos _).le]
        have hcs : HasCompactSupport (fun x ↦ frobeniusInner S (spatialJacobian δΨ x) * ρ x) := by
          refine HasCompactSupport.of_support_subset_isCompact hδΨ_cs fun x hx ↦ ?_
          by_contra hnot
          have hev : δΨ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          have h0 : ∀ i j, fderiv ℝ (fun y ↦ δΨ y i) x (EuclideanSpace.single j 1) = 0 := by
            intro i j
            have hi : (fun y ↦ δΨ y i) =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [hy]
            simp [hi.fderiv_eq]
          simp [h0] at hx
        exact (hcont_j.mul hρ.continuous).integrable_of_hasCompactSupport hcs
      have hlaw' : Measure.map X ρ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) :=
        (hasPushforwardLaw_iff X ρ₀ _).mp hlaw
      rw [← hlaw'] at hint_w
      exact hint_w.comp_aemeasurable hX
    have hint_b : Integrable (fun a ↦ inner ℝ (β (X a)) (δΨ (X a))) ρ₀ := by
      convert hint_j.sub hint₁ using 1
      ext a
      simp only [Pi.sub_apply]
      ring
    have hcoe : (fun x ↦ ENNReal.ofReal (ρ x)) = fun x ↦ (Real.toNNReal (ρ x) : ENNReal) := rfl
    rw [integral_sub hint_j hint_b,
      integral_frobenius_jacobian_eq hX hlaw hρ hpos hδΨ hδΨ_cs,
      hlaw.integral_comp hX (hβ.inner hδΨ.continuous).aestronglyMeasurable, hcoe,
      integral_withDensity_eq_integral_smul hρ.continuous.measurable.real_toNNReal]
    have hgradρ_cont : Continuous (fun x ↦ matVec S (spatialGrad ρ x)) := by
      have hpi : Continuous (fun y (i : Fin d) ↦ fderiv ℝ ρ y (EuclideanSpace.single i 1)) := by
        rw [continuous_pi_iff]
        intro i
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
          ((hρ.fderiv_right (m := 0) (by norm_num)).continuous)
      have hg_cont : Continuous (spatialGrad ρ) := by
        have heq : spatialGrad ρ = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
            fun y (i : Fin d) ↦ fderiv ℝ ρ y (EuclideanSpace.single i 1) := by
          ext y i
          exact spatialGrad_apply ρ y i
        rw [heq]
        exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpi
      have hfun : (fun x ↦ matVec S (spatialGrad ρ x)) = matVecCLM' S ∘ spatialGrad ρ :=
        funext fun x ↦ (matVecCLM'_apply S (spatialGrad ρ x)).symm
      rw [hfun]
      exact (matVecCLM' S).continuous.comp hg_cont
    have hint1 : Integrable (fun x ↦ inner ℝ (matVec S (spatialGrad ρ x)) (δΨ x)) :=
      (hgradρ_cont.inner hδΨ.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_of_eq_zero hδΨ_cs fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have hint2 : Integrable (fun x ↦ Real.toNNReal (ρ x) • inner ℝ (β x) (δΨ x)) := by
      have heq : (fun x ↦ Real.toNNReal (ρ x) • inner ℝ (β x) (δΨ x)) =
          fun x ↦ ρ x * inner ℝ (β x) (δΨ x) := by
        ext x
        change max (ρ x) 0 * inner ℝ (β x) (δΨ x) = _
        rw [max_eq_left (hpos x).le]
      rw [heq]
      exact (hρ.continuous.mul (hβ.inner hδΨ.continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_eq_zero hδΨ_cs fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have hlog_x : ∀ x,
        inner ℝ (ρ x • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)) (δΨ x) =
        inner ℝ (matVec S (spatialGrad ρ x)) (δΨ x) := by
      intro x
      rw [← matVec_smul_right', smul_spatialGrad_log (hρ.differentiable one_ne_zero x) (hpos x)]
    have hsum_fn : ∀ x,
        inner ℝ (ρ x • (β x + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x))) (δΨ x) =
        inner ℝ (matVec S (spatialGrad ρ x)) (δΨ x) +
          Real.toNNReal (ρ x) • inner ℝ (β x) (δΨ x) := by
      intro x
      have hnn : Real.toNNReal (ρ x) • inner ℝ (β x) (δΨ x) = ρ x * inner ℝ (β x) (δΨ x) := by
        change max (ρ x) 0 * inner ℝ (β x) (δΨ x) = _
        rw [max_eq_left (hpos x).le]
      rw [smul_add, inner_add_left, hlog_x x, hnn, inner_smul_left, conj_trivial, add_comm]
    simp_rw [hlog_x, hsum_fn]
    rw [integral_add hint1 hint2]
    ring
  have hlin : HasDerivAt
      (fun ε : ℝ ↦ vectorPotentialHamiltonian R S ρ₀ X P U β Ψ +
        ε * (-∫ x, inner ℝ (ρ x • (β x + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)))
          (δΨ x)))
      (-∫ x, inner ℝ (ρ x • (β x + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)))
        (δΨ x)) 0 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const
        (-∫ x, inner ℝ (ρ x • (β x + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)))
          (δΨ x))).const_add (vectorPotentialHamiltonian R S ρ₀ X P U β Ψ)
  refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [hexp, hibp]

/-- Adjoint-matching quadratic penalty `𝒥(Ψ) = (γ / 2) ∫ ‖P - Ψ(X)‖² dρ₀`
(Remark 1, equation (26)). -/
noncomputable def adjointMatchingPenalty
    (γ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (γ / 2 : ℝ) * ∫ a, inner ℝ (P a - Ψ (X a)) (P a - Ψ (X a)) ∂ρ₀

theorem adjointMatchingPenalty_nonneg
    {γ : ℝ} (hγ : 0 ≤ γ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ adjointMatchingPenalty γ ρ₀ X P Ψ := by
  unfold adjointMatchingPenalty
  exact mul_nonneg (by positivity) (integral_nonneg fun a ↦ real_inner_self_nonneg)

/-- Adding `adjointMatchingPenalty` to `vectorPotentialHamiltonian` has vanishing first
variation along the constraint manifold `P = Ψ(X)`, so it leaves all resulting equations of
motion unchanged (Remark 1, line 215). -/
theorem adjointMatchingPenalty_hasDerivAt_zero_on_manifold
    (γ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hmanifold : ∀ a, P a = Ψ (X a))
    (δP δΨ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun ε : ℝ ↦ adjointMatchingPenalty γ ρ₀ X (fun a ↦ P a + ε • δP a) Ψ) 0 0 ∧
    HasDerivAt (fun ε : ℝ ↦ adjointMatchingPenalty γ ρ₀ X P (fun x ↦ Ψ x + ε • δΨ x)) 0 0 := by
  have hP_eq : (fun ε : ℝ ↦ adjointMatchingPenalty γ ρ₀ X (fun a ↦ P a + ε • δP a) Ψ) =
      fun ε : ℝ ↦ ε ^ 2 * ((γ / 2 : ℝ) * ∫ a, inner ℝ (δP a) (δP a) ∂ρ₀) := by
    ext ε
    unfold adjointMatchingPenalty
    have hfun : (fun a ↦ inner ℝ ((P a + ε • δP a) - Ψ (X a)) ((P a + ε • δP a) - Ψ (X a))) =
        fun a ↦ ε ^ 2 * inner ℝ (δP a) (δP a) := by
      ext a
      rw [hmanifold a, add_sub_cancel_left, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hfun, integral_const_mul]
    ring
  have hΨ_eq : (fun ε : ℝ ↦ adjointMatchingPenalty γ ρ₀ X P (fun x ↦ Ψ x + ε • δΨ x)) =
      fun ε : ℝ ↦ ε ^ 2 * ((γ / 2 : ℝ) * ∫ a, inner ℝ (δΨ (X a)) (δΨ (X a)) ∂ρ₀) := by
    ext ε
    unfold adjointMatchingPenalty
    have hfun : (fun a ↦ inner ℝ (P a - (Ψ (X a) + ε • δΨ (X a)))
        (P a - (Ψ (X a) + ε • δΨ (X a)))) =
        fun a ↦ ε ^ 2 * inner ℝ (δΨ (X a)) (δΨ (X a)) := by
      ext a
      rw [hmanifold a, sub_add_cancel_left, inner_neg_left, inner_neg_right, neg_neg,
        inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hfun, integral_const_mul]
    ring
  rw [hP_eq, hΨ_eq]
  exact ⟨by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const _,
    by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const _⟩

/-- Ideal barotropic fluid Hamiltonian obtained from `vectorPotentialHamiltonian` by setting
`Σ = 0` and adding internal energy `∫ e(ρ(x)) dx` (Remark 1, line 216). -/
noncomputable def barotropicFluidHamiltonian
    (R : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U β Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (e : ℝ → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  vectorPotentialHamiltonian R 0 ρ₀ X P U β Ψ + ∫ x, e (ρ x)

end VectorPotentialRemark

section GaussianIPFExample

variable {d : ℕ}

/-- Standard `d`-dimensional Gaussian density `π_T(x) = (2π)^(-d/2) exp(-(1 / 2) ‖x‖²)`
(Example 1, line 220). -/
noncomputable def stdNormalDensity (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)

theorem stdNormalDensity_pos (x : EuclideanSpace ℝ (Fin d)) :
    0 < stdNormalDensity x := by
  unfold stdNormalDensity
  exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) d) (Real.exp_pos _)

theorem log_stdNormalDensity (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (stdNormalDensity x) =
      -(1 / 2 : ℝ) * ‖x‖ ^ 2 - (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi)) := by
  unfold stdNormalDensity
  have h1 : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ d :=
    pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) d
  rw [Real.log_mul h1.ne' (Real.exp_ne_zero _), Real.log_pow, Real.log_inv, Real.log_exp]
  ring

/-- First-step iterative proportional fitting terminal potential
`ψ_T^{(1)}(x) = -(1 / 2) ‖x‖² - log ρ_T^{(0)}(x)` (Example 1, equation (27)). -/
noncomputable def ipfStepOnePotential (ρ₀_T : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * ‖x‖ ^ 2 - Real.log (ρ₀_T x)

/-- Difference between `ipfStepOnePotential` and `log π_T(x) - log ρ_T^{(0)}(x)` is the spatial
constant `d * log(√(2π))`, so their spatial gradients are identical (equation (27)). -/
theorem spatialGrad_ipfStepOnePotential_eq (ρ₀_T : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (ipfStepOnePotential ρ₀_T) x =
      spatialGrad (fun y ↦ Real.log (stdNormalDensity y) - Real.log (ρ₀_T y)) x := by
  have hdiff : ipfStepOnePotential ρ₀_T =
      fun y ↦ (Real.log (stdNormalDensity y) - Real.log (ρ₀_T y)) +
        (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi)) := by
    ext y
    unfold ipfStepOnePotential
    rw [log_stdNormalDensity]
    ring
  ext i
  rw [hdiff, spatialGrad_apply, spatialGrad_apply, fderiv_add_const]

/-- Inductive iterative proportional fitting terminal potential sequence
`ψ_T^{(K)}(x) = K log π_T(x) - ∑_{k=0}^{K-1} log ρ_T^{(k)}(x)` (Example 1, equation (28)). -/
noncomputable def ipfPotentialSeq (πT : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (K : ℝ) * Real.log (πT x) - ∑ k ∈ Finset.range K, Real.log (ρ_seq k x)

theorem ipfPotentialSeq_zero (πT : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ipfPotentialSeq πT ρ_seq 0 x = 0 := by
  simp [ipfPotentialSeq]

theorem ipfPotentialSeq_one (πT : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ipfPotentialSeq πT ρ_seq 1 x = Real.log (πT x) - Real.log (ρ_seq 0 x) := by
  simp [ipfPotentialSeq]

/-- Inductive recurrence `ψ_T^{(K+1)}(x) = ψ_T^{(K)}(x) + log π_T(x) - log ρ_T^{(K)}(x)`. -/
theorem ipfPotentialSeq_succ (πT : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ipfPotentialSeq πT ρ_seq (K + 1) x =
      ipfPotentialSeq πT ρ_seq K x + Real.log (πT x) - Real.log (ρ_seq K x) := by
  unfold ipfPotentialSeq
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Fixed-point property of the IPF terminal gradient: when `∇_x log ρ_T^{(K)} = ∇_x log π_T`,
the terminal gradient `∇_x ψ_T^{(K+1)}` remains stationary (`= ∇_x ψ_T^{(K)}`)
(Example 1, line 234). -/
theorem spatialGrad_ipfPotentialSeq_fixedPoint
    {πT : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hdiff_K : DifferentiableAt ℝ (ipfPotentialSeq πT ρ_seq K) x)
    (hdiff_π : DifferentiableAt ℝ (fun y ↦ Real.log (πT y)) x)
    (hdiff_ρ : DifferentiableAt ℝ (fun y ↦ Real.log (ρ_seq K y)) x)
    (hmatch : spatialGrad (fun y ↦ Real.log (ρ_seq K y)) x =
      spatialGrad (fun y ↦ Real.log (πT y)) x) :
    spatialGrad (ipfPotentialSeq πT ρ_seq (K + 1)) x =
      spatialGrad (ipfPotentialSeq πT ρ_seq K) x := by
  have heq : ipfPotentialSeq πT ρ_seq (K + 1) =
      (ipfPotentialSeq πT ρ_seq K + fun y ↦ Real.log (πT y)) - fun y ↦ Real.log (ρ_seq K y) := by
    ext y
    exact ipfPotentialSeq_succ πT ρ_seq K y
  ext i
  rw [heq, spatialGrad_apply, spatialGrad_apply,
    fderiv_sub (hdiff_K.add hdiff_π) hdiff_ρ, fderiv_add hdiff_K hdiff_π]
  simp only [sub_apply, add_apply]
  have hm := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hmatch
  rw [spatialGrad_apply, spatialGrad_apply] at hm
  linarith

end GaussianIPFExample

end Papers.arxiv_2603_30019
