module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Marco Quadrelli, Rashied
   Amini, Maria Hakuba, Charles Reynerson, David Wiese, "Modeling and Control for Distributed
   Measurements of the Earth's Energy Imbalance", arXiv:2604.21024,
   https://arxiv.org/abs/2604.21024. Original paper copyright (c) 2026 the author(s) and (c) 2025
   California Institute of Technology (government sponsorship acknowledged), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_21024.Defs
public import PaperLib.Dynamics.RigidBody.EulerEquations
public import PaperLib.Geometry.Sphere.GeographicChart

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sections 2b and 2c: Attitude Dynamics, Torques, and Multi-Facet Radiation (`arXiv:2604.21024`)

Formalization of rigid-body attitude dynamics, scalar-last quaternion kinematics, external
attitude disturbance torques, and multi-facet radiation pressure for *Modeling and Control for
Distributed Measurements of the Earth's Energy Imbalance* (`arXiv:2604.21024`):

1. **Forced Euler attitude dynamics (§2b)**: `IsForcedEulerAttitude`, equivalence with spatial
   angular-momentum transport via `Dynamics.hasDerivAt_mulVec_of_bodyAngularVel`, reduction to
   `Dynamics.IsMatrixEulerSolution` when external and control torques balance, isotropic rigidity,
   and non-isotropic non-constancy witnesses on `section4Spacecraft`.
2. **Scalar-last quaternion kinematics (§2b)**: `IsScalarLastQuatKinematics`, equivalence with the
   Hamilton quaternion multiplication law via `scalarLastQuatEquiv`, norm-square conservation, and
   `SO(3)` rotation-matrix kinematics lifted through `scalarLastToFirst`.
3. **Gravity gradient and center-of-pressure torques (§2b)**: physical `gravityGradientTorque`
   ($3\mu r^{-5}\,\mathbf{r} \times J_B\mathbf{r}$), isotropic vanishing, orthogonality, unit-vector
   reduction, exact $r^2$ scaling comparison against `printedGravityGradientTorque` with a concrete
   LEO witness on `earthCelestialParams` and `section4Spacecraft`, and center-of-pressure offset
   torques (`cpTorque`, `dragTorque`, `srpTorque`, `albedoTorque`).
4. **Multi-facet radiation model and spherical integration (§2c)**: `facetSolarForce`,
   `facetAlbedoForce`, `facetRadiationForce`, `facetRadiationAccel`, `totalRadiationForce`,
   `totalRadiationTorque`, closed-polyhedron flux cancellation and `section4Octahedron` evaluations,
   and spherical integration (`Geometry.Sphere.sphericalSurfaceIntegral`) comparing the quadratic
   specular cosine law (`-\pi R^2 P_\odot`) against the printed linear specular formula
   (`-\pi R^2 P_\odot (1 + \rho / 3)`).

## Formalization Notes

- **Gravity-gradient radius power**: Section 2b prints
  $3(\mu / r^3)\,\mathbf{r} \times [J_B\mathbf{r}]$ using the unnormalized position vector
  $\mathbf{r}$ instead of $\hat{\mathbf{r}} = \mathbf{r}/r$ (or factor $3\mu / r^5$), inflating the
  torque by $r^2$ (`printedGravityGradientTorque_eq_normSq_smul`,
  `printedGravityGradientTorque_ne_gravityGradientTorque_witness`).
- **Multi-facet specular cosine power**: Section 2c prints $2\rho_j \cos\theta_j\,\mathbf{n}_j$
  with a linear cosine factor in both solar and albedo facet forces rather than the quadratic
  $2\rho_j \cos^2\theta_j\,\mathbf{n}_j$ law of Section 2a; spherical integration over a sphere of
  radius $R$ yields $-\pi R^2 P_\odot (1 + \rho/3)\mathbf{e}_\odot$ instead of the
  reflectivity-invariant $-\pi R^2 P_\odot \mathbf{e}_\odot$
  (`sphericalIntegral_printed_vs_quadratic_specular`).
- **Direction-vector symbol alignment**: Section 2c writes $\mathbf{s}_\odot, \mathbf{s}_\oplus$
  in the incidence-angle formulas where $\mathbf{r}_\odot, \mathbf{r}_\oplus$ were defined earlier
  in the same subsection (`cos_arccos_incidence`).
-/

@[expose] public section

namespace Papers.arxiv_2604_21024

open scoped Matrix Quaternion

/-! ### 1. Forced Euler attitude dynamics -/

section ForcedEulerAttitude

/-- Predicate asserting that `ω : ℝ → Fin 3 → ℝ` satisfies the forced Euler attitude equation
`[J_B] ω'(t) + ω(t) × ([J_B] ω(t)) = σ(t) + τ(t)` everywhere with derivative `ω'`, external
disturbance torque `σ`, and control torque `τ`. -/
def IsForcedEulerAttitude (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (ω ω' σ τ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt ω (ω' t) t ∧ J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t) = σ t + τ t

/-- Definitional expansion of `IsForcedEulerAttitude`. -/
theorem isForcedEulerAttitude_def (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (ω ω' σ τ : ℝ → Fin 3 → ℝ) :
    IsForcedEulerAttitude J_B ω ω' σ τ =
      ∀ t : ℝ, HasDerivAt ω (ω' t) t ∧ J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t) = σ t + τ t :=
  rfl

/-- Characterization of `IsForcedEulerAttitude`. -/
@[simp, grind =]
theorem isForcedEulerAttitude_iff {J_B : Matrix (Fin 3) (Fin 3) ℝ}
    {ω ω' σ τ : ℝ → Fin 3 → ℝ} :
    IsForcedEulerAttitude J_B ω ω' σ τ ↔
      ∀ t : ℝ, HasDerivAt ω (ω' t) t ∧ J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t) = σ t + τ t :=
  Iff.rfl

/-- **Transport theorem equivalence**: for a differentiable orthogonal frame curve `R(t) ∈ O(3)`
with entrywise derivative `R'(t)` and body angular velocity `ω(t) = bodyAngularVel (R t) (R' t)`,
the forced Euler equation holds iff the inertial angular momentum `R(t) J_B ω(t)` has derivative
`R(t) (σ(t) + τ(t))`. -/
theorem isForcedEulerAttitude_iff_spatialAngularMomentum {J_B : Matrix (Fin 3) (Fin 3) ℝ}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ω' σ τ : ℝ → Fin 3 → ℝ}
    (hO : ∀ t, R t ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    (hω : ∀ t, ω t = Dynamics.bodyAngularVel (R t) (R' t))
    (hω' : ∀ t, HasDerivAt ω (ω' t) t) :
    IsForcedEulerAttitude J_B ω ω' σ τ ↔
      ∀ t, HasDerivAt (fun s ↦ R s *ᵥ (J_B *ᵥ ω s)) (R t *ᵥ (σ t + τ t)) t := by
  have htrans : ∀ t, HasDerivAt (fun s ↦ R s *ᵥ (J_B *ᵥ ω s))
      (R t *ᵥ (J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t))) t := fun t ↦ by
    have hd := Dynamics.hasDerivAt_mulVec_of_bodyAngularVel
      (Filter.Eventually.of_forall hO) (hR t) (Dynamics.hasDerivAt_const_mulVec J_B (hω' t))
    rwa [← hω t] at hd
  rw [isForcedEulerAttitude_iff]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ⟨hω' t, ?_⟩⟩
  · rw [← (h t).2]
    exact htrans t
  · have heq := (htrans t).unique (h t)
    have hmul := congrArg (fun v ↦ (R t)ᵀ *ᵥ v) heq
    have hRtR : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hO t)
    simpa only [Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec] using hmul

/-- **Torque-free specialization**: when `σ + τ = 0`, `IsForcedEulerAttitude` is equivalent to
`Dynamics.IsMatrixEulerSolution`. -/
theorem isForcedEulerAttitude_iff_isMatrixEulerSolution {J_B : Matrix (Fin 3) (Fin 3) ℝ}
    {ω ω' σ τ : ℝ → Fin 3 → ℝ} (hω' : ∀ t, HasDerivAt ω (ω' t) t) (hfree : σ + τ = 0) :
    IsForcedEulerAttitude J_B ω ω' σ τ ↔ Dynamics.IsMatrixEulerSolution J_B ω := by
  have hzero : ∀ t, σ t + τ t = 0 := fun t ↦ congrFun hfree t
  rw [isForcedEulerAttitude_iff, Dynamics.isMatrixEulerSolution_iff_hasDerivAt hω']
  refine ⟨fun h t ↦ add_eq_zero_iff_eq_neg.mp ((h t).2.trans (hzero t)),
    fun h t ↦ ⟨hω' t, (hzero t).symm ▸ add_eq_zero_iff_eq_neg.mpr (h t)⟩⟩

/-- **Isotropic rigidity for diagonal inertia**: when `I₀ = I₁ = I₂ ≠ 0` and `σ + τ = 0`, every
solution of `IsForcedEulerAttitude (Matrix.diagonal I) ω ω' σ τ` is constant in time. -/
theorem const_of_isForcedEulerAttitude_diagonal_isotropic {I : Fin 3 → ℝ}
    {ω ω' σ τ : ℝ → Fin 3 → ℝ} (h : IsForcedEulerAttitude (Matrix.diagonal I) ω ω' σ τ)
    (h01 : I 0 = I 1) (h12 : I 1 = I 2) (h0 : I 0 ≠ 0) (hfree : σ + τ = 0) (t : ℝ) :
    ω t = ω 0 := by
  have hω' : ∀ s, HasDerivAt ω (ω' s) s := fun s ↦ (isForcedEulerAttitude_iff.mp h s).1
  have hm := (isForcedEulerAttitude_iff_isMatrixEulerSolution hω' hfree).mp h
  exact Dynamics.const_of_isMatrixEulerSolution_diagonal_isotropic hm h01 h12 h0 t

/-- **Isotropic rigidity**: when `J_B = J • 1` with `J ≠ 0` and `σ + τ = 0`, every solution of
`IsForcedEulerAttitude (J • 1) ω ω' σ τ` is constant in time. -/
theorem const_of_isForcedEulerAttitude_isotropic {J : ℝ} {ω ω' σ τ : ℝ → Fin 3 → ℝ}
    (h : IsForcedEulerAttitude (J • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ω ω' σ τ)
    (hJ : J ≠ 0) (hfree : σ + τ = 0) (t : ℝ) : ω t = ω 0 := by
  have hdiag : J • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![J, J, J] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag] at h
  exact const_of_isForcedEulerAttitude_diagonal_isotropic h rfl rfl hJ hfree t

/-- Constant non-axisymmetric angular rate `![1, 1, 0]` cannot solve the torque-free forced Euler
equation on `section4Spacecraft.inertia`. -/
theorem section4Spacecraft_torqueFree_const_false :
    ¬ IsForcedEulerAttitude section4Spacecraft.inertia (fun _ ↦ ![1, 1, 0]) (fun _ ↦ 0) 0 0 := by
  intro h
  have h0 := (isForcedEulerAttitude_iff.mp h 0).2
  rw [section4Spacecraft_inertia_eq] at h0
  have hz := congrFun h0 2
  simp [Matrix.mulVec_diagonal, cross_apply] at hz
  norm_num at hz

/-- Genuine non-constant torque-free solution witness on the non-isotropic inertia tensor
`section4Spacecraft.inertia`, constructed from `Dynamics.eulerJacobiCurve`. -/
theorem section4Spacecraft_torqueFree_nonconst_witness :
    ∃ ω ω' : ℝ → Fin 3 → ℝ,
      IsForcedEulerAttitude section4Spacecraft.inertia ω ω' 0 0 ∧ ¬ ∀ t, ω t = ω 0 := by
  let I : Fin 3 → ℝ := ![47 / 5, 52 / 5, 59 / 5]
  have hni := section4Spacecraft_nonisotropic
  rw [section4Spacecraft_inertia_eq] at hni
  have h0 : 0 < I 0 := hni.1
  have h01 : I 0 < I 1 := hni.2.1
  have h12 : I 1 < I 2 := hni.2.2.1
  let ω := Dynamics.eulerJacobiCurve I 15 150 1 1 0
  let ω' : ℝ → Fin 3 → ℝ := fun t ↦ Dynamics.eulerField I (ω t)
  have hprinc : Dynamics.IsPrincipalEulerSolution I ω :=
    Dynamics.isPrincipalEulerSolution_eulerJacobiCurve h0 h01 h12
      (by norm_num [I]) (by norm_num [I]) (one_pow 2) (one_pow 2) 0
  have hω' : ∀ t, HasDerivAt ω (ω' t) t := fun t ↦
    (Dynamics.isPrincipalEulerSolution_iff.mp hprinc) t
  have hmat : Dynamics.IsMatrixEulerSolution section4Spacecraft.inertia ω := by
    rw [section4Spacecraft_inertia_eq]
    exact (Dynamics.isMatrixEulerSolution_diagonal_iff h0.ne' (h0.trans h01).ne'
      ((h0.trans h01).trans h12).ne' ω).mpr hprinc
  refine ⟨ω, ω', (isForcedEulerAttitude_iff_isMatrixEulerSolution hω' (add_zero 0)).mpr hmat, ?_⟩
  intro hconst
  have hfield0 : Dynamics.eulerField I (ω 0) = 0 := by
    have hc : HasDerivAt ω 0 0 := (hasDerivAt_const (0 : ℝ) (ω 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hconst)
    exact (hω' 0).unique hc
  have hK : Dynamics.rotKineticEnergyTwo I (ω 0) = 15 :=
    Dynamics.rotKineticEnergyTwo_eulerJacobiCurve h0 h01 h12
      (by norm_num [I]) (by norm_num [I]) (one_pow 2) (one_pow 2) 0 0
  have hC : Dynamics.angularMomentumNormSq I (ω 0) = 150 :=
    Dynamics.angularMomentumNormSq_eulerJacobiCurve h0 h01 h12
      (by norm_num [I]) (by norm_num [I]) (one_pow 2) (one_pow 2) 0 0
  have hf0 : ((I 1 - I 2) / I 0) * (ω 0 1 * ω 0 2) = 0 := by
    simpa [Dynamics.eulerField_apply_zero] using congrFun hfield0 0
  have hf1 : ((I 2 - I 0) / I 1) * (ω 0 2 * ω 0 0) = 0 := by
    simpa [Dynamics.eulerField_apply_one] using congrFun hfield0 1
  have hf2 : ((I 0 - I 1) / I 2) * (ω 0 0 * ω 0 1) = 0 := by
    simpa [Dynamics.eulerField_apply_two] using congrFun hfield0 2
  have hne12 : (I 1 - I 2) / I 0 ≠ 0 := div_ne_zero (sub_ne_zero.mpr h12.ne) h0.ne'
  have hne20 : (I 2 - I 0) / I 1 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (h01.trans h12).ne') (h0.trans h01).ne'
  have hne01 : (I 0 - I 1) / I 2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr h01.ne) ((h0.trans h01).trans h12).ne'
  rw [Dynamics.rotKineticEnergyTwo_apply] at hK
  rw [Dynamics.angularMomentumNormSq_apply] at hC
  have hdisj : 150 = I 0 * 15 ∨ 150 = I 1 * 15 ∨ 150 = I 2 * 15 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hf0).resolve_left hne12) with hw1 | hw2
    · rcases mul_eq_zero.mp ((mul_eq_zero.mp hf1).resolve_left hne20) with hw2' | hw0
      · left; rw [← hC, ← hK, hw1, hw2']; ring
      · right; right; rw [← hC, ← hK, hw1, hw0]; ring
    · rcases mul_eq_zero.mp ((mul_eq_zero.mp hf2).resolve_left hne01) with hw0 | hw1
      · right; left; rw [← hC, ← hK, hw2, hw0]; ring
      · left; rw [← hC, ← hK, hw1, hw2]; ring
  rcases hdisj with heq | heq | heq <;> norm_num [I] at heq

end ForcedEulerAttitude

/-! ### 2. Scalar-last quaternion kinematics -/

section ScalarLastQuatKinematics

/-- Predicate asserting that a scalar-last quaternion curve `q : ℝ → Fin 4 → ℝ` satisfies the
attitude kinematic equation `q'(t) = (1 / 2) • (Ξ(q(t)) *ᵥ ω(t))` everywhere. -/
def IsScalarLastQuatKinematics (q : ℝ → Fin 4 → ℝ) (ω : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt q
    ((1 / 2 : ℝ) • (scalarLastKinematicMatrix (scalarLastQuatEquiv (q t)) *ᵥ ω t)) t

/-- Definitional expansion of `IsScalarLastQuatKinematics`. -/
theorem isScalarLastQuatKinematics_def (q : ℝ → Fin 4 → ℝ) (ω : ℝ → Fin 3 → ℝ) :
    IsScalarLastQuatKinematics q ω =
      ∀ t : ℝ, HasDerivAt q
        ((1 / 2 : ℝ) • (scalarLastKinematicMatrix (scalarLastQuatEquiv (q t)) *ᵥ ω t)) t :=
  rfl

/-- Characterization of `IsScalarLastQuatKinematics`. -/
@[simp, grind =]
theorem isScalarLastQuatKinematics_iff {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ} :
    IsScalarLastQuatKinematics q ω ↔
      ∀ t : ℝ, HasDerivAt q
        ((1 / 2 : ℝ) • (scalarLastKinematicMatrix (scalarLastQuatEquiv (q t)) *ᵥ ω t)) t :=
  Iff.rfl

/-- Pointwise algebraic identity relating the scalar-last kinematic velocity vector to the
Hamilton product `q * pureOfVec ω`. -/
theorem scalarLastQuatEquiv_half_kinematic_mulVec (q : ℍ[ℝ]) (ω : Fin 3 → ℝ) :
    scalarLastQuatEquiv ((1 / 2 : ℝ) • (scalarLastKinematicMatrix q *ᵥ ω)) =
      (1 / 2 : ℝ) • (q * Quaternion.pureOfVec ω) := by
  rw [map_smul, scalarLastQuatEquiv_scalarLastKinematicMatrix_mulVec]

private noncomputable def scalarLastQuatCLE : (Fin 4 → ℝ) ≃L[ℝ] ℍ[ℝ] where
  toLinearEquiv := scalarLastQuatEquiv
  continuous_toFun := scalarLastQuatEquiv.toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := scalarLastQuatEquiv.symm.toLinearMap.continuous_of_finiteDimensional

private noncomputable def scalarLastToFirstCLE : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) where
  toLinearEquiv := scalarLastToFirst
  continuous_toFun := scalarLastToFirst.toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := scalarLastToFirst.symm.toLinearMap.continuous_of_finiteDimensional

private lemma hasDerivAt_scalarLastQuatEquiv_iff (q : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt q v t ↔
      HasDerivAt (fun s ↦ scalarLastQuatEquiv (q s)) (scalarLastQuatEquiv v) t := by
  refine ⟨fun h ↦ scalarLastQuatCLE.hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  have h' := scalarLastQuatCLE.symm.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s ↦ scalarLastQuatEquiv.symm (scalarLastQuatEquiv (q s)))
    (scalarLastQuatEquiv.symm (scalarLastQuatEquiv v)) t at h'
  simpa only [LinearEquiv.symm_apply_apply] using h'

/-- **Quaternion-multiplication kinematics equivalence**: `IsScalarLastQuatKinematics q ω` holds
iff the lifted Hamilton quaternion curve `s ↦ scalarLastQuatEquiv (q s)` has derivative
`(1 / 2) • (scalarLastQuatEquiv (q t) * Quaternion.pureOfVec (ω t))`. -/
theorem isScalarLastQuatKinematics_iff_quatMul (q : ℝ → Fin 4 → ℝ) (ω : ℝ → Fin 3 → ℝ) :
    IsScalarLastQuatKinematics q ω ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ scalarLastQuatEquiv (q s))
        ((1 / 2 : ℝ) • (scalarLastQuatEquiv (q t) * Quaternion.pureOfVec (ω t))) t := by
  rw [isScalarLastQuatKinematics_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_scalarLastQuatEquiv_iff, scalarLastQuatEquiv_half_kinematic_mulVec]

/-- Equivalent form of `isScalarLastQuatKinematics_iff_quatMul` writing the pure angular velocity
quaternion as `scalarLastQuatEquiv (Fin.snoc (ω t) 0)`. -/
theorem isScalarLastQuatKinematics_iff_quatMul_snoc (q : ℝ → Fin 4 → ℝ) (ω : ℝ → Fin 3 → ℝ) :
    IsScalarLastQuatKinematics q ω ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ scalarLastQuatEquiv (q s))
        ((1 / 2 : ℝ) •
          (scalarLastQuatEquiv (q t) * scalarLastQuatEquiv (Fin.snoc (ω t) 0))) t := by
  simp only [scalarLastQuatEquiv_snoc_zero]
  exact isScalarLastQuatKinematics_iff_quatMul q ω

private lemma hasDerivAt_scalarLastToFirst_of_kinematics {q : ℝ → Fin 4 → ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hq : IsScalarLastQuatKinematics q ω) (t : ℝ) :
    HasDerivAt (fun s ↦ scalarLastToFirst (q s))
      ((1 / 2 : ℝ) •
        (Quaternion.kinematicMatrix (Quaternion.finFourLinearEquiv (scalarLastToFirst (q t))) *ᵥ
          ω t)) t := by
  have hcomp := scalarLastToFirstCLE.hasFDerivAt.comp_hasDerivAt t (hq t)
  change HasDerivAt (fun s ↦ scalarLastToFirst (q s))
    (scalarLastToFirst
      ((1 / 2 : ℝ) • (scalarLastKinematicMatrix (scalarLastQuatEquiv (q t)) *ᵥ ω t))) t at hcomp
  rwa [map_smul, scalarLastToFirst_scalarLastKinematicMatrix_mulVec,
    ← finFourLinearEquiv_scalarLastToFirst] at hcomp

/-- Along any scalar-last quaternion kinematics trajectory, `(d/dt)(q(t) · q(t)) = 0`. -/
theorem isScalarLastQuatKinematics_normSq_deriv {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hq : IsScalarLastQuatKinematics q ω) (t : ℝ) :
    HasDerivAt (fun s ↦ q s ⬝ᵥ q s) 0 t := by
  have hp := Quaternion.hasDerivAt_dotProduct_self_of_kinematics
    (hasDerivAt_scalarLastToFirst_of_kinematics hq t)
  have heq : (fun s ↦ scalarLastToFirst (q s) ⬝ᵥ scalarLastToFirst (q s)) = fun s ↦ q s ⬝ᵥ q s :=
    funext fun s ↦ scalarLastToFirst_dotProduct (q s) (q s)
  rwa [heq] at hp

/-- Global norm-square conservation along scalar-last quaternion kinematics:
`q(t) · q(t) = q(0) · q(0)`. -/
theorem isScalarLastQuatKinematics_normSq_const {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hq : IsScalarLastQuatKinematics q ω) (t : ℝ) :
    q t ⬝ᵥ q t = q 0 ⬝ᵥ q 0 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (isScalarLastQuatKinematics_normSq_deriv hq s).differentiableAt)
    (fun s ↦ (isScalarLastQuatKinematics_normSq_deriv hq s).deriv) t 0

/-- Unit-quaternion invariance along scalar-last quaternion kinematics: if `q(0) · q(0) = 1`,
then `Quaternion.normSq (scalarLastQuatEquiv (q t)) = 1` for all `t`. -/
theorem isScalarLastQuatKinematics_unit_normSq {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hq : IsScalarLastQuatKinematics q ω) (h0 : q 0 ⬝ᵥ q 0 = 1) (t : ℝ) :
    Quaternion.normSq (scalarLastQuatEquiv (q t)) = 1 := by
  rw [normSq_scalarLastQuatEquiv, isScalarLastQuatKinematics_normSq_const hq t, h0]

/-- **Rotation-matrix kinematics**: along any scalar-last quaternion kinematics trajectory
`IsScalarLastQuatKinematics q ω`, the attitude matrix `R(t) = Quaternion.rotMatrix (q t)`
satisfies `R'(t) = R(t) * ω(t)^` unconditionally. -/
theorem isScalarLastQuatKinematics_rotMatrix_deriv {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hq : IsScalarLastQuatKinematics q ω) (t : ℝ) :
    HasDerivAt (fun s ↦ Quaternion.rotMatrix (scalarLastQuatEquiv (q s)))
      (Quaternion.rotMatrix (scalarLastQuatEquiv (q t)) *
        TauCeti.crossProductMatrix ℝ (ω t)) t := by
  have hrot := Quaternion.hasDerivAt_rotMatrix_of_kinematics
    (hasDerivAt_scalarLastToFirst_of_kinematics hq t)
  simpa only [finFourLinearEquiv_scalarLastToFirst] using hrot

/-- Along a unit-norm scalar-last quaternion kinematics trajectory, the induced rotation curve
`R(t) = Quaternion.rotMatrix (scalarLastQuatEquiv (q t))` lies in `SO(3)` and recovers `ω(t)` as
its body angular velocity. -/
theorem isScalarLastQuatKinematics_bodyAngularVel {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hq : IsScalarLastQuatKinematics q ω) (h0 : q 0 ⬝ᵥ q 0 = 1) (t : ℝ) :
    let R := fun s ↦ Quaternion.rotMatrix (scalarLastQuatEquiv (q s))
    R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Dynamics.bodyAngularVel (R t) (R t * TauCeti.crossProductMatrix ℝ (ω t)) = ω t := by
  intro R
  have hSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Quaternion.rotMatrix_mem_specialOrthogonalGroup (isScalarLastQuatKinematics_unit_normSq hq h0 t)
  exact ⟨hSO, Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix hSO.1 rfl⟩

end ScalarLastQuatKinematics

/-! ### 3. Gravity gradient and center-of-pressure disturbance torques -/

section DisturbanceTorques

/-- Physical gravity-gradient torque `(3 * μ / r⁵) • (r × (J_B r))` for gravitational parameter
`μ`, body-frame inertia tensor `J_B`, and position vector `r` (where `rNorm = √(r · r)`). -/
noncomputable def gravityGradientTorque (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 5) • (r ⨯₃ (J_B *ᵥ r))

/-- Definitional expansion of `gravityGradientTorque`. -/
theorem gravityGradientTorque_def (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) :
    gravityGradientTorque μ J_B r = (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 5) • (r ⨯₃ (J_B *ᵥ r)) :=
  rfl

/-- Evaluation of `gravityGradientTorque`. -/
@[simp, grind =]
theorem gravityGradientTorque_apply (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) :
    gravityGradientTorque μ J_B r = (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 5) • (r ⨯₃ (J_B *ᵥ r)) :=
  rfl

private lemma vec_dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Fintype.sum_nonneg fun k ↦ mul_self_nonneg (v k)

/-- Printed attitude formula `(3 * μ / r³) • (r × (J_B r))` using the unnormalized position
vector `r` in place of the unit vector `r̂` (or `r⁵` in the denominator). -/
noncomputable def printedGravityGradientTorque (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 3) • (r ⨯₃ (J_B *ᵥ r))

/-- Definitional expansion of `printedGravityGradientTorque`. -/
theorem printedGravityGradientTorque_def (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) :
    printedGravityGradientTorque μ J_B r =
      (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 3) • (r ⨯₃ (J_B *ᵥ r)) :=
  rfl

/-- Evaluation of `printedGravityGradientTorque`. -/
@[simp, grind =]
theorem printedGravityGradientTorque_apply (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) :
    printedGravityGradientTorque μ J_B r =
      (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 3) • (r ⨯₃ (J_B *ᵥ r)) :=
  rfl

/-- For an isotropic inertia tensor `J_B = J • 1`, `gravityGradientTorque` vanishes identically. -/
theorem gravityGradientTorque_isotropic_eq_zero (μ J : ℝ) (r : Fin 3 → ℝ) :
    gravityGradientTorque μ (J • (1 : Matrix (Fin 3) (Fin 3) ℝ)) r = 0 := by
  rw [gravityGradientTorque_def, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.map_smul,
    cross_self, smul_zero, smul_zero]

/-- For an isotropic inertia tensor `J_B = J • 1`, `printedGravityGradientTorque` also vanishes. -/
theorem printedGravityGradientTorque_isotropic_eq_zero (μ J : ℝ) (r : Fin 3 → ℝ) :
    printedGravityGradientTorque μ (J • (1 : Matrix (Fin 3) (Fin 3) ℝ)) r = 0 := by
  rw [printedGravityGradientTorque_def, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.map_smul,
    cross_self, smul_zero, smul_zero]

/-- `gravityGradientTorque` is orthogonal to the position vector `r`. -/
theorem gravityGradientTorque_orthogonal_r (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) : r ⬝ᵥ gravityGradientTorque μ J_B r = 0 := by
  rw [gravityGradientTorque_def, dotProduct_smul, dot_self_cross, smul_zero]

/-- `gravityGradientTorque` is orthogonal to the inertia-weighted vector `J_B *ᵥ r`. -/
theorem gravityGradientTorque_orthogonal_inertia_r (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) : (J_B *ᵥ r) ⬝ᵥ gravityGradientTorque μ J_B r = 0 := by
  rw [gravityGradientTorque_def, dotProduct_smul, dot_cross_self, smul_zero]

/-- Unit-vector form of the physical gravity-gradient torque: for `r ≠ 0`, writing
`rNorm = √(r · r)` and `rHat = rNorm⁻¹ • r`,
`gravityGradientTorque μ J_B r = (3 * μ / rNorm ^ 3) • (rHat × (J_B rHat))`. -/
theorem gravityGradientTorque_eq_unit (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ) {r : Fin 3 → ℝ}
    (hr : r ≠ 0) :
    let rNorm := Real.sqrt (r ⬝ᵥ r)
    let rHat := rNorm⁻¹ • r
    gravityGradientTorque μ J_B r = (3 * μ / rNorm ^ 3) • (rHat ⨯₃ (J_B *ᵥ rHat)) := by
  intro rNorm rHat
  have hpos_sq : 0 < r ⬝ᵥ r :=
    (vec_dotProduct_self_nonneg r).lt_of_ne' (mt dotProduct_self_eq_zero.mp hr)
  have hnorm_pos : 0 < rNorm := Real.sqrt_pos.mpr hpos_sq
  rw [gravityGradientTorque_def]
  simp only [rHat, Matrix.mulVec_smul, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  dsimp only [rNorm]
  field_simp [hnorm_pos.ne']

/-- Exact scaling relation between the printed gravity-gradient formula and the
physical gravity-gradient torque: `printedGravityGradientTorque = (r · r) • gravityGradientTorque`.
-/
theorem printedGravityGradientTorque_eq_normSq_smul (μ : ℝ) (J_B : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3 → ℝ) :
    printedGravityGradientTorque μ J_B r = (r ⬝ᵥ r) • gravityGradientTorque μ J_B r := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hpos_sq : 0 < r ⬝ᵥ r :=
      (vec_dotProduct_self_nonneg r).lt_of_ne' (mt dotProduct_self_eq_zero.mp hr)
    have hnorm_pos : 0 < Real.sqrt (r ⬝ᵥ r) := Real.sqrt_pos.mpr hpos_sq
    have hsq : Real.sqrt (r ⬝ᵥ r) ^ 2 = r ⬝ᵥ r := Real.sq_sqrt hpos_sq.le
    rw [printedGravityGradientTorque_def, gravityGradientTorque_def, smul_smul]
    congr 1
    calc
      3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 3
        = Real.sqrt (r ⬝ᵥ r) ^ 2 * (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 5) := by
            field_simp [hnorm_pos.ne']
      _ = (r ⬝ᵥ r) * (3 * μ / Real.sqrt (r ⬝ᵥ r) ^ 5) := by rw [hsq]

/-- General discrepancy criterion for the printed gravity-gradient torque: whenever `μ ≠ 0`,
`r · r ≠ 1`, and `r × (J_B r) ≠ 0`, the printed formula differs from `gravityGradientTorque`. -/
theorem printedGravityGradientTorque_ne_gravityGradientTorque {μ : ℝ}
    {J_B : Matrix (Fin 3) (Fin 3) ℝ} {r : Fin 3 → ℝ} (hμ : μ ≠ 0) (hr1 : r ⬝ᵥ r ≠ 1)
    (hcross : r ⨯₃ (J_B *ᵥ r) ≠ 0) :
    printedGravityGradientTorque μ J_B r ≠ gravityGradientTorque μ J_B r := by
  have hr0 : r ≠ 0 := fun hz ↦ by simp [hz] at hcross
  have hpos_sq : 0 < r ⬝ᵥ r :=
    (vec_dotProduct_self_nonneg r).lt_of_ne' (mt dotProduct_self_eq_zero.mp hr0)
  have hnorm_ne : Real.sqrt (r ⬝ᵥ r) ≠ 0 := (Real.sqrt_pos.mpr hpos_sq).ne'
  have hg_ne : gravityGradientTorque μ J_B r ≠ 0 := by
    rw [gravityGradientTorque_def, smul_ne_zero_iff]
    refine ⟨div_ne_zero (mul_ne_zero (by norm_num) hμ) (pow_ne_zero 5 hnorm_ne), hcross⟩
  rw [printedGravityGradientTorque_eq_normSq_smul]
  intro heq
  have hsub : ((r ⬝ᵥ r) - 1) • gravityGradientTorque μ J_B r = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hzero | hzero
  · exact hr1 (sub_eq_zero.mp hzero)
  · exact hg_ne hzero

/-- Concrete LEO counterexample on `earthCelestialParams` and `section4Spacecraft` at orbital
position `r = ![4200000, 5600000, 0]` (`‖r‖ = 7000 km > R_E`): the printed gravity-gradient formula
equals `7000000²` times the physical gravity-gradient torque and strictly disagrees with it. -/
theorem printedGravityGradientTorque_ne_gravityGradientTorque_witness :
    let r : Fin 3 → ℝ := ![4200000, 5600000, 0]
    let μ := earthCelestialParams.mu
    let J_B := section4Spacecraft.inertia
    r ⬝ᵥ r = 7000000 ^ 2 ∧
      earthCelestialParams.earthRadius ^ 2 < r ⬝ᵥ r ∧
      gravityGradientTorque μ J_B r ≠ 0 ∧
      printedGravityGradientTorque μ J_B r = (7000000 ^ 2 : ℝ) • gravityGradientTorque μ J_B r ∧
      printedGravityGradientTorque μ J_B r ≠ gravityGradientTorque μ J_B r := by
  intro r μ J_B
  have hrdot : r ⬝ᵥ r = 7000000 ^ 2 := by
    simp only [r, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hcross : r ⨯₃ (J_B *ᵥ r) ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    simp only [J_B, section4Spacecraft_inertia_eq, r, cross_apply, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at h2
    norm_num at h2
  have hμ : μ ≠ 0 := earthCelestialParams_isPhysical.1.ne'
  have hne : printedGravityGradientTorque μ J_B r ≠ gravityGradientTorque μ J_B r :=
    printedGravityGradientTorque_ne_gravityGradientTorque hμ (by rw [hrdot]; norm_num) hcross
  have hscaled := printedGravityGradientTorque_eq_normSq_smul μ J_B r
  rw [hrdot] at hscaled
  have hg_ne : gravityGradientTorque μ J_B r ≠ 0 := by
    intro hg0
    rw [hg0, smul_zero] at hscaled
    exact hne (hscaled.trans hg0.symm)
  refine ⟨hrdot, ?_, hg_ne, hscaled, hne⟩
  rw [hrdot, earthCelestialParams_earthRadius]
  norm_num

/-- Disturbance torque produced by an external body-frame acceleration `accel` acting at the
center-of-pressure offset `sc.cpOffset`: `cpOffset × (mass • accel)`. -/
def cpTorque (sc : SpacecraftParams) (accel : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sc.cpOffset ⨯₃ (sc.mass • accel)

/-- Definitional expansion of `cpTorque`. -/
theorem cpTorque_def (sc : SpacecraftParams) (accel : Fin 3 → ℝ) :
    cpTorque sc accel = sc.cpOffset ⨯₃ (sc.mass • accel) :=
  rfl

/-- Evaluation of `cpTorque`. -/
@[simp, grind =]
theorem cpTorque_apply (sc : SpacecraftParams) (accel : Fin 3 → ℝ) :
    cpTorque sc accel = sc.cpOffset ⨯₃ (sc.mass • accel) :=
  rfl

/-- Atmospheric drag torque `r_CP × (m • a_drag)`. -/
def dragTorque (sc : SpacecraftParams) (a_drag : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cpTorque sc a_drag

/-- Definitional expansion of `dragTorque`. -/
theorem dragTorque_def (sc : SpacecraftParams) (a_drag : Fin 3 → ℝ) :
    dragTorque sc a_drag = cpTorque sc a_drag :=
  rfl

/-- Evaluation of `dragTorque`. -/
@[simp, grind =]
theorem dragTorque_apply (sc : SpacecraftParams) (a_drag : Fin 3 → ℝ) :
    dragTorque sc a_drag = sc.cpOffset ⨯₃ (sc.mass • a_drag) :=
  rfl

/-- Solar radiation pressure torque `r_CP × (m • a_srp)`. -/
def srpTorque (sc : SpacecraftParams) (a_srp : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cpTorque sc a_srp

/-- Definitional expansion of `srpTorque`. -/
theorem srpTorque_def (sc : SpacecraftParams) (a_srp : Fin 3 → ℝ) :
    srpTorque sc a_srp = cpTorque sc a_srp :=
  rfl

/-- Evaluation of `srpTorque`. -/
@[simp, grind =]
theorem srpTorque_apply (sc : SpacecraftParams) (a_srp : Fin 3 → ℝ) :
    srpTorque sc a_srp = sc.cpOffset ⨯₃ (sc.mass • a_srp) :=
  rfl

/-- Earth albedo radiation pressure torque `r_CP × (m • a_alb)`. -/
def albedoTorque (sc : SpacecraftParams) (a_alb : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cpTorque sc a_alb

/-- Definitional expansion of `albedoTorque`. -/
theorem albedoTorque_def (sc : SpacecraftParams) (a_alb : Fin 3 → ℝ) :
    albedoTorque sc a_alb = cpTorque sc a_alb :=
  rfl

/-- Evaluation of `albedoTorque`. -/
@[simp, grind =]
theorem albedoTorque_apply (sc : SpacecraftParams) (a_alb : Fin 3 → ℝ) :
    albedoTorque sc a_alb = sc.cpOffset ⨯₃ (sc.mass • a_alb) :=
  rfl

/-- Scalar-pulled form `cpTorque sc accel = sc.mass • (sc.cpOffset × accel)`. -/
theorem cpTorque_eq_mass_smul (sc : SpacecraftParams) (accel : Fin 3 → ℝ) :
    cpTorque sc accel = sc.mass • (sc.cpOffset ⨯₃ accel) := by
  rw [cpTorque_def, LinearMap.map_smul]

/-- `cpTorque` is orthogonal to the center-of-pressure offset `sc.cpOffset`. -/
theorem cpTorque_orthogonal_cpOffset (sc : SpacecraftParams) (accel : Fin 3 → ℝ) :
    sc.cpOffset ⬝ᵥ cpTorque sc accel = 0 := by
  rw [cpTorque_def, dot_self_cross]

/-- `cpTorque` is orthogonal to the disturbing acceleration `accel`. -/
theorem cpTorque_orthogonal_accel (sc : SpacecraftParams) (accel : Fin 3 → ℝ) :
    accel ⬝ᵥ cpTorque sc accel = 0 := by
  rw [cpTorque_eq_mass_smul, dotProduct_smul, dot_cross_self, smul_zero]

/-- If the center of pressure coincides with the center of mass (`sc.cpOffset = 0`), then
`cpTorque` vanishes. -/
theorem cpTorque_zero_of_cpOffset_zero {sc : SpacecraftParams} (h : sc.cpOffset = 0)
    (accel : Fin 3 → ℝ) : cpTorque sc accel = 0 := by
  simp [h]

/-- Whenever `sc.mass ≠ 0` and `accel` is not collinear with `sc.cpOffset`, `cpTorque` is
nonzero. -/
theorem cpTorque_ne_zero_of_cross_ne_zero {sc : SpacecraftParams} (hm : sc.mass ≠ 0)
    {accel : Fin 3 → ℝ} (hc : sc.cpOffset ⨯₃ accel ≠ 0) : cpTorque sc accel ≠ 0 := by
  rw [cpTorque_eq_mass_smul, smul_ne_zero_iff]
  exact ⟨hm, hc⟩

/-- Non-vanishing CP-offset torque witness on `section4Spacecraft`: since
`section4Spacecraft.cpOffset ≠ 0`, an acceleration along `![1, 0, 0]` generates the nonzero torque
`![0, 0, -1]`. -/
theorem section4Spacecraft_cpTorque_witness :
    section4Spacecraft.cpOffset ≠ 0 ∧
      cpTorque section4Spacecraft ![1, 0, 0] = ![0, 0, -1] ∧
      cpTorque section4Spacecraft ![1, 0, 0] ≠ 0 := by
  refine ⟨section4Spacecraft_cpOffset_ne_zero, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [section4Spacecraft_cpOffset, section4Spacecraft_mass]
    · simp [section4Spacecraft_cpOffset, section4Spacecraft_mass]
    · simp [section4Spacecraft_cpOffset, section4Spacecraft_mass]
      norm_num
  · intro h
    have h2 := congrFun h 2
    simp [section4Spacecraft_cpOffset, section4Spacecraft_mass] at h2

end DisturbanceTorques

/-! ### 4. Multi-facet radiation model and spherical specular integration -/

section MultiFacetRadiation

/-- Physical solar radiation force acting on facet `f` under radiation pressure `P_sun` and Sun
unit direction `rSun`, using the quadratic specular cosine law `2 * ρ * cos² θ * n` matching
the orbital solar radiation pressure model. -/
noncomputable def facetSolarForce (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let cosTheta := f.normal ⬝ᵥ rSun
  if 0 < cosTheta then
    -(P_sun * f.area) •
      (((1 - f.reflectivity) * cosTheta) • rSun + (2 * f.reflectivity * cosTheta ^ 2) • f.normal)
  else 0

/-- Definitional expansion of `facetSolarForce`. -/
theorem facetSolarForce_def (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ) :
    facetSolarForce f P_sun rSun =
      let cosTheta := f.normal ⬝ᵥ rSun
      if 0 < cosTheta then
        -(P_sun * f.area) •
          (((1 - f.reflectivity) * cosTheta) • rSun +
            (2 * f.reflectivity * cosTheta ^ 2) • f.normal)
      else 0 :=
  rfl

/-- Evaluation of `facetSolarForce`. -/
@[simp, grind =]
theorem facetSolarForce_apply (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ) :
    facetSolarForce f P_sun rSun =
      if 0 < f.normal ⬝ᵥ rSun then
        -(P_sun * f.area) •
          (((1 - f.reflectivity) * (f.normal ⬝ᵥ rSun)) • rSun +
            (2 * f.reflectivity * (f.normal ⬝ᵥ rSun) ^ 2) • f.normal)
      else 0 :=
  rfl

/-- Physical Earth albedo radiation force acting on facet `f` under incident albedo pressure
`P_alb` and effective albedo unit direction `rEarth`, using the quadratic specular cosine law
`2 * ρ * cos² φ * n`. -/
noncomputable def facetAlbedoForce (f : SurfaceFacet) (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let cosPhi := f.normal ⬝ᵥ rEarth
  if 0 < cosPhi then
    -(P_alb * f.area) •
      (((1 - f.reflectivity) * cosPhi) • rEarth + (2 * f.reflectivity * cosPhi ^ 2) • f.normal)
  else 0

/-- Definitional expansion of `facetAlbedoForce`. -/
theorem facetAlbedoForce_def (f : SurfaceFacet) (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    facetAlbedoForce f P_alb rEarth =
      let cosPhi := f.normal ⬝ᵥ rEarth
      if 0 < cosPhi then
        -(P_alb * f.area) •
          (((1 - f.reflectivity) * cosPhi) • rEarth +
            (2 * f.reflectivity * cosPhi ^ 2) • f.normal)
      else 0 :=
  rfl

/-- Evaluation of `facetAlbedoForce`. -/
@[simp, grind =]
theorem facetAlbedoForce_apply (f : SurfaceFacet) (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    facetAlbedoForce f P_alb rEarth =
      if 0 < f.normal ⬝ᵥ rEarth then
        -(P_alb * f.area) •
          (((1 - f.reflectivity) * (f.normal ⬝ᵥ rEarth)) • rEarth +
            (2 * f.reflectivity * (f.normal ⬝ᵥ rEarth) ^ 2) • f.normal)
      else 0 :=
  rfl

/-- Printed multi-facet solar radiation force on facet `f` with linear specular cosine factor
`2 * ρ * cos θ * n`. -/
noncomputable def printedFacetSolarForce (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let cosTheta := f.normal ⬝ᵥ rSun
  if 0 < cosTheta then
    -(P_sun * f.area) •
      (((1 - f.reflectivity) * cosTheta) • rSun + (2 * f.reflectivity * cosTheta) • f.normal)
  else 0

/-- Definitional expansion of `printedFacetSolarForce`. -/
theorem printedFacetSolarForce_def (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ) :
    printedFacetSolarForce f P_sun rSun =
      let cosTheta := f.normal ⬝ᵥ rSun
      if 0 < cosTheta then
        -(P_sun * f.area) •
          (((1 - f.reflectivity) * cosTheta) • rSun + (2 * f.reflectivity * cosTheta) • f.normal)
      else 0 :=
  rfl

/-- Evaluation of `printedFacetSolarForce`. -/
@[simp, grind =]
theorem printedFacetSolarForce_apply (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ) :
    printedFacetSolarForce f P_sun rSun =
      if 0 < f.normal ⬝ᵥ rSun then
        -(P_sun * f.area) •
          (((1 - f.reflectivity) * (f.normal ⬝ᵥ rSun)) • rSun +
            (2 * f.reflectivity * (f.normal ⬝ᵥ rSun)) • f.normal)
      else 0 :=
  rfl

/-- Printed multi-facet Earth albedo radiation force on facet `f` with linear specular cosine
factor `2 * ρ * cos φ * n`. -/
noncomputable def printedFacetAlbedoForce (f : SurfaceFacet) (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let cosPhi := f.normal ⬝ᵥ rEarth
  if 0 < cosPhi then
    -(P_alb * f.area) •
      (((1 - f.reflectivity) * cosPhi) • rEarth + (2 * f.reflectivity * cosPhi) • f.normal)
  else 0

/-- Definitional expansion of `printedFacetAlbedoForce`. -/
theorem printedFacetAlbedoForce_def (f : SurfaceFacet) (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    printedFacetAlbedoForce f P_alb rEarth =
      let cosPhi := f.normal ⬝ᵥ rEarth
      if 0 < cosPhi then
        -(P_alb * f.area) •
          (((1 - f.reflectivity) * cosPhi) • rEarth + (2 * f.reflectivity * cosPhi) • f.normal)
      else 0 :=
  rfl

/-- Evaluation of `printedFacetAlbedoForce`. -/
@[simp, grind =]
theorem printedFacetAlbedoForce_apply (f : SurfaceFacet) (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    printedFacetAlbedoForce f P_alb rEarth =
      if 0 < f.normal ⬝ᵥ rEarth then
        -(P_alb * f.area) •
          (((1 - f.reflectivity) * (f.normal ⬝ᵥ rEarth)) • rEarth +
            (2 * f.reflectivity * (f.normal ⬝ᵥ rEarth)) • f.normal)
      else 0 :=
  rfl

/-- Simplification of `facetSolarForce` on an illuminated facet (`0 < f.normal ⬝ᵥ rSun`). -/
theorem facetSolarForce_of_pos {f : SurfaceFacet} {P_sun : ℝ} {rSun : Fin 3 → ℝ}
    (h : 0 < f.normal ⬝ᵥ rSun) :
    facetSolarForce f P_sun rSun =
      -(P_sun * f.area) •
        (((1 - f.reflectivity) * (f.normal ⬝ᵥ rSun)) • rSun +
          (2 * f.reflectivity * (f.normal ⬝ᵥ rSun) ^ 2) • f.normal) := by
  simp [h]

/-- Vanishing of `facetSolarForce` on a dark facet (`f.normal ⬝ᵥ rSun ≤ 0`). -/
theorem facetSolarForce_of_nonpos {f : SurfaceFacet} {P_sun : ℝ} {rSun : Fin 3 → ℝ}
    (h : f.normal ⬝ᵥ rSun ≤ 0) :
    facetSolarForce f P_sun rSun = 0 := by
  simp [not_lt.mpr h]

/-- Simplification of `facetAlbedoForce` on an illuminated facet (`0 < f.normal ⬝ᵥ rEarth`). -/
theorem facetAlbedoForce_of_pos {f : SurfaceFacet} {P_alb : ℝ} {rEarth : Fin 3 → ℝ}
    (h : 0 < f.normal ⬝ᵥ rEarth) :
    facetAlbedoForce f P_alb rEarth =
      -(P_alb * f.area) •
        (((1 - f.reflectivity) * (f.normal ⬝ᵥ rEarth)) • rEarth +
          (2 * f.reflectivity * (f.normal ⬝ᵥ rEarth) ^ 2) • f.normal) := by
  simp [h]

/-- Vanishing of `facetAlbedoForce` on a dark facet (`f.normal ⬝ᵥ rEarth ≤ 0`). -/
theorem facetAlbedoForce_of_nonpos {f : SurfaceFacet} {P_alb : ℝ} {rEarth : Fin 3 → ℝ}
    (h : f.normal ⬝ᵥ rEarth ≤ 0) :
    facetAlbedoForce f P_alb rEarth = 0 := by
  simp [not_lt.mpr h]

/-- Incidence-angle recovery `cos(arccos(n · rDir)) = n · rDir` for unit normal `n` and unit
radiation direction `rDir`. In the multi-facet subsection of the source paper, the incidence-angle
definitions write `s_⊙` and `s_⊕` for the unit direction vectors `r_⊙` and `r_⊕` introduced
earlier in that subsection. -/
theorem cos_arccos_incidence {n rDir : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hr : rDir ⬝ᵥ rDir = 1) :
    Real.cos (Real.arccos (n ⬝ᵥ rDir)) = n ⬝ᵥ rDir := by
  have hsq : (n ⬝ᵥ rDir) ^ 2 ≤ 1 := by
    have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    have h2 : rDir 0 ^ 2 + rDir 1 ^ 2 + rDir 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hr
    have hd : n ⬝ᵥ rDir = n 0 * rDir 0 + n 1 * rDir 1 + n 2 * rDir 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hd]
    nlinarith [sq_nonneg (n 0 * rDir 1 - n 1 * rDir 0), sq_nonneg (n 0 * rDir 2 - n 2 * rDir 0),
      sq_nonneg (n 1 * rDir 2 - n 2 * rDir 1)]
  have hle : |n ⬝ᵥ rDir| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_one.mpr hsq
  have hbd := abs_le.mp hle
  exact Real.cos_arccos hbd.1 hbd.2

/-- Total radiation force on a single facet: sum of solar and Earth albedo forces. -/
noncomputable def facetRadiationForce (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ)
    (P_alb : ℝ) (rEarth : Fin 3 → ℝ) : Fin 3 → ℝ :=
  facetSolarForce f P_sun rSun + facetAlbedoForce f P_alb rEarth

/-- Definitional expansion of `facetRadiationForce`. -/
theorem facetRadiationForce_def (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ)
    (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    facetRadiationForce f P_sun rSun P_alb rEarth =
      facetSolarForce f P_sun rSun + facetAlbedoForce f P_alb rEarth :=
  rfl

/-- Evaluation of `facetRadiationForce`. -/
@[simp, grind =]
theorem facetRadiationForce_apply (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ)
    (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    facetRadiationForce f P_sun rSun P_alb rEarth =
      facetSolarForce f P_sun rSun + facetAlbedoForce f P_alb rEarth :=
  rfl

/-- Per-facet radiation acceleration `m⁻¹ • F_j^{rad}` for spacecraft mass `m`. -/
noncomputable def facetRadiationAccel (m : ℝ) (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ)
    (P_alb : ℝ) (rEarth : Fin 3 → ℝ) : Fin 3 → ℝ :=
  m⁻¹ • facetRadiationForce f P_sun rSun P_alb rEarth

/-- Definitional expansion of `facetRadiationAccel`. -/
theorem facetRadiationAccel_def (m : ℝ) (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ)
    (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    facetRadiationAccel m f P_sun rSun P_alb rEarth =
      m⁻¹ • facetRadiationForce f P_sun rSun P_alb rEarth :=
  rfl

/-- Evaluation of `facetRadiationAccel`. -/
@[simp, grind =]
theorem facetRadiationAccel_apply (m : ℝ) (f : SurfaceFacet) (P_sun : ℝ) (rSun : Fin 3 → ℝ)
    (P_alb : ℝ) (rEarth : Fin 3 → ℝ) :
    facetRadiationAccel m f P_sun rSun P_alb rEarth =
      m⁻¹ • (facetSolarForce f P_sun rSun + facetAlbedoForce f P_alb rEarth) :=
  rfl

/-- Total multi-facet radiation force summed over a finite facet collection. -/
noncomputable def totalRadiationForce {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet)
    (P_sun : ℝ) (rSun : Fin 3 → ℝ) (P_alb : ι → ℝ) (rEarth : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ j : ι, facetRadiationForce (facets j) P_sun rSun (P_alb j) rEarth

/-- Definitional expansion of `totalRadiationForce`. -/
theorem totalRadiationForce_def {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet)
    (P_sun : ℝ) (rSun : Fin 3 → ℝ) (P_alb : ι → ℝ) (rEarth : Fin 3 → ℝ) :
    totalRadiationForce facets P_sun rSun P_alb rEarth =
      ∑ j : ι, facetRadiationForce (facets j) P_sun rSun (P_alb j) rEarth :=
  rfl

/-- Evaluation of `totalRadiationForce`. -/
@[simp, grind =]
theorem totalRadiationForce_apply {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet)
    (P_sun : ℝ) (rSun : Fin 3 → ℝ) (P_alb : ι → ℝ) (rEarth : Fin 3 → ℝ) :
    totalRadiationForce facets P_sun rSun P_alb rEarth =
      ∑ j : ι, (facetSolarForce (facets j) P_sun rSun +
        facetAlbedoForce (facets j) (P_alb j) rEarth) :=
  rfl

/-- Total multi-facet radiation torque `∑_j r_j × (F_j^⊙ + F_j^⊕)`. -/
noncomputable def totalRadiationTorque {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet)
    (P_sun : ℝ) (rSun : Fin 3 → ℝ) (P_alb : ι → ℝ) (rEarth : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ j : ι, (facets j).pos ⨯₃ facetRadiationForce (facets j) P_sun rSun (P_alb j) rEarth

/-- Definitional expansion of `totalRadiationTorque`. -/
theorem totalRadiationTorque_def {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet)
    (P_sun : ℝ) (rSun : Fin 3 → ℝ) (P_alb : ι → ℝ) (rEarth : Fin 3 → ℝ) :
    totalRadiationTorque facets P_sun rSun P_alb rEarth =
      ∑ j : ι, (facets j).pos ⨯₃ facetRadiationForce (facets j) P_sun rSun (P_alb j) rEarth :=
  rfl

/-- Evaluation of `totalRadiationTorque`. -/
@[simp, grind =]
theorem totalRadiationTorque_apply {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet)
    (P_sun : ℝ) (rSun : Fin 3 → ℝ) (P_alb : ι → ℝ) (rEarth : Fin 3 → ℝ) :
    totalRadiationTorque facets P_sun rSun P_alb rEarth =
      ∑ j : ι, (facets j).pos ⨯₃
        (facetSolarForce (facets j) P_sun rSun + facetAlbedoForce (facets j) (P_alb j) rEarth) :=
  rfl

/-- Area-weighted normal vector sum vanishes for every closed polyhedron. -/
theorem sum_area_normal_eq_zero_of_isClosedPolyhedron {ι : Type*} [Fintype ι]
    {facets : ι → SurfaceFacet} (hclosed : SurfaceFacet.IsClosedPolyhedron facets) :
    ∑ j : ι, (facets j).area • (facets j).normal = 0 :=
  (SurfaceFacet.isClosedPolyhedron_iff facets).mp hclosed

/-- Signed projected area `∑_j A_j (n_j · rDir)` vanishes for every closed polyhedron. -/
theorem sum_area_dot_eq_zero_of_isClosedPolyhedron {ι : Type*} [Fintype ι]
    {facets : ι → SurfaceFacet} (hclosed : SurfaceFacet.IsClosedPolyhedron facets)
    (rDir : Fin 3 → ℝ) :
    ∑ j : ι, (facets j).area * ((facets j).normal ⬝ᵥ rDir) = 0 := by
  have hsum := congrArg (fun v ↦ v ⬝ᵥ rDir) (sum_area_normal_eq_zero_of_isClosedPolyhedron hclosed)
  simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] using hsum

/-- Uniform normal isotropic pressure produces zero net force on any closed polyhedron. -/
theorem totalUniformPressureForce_eq_zero_of_isClosedPolyhedron {ι : Type*} [Fintype ι]
    {facets : ι → SurfaceFacet} (hclosed : SurfaceFacet.IsClosedPolyhedron facets) (P : ℝ) :
    ∑ j : ι, (-(P * (facets j).area)) • (facets j).normal = 0 := by
  calc
    ∑ j : ι, (-(P * (facets j).area)) • (facets j).normal
      = (-P) • ∑ j : ι, (facets j).area • (facets j).normal := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, neg_mul]
    _ = 0 := by rw [sum_area_normal_eq_zero_of_isClosedPolyhedron hclosed, smul_zero]

/-- On any purely absorptive (`reflectivity = 0`) closed polyhedron subject to balanced opposing
radiation beams `(P, rDir)` and `(P, -rDir)`, the net radiation force vanishes identically. -/
theorem totalRadiationForce_absorptive_unif_illumination_eq_zero {ι : Type*} [Fintype ι]
    {facets : ι → SurfaceFacet} (hclosed : SurfaceFacet.IsClosedPolyhedron facets)
    (habs : ∀ j, (facets j).reflectivity = 0) (P : ℝ) (rDir : Fin 3 → ℝ) :
    totalRadiationForce facets P rDir (fun _ ↦ P) (-rDir) = 0 := by
  have hterm : ∀ j : ι,
      facetRadiationForce (facets j) P rDir P (-rDir) =
        -(P * (facets j).area * ((facets j).normal ⬝ᵥ rDir)) • rDir := fun j ↦ by
    rw [facetRadiationForce_def, facetSolarForce_apply, facetAlbedoForce_apply, habs j]
    simp only [sub_zero, one_mul, mul_zero, dotProduct_neg]
    rcases lt_trichotomy 0 ((facets j).normal ⬝ᵥ rDir) with hpos | hzero | hneg
    · simp [hpos, not_lt.mpr (neg_nonpos.mpr hpos.le), smul_smul, mul_assoc]
    · rw [← hzero]
      simp
    · have hpos' : 0 < -((facets j).normal ⬝ᵥ rDir) := neg_pos.mpr hneg
      simp [not_lt.mpr hneg.le, hpos', smul_smul, mul_assoc]
  rw [totalRadiationForce_def]
  calc
    ∑ j : ι, facetRadiationForce (facets j) P rDir P (-rDir)
      = ∑ j : ι, -(P * (facets j).area * ((facets j).normal ⬝ᵥ rDir)) • rDir :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (-P * ∑ j : ι, (facets j).area * ((facets j).normal ⬝ᵥ rDir)) • rDir := by
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by rw [sum_area_dot_eq_zero_of_isClosedPolyhedron hclosed rDir, mul_zero, zero_smul]

/-- Closed-polyhedron cancellation of symmetric normal sums on `section4Octahedron`: the
area-weighted upward-facing normals cancel the area-weighted downward-facing normals. -/
theorem section4Octahedron_sum_normal_z_pos :
    (∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ 0 < (section4Octahedron j).normal ⬝ᵥ ![0, 0, 1]),
      (section4Octahedron j).area • (section4Octahedron j).normal) =
    -(∑ j ∈ Finset.univ.filter
        (fun j : Fin 8 ↦ ¬ 0 < (section4Octahedron j).normal ⬝ᵥ ![0, 0, 1]),
      (section4Octahedron j).area • (section4Octahedron j).normal) := by
  have hsum := sum_area_normal_eq_zero_of_isClosedPolyhedron section4Octahedron_isClosedPolyhedron
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin 8 ↦ 0 < (section4Octahedron j).normal ⬝ᵥ ![0, 0, 1])] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Exact evaluation of `totalRadiationForce` on `section4Octahedron` under pure solar pressure
along `rSun = ![0, 0, 1]`: the net force equals `![0, 0, -(9 / 5) * P_sun]`. -/
theorem section4Octahedron_solar_force (P_sun : ℝ) :
    totalRadiationForce section4Octahedron P_sun ![0, 0, 1] (fun _ ↦ 0) ![0, 0, 1] =
      ![0, 0, -(9 / 5) * P_sun] := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr hsqrt
  have hinv_neg : ¬ (0 < -(Real.sqrt 3)⁻¹) := not_lt.mpr (neg_nonpos.mpr hinv_pos.le)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := hsqrt.ne'
  rw [totalRadiationForce_apply, section4Octahedron_def, Fin.sum_univ_eight]
  ext i
  fin_cases i
  · simp [octahedronFacet_normal, octahedronFacet_area, octahedronFacet_reflectivity,
      dotProduct, Fin.sum_univ_three, hinv_pos, hinv_neg]
  · simp [octahedronFacet_normal, octahedronFacet_area, octahedronFacet_reflectivity,
      dotProduct, Fin.sum_univ_three, hinv_pos, hinv_neg]
  · simp [octahedronFacet_normal, octahedronFacet_area, octahedronFacet_reflectivity,
      dotProduct, Fin.sum_univ_three, hinv_pos, hinv_neg]
    field_simp [hsqrt_ne]
    ring

/-- Under pure solar radiation along `![0, 0, 1]`, the net radiation torque on the symmetric
`section4Octahedron` vanishes identically. -/
theorem section4Octahedron_solar_torque (P_sun : ℝ) :
    totalRadiationTorque section4Octahedron P_sun ![0, 0, 1] (fun _ ↦ 0) ![0, 0, 1] = 0 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr hsqrt
  have hinv_neg : ¬ (0 < -(Real.sqrt 3)⁻¹) := not_lt.mpr (neg_nonpos.mpr hinv_pos.le)
  rw [totalRadiationTorque_apply, section4Octahedron_def, Fin.sum_univ_eight]
  ext i
  (fin_cases i <;>
    simp [octahedronFacet_normal, octahedronFacet_area, octahedronFacet_reflectivity,
      octahedronFacet_pos, dotProduct, Fin.sum_univ_three, cross_apply, hinv_pos, hinv_neg]);
    ring

/-- Asymmetric Earth albedo pressure across facets produces a nonzero radiation torque on
`section4Octahedron`. -/
theorem section4Octahedron_asymmetric_albedo_torque_witness :
    totalRadiationTorque section4Octahedron 0 ![0, 0, 1] (Pi.single 0 1) ![0, 0, 1] ≠ 0 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr hsqrt
  have hinv_neg : ¬ (0 < -(Real.sqrt 3)⁻¹) := not_lt.mpr (neg_nonpos.mpr hinv_pos.le)
  intro h
  have h0 := congrFun h 0
  rw [totalRadiationTorque_apply, section4Octahedron_def, Fin.sum_univ_eight] at h0
  simp [octahedronFacet_normal, octahedronFacet_area, octahedronFacet_reflectivity,
    octahedronFacet_pos, dotProduct, Fin.sum_univ_three, cross_apply, hinv_pos, hinv_neg] at h0
  field_simp [hsqrt.ne'] at h0
  norm_num at h0

/-- Facet-level discrepancy between the physical quadratic specular law `facetSolarForce` and the
printed linear specular formula `printedFacetSolarForce` when `0 < P_sun`, `0 < area`,
`0 < reflectivity`, and `0 < cos θ < 1`. -/
theorem facetSolarForce_ne_printedFacetSolarForce {f : SurfaceFacet} {P_sun : ℝ}
    {rSun : Fin 3 → ℝ} (hP : 0 < P_sun) (hA : 0 < f.area) (hρ : 0 < f.reflectivity)
    (hn : f.normal ≠ 0) (hpos : 0 < f.normal ⬝ᵥ rSun) (hlt : f.normal ⬝ᵥ rSun < 1) :
    facetSolarForce f P_sun rSun ≠ printedFacetSolarForce f P_sun rSun := by
  rw [facetSolarForce_of_pos hpos, printedFacetSolarForce_apply]
  simp only [hpos, ↓reduceIte]
  intro heq
  have h1 := (smul_right_inj (neg_ne_zero.mpr (mul_pos hP hA).ne')).mp heq
  have h2 := add_left_cancel h1
  have h3 := smul_left_injective ℝ hn h2
  have hmul : 0 < 2 * f.reflectivity * (f.normal ⬝ᵥ rSun) := by positivity
  nlinarith

/-- Concrete facet-level discrepancy witness on `octahedronFacet 1 1 1` illuminated along
`![0, 0, 1]`. -/
theorem octahedronFacet_solarForce_ne_printed_witness :
    let f := octahedronFacet 1 1 1
    f.IsPhysical ∧
      facetSolarForce f 1 ![0, 0, 1] ≠ printedFacetSolarForce f 1 ![0, 0, 1] := by
  intro f
  have hphys : f.IsPhysical := octahedronFacet_isPhysical (by norm_num) (by norm_num) (by norm_num)
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdot : f.normal ⬝ᵥ ![0, 0, 1] = (Real.sqrt 3)⁻¹ := by
    simp [f, octahedronFacet_normal, dotProduct, Fin.sum_univ_three]
  have hlt1 : (Real.sqrt 3)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hn : f.normal ≠ 0 := by
    intro h0
    have hz := congrFun h0 2
    simp [f, octahedronFacet_normal] at hz
  refine ⟨hphys, facetSolarForce_ne_printedFacetSolarForce one_pos ?_ ?_ hn ?_ ?_⟩
  · simp [f, octahedronFacet_area, hsqrt]
  · simp [f, octahedronFacet_reflectivity]
  · rw [hdot]; exact inv_pos.mpr hsqrt
  · rwa [hdot]

/-- Differential solar radiation force per unit surface area at sphere coordinates `(θ, φ)` under
the quadratic specular cosine law `2 * ρ * cos² θ_s * n`. -/
noncomputable def sphereQuadraticForceDensity (P_sun ρ : ℝ) (rSun : Fin 3 → ℝ)
    (θ φ : ℝ) : Fin 3 → ℝ :=
  let n := Geometry.Sphere.unitNormal θ φ
  let cosTheta := n ⬝ᵥ rSun
  if 0 < cosTheta then
    -P_sun • (((1 - ρ) * cosTheta) • rSun + (2 * ρ * cosTheta ^ 2) • n)
  else 0

/-- Definitional expansion of `sphereQuadraticForceDensity`. -/
theorem sphereQuadraticForceDensity_def (P_sun ρ : ℝ) (rSun : Fin 3 → ℝ) (θ φ : ℝ) :
    sphereQuadraticForceDensity P_sun ρ rSun θ φ =
      let n := Geometry.Sphere.unitNormal θ φ
      let cosTheta := n ⬝ᵥ rSun
      if 0 < cosTheta then
        -P_sun • (((1 - ρ) * cosTheta) • rSun + (2 * ρ * cosTheta ^ 2) • n)
      else 0 :=
  rfl

/-- Evaluation of `sphereQuadraticForceDensity`. -/
@[simp, grind =]
theorem sphereQuadraticForceDensity_apply (P_sun ρ : ℝ) (rSun : Fin 3 → ℝ) (θ φ : ℝ) :
    sphereQuadraticForceDensity P_sun ρ rSun θ φ =
      if 0 < Geometry.Sphere.unitNormal θ φ ⬝ᵥ rSun then
        -P_sun • (((1 - ρ) * (Geometry.Sphere.unitNormal θ φ ⬝ᵥ rSun)) • rSun +
          (2 * ρ * (Geometry.Sphere.unitNormal θ φ ⬝ᵥ rSun) ^ 2) •
            Geometry.Sphere.unitNormal θ φ)
      else 0 :=
  rfl

/-- Differential solar radiation force per unit surface area at sphere coordinates `(θ, φ)` under
the printed Section 2c linear specular cosine law `2 * ρ * cos θ_s * n`. -/
noncomputable def spherePrintedForceDensity (P_sun ρ : ℝ) (rSun : Fin 3 → ℝ)
    (θ φ : ℝ) : Fin 3 → ℝ :=
  let n := Geometry.Sphere.unitNormal θ φ
  let cosTheta := n ⬝ᵥ rSun
  if 0 < cosTheta then
    -P_sun • (((1 - ρ) * cosTheta) • rSun + (2 * ρ * cosTheta) • n)
  else 0

/-- Definitional expansion of `spherePrintedForceDensity`. -/
theorem spherePrintedForceDensity_def (P_sun ρ : ℝ) (rSun : Fin 3 → ℝ) (θ φ : ℝ) :
    spherePrintedForceDensity P_sun ρ rSun θ φ =
      let n := Geometry.Sphere.unitNormal θ φ
      let cosTheta := n ⬝ᵥ rSun
      if 0 < cosTheta then
        -P_sun • (((1 - ρ) * cosTheta) • rSun + (2 * ρ * cosTheta) • n)
      else 0 :=
  rfl

/-- Evaluation of `spherePrintedForceDensity`. -/
@[simp, grind =]
theorem spherePrintedForceDensity_apply (P_sun ρ : ℝ) (rSun : Fin 3 → ℝ) (θ φ : ℝ) :
    spherePrintedForceDensity P_sun ρ rSun θ φ =
      if 0 < Geometry.Sphere.unitNormal θ φ ⬝ᵥ rSun then
        -P_sun • (((1 - ρ) * (Geometry.Sphere.unitNormal θ φ ⬝ᵥ rSun)) • rSun +
          (2 * ρ * (Geometry.Sphere.unitNormal θ φ ⬝ᵥ rSun)) • Geometry.Sphere.unitNormal θ φ)
      else 0 :=
  rfl

private lemma integral_sin_pow_mul_cos_zero_pi_div_two (n : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n * Real.cos θ = 1 / ((n : ℝ) + 1) := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x ↦ Real.sin x ^ (n + 1) / ((n : ℝ) + 1))
        (Real.sin θ ^ n * Real.cos θ) θ := fun θ _ ↦ by
    have hpow := ((Real.hasDerivAt_sin θ).pow (n + 1)).div_const ((n : ℝ) + 1)
    refine hpow.congr_deriv ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_sin.pow n).mul Real.continuous_cos).intervalIntegrable _ _)]
  simp [Real.sin_pi_div_two]

private lemma sphericalSurfaceIntegral_trigPhi_zero (R : ℝ) (h c : ℝ → ℝ)
    (hc : (∀ φ, c φ = Real.cos φ) ∨ (∀ φ, c φ = Real.sin φ)) :
    Geometry.Sphere.sphericalSurfaceIntegral R (fun θ φ ↦ h θ * c φ) = 0 := by
  have hc_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), c φ = 0 := by
    rcases hc with hcos | hsin
    · simp_rw [hcos]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ Real.hasDerivAt_sin φ)
        (Real.continuous_cos.intervalIntegrable _ _), Real.sin_two_pi, Real.sin_zero, sub_self]
    · simp_rw [hsin]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun φ _ ↦ ((Real.hasDerivAt_cos φ).neg).congr_deriv (neg_neg _))
        (Real.continuous_sin.intervalIntegrable _ _), Pi.neg_apply, Pi.neg_apply,
        Real.cos_two_pi, Real.cos_zero]
      ring
  rw [Geometry.Sphere.sphericalSurfaceIntegral_def]
  have hzero : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (h θ * c φ) * (R ^ 2 * Real.cos θ) = 0 := fun θ ↦ by
    have hpull : (fun φ ↦ (h θ * c φ) * (R ^ 2 * Real.cos θ)) =
        fun φ ↦ (h θ * (R ^ 2 * Real.cos θ)) * c φ := by
      ext φ; ring
    rw [hpull, intervalIntegral.integral_const_mul, hc_int, mul_zero]
  simp_rw [hzero]
  simp

private lemma sphericalSurfaceIntegral_zAxis_piecewise (R : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Geometry.Sphere.sphericalSurfaceIntegral R (fun θ _ ↦ if 0 < Real.sin θ then g θ else 0) =
      (2 * Real.pi * R ^ 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ * Real.cos θ := by
  rw [Geometry.Sphere.sphericalSurfaceIntegral_def]
  have hinner : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (if 0 < Real.sin θ then g θ else 0) * (R ^ 2 * Real.cos θ) =
      (2 * Real.pi * R ^ 2) * (if 0 < Real.sin θ then g θ * Real.cos θ else 0) := fun θ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  congr 1
  have hneg_zero : Set.EqOn (fun θ ↦ if 0 < Real.sin θ then g θ * Real.cos θ else 0) (fun _ ↦ 0)
      (Set.Ioc (-Real.pi / 2) 0) := fun θ hθ ↦ by
    have hsin_le : Real.sin θ ≤ 0 := by
      have hneg_mem : 0 ≤ -θ ∧ -θ ≤ Real.pi :=
        ⟨neg_nonneg.mpr hθ.2, by linarith [hθ.1, Real.pi_pos]⟩
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hneg_mem.1 hneg_mem.2
      rw [Real.sin_neg] at hsn
      linarith
    simp [not_lt.mpr hsin_le]
  have hpos_eq : Set.EqOn (fun θ ↦ if 0 < Real.sin θ then g θ * Real.cos θ else 0)
      (fun θ ↦ g θ * Real.cos θ) (Set.Ioc 0 (Real.pi / 2)) := fun θ hθ ↦ by
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos]))
    simp [hsin_pos]
  have hle1 : -Real.pi / 2 ≤ (0 : ℝ) := by linarith [Real.pi_pos]
  have hle2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hint1 : IntervalIntegrable (fun θ ↦ if 0 < Real.sin θ then g θ * Real.cos θ else 0)
      MeasureTheory.volume (-Real.pi / 2) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle1]
    exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
      hneg_zero.symm measurableSet_Ioc
  have hint2 : IntervalIntegrable (fun θ ↦ if 0 < Real.sin θ then g θ * Real.cos θ else 0)
      MeasureTheory.volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle2]
    exact (hg.mul Real.continuous_cos).integrableOn_Ioc.congr_fun hpos_eq.symm measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : ∫ θ in (-Real.pi / 2)..(0 : ℝ),
      (if 0 < Real.sin θ then g θ * Real.cos θ else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hle1, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      hneg_zero]
    simp
  have hi2 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (if 0 < Real.sin θ then g θ * Real.cos θ else 0) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ * Real.cos θ := by
    rw [intervalIntegral.integral_of_le hle2, intervalIntegral.integral_of_le hle2]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpos_eq
  rw [hi1, hi2, zero_add]

private lemma unitNormal_dot_e3 (θ φ : ℝ) :
    Geometry.Sphere.unitNormal θ φ ⬝ᵥ ![0, 0, 1] = Real.sin θ := by
  simp [Geometry.Sphere.unitNormal_def, dotProduct, Fin.sum_univ_three]

private lemma sphericalSurfaceIntegral_zAxis_sin_lin_pow (R a b : ℝ) (m : ℕ) :
    Geometry.Sphere.sphericalSurfaceIntegral R
      (fun θ _ ↦ if 0 < Real.sin θ then a * Real.sin θ + b * Real.sin θ ^ m else 0) =
      (2 * Real.pi * R ^ 2) * (a * (1 / 2) + b * (1 / ((m : ℝ) + 1))) := by
  have hg : Continuous (fun θ ↦ a * Real.sin θ + b * Real.sin θ ^ m) :=
    (continuous_const.mul Real.continuous_sin).add
      (continuous_const.mul (Real.continuous_sin.pow m))
  rw [sphericalSurfaceIntegral_zAxis_piecewise R hg]
  have hsplit : (fun θ ↦ (a * Real.sin θ + b * Real.sin θ ^ m) * Real.cos θ) =
      fun θ ↦ a * (Real.sin θ ^ 1 * Real.cos θ) + b * (Real.sin θ ^ m * Real.cos θ) := by
    ext θ; ring
  have hi1 : IntervalIntegrable (fun θ ↦ a * (Real.sin θ ^ 1 * Real.cos θ))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_const.mul ((Real.continuous_sin.pow 1).mul Real.continuous_cos)).intervalIntegrable
      _ _
  have him : IntervalIntegrable (fun θ ↦ b * (Real.sin θ ^ m * Real.cos θ))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_const.mul ((Real.continuous_sin.pow m).mul Real.continuous_cos)).intervalIntegrable
      _ _
  rw [hsplit, intervalIntegral.integral_add hi1 him, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_pow_mul_cos_zero_pi_div_two 1,
    integral_sin_pow_mul_cos_zero_pi_div_two m]
  norm_num

/-- **Exact spherical integral of the quadratic specular radiation law**: integrating
`sphereQuadraticForceDensity P_sun ρ ![0, 0, 1]` over a sphere of radius `R` yields the
reflectivity-independent net solar radiation force `![0, 0, -(π R² P_sun)]`. -/
theorem sphericalSurfaceIntegral_sphereQuadraticForceDensity (R P_sun ρ : ℝ) (i : Fin 3) :
    Geometry.Sphere.sphericalSurfaceIntegral R
      (fun θ φ ↦ sphereQuadraticForceDensity P_sun ρ ![0, 0, 1] θ φ i) =
      ![0, 0, -(Real.pi * R ^ 2 * P_sun)] i := by
  match i with
  | 0 =>
    have hfn : (fun θ φ ↦ sphereQuadraticForceDensity P_sun ρ ![0, 0, 1] θ φ 0) =
        fun θ φ ↦
          (if 0 < Real.sin θ then -P_sun * (2 * ρ * Real.sin θ ^ 2 * Real.cos θ) else 0) *
            Real.cos φ := by
      ext θ φ
      simp only [sphereQuadraticForceDensity_apply, unitNormal_dot_e3]
      split_ifs
      · simp [Geometry.Sphere.unitNormal_def]; ring
      · simp
    rw [hfn]
    exact sphericalSurfaceIntegral_trigPhi_zero R _ Real.cos (Or.inl fun _ ↦ rfl)
  | 1 =>
    have hfn : (fun θ φ ↦ sphereQuadraticForceDensity P_sun ρ ![0, 0, 1] θ φ 1) =
        fun θ φ ↦
          (if 0 < Real.sin θ then -P_sun * (2 * ρ * Real.sin θ ^ 2 * Real.cos θ) else 0) *
            Real.sin φ := by
      ext θ φ
      simp only [sphereQuadraticForceDensity_apply, unitNormal_dot_e3]
      split_ifs
      · simp [Geometry.Sphere.unitNormal_def]; ring
      · simp
    rw [hfn]
    exact sphericalSurfaceIntegral_trigPhi_zero R _ Real.sin (Or.inr fun _ ↦ rfl)
  | 2 =>
    have hfn : (fun θ φ ↦ sphereQuadraticForceDensity P_sun ρ ![0, 0, 1] θ φ 2) =
        fun θ _ ↦ if 0 < Real.sin θ then
          (-P_sun * (1 - ρ)) * Real.sin θ + (-P_sun * (2 * ρ)) * Real.sin θ ^ 3 else 0 := by
      ext θ φ
      simp only [sphereQuadraticForceDensity_apply, unitNormal_dot_e3]
      split_ifs
      · simp [Geometry.Sphere.unitNormal_def]; ring
      · rfl
    rw [hfn, sphericalSurfaceIntegral_zAxis_sin_lin_pow R (-P_sun * (1 - ρ)) (-P_sun * (2 * ρ)) 3]
    change (2 * Real.pi * R ^ 2) *
        ((-P_sun * (1 - ρ)) * (1 / 2) + (-P_sun * (2 * ρ)) * (1 / ((3 : ℕ) + 1))) =
      -(Real.pi * R ^ 2 * P_sun)
    norm_num
    ring

/-- **Exact spherical integral of the printed linear specular law**: integrating
`spherePrintedForceDensity P_sun ρ ![0, 0, 1]` over a sphere of radius `R` yields
`![0, 0, -(π R² P_sun (1 + ρ / 3))]`. -/
theorem sphericalSurfaceIntegral_spherePrintedForceDensity (R P_sun ρ : ℝ) (i : Fin 3) :
    Geometry.Sphere.sphericalSurfaceIntegral R
      (fun θ φ ↦ spherePrintedForceDensity P_sun ρ ![0, 0, 1] θ φ i) =
      ![0, 0, -(Real.pi * R ^ 2 * P_sun * (1 + ρ / 3))] i := by
  match i with
  | 0 =>
    have hfn : (fun θ φ ↦ spherePrintedForceDensity P_sun ρ ![0, 0, 1] θ φ 0) =
        fun θ φ ↦
          (if 0 < Real.sin θ then -P_sun * (2 * ρ * Real.sin θ * Real.cos θ) else 0) *
            Real.cos φ := by
      ext θ φ
      simp only [spherePrintedForceDensity_apply, unitNormal_dot_e3]
      split_ifs
      · simp [Geometry.Sphere.unitNormal_def]; ring
      · simp
    rw [hfn]
    exact sphericalSurfaceIntegral_trigPhi_zero R _ Real.cos (Or.inl fun _ ↦ rfl)
  | 1 =>
    have hfn : (fun θ φ ↦ spherePrintedForceDensity P_sun ρ ![0, 0, 1] θ φ 1) =
        fun θ φ ↦
          (if 0 < Real.sin θ then -P_sun * (2 * ρ * Real.sin θ * Real.cos θ) else 0) *
            Real.sin φ := by
      ext θ φ
      simp only [spherePrintedForceDensity_apply, unitNormal_dot_e3]
      split_ifs
      · simp [Geometry.Sphere.unitNormal_def]; ring
      · simp
    rw [hfn]
    exact sphericalSurfaceIntegral_trigPhi_zero R _ Real.sin (Or.inr fun _ ↦ rfl)
  | 2 =>
    have hfn : (fun θ φ ↦ spherePrintedForceDensity P_sun ρ ![0, 0, 1] θ φ 2) =
        fun θ _ ↦ if 0 < Real.sin θ then
          (-P_sun * (1 - ρ)) * Real.sin θ + (-P_sun * (2 * ρ)) * Real.sin θ ^ 2 else 0 := by
      ext θ φ
      simp only [spherePrintedForceDensity_apply, unitNormal_dot_e3]
      split_ifs
      · simp [Geometry.Sphere.unitNormal_def]; ring
      · rfl
    rw [hfn, sphericalSurfaceIntegral_zAxis_sin_lin_pow R (-P_sun * (1 - ρ)) (-P_sun * (2 * ρ)) 2]
    change (2 * Real.pi * R ^ 2) *
        ((-P_sun * (1 - ρ)) * (1 / 2) + (-P_sun * (2 * ρ)) * (1 / ((2 : ℕ) + 1))) =
      -(Real.pi * R ^ 2 * P_sun * (1 + ρ / 3))
    norm_num
    ring

/-- **Spherical integration discrepancy between the printed and quadratic specular laws**:
integrating `sphereQuadraticForceDensity` over a sphere of radius `R` yields the exact
reflectivity-independent radiation force `-π R² P_sun` along `![0, 0, 1]`, whereas integrating the
printed linear specular formula `spherePrintedForceDensity` yields
`-π R² P_sun (1 + ρ / 3)`, strictly overestimating the force magnitude whenever `R > 0`,
`P_sun > 0`, and `ρ > 0` (by a factor of `4 / 3` at `R = 1, ρ = 1`). -/
theorem sphericalIntegral_printed_vs_quadratic_specular (R P_sun ρ : ℝ) :
    let F_quad := fun i : Fin 3 ↦ Geometry.Sphere.sphericalSurfaceIntegral R
      (fun θ φ ↦ sphereQuadraticForceDensity P_sun ρ ![0, 0, 1] θ φ i)
    let F_print := fun i : Fin 3 ↦ Geometry.Sphere.sphericalSurfaceIntegral R
      (fun θ φ ↦ spherePrintedForceDensity P_sun ρ ![0, 0, 1] θ φ i)
    F_quad = ![0, 0, -(Real.pi * R ^ 2 * P_sun)] ∧
      F_print = ![0, 0, -(Real.pi * R ^ 2 * P_sun * (1 + ρ / 3))] ∧
      F_print 2 - F_quad 2 = -(Real.pi * R ^ 2 * P_sun * (ρ / 3)) ∧
      (0 < R → 0 < P_sun → 0 < ρ → F_print 2 < F_quad 2 ∧ F_print ≠ F_quad) ∧
      (P_sun ≠ 0 →
        Geometry.Sphere.sphericalSurfaceIntegral 1
            (fun θ φ ↦ spherePrintedForceDensity P_sun 1 ![0, 0, 1] θ φ 2) =
          (4 / 3 : ℝ) * Geometry.Sphere.sphericalSurfaceIntegral 1
            (fun θ φ ↦ sphereQuadraticForceDensity P_sun 1 ![0, 0, 1] θ φ 2) ∧
        Geometry.Sphere.sphericalSurfaceIntegral 1
            (fun θ φ ↦ spherePrintedForceDensity P_sun 1 ![0, 0, 1] θ φ 2) ≠
          Geometry.Sphere.sphericalSurfaceIntegral 1
            (fun θ φ ↦ sphereQuadraticForceDensity P_sun 1 ![0, 0, 1] θ φ 2)) := by
  intro F_quad F_print
  have hQ : F_quad = ![0, 0, -(Real.pi * R ^ 2 * P_sun)] :=
    funext (sphericalSurfaceIntegral_sphereQuadraticForceDensity R P_sun ρ)
  have hP : F_print = ![0, 0, -(Real.pi * R ^ 2 * P_sun * (1 + ρ / 3))] :=
    funext (sphericalSurfaceIntegral_spherePrintedForceDensity R P_sun ρ)
  refine ⟨hQ, hP, ?_, ?_, ?_⟩
  · rw [hP, hQ]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  · intro hR hPsun hρ
    have hdiff : F_print 2 - F_quad 2 < 0 := by
      rw [hP, hQ]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hpos : 0 < Real.pi * R ^ 2 * P_sun * (ρ / 3) :=
        mul_pos (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hR)) hPsun)
          (div_pos hρ (by norm_num))
      linarith
    exact ⟨sub_neg.mp hdiff, fun heq ↦ (sub_neg.mp hdiff).ne (congrFun heq 2)⟩
  · intro hPsun
    have hq1 := sphericalSurfaceIntegral_sphereQuadraticForceDensity 1 P_sun 1 2
    have hp1 := sphericalSurfaceIntegral_spherePrintedForceDensity 1 P_sun 1 2
    rw [hq1, hp1]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
    refine ⟨by ring, fun heq ↦ hPsun ?_⟩
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hzero : -(Real.pi * P_sun * (1 + 1 / 3)) - -(Real.pi * P_sun) = 0 := sub_eq_zero.mpr heq
    have hfac : -(Real.pi * P_sun) * (1 / 3 : ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left hpi
    · norm_num at h2

end MultiFacetRadiation

end Papers.arxiv_2604_21024
