module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mian Xie, Pedro Navas, Susana López-Querol,
   "An implicit locking-free B-spline Material Point Method for large strain geotechnical
   modelling", arXiv:2609.26104v1, https://arxiv.org/abs/2609.26104v1, DOI:
   https://doi.org/10.1002/nag.3599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26104.BSplineConnectivity
public import Papers.arxiv_2609_26104.ImplicitAlgorithm
public import Papers.arxiv_2609_26104.LargeStrainConstitutive
public import Papers.arxiv_2609_26104.ModifiedFBar

import Mathlib.Algebra.Order.Star.Real

/-!
# End-to-End Coupled Implicit Locking-Free B-Spline MPM Loading Step

Formalization of one complete loading step ($t \to t + \mathrm{d}t$, Section 2.4, Steps (1)–(11))
of the implicit locking-free B-spline Material Point Method (BSMPM) of Xie, Navas, and
López-Querol (`arXiv:2609.26104`), composing all four sibling modules:

1. **Step (2) P2G kinematic and external force transfers**: `BSplineMPM.nodalExtForce`, the bridge
   `BSplineMPM.lumpedNodalMass_eq_nodalMass`, global mass and external force conservation, total
   linear momentum / inertial force conservation (`BSplineMPM.sum_nodalMass_smul_nodalAvg_eq`),
   and active-node constant-velocity reproduction (`BSplineMPM.nodalAvg_const_vel`).
2. **Steps (4)–(5a) kinematics, modified F-bar Hencky–Cauchy stress update, and B-matrix**:
   `BSplineMPM.incDeformationGrad`, `BSplineMPM.updatedDeformationGrad`, `BSplineMPM.updatedVolume`,
   `BSplineMPM.elasticPredictorCauchyStress`, `BSplineMPM.planeStrainBMatrix`,
   `BSplineMPM.internalNodalForce`, rigid-translation invariance
   (`BSplineMPM.incDeformationGrad_const`,
   `BSplineMPM.elasticPredictorCauchyStress_rigidTranslation`), additive volumetric decoupling of
   modified F-bar Hencky strain (`BSplineMPM.trace_henckyStrain_modifiedFBar`), Cauchy stress
   symmetry, uniform-deformation reduction
   (`BSplineMPM.cauchyGreenUpdate_eq_modifiedFBar_of_uniform`), exact continuum virtual-work
   equivalence (`BSplineMPM.dotProduct_planeStrainBMatrix_mulVec_voigtStressVec2D`), and discrete
   action–reaction balance (`BSplineMPM.sum_planeStrainBMatrix_transpose_mulVec_eq_zero`,
   `BSplineMPM.sum_internalNodalForce_eq_zero`).
3. **Steps (10)–(11) converged G2P updates and next-step invariant**:
   `BSplineMPM.updatedParticlePos`, `BSplineMPM.updatedParticleDispl`,
   `BSplineMPM.updatedParticleAccel`, `BSplineMPM.updatedParticleVel`, position–displacement
   increment consistency, rigid-translation and constant-acceleration reproduction, exact
   P2G–Newmark–G2P trapezoidal velocity consistency
   (`BSplineMPM.updatedParticleVel_uniform_eq_newmarkVel`), and Step (11e) `PosDef` preservation
   (`BSplineMPM.posDef_savedCauchyGreen`).
4. **End-to-end Fig. 1 2-D quadratic BSMPM coupled step witness**: concrete 2-particle, 30-node
   (`6 × 5`, `q = 2`) coupled step on `(1, 2) × (1, 2)` with Table 1 granular column collapse
   parameters ($E = 5840$, $\nu = 0.3$, $\Delta t = 0.00025$) simultaneously certifying all four
   modules (`BSplineMPM.fig1_coupled_step_witness`).

## Main declarations

* **Step (2)**: `BSplineMPM.nodalExtForce`, `BSplineMPM.lumpedNodalMass_eq_nodalMass`,
  `BSplineMPM.sum_nodalMass_eq_sum`, `BSplineMPM.sum_nodalExtForce_eq_sum`,
  `BSplineMPM.nodalMass_smul_nodalAvg_eq_p2gWeighted`, `BSplineMPM.sum_nodalMass_smul_nodalAvg_eq`,
  `BSplineMPM.nodalAvg_const_vel`.
* **Steps (4)–(5a)**: `BSplineMPM.incDeformationGrad`, `BSplineMPM.incDeformationGrad_zero`,
  `BSplineMPM.incDeformationGrad_const`, `BSplineMPM.updatedDeformationGrad`,
  `BSplineMPM.det_updatedDeformationGrad`, `BSplineMPM.updatedVolume`,
  `BSplineMPM.updatedVolume_pos`, `BSplineMPM.elasticPredictorCauchyStress`,
  `BSplineMPM.trace_henckyStrain_modifiedFBar`, `BSplineMPM.isSymm_elasticPredictorCauchyStress`,
  `BSplineMPM.elasticPredictorCauchyStress_rigidTranslation`,
  `BSplineMPM.cauchyGreenUpdate_eq_modifiedFBar_of_uniform`, `BSplineMPM.sum_spatialGrad_eq_zero`,
  `BSplineMPM.planeStrainBMatrix`, `BSplineMPM.planeStrainBMatrix_mulVec_const`,
  `BSplineMPM.sum_planeStrainBMatrix_transpose_mulVec_eq_zero`,
  `BSplineMPM.dotProduct_planeStrainBMatrix_mulVec_voigtStressVec2D`,
  `BSplineMPM.internalNodalForce`, `BSplineMPM.sum_internalNodalForce_eq_zero`.
* **Steps (10)–(11)**: `BSplineMPM.updatedParticlePos`, `BSplineMPM.updatedParticleDispl`,
  `BSplineMPM.updatedParticleAccel`, `BSplineMPM.updatedParticleVel`,
  `BSplineMPM.updatedParticlePos_eq_add_interpDispl`,
  `BSplineMPM.updatedParticlePos_sub_eq_updatedParticleDispl_sub`,
  `BSplineMPM.updatedParticlePos_const`, `BSplineMPM.updatedParticleDispl_const`,
  `BSplineMPM.updatedParticleAccel_const`, `BSplineMPM.updatedParticleVel_uniform_eq_newmarkVel`,
  `BSplineMPM.posDef_savedCauchyGreen`.
* **Fig. 1 witness**: `BSplineMPM.fig1WitnessPos`, `BSplineMPM.fig1WitnessShape`,
  `BSplineMPM.fig1WitnessGrad`, `BSplineMPM.fig1WitnessMass`, `BSplineMPM.fig1WitnessDispl`,
  `BSplineMPM.fig1_coupled_step_witness`.

## Source correspondence

Anchored to `NAG-BSMPM.tex`, Section 2.4 (`\label{subsec:24}`):
* Step (1): `BSplineMPM.fig1WitnessPos`, `BSplineMPM.fig1WitnessShape`,
  `BSplineMPM.fig1WitnessGrad`, `BSplineMPM.fig1_coupled_step_witness`.
* Step (2a)–(2d): `BSplineMPM.lumpedNodalMass_eq_nodalMass`, `BSplineMPM.sum_nodalMass_eq_sum`,
  `BSplineMPM.nodalExtForce`, `BSplineMPM.sum_nodalExtForce_eq_sum`,
  `BSplineMPM.sum_nodalMass_smul_nodalAvg_eq`, `BSplineMPM.nodalAvg_const_vel`.
* Step (4a)–(4i): `BSplineMPM.incDeformationGrad`, `BSplineMPM.incDeformationGrad_const`,
  `BSplineMPM.updatedDeformationGrad`, `BSplineMPM.det_updatedDeformationGrad`,
  `BSplineMPM.updatedVolume`, `BSplineMPM.updatedVolume_pos`,
  `BSplineMPM.elasticPredictorCauchyStress`, `BSplineMPM.trace_henckyStrain_modifiedFBar`,
  `BSplineMPM.isSymm_elasticPredictorCauchyStress`,
  `BSplineMPM.elasticPredictorCauchyStress_rigidTranslation`,
  `BSplineMPM.cauchyGreenUpdate_eq_modifiedFBar_of_uniform`.
* Steps (5a), (6): `BSplineMPM.sum_spatialGrad_eq_zero`, `BSplineMPM.planeStrainBMatrix`,
  `BSplineMPM.planeStrainBMatrix_mulVec_const`,
  `BSplineMPM.sum_planeStrainBMatrix_transpose_mulVec_eq_zero`,
  `BSplineMPM.dotProduct_planeStrainBMatrix_mulVec_voigtStressVec2D`,
  `BSplineMPM.internalNodalForce`, `BSplineMPM.sum_internalNodalForce_eq_zero`,
  `BSplineMPM.fig1_coupled_step_witness`.
* Steps (10a)–(10b), (11a)–(11e): `BSplineMPM.updatedParticlePos`,
  `BSplineMPM.updatedParticleDispl`, `BSplineMPM.updatedParticleAccel`,
  `BSplineMPM.updatedParticleVel`, `BSplineMPM.updatedParticlePos_sub_eq_updatedParticleDispl_sub`,
  `BSplineMPM.updatedParticlePos_const`, `BSplineMPM.updatedParticleAccel_const`,
  `BSplineMPM.updatedParticleVel_uniform_eq_newmarkVel`, `BSplineMPM.posDef_savedCauchyGreen`.

-/

@[expose] public section

namespace Papers.arxiv_2609_26104

open Matrix
open scoped Matrix

/-! ### 1. Step (2): Particle-to-Grid (P2G) Kinematic and External Force Transfers -/

section Step2P2G

variable {P G E : Type*} [Fintype P]

/-- Particle-to-grid (P2G) nodal external force transfer `Fext_I = ∑ p, N I p • fext p`
accumulating material-point external forces `fext` onto grid node `I` in a real module `E`. -/
noncomputable def nodalExtForce [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (fext : P → E) (I : G) : E :=
  ∑ p, N I p • fext p
/-- Definitional unfolding of `BSplineMPM.nodalExtForce`. -/
theorem nodalExtForce_def [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (fext : P → E) (I : G) :
    nodalExtForce N fext I = ∑ p, N I p • fext p := rfl
/-- Zero material-point external forces map to zero nodal external force at every grid node. -/
@[simp, grind =]
theorem nodalExtForce_zero [AddCommMonoid E] [Module ℝ E] (N : G → P → ℝ) (I : G) :
    nodalExtForce N (0 : P → E) I = 0 := by simp [nodalExtForce_def]

/-- Exact bridge identifying 2-D B-spline `BSplineMPM.lumpedNodalMass` with general P2G
`BSplineMPM.nodalMass` evaluated at `BSplineMPM.shapeFun2D`. -/
theorem lumpedNodalMass_eq_nodalMass (kx ky : ℕ → ℝ) (q nx ny : ℕ)
    (pos : P → EuclideanSpace ℝ (Fin 2)) (mass : P → ℝ) (I : Fin nx × Fin ny) :
    lumpedNodalMass kx ky q pos mass I.1.val I.2.val =
      nodalMass (fun (J : Fin nx × Fin ny) p ↦ shapeFun2D kx ky q J.1.val J.2.val (pos p))
        mass I := by
  rw [lumpedNodalMass_def, nodalMass_def]

/-- **Exact global mass conservation**: under partition of unity `∑ I, N I p = 1`, the sum of
lumped nodal masses equals the total material-point mass. -/
theorem sum_nodalMass_eq_sum [Fintype G] {N : G → P → ℝ}
    (hpou : ∀ p, ∑ I, N I p = 1) (m : P → ℝ) :
    ∑ I, nodalMass N m I = ∑ p, m p := by
  simp_rw [nodalMass_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_mul, hpou p, one_mul]

/-- **Exact total external force conservation**: under partition of unity `∑ I, N I p = 1`, the
sum of nodal external forces equals the sum of material-point external forces in any real module
`E`. -/
theorem sum_nodalExtForce_eq_sum [Fintype G] [AddCommMonoid E] [Module ℝ E]
    {N : G → P → ℝ} (hpou : ∀ p, ∑ I, N I p = 1) (fext : P → E) :
    ∑ I, nodalExtForce N fext I = ∑ p, fext p := by
  simp_rw [nodalExtForce_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_smul, hpou p, one_smul]

/-- Nodal momentum / inertial-force recovery: multiplying `BSplineMPM.nodalAvg N m v I` by
`BSplineMPM.nodalMass N m I` recovers `BSplineMPM.p2gWeighted N m v I` at every grid node `I`
whenever active nodes have nonzero nodal mass. -/
theorem nodalMass_smul_nodalAvg_eq_p2gWeighted [AddCommGroup E] [Module ℝ E]
    {N : G → P → ℝ} {m : P → ℝ}
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0) (v : P → E) (I : G) :
    nodalMass N m I • nodalAvg N m v I = p2gWeighted N m v I := by
  rw [nodalAvg_def, smul_smul]
  by_cases hM : nodalMass N m I = 0
  · rw [hM, zero_mul, zero_smul, p2gWeighted_def]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hNp : N I p = 0 := by
      by_contra h
      exact hact I p h hM
    simp [hNp]
  · rw [mul_inv_cancel₀ hM, one_smul]

/-- **Exact total linear momentum and inertial force conservation**: under active-node
non-vanishing and partition of unity, P2G mass-averaged mapping preserves the global mass-weighted
sum `∑ I, m_I • v_I = ∑ p, m_p • v_p` in any real vector space `E` (covering both linear momentum
for `v` and inertial force for `a`). -/
theorem sum_nodalMass_smul_nodalAvg_eq [Fintype G] [AddCommGroup E] [Module ℝ E]
    {N : G → P → ℝ} {m : P → ℝ}
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1) (v : P → E) :
    ∑ I, nodalMass N m I • nodalAvg N m v I = ∑ p, m p • v p := by
  simp_rw [nodalMass_smul_nodalAvg_eq_p2gWeighted hact, p2gWeighted_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_mul, hpou p, one_mul]

/-- **Exact constant-velocity (and constant-acceleration) reproduction on active nodes**: at any
grid node `I` with `nodalMass N m I ≠ 0`, a spatially constant particle vector field `v₀` maps to
`v₀` under `BSplineMPM.nodalAvg`. -/
theorem nodalAvg_const_vel [AddCommGroup E] [Module ℝ E]
    {N : G → P → ℝ} {m : P → ℝ} {I : G} (hM : nodalMass N m I ≠ 0) (v₀ : E) :
    nodalAvg N m (fun _ ↦ v₀) I = v₀ := by
  rw [nodalAvg_def, p2gWeighted_def, ← Finset.sum_smul, ← nodalMass_def, smul_smul,
    inv_mul_cancel₀ hM, one_smul]

end Step2P2G

/-! ### 2. Steps (4)–(5a): Deformation Gradient, Modified F-Bar Hencky–Cauchy Update & B-Matrix -/

section Step4DeformationAndVolume

/-- Incremental deformation gradient `ΔF_p = I + ∑ I, u_I ⊗ ∇ N_{Ip}` at material point `p`
computed from nodal displacement increments `u` and shape-function gradients `gradN`. -/
noncomputable def incDeformationGrad {G P : Type*} [Fintype G] {d : ℕ}
    (u : G → Fin d → ℝ) (gradN : G → P → Fin d → ℝ) (p : P) : Matrix (Fin d) (Fin d) ℝ :=
  1 + ∑ I, Matrix.vecMulVec (u I) (gradN I p)
/-- Definitional unfolding of `BSplineMPM.incDeformationGrad`. -/
theorem incDeformationGrad_def {G P : Type*} [Fintype G] {d : ℕ}
    (u : G → Fin d → ℝ) (gradN : G → P → Fin d → ℝ) (p : P) :
    incDeformationGrad u gradN p = 1 + ∑ I, Matrix.vecMulVec (u I) (gradN I p) := rfl
/-- Entrywise evaluation of `BSplineMPM.incDeformationGrad`. -/
@[simp, grind =]
theorem incDeformationGrad_apply {G P : Type*} [Fintype G] {d : ℕ}
    (u : G → Fin d → ℝ) (gradN : G → P → Fin d → ℝ) (p : P) (i j : Fin d) :
    incDeformationGrad u gradN p i j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j + ∑ I, u I i * gradN I p j := by
  simp [incDeformationGrad_def, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- Zero nodal displacements yield the identity incremental deformation gradient `ΔF_p = I`. -/
@[simp, grind =]
theorem incDeformationGrad_zero {G P : Type*} [Fintype G] {d : ℕ}
    (gradN : G → P → Fin d → ℝ) (p : P) :
    incDeformationGrad (0 : G → Fin d → ℝ) gradN p = 1 := by ext i j; simp

/-- **Exact rigid-translation invariance of the incremental deformation gradient**: whenever the
nodal displacement field is a constant translation `u I = c` and `∑ I, gradN I p = 0`, the
incremental deformation gradient equals the identity `I`. -/
theorem incDeformationGrad_const {G P : Type*} [Fintype G] {d : ℕ}
    {gradN : G → P → Fin d → ℝ} {p : P} (hgrad : ∑ I, gradN I p = 0) (c : Fin d → ℝ) :
    incDeformationGrad (fun _ ↦ c) gradN p = 1 := by
  ext i j
  simp only [incDeformationGrad_apply, ← Finset.mul_sum]
  have h0 : ∑ I, gradN I p j = 0 := by simpa [Finset.sum_apply] using congr_fun hgrad j
  rw [h0, mul_zero, add_zero]

/-- Multiplicative update of the total deformation gradient `F_p(t + dt) = ΔF_p * F_p(t)`. -/
def updatedDeformationGrad {d : ℕ} (dF F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  dF * F
/-- Definitional unfolding of `BSplineMPM.updatedDeformationGrad`. -/
theorem updatedDeformationGrad_def {d : ℕ} (dF F : Matrix (Fin d) (Fin d) ℝ) :
    updatedDeformationGrad dF F = dF * F := rfl
/-- Left identity law for `BSplineMPM.updatedDeformationGrad`. -/
@[simp, grind =]
theorem updatedDeformationGrad_one_left {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    updatedDeformationGrad 1 F = F := Matrix.one_mul F
/-- Right identity law for `BSplineMPM.updatedDeformationGrad`. -/
@[simp, grind =]
theorem updatedDeformationGrad_one_right {d : ℕ} (dF : Matrix (Fin d) (Fin d) ℝ) :
    updatedDeformationGrad dF 1 = dF := Matrix.mul_one dF
/-- Multiplicative determinant update `J_p(t + dt) = ΔJ_p * J_p(t)`. -/
@[simp, grind =]
theorem det_updatedDeformationGrad {d : ℕ} (dF F : Matrix (Fin d) (Fin d) ℝ) :
    (updatedDeformationGrad dF F).det = dF.det * F.det := Matrix.det_mul dF F

/-- Material-point volume update `V_p(t + dt) = ΔJ_p * V_p(t)`. -/
def updatedVolume (dJ V : ℝ) : ℝ := dJ * V
/-- Definitional unfolding of `BSplineMPM.updatedVolume`. -/
theorem updatedVolume_def (dJ V : ℝ) : updatedVolume dJ V = dJ * V := rfl
/-- Unit incremental Jacobian preserves the material-point volume. -/
@[simp, grind =]
theorem updatedVolume_one (V : ℝ) : updatedVolume 1 V = V := one_mul V
/-- Zero initial volume remains zero under `BSplineMPM.updatedVolume`. -/
@[simp, grind =]
theorem updatedVolume_zero (dJ : ℝ) : updatedVolume dJ 0 = 0 := mul_zero dJ
/-- Positivity preservation of `BSplineMPM.updatedVolume` for `0 < ΔJ` and `0 < V`. -/
theorem updatedVolume_pos {dJ V : ℝ} (hdJ : 0 < dJ) (hV : 0 < V) :
    0 < updatedVolume dJ V := mul_pos hdJ hV

end Step4DeformationAndVolume

section Step4ConstitutiveChain

variable {ι P G : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [Fintype G]

/-- Coupled elastic predictor Cauchy stress update: computes
`bNew_p = modifiedFBarCauchyGreen dF N m b p`, `εNew_p = henckyStrain bNew_p`,
`τNew_p = kirchhoffStress E ν εNew_p`, and `σNew_p = cauchyStress τNew_p (dF p * F p).det`. -/
noncomputable def elasticPredictorCauchyStress (E ν : ℝ) (N : G → P → ℝ) (m : P → ℝ)
    (dF F b : P → Matrix ι ι ℝ) (p : P) : Matrix ι ι ℝ :=
  let bNew := modifiedFBarCauchyGreen dF N m b p
  let εNew := henckyStrain bNew
  let τNew := kirchhoffStress E ν εNew
  cauchyStress τNew (dF p * F p).det
/-- Definitional unfolding of `BSplineMPM.elasticPredictorCauchyStress`. -/
theorem elasticPredictorCauchyStress_def (E ν : ℝ) (N : G → P → ℝ) (m : P → ℝ)
    (dF F b : P → Matrix ι ι ℝ) (p : P) :
    elasticPredictorCauchyStress E ν N m dF F b p =
      cauchyStress
        (kirchhoffStress E ν (henckyStrain (modifiedFBarCauchyGreen dF N m b p)))
        (dF p * F p).det := rfl

/-- **Exact additive volumetric decoupling of modified F-bar Hencky strain**: for nonnegative
shape functions and masses, active-node non-vanishing, partition of unity, positive incremental
Jacobians, and positive definite prior Cauchy–Green tensors, the trace of the updated Hencky
strain equals `ln(ΔJ̄_p) + (1/2) ln det(b̄_p^e)`. -/
theorem trace_henckyStrain_modifiedFBar [Nonempty ι]
    {dF : P → Matrix ι ι ℝ} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1)
    (hdF : ∀ r, 0 < (dF r).det) (hb : ∀ r, (b r).PosDef) (p : P) :
    (henckyStrain (modifiedFBarCauchyGreen dF N m b p)).trace =
      Real.log (massRemap N m (fun r ↦ (dF r).det) p) +
        (1 / 2 : ℝ) * Real.log (massRemap N m b p).det := by
  have hpos := posDef_modifiedFBarCauchyGreen hN hm hact hpou hdF hb p
  have hJBar := massRemap_pos hN hm hact hpou hdF p
  have hbBar := (posDef_massRemap hN hm hact hpou hb p).det_pos
  rw [trace_henckyStrain hpos, det_modifiedFBarCauchyGreen hN hm hact hpou hdF b p,
    Real.log_mul (pow_ne_zero 2 hJBar.ne') hbBar.ne', Real.log_pow]
  push_cast
  ring

/-- Symmetry of the recovered Cauchy stress tensor `BSplineMPM.elasticPredictorCauchyStress`. -/
theorem isSymm_elasticPredictorCauchyStress (E ν : ℝ) (N : G → P → ℝ) (m : P → ℝ)
    (dF F b : P → Matrix ι ι ℝ) (p : P) :
    (elasticPredictorCauchyStress E ν N m dF F b p).IsSymm := by
  rw [elasticPredictorCauchyStress_def]
  exact isSymm_cauchyStress (isSymm_kirchhoffStress (isSymm_henckyStrain _)) _

/-- **Exact rigid-translation invariance of the modified F-bar constitutive update**: under a
constant nodal translation `u I = c` where the shape-function gradients sum to zero at every
particle, every particle satisfies `ΔF_p = I`, `ΔJ_p = 1`, `ΔJ̄_p = 1`, `ΔF̄_p = I`,
`b_p^{e,k} = b̄_p^e`, `V_p(t + dt) = V_p(t)`, and zero spurious straining in the elastic predictor
Cauchy stress. -/
theorem elasticPredictorCauchyStress_rigidTranslation {d : ℕ}
    {N : G → P → ℝ} {gradN : G → P → Fin d → ℝ} {m : P → ℝ}
    (hgrad : ∀ r, ∑ I, gradN I r = 0)
    (hact : ∀ I r, N I r ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ r, ∑ I, N I r = 1)
    (E ν : ℝ) (c : Fin d → ℝ) (F b : P → Matrix (Fin d) (Fin d) ℝ) (V : P → ℝ) (p : P) :
    let dF := fun r ↦ incDeformationGrad (fun _ ↦ c) gradN r
    let dJBar := massRemap N m (fun r ↦ (dF r).det) p
    dF p = 1 ∧
      (dF p).det = 1 ∧
      dJBar = 1 ∧
      fBarGrad (dF p) dJBar = 1 ∧
      modifiedFBarCauchyGreen dF N m b p = massRemap N m b p ∧
      updatedVolume (dF p).det (V p) = V p ∧
      elasticPredictorCauchyStress E ν N m dF F b p =
        cauchyStress (kirchhoffStress E ν (henckyStrain (massRemap N m b p))) (F p).det := by
  intro dF dJBar
  have hdF_all : ∀ r, dF r = 1 := fun r ↦ incDeformationGrad_const (hgrad r) c
  have hdet_all : (fun r ↦ (dF r).det) = fun _ ↦ (1 : ℝ) := by
    funext r; rw [hdF_all r, Matrix.det_one]
  have hdFp : dF p = 1 := hdF_all p
  have hdetp : (dF p).det = 1 := by rw [hdFp, Matrix.det_one]
  have hdJBar : dJBar = 1 := by
    dsimp only [dJBar]
    rw [hdet_all]
    exact massRemap_const hact hpou 1 p
  have hfBar : fBarGrad (dF p) dJBar = 1 := by
    rw [hdFp, hdJBar]
    simpa only [Matrix.det_one] using fBarGrad_self (F := (1 : Matrix (Fin d) (Fin d) ℝ))
      (by rw [Matrix.det_one]; exact zero_lt_one)
  have hbNew : modifiedFBarCauchyGreen dF N m b p = massRemap N m b p := by
    rw [modifiedFBarCauchyGreen_def]
    change fBarGrad (dF p) dJBar * massRemap N m b p * (fBarGrad (dF p) dJBar)ᵀ = _
    rw [hfBar, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hVol : updatedVolume (dF p).det (V p) = V p := by rw [hdetp, updatedVolume_one]
  have hStress :
      elasticPredictorCauchyStress E ν N m dF F b p =
        cauchyStress (kirchhoffStress E ν (henckyStrain (massRemap N m b p))) (F p).det := by
    rw [elasticPredictorCauchyStress_def, hbNew, hdFp, Matrix.one_mul]
  exact ⟨hdFp, hdetp, hdJBar, hfBar, hbNew, hVol, hStress⟩

/-- **Exact consistency with the standard large-strain constitutive chain on spatially uniform
deformations**: when `dF r = dF₀` (with `0 < dF₀.det`), `F r = F₀`, and `b r = b₀` are constant
across all particles, the modified F-bar Cauchy–Green tensor, Hencky strain, Kirchhoff stress, and
Cauchy stress coincide identically with `cauchyGreenUpdate`, `henckyStrain`, `kirchhoffStress`, and
`cauchyStress`. -/
theorem cauchyGreenUpdate_eq_modifiedFBar_of_uniform
    {N : G → P → ℝ} {m : P → ℝ}
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1)
    {dF₀ : Matrix ι ι ℝ} (hdF₀ : 0 < dF₀.det)
    (E ν : ℝ) (F₀ b₀ : Matrix ι ι ℝ) (p : P) :
    cauchyGreenUpdate dF₀ b₀ =
        modifiedFBarCauchyGreen (fun _ ↦ dF₀) N m (fun _ ↦ b₀) p ∧
      henckyStrain (cauchyGreenUpdate dF₀ b₀) =
        henckyStrain (modifiedFBarCauchyGreen (fun _ ↦ dF₀) N m (fun _ ↦ b₀) p) ∧
      kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate dF₀ b₀)) =
        kirchhoffStress E ν
          (henckyStrain (modifiedFBarCauchyGreen (fun _ ↦ dF₀) N m (fun _ ↦ b₀) p)) ∧
      cauchyStress (kirchhoffStress E ν (henckyStrain (cauchyGreenUpdate dF₀ b₀)))
          (dF₀ * F₀).det =
        elasticPredictorCauchyStress E ν N m (fun _ ↦ dF₀) (fun _ ↦ F₀) (fun _ ↦ b₀) p := by
  have hb : modifiedFBarCauchyGreen (fun _ ↦ dF₀) N m (fun _ ↦ b₀) p =
      cauchyGreenUpdate dF₀ b₀ := by
    rw [modifiedFBarCauchyGreen_const hact hpou hdF₀ b₀ p, cauchyGreenUpdate_def]
  exact ⟨hb.symm, congrArg henckyStrain hb.symm,
    congrArg (fun x ↦ kirchhoffStress E ν (henckyStrain x)) hb.symm,
    by rw [elasticPredictorCauchyStress_def, hb]⟩

end Step4ConstitutiveChain

section Step5SpatialAssembly

/-- Spatial gradient partition-of-unity preservation: if `∑ I, gradN I = 0`, then the pushed-forward
spatial gradients `BSplineMPM.spatialGrad (gradN I) dF` also sum to zero. -/
theorem sum_spatialGrad_eq_zero {G : Type*} [Fintype G] {d : ℕ}
    {gradN : G → Fin d → ℝ} (hgrad : ∑ I, gradN I = 0) (dF : Matrix (Fin d) (Fin d) ℝ) :
    ∑ I, spatialGrad (gradN I) dF = 0 := by
  simp_rw [spatialGrad_apply]
  rw [← Matrix.sum_vecMul, hgrad, Matrix.zero_vecMul]

/-- 2-D plane-strain Voigt strain-displacement matrix `G` (`3 × (2 |G|)`) mapping nodal 2-D
displacement DOFs `G × Fin 2` to engineering-shear Voigt strains `(ε_xx, ε_yy, γ_xy)` from spatial
shape-function gradients `gradX : G → Fin 2 → ℝ`. -/
def planeStrainBMatrix {G : Type*} (gradX : G → Fin 2 → ℝ) : Matrix (Fin 3) (G × Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c.2 with
    | 0, 0 => gradX c.1 0 | 0, 1 => 0
    | 1, 0 => 0           | 1, 1 => gradX c.1 1
    | 2, 0 => gradX c.1 1 | 2, 1 => gradX c.1 0
/-- Definitional unfolding of `BSplineMPM.planeStrainBMatrix`. -/
theorem planeStrainBMatrix_def {G : Type*} (gradX : G → Fin 2 → ℝ) :
    planeStrainBMatrix gradX =
      Matrix.of fun r c ↦
        match r, c.2 with
        | 0, 0 => gradX c.1 0 | 0, 1 => 0
        | 1, 0 => 0           | 1, 1 => gradX c.1 1
        | 2, 0 => gradX c.1 1 | 2, 1 => gradX c.1 0 := rfl

/-- Rigid-translation nullspace of `BSplineMPM.planeStrainBMatrix`: whenever `∑ I, gradX I = 0`,
every constant nodal displacement vector `c : Fin 2 → ℝ` produces zero Voigt strain. -/
theorem planeStrainBMatrix_mulVec_const {G : Type*} [Fintype G]
    {gradX : G → Fin 2 → ℝ} (hgrad : ∑ I, gradX I = 0) (c : Fin 2 → ℝ) :
    planeStrainBMatrix gradX *ᵥ (fun d : G × Fin 2 ↦ c d.2) = 0 := by
  have h0 : ∑ I : G, gradX I 0 = 0 := by simpa [Finset.sum_apply] using congr_fun hgrad 0
  have h1 : ∑ I : G, gradX I 1 = 0 := by simpa [Finset.sum_apply] using congr_fun hgrad 1
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      planeStrainBMatrix_def, Finset.sum_add_distrib, ← Finset.sum_mul, h0, h1]

/-- **Discrete action–reaction balance (self-equilibrium of nodal internal forces)**: whenever
`∑ I, gradX I = 0`, the nodal internal force vector `(planeStrainBMatrix gradX)ᵀ *ᵥ σ` sums to
zero over all grid nodes in each Cartesian direction `k : Fin 2`. -/
theorem sum_planeStrainBMatrix_transpose_mulVec_eq_zero {G : Type*} [Fintype G]
    {gradX : G → Fin 2 → ℝ} (hgrad : ∑ I, gradX I = 0) (σ : Fin 3 → ℝ) (k : Fin 2) :
    ∑ I : G, ((planeStrainBMatrix gradX)ᵀ *ᵥ σ) (I, k) = 0 := by
  have h0 : ∑ I : G, gradX I 0 = 0 := by simpa [Finset.sum_apply] using congr_fun hgrad 0
  have h1 : ∑ I : G, gradX I 1 = 0 := by simpa [Finset.sum_apply] using congr_fun hgrad 1
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, planeStrainBMatrix_def,
      Finset.sum_add_distrib, ← Finset.sum_mul, h0, h1]

/-- **Exact 2-D internal virtual-work equivalence**: for any symmetric `2 × 2` Cauchy stress tensor
`σ`, nodal virtual displacement field `u : G × Fin 2 → ℝ`, and spatial shape-function gradients
`gradX : G → Fin 2 → ℝ`, the Voigt internal virtual work `(B u) ⬝ᵥ voigt(σ)` equals both the
nodal-force pairing `u ⬝ᵥ (Bᵀ voigt(σ))` and the continuum double contraction
`∑ I, ∑ i, ∑ j, σ i j * (u (I, i) * gradX I j)`. -/
theorem dotProduct_planeStrainBMatrix_mulVec_voigtStressVec2D {G : Type*} [Fintype G]
    (gradX : G → Fin 2 → ℝ) {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm)
    (u : G × Fin 2 → ℝ) :
    (planeStrainBMatrix gradX *ᵥ u) ⬝ᵥ voigtStressVec2D σ =
        u ⬝ᵥ ((planeStrainBMatrix gradX)ᵀ *ᵥ voigtStressVec2D σ) ∧
      (planeStrainBMatrix gradX *ᵥ u) ⬝ᵥ voigtStressVec2D σ =
        ∑ I : G, ∑ i : Fin 2, ∑ j : Fin 2, σ i j * (u (I, i) * gradX I j) := by
  have h10 : σ 1 0 = σ 0 1 := by simpa using congr_fun (congr_fun hσ 0) 1
  have hadj : (planeStrainBMatrix gradX *ᵥ u) ⬝ᵥ voigtStressVec2D σ =
      u ⬝ᵥ ((planeStrainBMatrix gradX)ᵀ *ᵥ voigtStressVec2D σ) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine ⟨hadj, ?_⟩
  rw [hadj]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    planeStrainBMatrix_def, Matrix.transpose_apply, Matrix.of_apply, voigtStressVec2D_zero,
    voigtStressVec2D_one, voigtStressVec2D_two, h10]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  ring

/-- Assembled 2-D plane-strain internal nodal force vector
`Fint = ∑ p, V_p • ((planeStrainBMatrix (gradX p))ᵀ *ᵥ voigtStressVec2D (σ p))` summed over all
material points `p : P` on nodal DOFs `G × Fin 2`. -/
def internalNodalForce {G P : Type*} [Fintype P]
    (gradX : P → G → Fin 2 → ℝ) (σ : P → Matrix (Fin 2) (Fin 2) ℝ) (V : P → ℝ) :
    G × Fin 2 → ℝ :=
  ∑ p, V p • ((planeStrainBMatrix (gradX p))ᵀ *ᵥ voigtStressVec2D (σ p))
/-- Definitional unfolding of `BSplineMPM.internalNodalForce`. -/
theorem internalNodalForce_def {G P : Type*} [Fintype P]
    (gradX : P → G → Fin 2 → ℝ) (σ : P → Matrix (Fin 2) (Fin 2) ℝ) (V : P → ℝ) :
    internalNodalForce gradX σ V =
      ∑ p, V p • ((planeStrainBMatrix (gradX p))ᵀ *ᵥ voigtStressVec2D (σ p)) := rfl

/-- **Global self-equilibrium of assembled internal nodal forces**: whenever the spatial
shape-function gradients sum to zero at every material point `p`, the assembled internal nodal
force vector `BSplineMPM.internalNodalForce gradX σ V` sums to zero over all grid nodes in each
Cartesian direction `k : Fin 2`. -/
theorem sum_internalNodalForce_eq_zero {G P : Type*} [Fintype G] [Fintype P]
    {gradX : P → G → Fin 2 → ℝ} (hgrad : ∀ p, ∑ I, gradX p I = 0)
    (σ : P → Matrix (Fin 2) (Fin 2) ℝ) (V : P → ℝ) (k : Fin 2) :
    ∑ I : G, internalNodalForce gradX σ V (I, k) = 0 := by
  simp_rw [internalNodalForce_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Finset.mul_sum,
    sum_planeStrainBMatrix_transpose_mulVec_eq_zero (hgrad p) (voigtStressVec2D (σ p)) k,
    mul_zero]

end Step5SpatialAssembly

/-! ### 3. Steps (10)–(11): Converged Grid-to-Particle Kinematics Update and Consistency -/

section Step11G2P

variable {G P E : Type*} [Fintype G]

/-- Converged particle position update `x_p(t + dt) = x_p(t) + ∑ I, N I p • u_I`. -/
noncomputable def updatedParticlePos [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (x : P → E) (u : G → E) (p : P) : E :=
  x p + ∑ I, N I p • u I
/-- Definitional unfolding of `BSplineMPM.updatedParticlePos`. -/
theorem updatedParticlePos_def [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (x : P → E) (u : G → E) (p : P) :
    updatedParticlePos N x u p = x p + ∑ I, N I p • u I := rfl
/-- Zero nodal displacements leave particle positions unchanged. -/
@[simp, grind =]
theorem updatedParticlePos_zero [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (x : P → E) (p : P) :
    updatedParticlePos N x (0 : G → E) p = x p := by simp [updatedParticlePos_def]

/-- Converged particle displacement update `u_p(t + dt) = u_p(t) + ∑ I, N I p • u_I`. -/
noncomputable def updatedParticleDispl [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (up : P → E) (u : G → E) (p : P) : E :=
  up p + ∑ I, N I p • u I
/-- Definitional unfolding of `BSplineMPM.updatedParticleDispl`. -/
theorem updatedParticleDispl_def [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (up : P → E) (u : G → E) (p : P) :
    updatedParticleDispl N up u p = up p + ∑ I, N I p • u I := rfl
/-- Zero nodal displacements leave accumulated particle displacements unchanged. -/
@[simp, grind =]
theorem updatedParticleDispl_zero [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (up : P → E) (p : P) :
    updatedParticleDispl N up (0 : G → E) p = up p := by simp [updatedParticleDispl_def]

/-- Converged particle acceleration update `a_p(t + dt) = ∑ I, N I p • a_I`. -/
noncomputable def updatedParticleAccel [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (a : G → E) (p : P) : E :=
  ∑ I, N I p • a I
/-- Definitional unfolding of `BSplineMPM.updatedParticleAccel`. -/
theorem updatedParticleAccel_def [AddCommMonoid E] [Module ℝ E]
    (N : G → P → ℝ) (a : G → E) (p : P) :
    updatedParticleAccel N a p = ∑ I, N I p • a I := rfl
/-- Zero nodal accelerations map to zero particle acceleration. -/
@[simp, grind =]
theorem updatedParticleAccel_zero [AddCommMonoid E] [Module ℝ E] (N : G → P → ℝ) (p : P) :
    updatedParticleAccel N (0 : G → E) p = 0 := by simp [updatedParticleAccel_def]

/-- Bridge identifying `BSplineMPM.updatedParticlePos` on a 2-D B-spline grid with
`BSplineMPM.interpDispl`. -/
theorem updatedParticlePos_eq_add_interpDispl [AddCommMonoid E] [Module ℝ E]
    (kx ky : ℕ → ℝ) (q nx ny : ℕ) (pos : P → EuclideanSpace ℝ (Fin 2))
    (x : P → E) (u : Fin nx × Fin ny → E) (p : P) :
    updatedParticlePos
        (fun (I : Fin nx × Fin ny) r ↦ shapeFun2D kx ky q I.1.val I.2.val (pos r)) x u p =
      x p + interpDispl kx ky q nx ny u (pos p) := by
  rw [updatedParticlePos_def, interpDispl_def]

/-- **Exact kinematic consistency between position and displacement updates**:
`x_p(t + dt) - x_p(t) = u_p(t + dt) - u_p(t)` unconditionally in any real vector space `E`. -/
theorem updatedParticlePos_sub_eq_updatedParticleDispl_sub [AddCommGroup E] [Module ℝ E]
    (N : G → P → ℝ) (x up : P → E) (u : G → E) (p : P) :
    updatedParticlePos N x u p - x p = updatedParticleDispl N up u p - up p := by
  rw [updatedParticlePos_def, updatedParticleDispl_def, add_sub_cancel_left, add_sub_cancel_left]

/-- **Rigid-translation consistency for particle positions**: under partition of unity, a constant
nodal displacement `u I = c` translates particle `p` by `c`. -/
theorem updatedParticlePos_const [AddCommMonoid E] [Module ℝ E]
    {N : G → P → ℝ} {p : P} (hpou : ∑ I, N I p = 1) (x : P → E) (c : E) :
    updatedParticlePos N x (fun _ ↦ c) p = x p + c := by
  rw [updatedParticlePos_def, ← Finset.sum_smul, hpou, one_smul]

/-- **Rigid-translation consistency for particle displacements**: under partition of unity, a
constant nodal displacement `u I = c` increments `u_p` by `c`. -/
theorem updatedParticleDispl_const [AddCommMonoid E] [Module ℝ E]
    {N : G → P → ℝ} {p : P} (hpou : ∑ I, N I p = 1) (up : P → E) (c : E) :
    updatedParticleDispl N up (fun _ ↦ c) p = up p + c := by
  rw [updatedParticleDispl_def, ← Finset.sum_smul, hpou, one_smul]

/-- **Constant-acceleration reproduction**: under partition of unity, a constant nodal acceleration
`a I = a₁` maps to `a_p(t + dt) = a₁`. -/
theorem updatedParticleAccel_const [AddCommMonoid E] [Module ℝ E]
    {N : G → P → ℝ} {p : P} (hpou : ∑ I, N I p = 1) (a₁ : E) :
    updatedParticleAccel N (fun _ ↦ a₁) p = a₁ := by
  rw [updatedParticleAccel_def, ← Finset.sum_smul, hpou, one_smul]

end Step11G2P

section Step11VelocityAndSavedState

/-- Converged trapezoidal particle velocity update
`v_p(t + dt) = v_p(t) + (dt / 2) • (a_p(t) + a_p(t + dt))`. -/
noncomputable def updatedParticleVel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (dt : ℝ) (vp ap apNew : E) : E :=
  vp + (dt / 2) • (ap + apNew)
/-- Definitional unfolding of `BSplineMPM.updatedParticleVel`. -/
theorem updatedParticleVel_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (dt : ℝ) (vp ap apNew : E) :
    updatedParticleVel dt vp ap apNew = vp + (dt / 2) • (ap + apNew) := rfl
/-- Zero time increment `dt = 0` leaves particle velocity unchanged. -/
@[simp, grind =]
theorem updatedParticleVel_zero_dt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (vp ap apNew : E) : updatedParticleVel 0 vp ap apNew = vp := by simp [updatedParticleVel_def]
/-- Zero initial and updated accelerations leave particle velocity unchanged. -/
@[simp, grind =]
theorem updatedParticleVel_zero_accel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (dt : ℝ) (vp : E) : updatedParticleVel dt vp 0 0 = vp := by simp [updatedParticleVel_def]

/-- **End-to-end kinematic consistency of P2G + Newmark + G2P velocity updates**: on a spatially
uniform particle velocity `v₀`, particle acceleration `a₀`, and converged nodal displacement `u₀`
with `dt ≠ 0`, the particle trapezoidal velocity update `BSplineMPM.updatedParticleVel` produces
the exact same velocity as the nodal Newmark velocity update `BSplineMPM.newmarkVelUpdate dt u₀
v₀`. -/
theorem updatedParticleVel_uniform_eq_newmarkVel {G P E : Type*} [Fintype G] [Fintype P]
    [AddCommGroup E] [Module ℝ E]
    {N : G → P → ℝ} {m : P → ℝ} {p : P}
    (hact : ∀ I, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∑ I, N I p = 1) {dt : ℝ} (hdt : dt ≠ 0) (u₀ v₀ a₀ : E) :
    let vI := fun I ↦ nodalAvg N m (fun _ ↦ v₀) I
    let aI := fun I ↦ nodalAvg N m (fun _ ↦ a₀) I
    let aINew := fun I ↦ newmarkAccelUpdate dt u₀ (vI I) (aI I)
    updatedParticleVel dt v₀ a₀ (updatedParticleAccel N aINew p) =
      newmarkVelUpdate dt u₀ v₀ := by
  intro vI aI aINew
  have hap : updatedParticleAccel N aINew p = newmarkAccelUpdate dt u₀ v₀ a₀ := by
    rw [updatedParticleAccel_def]
    calc ∑ I, N I p • aINew I
        = ∑ I, N I p • newmarkAccelUpdate dt u₀ v₀ a₀ := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          by_cases hNp : N I p = 0
          · simp [hNp]
          · have hM := hact I hNp
            dsimp only [aINew, vI, aI]
            rw [nodalAvg_const_vel hM v₀, nodalAvg_const_vel hM a₀]
      _ = newmarkAccelUpdate dt u₀ v₀ a₀ := by rw [← Finset.sum_smul, hpou, one_smul]
  rw [hap, updatedParticleVel_def, ← newmarkVelUpdate_eq_trapezoidal hdt u₀ v₀ a₀]

/-- **Positive-definiteness invariant for saved remapped Cauchy–Green tensors**: under nonnegative
shape functions and masses, active-node non-vanishing, partition of unity, positive incremental
Jacobians, and positive definite prior Cauchy–Green tensors, the remapped left elastic
Cauchy–Green tensor `massRemap N m (modifiedFBarCauchyGreen dF N m b) p` remains symmetric
positive definite. -/
theorem posDef_savedCauchyGreen {ι P G : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype P] [Fintype G]
    {dF : P → Matrix ι ι ℝ} {N : G → P → ℝ} {m : P → ℝ} {b : P → Matrix ι ι ℝ}
    (hN : ∀ I p, 0 ≤ N I p) (hm : ∀ p, 0 ≤ m p)
    (hact : ∀ I p, N I p ≠ 0 → nodalMass N m I ≠ 0)
    (hpou : ∀ p, ∑ I, N I p = 1)
    (hdF : ∀ r, 0 < (dF r).det) (hb : ∀ r, (b r).PosDef) (p : P) :
    (massRemap N m (modifiedFBarCauchyGreen dF N m b) p).PosDef :=
  posDef_massRemap hN hm hact hpou
    (fun r ↦ posDef_modifiedFBarCauchyGreen hN hm hact hpou hdF hb r) p

end Step11VelocityAndSavedState

/-! ### 4. End-to-End Fig. 1 2-D Quadratic BSMPM Coupled Step Witness -/

section Fig1CoupledWitness

/-- Two material points `p₀ = (5/4, 5/4)` and `p₁ = (7/4, 7/4)` inside the internal patch
`(1, 2) × (1, 2)` of the quadratic `4 × 3` open-knot 2-D B-spline mesh (`6 × 5 = 30` nodes). -/
noncomputable def fig1WitnessPos (p : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if p = 0 then WithLp.toLp 2 ![(5 / 4 : ℝ), 5 / 4] else WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4]
/-- Definitional unfolding of `BSplineMPM.fig1WitnessPos`. -/
theorem fig1WitnessPos_def (p : Fin 2) :
    fig1WitnessPos p =
      if p = 0 then WithLp.toLp 2 ![(5 / 4 : ℝ), 5 / 4]
      else WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4] := rfl
/-- Evaluation of `BSplineMPM.fig1WitnessPos` at particle `0`. -/
@[simp, grind =]
theorem fig1WitnessPos_zero : fig1WitnessPos 0 = WithLp.toLp 2 ![(5 / 4 : ℝ), 5 / 4] := rfl
/-- Evaluation of `BSplineMPM.fig1WitnessPos` at particle `1`. -/
@[simp, grind =]
theorem fig1WitnessPos_one : fig1WitnessPos 1 = WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4] := rfl

/-- Quadratic (`q = 2`) tensor-product B-spline shape function matrix `N_{Ip}` for the two-particle
witness on `fig1KnotX × fig1KnotY` (`6 × 5` grid nodes, `2` material points). -/
noncomputable def fig1WitnessShape (I : Fin 6 × Fin 5) (p : Fin 2) : ℝ :=
  shapeFun2D fig1KnotX fig1KnotY 2 I.1.val I.2.val (fig1WitnessPos p)
/-- Definitional unfolding of `BSplineMPM.fig1WitnessShape`. -/
theorem fig1WitnessShape_def (I : Fin 6 × Fin 5) (p : Fin 2) :
    fig1WitnessShape I p =
      shapeFun2D fig1KnotX fig1KnotY 2 I.1.val I.2.val (fig1WitnessPos p) := rfl

/-- Quadratic (`q = 2`) tensor-product B-spline shape-function gradient `∇ N_{Ip} : Fin 2 → ℝ` for
the two-particle witness on `fig1KnotX × fig1KnotY`. -/
noncomputable def fig1WitnessGrad (I : Fin 6 × Fin 5) (p : Fin 2) : Fin 2 → ℝ :=
  fun r ↦ shapeGrad2D fig1KnotX fig1KnotY 2 I.1.val I.2.val (fig1WitnessPos p) r
/-- Definitional unfolding of `BSplineMPM.fig1WitnessGrad`. -/
theorem fig1WitnessGrad_def (I : Fin 6 × Fin 5) (p : Fin 2) :
    fig1WitnessGrad I p =
      fun r ↦ shapeGrad2D fig1KnotX fig1KnotY 2 I.1.val I.2.val (fig1WitnessPos p) r := rfl

/-- Distinct strictly positive particle masses `m₀ = 1`, `m₁ = 2` for the two-particle witness. -/
def fig1WitnessMass (p : Fin 2) : ℝ := if p = 0 then 1 else 2
/-- Definitional unfolding of `BSplineMPM.fig1WitnessMass`. -/
theorem fig1WitnessMass_def (p : Fin 2) : fig1WitnessMass p = if p = 0 then 1 else 2 := rfl
/-- Mass of particle `0` in `BSplineMPM.fig1WitnessMass`. -/
@[simp, grind =]
theorem fig1WitnessMass_zero : fig1WitnessMass 0 = 1 := rfl
/-- Mass of particle `1` in `BSplineMPM.fig1WitnessMass`. -/
@[simp, grind =]
theorem fig1WitnessMass_one : fig1WitnessMass 1 = 2 := rfl

/-- Non-trivial incremental nodal displacement field on the quadratic `6 × 5` open-knot grid,
displacing active node `(3, 3)` (1-based index `19`) by `(1, 1/2)` and vanishing elsewhere. -/
noncomputable def fig1WitnessDispl (I : Fin 6 × Fin 5) : Fin 2 → ℝ :=
  if I = (⟨3, by decide⟩, ⟨3, by decide⟩) then ![1, 1 / 2] else 0
/-- Definitional unfolding of `BSplineMPM.fig1WitnessDispl`. -/
theorem fig1WitnessDispl_def (I : Fin 6 × Fin 5) :
    fig1WitnessDispl I =
      if I = (⟨3, by decide⟩, ⟨3, by decide⟩) then ![1, 1 / 2] else 0 := rfl

private lemma basis_and_deriv_idx3_on_Ioo_one_two {k : ℕ → ℝ}
    (hk3 : k 3 = 1) (hk4 : k 4 = 2) (hk5 : k 5 = 3) (t : ℝ) (ht : t ∈ Set.Ioo (1 : ℝ) 2) :
    BSpline.basis k 2 3 t = (t - 1) ^ 2 / 2 ∧ basisDeriv k 2 3 t = t - 1 := by
  have hb0_3 : BSpline.basis k 0 3 t = 1 := by
    simp [BSpline.basis_zero_apply, hk3, hk4, ht.1.le, ht.2]
  have hb0_4 : BSpline.basis k 0 4 t = 0 := by
    simp [BSpline.basis_zero_apply, hk4, not_le_of_gt ht.2]
  have hb0_5 : BSpline.basis k 0 5 t = 0 := by
    simp [BSpline.basis_zero_apply, hk5, show ¬ (3 : ℝ) ≤ t by linarith [ht.2]]
  have hb1_3 : BSpline.basis k 1 3 t = t - 1 := by
    rw [BSpline.basis_succ_apply, hb0_3, hb0_4, hk3, hk4, hk5]; norm_num
  have hb1_4 : BSpline.basis k 1 4 t = 0 := by
    rw [BSpline.basis_succ_apply, hb0_4, hb0_5]; simp
  have hb2_3 : BSpline.basis k 2 3 t = (t - 1) ^ 2 / 2 := by
    rw [BSpline.basis_succ_apply, hb1_3, hb1_4, hk3, hk5]; norm_num; ring
  have hd2_3 : basisDeriv k 2 3 t = t - 1 := by
    rw [basisDeriv_succ_apply, hb1_3, hb1_4, hk3, hk5]; norm_num
  exact ⟨hb2_3, hd2_3⟩

private lemma fig1WitnessGrad_node33 :
    fig1WitnessGrad (⟨3, by decide⟩, ⟨3, by decide⟩) 0 = ![(1 / 128 : ℝ), 1 / 128] ∧
      fig1WitnessGrad (⟨3, by decide⟩, ⟨3, by decide⟩) 1 = ![(27 / 128 : ℝ), 27 / 128] := by
  have hkx := basis_and_deriv_idx3_on_Ioo_one_two (k := fig1KnotX)
    (by simp [fig1KnotX_apply]) (by simp [fig1KnotX_apply]) (by simp [fig1KnotX_apply])
  have hky := basis_and_deriv_idx3_on_Ioo_one_two (k := fig1KnotY)
    (by simp [fig1KnotY_apply]) (by simp [fig1KnotY_apply]) (by simp [fig1KnotY_apply])
  have h54 : (5 / 4 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h74 : (7 / 4 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  constructor
  · have hx := hkx (5 / 4) h54
    have hy := hky (5 / 4) h54
    ext r
    fin_cases r <;>
      simp [fig1WitnessGrad_def, shapeGrad2D_apply_zero, shapeGrad2D_apply_one,
        shapeGradX2D_apply, shapeGradY2D_apply, fig1WitnessPos_zero, hx.1, hx.2, hy.1, hy.2] <;>
      norm_num
  · have hx := hkx (7 / 4) h74
    have hy := hky (7 / 4) h74
    ext r
    fin_cases r <;>
      simp [fig1WitnessGrad_def, shapeGrad2D_apply_zero, shapeGrad2D_apply_one,
        shapeGradX2D_apply, shapeGradY2D_apply, fig1WitnessPos_one, hx.1, hx.2, hy.1, hy.2] <;>
      norm_num

private lemma fig1Witness_incDeformationGrad_props (p : Fin 2) :
    let dF := incDeformationGrad fig1WitnessDispl fig1WitnessGrad p
    dF 0 1 ≠ 0 ∧ 0 < dF.det := by
  intro dF
  let I₀ : Fin 6 × Fin 5 := (⟨3, by decide⟩, ⟨3, by decide⟩)
  have hdF_eq : dF = 1 + Matrix.vecMulVec (fig1WitnessDispl I₀) (fig1WitnessGrad I₀ p) := by
    rw [show dF = incDeformationGrad fig1WitnessDispl fig1WitnessGrad p from rfl,
      incDeformationGrad_def]
    congr 1
    refine Finset.sum_eq_single I₀ (fun I _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ I₀) hnot)
    have h0 : fig1WitnessDispl I = 0 := by
      rw [fig1WitnessDispl_def, ite_eq_right_iff]
      exact fun h ↦ absurd h hne
    rw [h0]
    ext i j
    simp [Matrix.vecMulVec_apply]
  obtain ⟨hg0, hg1⟩ := fig1WitnessGrad_node33
  have hdispl : fig1WitnessDispl I₀ = ![1, 1 / 2] := by simp [fig1WitnessDispl_def, I₀]
  rw [hdF_eq, hdispl]
  fin_cases p
  · change (1 + Matrix.vecMulVec ![1, 1 / 2] (fig1WitnessGrad I₀ 0)) 0 1 ≠ 0 ∧
      0 < (1 + Matrix.vecMulVec ![1, 1 / 2] (fig1WitnessGrad I₀ 0)).det
    rw [hg0, Matrix.det_fin_two]
    constructor <;> norm_num [Matrix.vecMulVec_apply]
  · change (1 + Matrix.vecMulVec ![1, 1 / 2] (fig1WitnessGrad I₀ 1)) 0 1 ≠ 0 ∧
      0 < (1 + Matrix.vecMulVec ![1, 1 / 2] (fig1WitnessGrad I₀ 1)).det
    rw [hg1, Matrix.det_fin_two]
    constructor <;> norm_num [Matrix.vecMulVec_apply]

/-- **End-to-end joint intended-domain non-vacuity witness on the quadratic `4 × 3` open-knot 2-D
BSMPM grid**: couples all four BSMPM modules (`BSplineConnectivity`, `LargeStrainConstitutive`,
`ModifiedFBar`, and `ImplicitAlgorithm`) on a 2-particle, 30-node (`6 × 5`, `q = 2`) loading
increment inside `(1, 2) × (1, 2)` using `BSplineMPM.granularCollapseParams` (`E = 5840`,
`ν = 0.3`, `dt = 0.00025`), certifying: (a) exact 9-node connectivity
`{7, 8, 9, 12, 13, 14, 17, 18, 19}` via `p2NGlobal`, (b) 2-D partition of unity and zero-sum
gradients, (c) P2G mass conservation, (d) non-diagonal positive-determinant `ΔF_p` and positive
updated volumes, (e) strict `PosDef` of modified F-bar updated `b^e` and saved remapped `b̄^e`,
exact Hencky-strain trace, and symmetric Kirchhoff and Cauchy stresses, and (f) strict `PosDef` of
`planeStrainVoigtTangent 5840 0.3` and the 18-DOF active-node `initialGlobalStiffness`. -/
theorem fig1_coupled_step_witness :
    let E := granularCollapseParams.youngsModulus
    let ν := granularCollapseParams.poissonsRatio
    let dt : ℝ := 0.00025
    let dF := fun p ↦ incDeformationGrad fig1WitnessDispl fig1WitnessGrad p
    let F := witnessDeformationInc
    let b := witnessCauchyGreen
    let V := fun p ↦ updatedVolume (dF p).det (1 / 4 : ℝ)
    let M : Matrix ({I : Fin 6 × Fin 5 // I ∈ p2NPatch 2 6 5 3 3} × Fin 2)
        ({I : Fin 6 × Fin 5 // I ∈ p2NPatch 2 6 5 3 3} × Fin 2) ℝ :=
      Matrix.diagonal fun d ↦ nodalMass fig1WitnessShape fig1WitnessMass d.1.val
    let G : Fin 2 → Matrix (Fin 3) ({I : Fin 6 × Fin 5 // I ∈ p2NPatch 2 6 5 3 3} × Fin 2) ℝ :=
      fun p ↦ planeStrainBMatrix fun I ↦ spatialGrad (fig1WitnessGrad I.val p) (dF p)
    let D : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ planeStrainVoigtTangent E ν
    (∀ p : Fin 2,
      (p2NGlobal fig1KnotX fig1KnotY 2 6 5 (fig1WitnessPos p)).image
          (fun I ↦ nodeOneBasedIdx 5 I.1 I.2) =
        {7, 8, 9, 12, 13, 14, 17, 18, 19}) ∧
    (∀ p : Fin 2, ∑ I : Fin 6 × Fin 5, fig1WitnessShape I p = 1) ∧
    (∀ p : Fin 2, ∑ I : Fin 6 × Fin 5, fig1WitnessGrad I p = 0) ∧
    (∑ I : Fin 6 × Fin 5, nodalMass fig1WitnessShape fig1WitnessMass I =
      fig1WitnessMass 0 + fig1WitnessMass 1) ∧
    (∀ p : Fin 2, dF p 0 1 ≠ 0 ∧ 0 < (dF p).det ∧ 0 < V p) ∧
    (∀ p : Fin 2,
      (modifiedFBarCauchyGreen dF fig1WitnessShape fig1WitnessMass b p).PosDef ∧
      (massRemap fig1WitnessShape fig1WitnessMass
        (modifiedFBarCauchyGreen dF fig1WitnessShape fig1WitnessMass b) p).PosDef ∧
      (henckyStrain (modifiedFBarCauchyGreen dF fig1WitnessShape fig1WitnessMass b p)).trace =
        Real.log (massRemap fig1WitnessShape fig1WitnessMass (fun r ↦ (dF r).det) p) +
          (1 / 2 : ℝ) * Real.log (massRemap fig1WitnessShape fig1WitnessMass b p).det ∧
      (kirchhoffStress E ν
        (henckyStrain (modifiedFBarCauchyGreen dF fig1WitnessShape fig1WitnessMass b p))).IsSymm ∧
      (elasticPredictorCauchyStress E ν fig1WitnessShape fig1WitnessMass dF F b p).IsSymm) ∧
    (planeStrainVoigtTangent E ν).PosDef ∧
    (initialGlobalStiffness dt M G D V).PosDef := by
  intro E ν dt dF F b V M G D
  have hkx := isSimpleOpenKnot_fig1KnotX.monotone
  have hky := isSimpleOpenKnot_fig1KnotY.monotone
  have hpatch : ∀ p : Fin 2,
      p2NGlobal fig1KnotX fig1KnotY 2 6 5 (fig1WitnessPos p) = p2NPatch 2 6 5 3 3 := by
    intro p
    rw [p2NGlobal_eq_p2NEfficient, p2NEfficient_def, p2NPatch_def]
    fin_cases p
    · rw [activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hkx 2 6 3
          (by simp [fig1WitnessPos_zero, fig1KnotX_apply]; norm_num),
        activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hky 2 5 3
          (by simp [fig1WitnessPos_zero, fig1KnotY_apply]; norm_num)]
    · rw [activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hkx 2 6 3
          (by simp [fig1WitnessPos_one, fig1KnotX_apply]; norm_num),
        activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hky 2 5 3
          (by simp [fig1WitnessPos_one, fig1KnotY_apply]; norm_num)]
  have hconn : ∀ p : Fin 2,
      (p2NGlobal fig1KnotX fig1KnotY 2 6 5 (fig1WitnessPos p)).image
          (fun I ↦ nodeOneBasedIdx 5 I.1 I.2) =
        {7, 8, 9, 12, 13, 14, 17, 18, 19} := fun p ↦ by rw [hpatch p]; decide
  have hdom : ∀ p : Fin 2,
      fig1WitnessPos p 0 ∈ Set.Ico (fig1KnotX 2) (fig1KnotX 6) ∧
      fig1WitnessPos p 1 ∈ Set.Ico (fig1KnotY 2) (fig1KnotY 5) := fun p ↦ by
    fin_cases p <;>
      simp [fig1WitnessPos_zero, fig1WitnessPos_one, fig1KnotX_apply, fig1KnotY_apply] <;>
      norm_num
  have hN : ∀ I p, 0 ≤ fig1WitnessShape I p := fun I p ↦
    shapeFun2D_nonneg hkx hky 2 I.1.val I.2.val (fig1WitnessPos p)
  have hm_pos : ∀ p, 0 < fig1WitnessMass p := fun p ↦ by
    fin_cases p <;> norm_num [fig1WitnessMass_zero, fig1WitnessMass_one]
  have hm : ∀ p, 0 ≤ fig1WitnessMass p := fun p ↦ (hm_pos p).le
  have hact : ∀ I p, fig1WitnessShape I p ≠ 0 → nodalMass fig1WitnessShape fig1WitnessMass I ≠ 0 :=
    nodalMass_ne_zero_of_ne_zero hN hm_pos
  have hpou : ∀ p : Fin 2, ∑ I : Fin 6 × Fin 5, fig1WitnessShape I p = 1 := fun p ↦
    sum_shapeFun2D_eq_one hkx hky (by decide) (by decide) (hdom p).1 (hdom p).2
  have hgrad : ∀ p : Fin 2, ∑ I : Fin 6 × Fin 5, fig1WitnessGrad I p = 0 := fun p ↦ by
    have h0 := sum_shapeGrad2D_eq_zero hkx hky (q := 2) (nx := 6) (ny := 5) (hdom p).1 (hdom p).2
    ext r
    have hsum : (∑ I : Fin 6 × Fin 5,
          shapeGrad2D fig1KnotX fig1KnotY 2 I.1.val I.2.val (fig1WitnessPos p)) r =
        ∑ I : Fin 6 × Fin 5, fig1WitnessGrad I p r := by
      change (WithLp.addEquiv 2 (Fin 2 → ℝ)
        (∑ I : Fin 6 × Fin 5,
          shapeGrad2D fig1KnotX fig1KnotY 2 I.1.val I.2.val (fig1WitnessPos p))) r = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [Finset.sum_apply, ← hsum, h0, PiLp.zero_apply, Pi.zero_apply]
  have hmass : ∑ I : Fin 6 × Fin 5, nodalMass fig1WitnessShape fig1WitnessMass I =
      fig1WitnessMass 0 + fig1WitnessMass 1 := by
    simpa [Fin.sum_univ_two] using sum_nodalMass_eq_sum hpou fig1WitnessMass
  have hdF_props : ∀ p : Fin 2, dF p 0 1 ≠ 0 ∧ 0 < (dF p).det ∧ 0 < V p := fun p ↦ by
    obtain ⟨h01, hdet⟩ := fig1Witness_incDeformationGrad_props p
    exact ⟨h01, hdet, updatedVolume_pos hdet (by norm_num)⟩
  have hdF_det : ∀ p : Fin 2, 0 < (dF p).det := fun p ↦ (hdF_props p).2.1
  have hD : (planeStrainVoigtTangent E ν).PosDef := by
    have hE : 0 < E := by simp [E, granularCollapseParams_youngsModulus]
    have hν₀ : -1 < ν := by norm_num [ν, granularCollapseParams_poissonsRatio]
    have hν₁ : ν < 1 / 2 := by norm_num [ν, granularCollapseParams_poissonsRatio]
    exact posDef_planeStrainVoigtTangent hE hν₀ hν₁
  have hM : M.PosDef := by
    refine Matrix.PosDef.diagonal fun d ↦ ?_
    have hmem : d.1.val ∈ p2NGlobal fig1KnotX fig1KnotY 2 6 5 (fig1WitnessPos 0) := by
      rw [hpatch 0]; exact d.1.property
    rw [mem_p2NGlobal] at hmem
    exact nodalMass_pos_of_ne_zero hN hm_pos hmem
  have hK : (initialGlobalStiffness dt M G D V).PosDef :=
    posDef_initialGlobalStiffness (by norm_num [dt]) hM G (fun _ ↦ hD.posSemidef)
      (fun p ↦ (hdF_props p).2.2.le)
  refine ⟨hconn, hpou, hgrad, hmass, hdF_props, fun p ↦ ?_, hD, hK⟩
  exact ⟨posDef_modifiedFBarCauchyGreen hN hm hact hpou hdF_det witnessCauchyGreen_posDef p,
    posDef_savedCauchyGreen hN hm hact hpou hdF_det witnessCauchyGreen_posDef p,
    trace_henckyStrain_modifiedFBar hN hm hact hpou hdF_det witnessCauchyGreen_posDef p,
    isSymm_kirchhoffStress (isSymm_henckyStrain _),
    isSymm_elasticPredictorCauchyStress E ν fig1WitnessShape fig1WitnessMass dF F b p⟩

end Fig1CoupledWitness

end Papers.arxiv_2609_26104
