module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Sachith Dunatunga, Ken
   Kamrin, "Continuum granular flow model with restitution-derived viscoelastic damping",
   arXiv:2604.21448 (v3), https://arxiv.org/abs/2604.21448v3, DOI:
   https://doi.org/10.1103/gcml-wkmk. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Elasticity.TensorInvariants
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constitutive Relations, Kinematics, and Viscoplasticity (`arxiv-2604.21448`)

Formalization of the discrete-element restitution background, continuum kinematics, isotropic
linear elasticity, Jaumann objective stress rate, Kelvin–Voigt viscous stress, Rayleigh shear
viscosity, and inertia-based $\mu(I)$ frictional viscoplasticity from Chandra, Dunatunga, and
Kamrin (2026), proven under standard Lean axioms.

## Main declarations

- DEM background: `newtonRestitution`, `newtonRestitution_mem_Icc`,
  `newtonRestitution_mem_Icc_of_neg`, `demNormalForce`, `demEffectiveMass`,
  `demKelvinVoigtDamping`, `demMaxwellDamping`,
  `demKelvinVoigtDamping_mul_demMaxwellDamping`, `demTangentialForce`, `le_coulomb_cap`,
  `demTangentialDamping`.
- Kinematics, elasticity, and Jaumann rate: `velocityGradient_decomp`,
  `velocityGradient_decomp_unique`, `additive_kinematic_decomp`,
  `spin_eq_viscoelastic_iff_isSymm_plastic`, `lameFirstFromBulkShear`, `compressionModulus`,
  `compressionModulus_lameFirstFromBulkShear`, `elasticStressRate`,
  `elasticStressRate_eq_of_isSymm`, `elasticStressRate_conj_orthogonal`, `jaumannRate`,
  `isSymm_jaumannRate`, `jaumannRate_frame_indifferent`, `totalCauchyStress`.
- Viscous stress and Rayleigh damping: `viscousStress`, `isSymm_viscousStress`,
  `trace_viscousStress`, `deviatoric_viscousStress`, `viscousStress_conj_orthogonal`,
  `frobenius_inner_viscousStress_self`, `viscousDissipation_nonneg`, `rayleighShearViscosity`,
  `rayleighShearViscosity_ratio_iff`, `shearModulus_lt_bulkModulus_of_poisson`.
- Inertia-based viscoplasticity: `meanPressure`, `equivDeviatoricStress`,
  `meanPressure_conj_orthogonal`, `equivDeviatoricStress_conj_orthogonal`,
  `norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress`, `inertialNumber`, `muOfI`,
  `muOfI_eq_div_add`, `muOfI_mem_Ioo`, `strictMonoOn_muOfI`, `IsYieldKKT`,
  `IsRigidSeparationKKT`, `viscoelasticSeparationPressure`,
  `viscoelasticSeparationPressure_eq_meanPressure`, `plasticFlowRateTensor`,
  `trace_plasticFlowRateTensor_eq_zero`, `isSymm_plasticFlowRateTensor`,
  `deviatoric_plasticFlowRateTensor`, `equivShearRate_plasticFlowRateTensor`,
  `frobenius_inner_stress_plasticFlowRateTensor`, `constitutive_glassBead_nonvacuous`.

## Source correspondence

* `article.tex` (`arXiv:2604.21448v3`):
  - Section 1 (`eq:newton_restitution`, `eq:dem_normal_contact_force`,
    `eq:normal_damping_coefficient_DEM`, `eq:normal_damping_coefficient_DEM_maxwell`, lines
    177–215): `newtonRestitution`, `demNormalForce`, `demEffectiveMass`,
    `demKelvinVoigtDamping`, `demMaxwellDamping`, `demTangentialForce`,
    `demTangentialDamping`.
  - Section 2.1 (`\label{subsec:gov_eq_cons}`, `eq:mass_momentum_balance`, `eq:kinematic_desc`,
    `eq:kinematic_additive_decomp`, `eq:stress_decomposition`, `eq:jaumann_rate`,
    `eq:elastic_tangent_matrix`, `eq:viscous_stress`, lines 245–293):
    `velocityGradient_decomp`, `additive_kinematic_decomp`, `totalCauchyStress`, `jaumannRate`,
    `jaumannRate_frame_indifferent`, `elasticStressRate`, `viscousStress`.
  - Section 2.3 (`eq:shear_viscosity_rayleigh`, lines 490–500): `rayleighShearViscosity`,
    `rayleighShearViscosity_ratio_iff`, `shearModulus_lt_bulkModulus_of_poisson`.
  - Section 2.4 (`\label{subsec:inertia_plasticity}`, `eq:drucker_prager_yield`, `eq:mu_i`,
    `eq:yield_cond`, `eq:separation_cond`, `eq:pressure_separation_cond`,
    `eq:plastic_flow_rule`, `eq:flow_rule_2`, `tab:constitutive_eqs`, lines 529–604):
    `meanPressure`, `equivDeviatoricStress`, `inertialNumber`, `muOfI`, `IsYieldKKT`,
    `IsRigidSeparationKKT`, `viscoelasticSeparationPressure`,
    `viscoelasticSeparationPressure_eq_meanPressure`, `plasticFlowRateTensor`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_21448

open Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. DEM Background and Restitution–Damping Relations -/

/-- Newton kinematic coefficient of restitution `-vtc / v0` for relative impact velocity `v0` and
release velocity `vtc`. -/
noncomputable def newtonRestitution (v0 vtc : ℝ) : ℝ := -vtc / v0

theorem newtonRestitution_def (v0 vtc : ℝ) : newtonRestitution v0 vtc = -vtc / v0 := by rfl

@[simp]
theorem newtonRestitution_apply (v0 vtc : ℝ) : newtonRestitution v0 vtc = -(vtc / v0) := by
  rw [newtonRestitution_def, neg_div]

/-- For a passive normal collision with positive impact velocity `v0 > 0` and opposing release
velocity `-v0 ≤ vtc ≤ 0`, Newton's restitution coefficient lies in `[0, 1]`. -/
theorem newtonRestitution_mem_Icc {v0 vtc : ℝ} (hv0 : 0 < v0) (hlo : -v0 ≤ vtc)
    (hhi : vtc ≤ 0) : newtonRestitution v0 vtc ∈ Set.Icc (0 : ℝ) 1 := by
  rw [newtonRestitution_def]
  exact ⟨div_nonneg (neg_nonneg.mpr hhi) hv0.le, (div_le_one hv0).mpr (by linarith)⟩

/-- For a passive normal collision with negative impact velocity `v0 < 0` and opposing release
velocity `0 ≤ vtc ≤ -v0`, Newton's restitution coefficient lies in `[0, 1]`. -/
theorem newtonRestitution_mem_Icc_of_neg {v0 vtc : ℝ} (hv0 : v0 < 0) (hlo : 0 ≤ vtc)
    (hhi : vtc ≤ -v0) : newtonRestitution v0 vtc ∈ Set.Icc (0 : ℝ) 1 := by
  rw [newtonRestitution_def, neg_div, ← div_neg]
  have hpos : 0 < -v0 := neg_pos.mpr hv0
  exact ⟨div_nonneg hlo hpos.le, (div_le_one hpos).mpr hhi⟩

/-- Linear spring–dashpot DEM normal contact force `kn * δn + cn * δnDot`. -/
def demNormalForce (kn δn cn δnDot : ℝ) : ℝ := kn * δn + cn * δnDot

theorem demNormalForce_def (kn δn cn δnDot : ℝ) :
    demNormalForce kn δn cn δnDot = kn * δn + cn * δnDot := by rfl

@[simp]
theorem demNormalForce_apply (kn δn cn δnDot : ℝ) :
    demNormalForce kn δn cn δnDot = kn * δn + cn * δnDot := by rfl

/-- Two-particle effective mass `mi * mj / (mi + mj)` for colliding grains of masses `mi` and `mj`.
-/
noncomputable def demEffectiveMass (mi mj : ℝ) : ℝ := mi * mj / (mi + mj)

theorem demEffectiveMass_def (mi mj : ℝ) :
    demEffectiveMass mi mj = mi * mj / (mi + mj) := by rfl

@[simp]
theorem demEffectiveMass_apply (mi mj : ℝ) :
    demEffectiveMass mi mj = mi * mj / (mi + mj) := by rfl

/-- Positivity and harmonic-mean upper bound of `demEffectiveMass` for positive grain masses. -/
theorem demEffectiveMass_pos_and_lt {mi mj : ℝ} (hi : 0 < mi) (hj : 0 < mj) :
    0 < demEffectiveMass mi mj ∧ demEffectiveMass mi mj < min mi mj := by
  rw [demEffectiveMass_def]
  have hsum : 0 < mi + mj := add_pos hi hj
  refine ⟨div_pos (mul_pos hi hj) hsum, lt_min ?_ ?_⟩
  · rw [div_lt_iff₀ hsum]; nlinarith
  · rw [div_lt_iff₀ hsum]; nlinarith

/-- Kelvin–Voigt DEM normal damping coefficient as a function of spring stiffness `kn`, effective
mass `mEff`, and coefficient of restitution `e`. -/
noncomputable def demKelvinVoigtDamping (kn mEff e : ℝ) : ℝ :=
  (2 * |Real.log e| / Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2)) * Real.sqrt (kn * mEff)

theorem demKelvinVoigtDamping_def (kn mEff e : ℝ) :
    demKelvinVoigtDamping kn mEff e =
      (2 * |Real.log e| / Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2)) *
        Real.sqrt (kn * mEff) := by rfl

@[simp]
theorem demKelvinVoigtDamping_apply (kn mEff e : ℝ) :
    demKelvinVoigtDamping kn mEff e =
      (2 * |Real.log e| / Real.sqrt (Real.log e ^ 2 + Real.pi ^ 2)) * Real.sqrt (kn * mEff) := by
  simp only [demKelvinVoigtDamping_def, sq_abs]

/-- Maxwell DEM normal damping coefficient dual to the Kelvin–Voigt normal damper. -/
noncomputable def demMaxwellDamping (kn mEff e : ℝ) : ℝ :=
  (Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2) / (2 * |Real.log e|)) * Real.sqrt (kn * mEff)

theorem demMaxwellDamping_def (kn mEff e : ℝ) :
    demMaxwellDamping kn mEff e =
      (Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2) / (2 * |Real.log e|)) *
        Real.sqrt (kn * mEff) := by rfl

@[simp]
theorem demMaxwellDamping_apply (kn mEff e : ℝ) :
    demMaxwellDamping kn mEff e =
      (Real.sqrt (Real.log e ^ 2 + Real.pi ^ 2) / (2 * |Real.log e|)) *
        Real.sqrt (kn * mEff) := by
  simp only [demMaxwellDamping_def, sq_abs]

/-- Reciprocal duality between the Kelvin–Voigt and Maxwell DEM normal damping coefficients: for
`0 < e < 1` and `0 ≤ kn, mEff`, their product equals `kn * mEff`. -/
theorem demKelvinVoigtDamping_mul_demMaxwellDamping {kn mEff e : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hkn : 0 ≤ kn) (hm : 0 ≤ mEff) :
    demKelvinVoigtDamping kn mEff e * demMaxwellDamping kn mEff e = kn * mEff := by
  rw [demKelvinVoigtDamping_def, demMaxwellDamping_def]
  have habs : |Real.log e| ≠ 0 := abs_ne_zero.mpr (Real.log_neg he0 he1).ne
  have hsqrt : Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  calc ((2 * |Real.log e| / Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2)) * Real.sqrt (kn * mEff)) *
        ((Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2) / (2 * |Real.log e|)) *
          Real.sqrt (kn * mEff))
      = ((2 * |Real.log e| / Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2)) *
          (Real.sqrt (|Real.log e| ^ 2 + Real.pi ^ 2) / (2 * |Real.log e|))) *
          (Real.sqrt (kn * mEff) * Real.sqrt (kn * mEff)) := by ring
    _ = 1 * (kn * mEff) := by
        rw [Real.mul_self_sqrt (mul_nonneg hkn hm)]
        field_simp [habs, hsqrt]
    _ = kn * mEff := one_mul _

/-- Regularized Coulomb tangential contact force magnitude `min (μg * Fn) (kt * δt + ct * δtDot)`.
-/
def demTangentialForce (μg Fn kt δt ct δtDot : ℝ) : ℝ :=
  min (μg * Fn) (kt * δt + ct * δtDot)

theorem demTangentialForce_def (μg Fn kt δt ct δtDot : ℝ) :
    demTangentialForce μg Fn kt δt ct δtDot = min (μg * Fn) (kt * δt + ct * δtDot) := by rfl

@[simp]
theorem demTangentialForce_apply (μg Fn kt δt ct δtDot : ℝ) :
    demTangentialForce μg Fn kt δt ct δtDot = min (μg * Fn) (kt * δt + ct * δtDot) := by rfl

/-- The regularized DEM tangential force is always bounded by the Coulomb friction cap `μg * Fn`.
-/
theorem le_coulomb_cap (μg Fn kt δt ct δtDot : ℝ) :
    demTangentialForce μg Fn kt δt ct δtDot ≤ μg * Fn := by
  rw [demTangentialForce_def]
  exact min_le_left _ _

/-- Proportional DEM tangential damping coefficient `ct = κ * cn`. -/
def demTangentialDamping (κ cn : ℝ) : ℝ := κ * cn

theorem demTangentialDamping_def (κ cn : ℝ) : demTangentialDamping κ cn = κ * cn := by rfl

@[simp]
theorem demTangentialDamping_apply (κ cn : ℝ) : demTangentialDamping κ cn = κ * cn := by rfl

/-! ### 2. Continuum Kinematics, Isotropic Elasticity, and Jaumann Stress Rate -/

/-- Kinematic symmetric/skew decomposition of the 3D spatial velocity gradient `L = D + W`. -/
theorem velocityGradient_decomp (L : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.infinitesimalStrain L + Matrix.infinitesimalRotation L = L :=
  Matrix.infinitesimalStrain_add_infinitesimalRotation L

/-- Uniqueness of the symmetric strain-rate and skew-symmetric spin decomposition of `L`. -/
theorem velocityGradient_decomp_unique {L D W : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm)
    (hW : Wᵀ = -W) (hsum : D + W = L) :
    D = Matrix.infinitesimalStrain L ∧ W = Matrix.infinitesimalRotation L := by
  rcases Matrix.existsUnique_symm_skew_decomp L with ⟨_, _, huniq⟩
  have h1 := huniq (D, W) ⟨hD, hW, hsum⟩
  have h2 := huniq (Matrix.infinitesimalStrain L, Matrix.infinitesimalRotation L)
    ⟨Matrix.isSymm_infinitesimalStrain L, Matrix.transpose_infinitesimalRotation L,
      Matrix.infinitesimalStrain_add_infinitesimalRotation L⟩
  exact Prod.ext_iff.mp (h1.trans h2.symm)

/-- Additive viscoelastic–plastic kinematic decomposition: `L = Lve + Lp` splits linearly into
strain-rate tensors `D = Dve + Dp` and spin tensors `W = Wve + Wp`. -/
theorem additive_kinematic_decomp {L Lve Lp : Matrix (Fin 3) (Fin 3) ℝ} (hL : L = Lve + Lp) :
    Matrix.infinitesimalStrain L =
        Matrix.infinitesimalStrain Lve + Matrix.infinitesimalStrain Lp ∧
      Matrix.infinitesimalRotation L =
        Matrix.infinitesimalRotation Lve + Matrix.infinitesimalRotation Lp := by
  rw [hL, Matrix.infinitesimalStrain_add, Matrix.infinitesimalRotation_add]
  exact ⟨rfl, rfl⟩

/-- Under isotropic irrotational plastic flow (`Wp = 0`), the total spin equals the viscoelastic
spin iff the plastic velocity gradient `Lp` is symmetric. -/
theorem spin_eq_viscoelastic_iff_isSymm_plastic {L Lve Lp : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : L = Lve + Lp) :
    Matrix.infinitesimalRotation L = Matrix.infinitesimalRotation Lve ↔ Lp.IsSymm := by
  rw [hL, Matrix.infinitesimalRotation_add, add_eq_left]
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.infinitesimalRotation_eq_zero_of_isSymm h⟩
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.infinitesimalRotation_apply, Matrix.zero_apply] at hij
  rw [transpose_apply]
  linarith

/-- First Lamé modulus `λ = K - (2 / 3) G` expressed in terms of bulk and shear moduli. -/
noncomputable def lameFirstFromBulkShear (K G : ℝ) : ℝ := K - (2 / 3 : ℝ) * G

theorem lameFirstFromBulkShear_def (K G : ℝ) :
    lameFirstFromBulkShear K G = K - (2 / 3 : ℝ) * G := by rfl

@[simp]
theorem lameFirstFromBulkShear_apply (K G : ℝ) :
    lameFirstFromBulkShear K G = K - (2 / 3 : ℝ) * G := by rfl

/-- Uniaxial compression (P-wave) modulus `M = λ + 2 G`. -/
def compressionModulus (lam G : ℝ) : ℝ := lam + 2 * G

theorem compressionModulus_def (lam G : ℝ) : compressionModulus lam G = lam + 2 * G := by rfl

@[simp]
theorem compressionModulus_apply (lam G : ℝ) : compressionModulus lam G = lam + 2 * G := by rfl

/-- Expression of the compression modulus in terms of bulk and shear moduli:
`M = K + (4 / 3) G`. -/
theorem compressionModulus_lameFirstFromBulkShear (K G : ℝ) :
    compressionModulus (lameFirstFromBulkShear K G) G = K + (4 / 3 : ℝ) * G := by
  rw [compressionModulus_def, lameFirstFromBulkShear_def]
  ring

/-- Objective elastic stress rate `C : Dve` determined by the 3D isotropic fourth-order elasticity
tensor `Elasticity.isotropicElasticity K G`. -/
noncomputable def elasticStressRate (K G : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.applyMatrix (Elasticity.isotropicElasticity K G) Dve

theorem elasticStressRate_def (K G : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticStressRate K G Dve =
      Elasticity.applyMatrix (Elasticity.isotropicElasticity K G) Dve := by rfl

@[simp]
theorem elasticStressRate_apply (K G : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    elasticStressRate K G Dve i j =
      ∑ k : Fin 3, ∑ l : Fin 3, Elasticity.isotropicElasticity K G i j k l * Dve k l := by
  rw [elasticStressRate_def, Elasticity.applyMatrix_apply]

/-- Closed-form action of the isotropic elastic stiffness tensor on a symmetric viscoelastic
strain-rate tensor `Dve`: `K (tr Dve) I + 2 G dev(Dve)`. -/
theorem elasticStressRate_eq_of_isSymm (K G : ℝ) {Dve : Matrix (Fin 3) (Fin 3) ℝ}
    (hDve : Dve.IsSymm) :
    elasticStressRate K G Dve =
      (K * Dve.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * G) • Elasticity.deviatoric Dve := by
  rw [elasticStressRate_def]
  exact Elasticity.isotropicElasticity_apply_symm_eq K G hDve

/-- Orthogonal frame equivariance of `elasticStressRate` under `Q ∈ O(3)`. -/
theorem elasticStressRate_conj_orthogonal (K G : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticStressRate K G (Q * Dve * Qᵀ) = Q * elasticStressRate K G Dve * Qᵀ := by
  have hmin :
      Elasticity.HasMinorSymm
        (Elasticity.isotropicElasticity K G : Elasticity.FourthOrderTensor (Fin 3)) := by
    rw [Elasticity.isotropicElasticity_def]
    exact Elasticity.hasMinorSymm_isotropicTensor _ _
  have hstr :
      Matrix.infinitesimalStrain (Q * Dve * Qᵀ) = Q * Matrix.infinitesimalStrain Dve * Qᵀ := by
    rw [Matrix.infinitesimalStrain_def, Matrix.infinitesimalStrain_def, transpose_mul,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
  rw [elasticStressRate_def, ← Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm hmin,
    hstr, Elasticity.applyMatrix_isotropicElasticity_conj_orthogonal K G hQ
      (Matrix.isSymm_infinitesimalStrain Dve),
    Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm hmin, elasticStressRate_def]

/-- Co-rotational Jaumann objective rate `σDot - W * σ + σ * W`. -/
def jaumannRate (σDot W σ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σDot - W * σ + σ * W

theorem jaumannRate_def (σDot W σ : Matrix (Fin 3) (Fin 3) ℝ) :
    jaumannRate σDot W σ = σDot - W * σ + σ * W := by rfl

@[simp]
theorem jaumannRate_apply (σDot W σ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    jaumannRate σDot W σ i j = σDot i j - (W * σ) i j + (σ * W) i j := by rfl

/-- The Jaumann rate preserves tensor symmetry when `σDot` and `σ` are symmetric and `W` is
skew-symmetric. -/
theorem isSymm_jaumannRate {σDot W σ : Matrix (Fin 3) (Fin 3) ℝ} (hσDot : σDot.IsSymm)
    (hσ : σ.IsSymm) (hW : Wᵀ = -W) : (jaumannRate σDot W σ).IsSymm := by
  rw [Matrix.IsSymm, jaumannRate_def, transpose_add, transpose_sub, transpose_mul, transpose_mul,
    hσDot.eq, hσ.eq, hW, neg_mul, mul_neg, sub_neg_eq_add]
  abel

private lemma orthogonal_transpose_mul_self {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp hQ)

private lemma orthogonal_mul_transpose_self {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp hQ)

/-- Frame-indifference (objectivity) of the Jaumann rate under arbitrary time-dependent orthogonal
frame transformations `s ↦ Q s ∈ O(3)`: the frame spin `Ω = QDot * Qᵀ` is skew-symmetric and the
transformed Jaumann rate satisfies
`jaumannRate σStarDot WStar σStar = Q * jaumannRate σDot W σ * Qᵀ`. -/
theorem jaumannRate_frame_indifferent (Q σ : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (W : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (hQ : ∀ s, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hQdiff : ∀ i j, DifferentiableAt ℝ (fun s ↦ Q s i j) t)
    (hσdiff : ∀ i j, DifferentiableAt ℝ (fun s ↦ σ s i j) t) :
    let σStar : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Q s * σ s * (Q s)ᵀ
    let Ω : Matrix (Fin 3) (Fin 3) ℝ :=
      (Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t) * (Q t)ᵀ
    let WStar : Matrix (Fin 3) (Fin 3) ℝ := Ω + Q t * W * (Q t)ᵀ
    Ωᵀ = -Ω ∧
      jaumannRate (Matrix.of fun i j ↦ deriv (fun s ↦ σStar s i j) t) WStar (σStar t) =
        Q t * jaumannRate (Matrix.of fun i j ↦ deriv (fun s ↦ σ s i j) t) W (σ t) * (Q t)ᵀ := by
  dsimp only
  set QDot : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t
  set σDot : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ deriv (fun s ↦ σ s i j) t
  set Ω : Matrix (Fin 3) (Fin 3) ℝ := QDot * (Q t)ᵀ
  have hQtQ : (Q t)ᵀ * Q t = 1 := orthogonal_transpose_mul_self (hQ t)
  have hΩ : Ωᵀ = -Ω := by
    ext i j
    have hconst : ∀ s, ∑ k : Fin 3, Q s i k * Q s j k = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      intro s
      have hs := congrFun (congrFun (orthogonal_mul_transpose_self (hQ s)) i) j
      simpa only [Matrix.mul_apply, transpose_apply] using hs
    have hhas :
        HasDerivAt (fun s ↦ ∑ k : Fin 3, Q s i k * Q s j k)
          (∑ k : Fin 3, (QDot i k * Q t j k + Q t i k * QDot j k)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hQdiff i k).hasDerivAt.mul (hQdiff j k).hasDerivAt
    have hsum : ∑ k : Fin 3, (QDot i k * Q t j k + Q t i k * QDot j k) = 0 :=
      hhas.deriv.symm.trans (by simp only [hconst, deriv_const'])
    simp only [Finset.sum_add_distrib] at hsum
    have hlhs : Ωᵀ i j = ∑ k : Fin 3, Q t i k * QDot j k := by
      simp only [Ω, transpose_apply, Matrix.mul_apply, mul_comm]
    have hrhs : (-Ω) i j = -∑ k : Fin 3, QDot i k * Q t j k := by
      simp only [Ω, Matrix.neg_apply, Matrix.mul_apply, transpose_apply]
    rw [hlhs, hrhs]; linarith
  have hQDot : QDot = Ω * Q t := by
    rw [show Ω * Q t = QDot * ((Q t)ᵀ * Q t) from Matrix.mul_assoc _ _ _, hQtQ, Matrix.mul_one]
  have hQDotT : QDotᵀ = -((Q t)ᵀ * Ω) := by rw [hQDot, transpose_mul, hΩ, Matrix.mul_neg]
  have hσStarDot :
      (Matrix.of fun i j ↦ deriv (fun s ↦ (Q s * σ s * (Q s)ᵀ) i j) t) =
        Ω * (Q t * σ t * (Q t)ᵀ) + Q t * σDot * (Q t)ᵀ - (Q t * σ t * (Q t)ᵀ) * Ω := by
    have hsum :
        (Matrix.of fun i j ↦ deriv (fun s ↦ (Q s * σ s * (Q s)ᵀ) i j) t) =
          QDot * σ t * (Q t)ᵀ + Q t * σDot * (Q t)ᵀ + Q t * σ t * QDotᵀ := by
      ext i j
      have hform :
          ∀ s, (Q s * σ s * (Q s)ᵀ) i j =
            ∑ l : Fin 3, ∑ k : Fin 3, Q s i k * σ s k l * Q s j l := fun s ↦ by
        simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      have hhas :
          HasDerivAt (fun s ↦ ∑ l : Fin 3, ∑ k : Fin 3, Q s i k * σ s k l * Q s j l)
            (∑ l : Fin 3, ∑ k : Fin 3,
              ((QDot i k * σ t k l + Q t i k * σDot k l) * Q t j l +
                Q t i k * σ t k l * QDot j l)) t :=
        HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun k _ ↦
          ((hQdiff i k).hasDerivAt.mul (hσdiff k l).hasDerivAt).mul (hQdiff j l).hasDerivAt
      simp_rw [Matrix.of_apply, hform]
      rw [hhas.deriv]
      simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [QDot, σDot, Matrix.of_apply]; ring
    rw [hsum, hQDotT, hQDot]
    simp only [Matrix.mul_neg, Matrix.mul_assoc]; abel
  refine ⟨hΩ, ?_⟩
  rw [jaumannRate_def, jaumannRate_def, hσStarDot]
  have h1 : (Ω + Q t * W * (Q t)ᵀ) * (Q t * σ t * (Q t)ᵀ) =
      Ω * (Q t * σ t * (Q t)ᵀ) + Q t * (W * σ t) * (Q t)ᵀ := by
    rw [Matrix.add_mul]; congr 1
    calc Q t * W * (Q t)ᵀ * (Q t * σ t * (Q t)ᵀ)
        = Q t * W * ((Q t)ᵀ * Q t) * σ t * (Q t)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q t * (W * σ t) * (Q t)ᵀ := by rw [hQtQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h2 : (Q t * σ t * (Q t)ᵀ) * (Ω + Q t * W * (Q t)ᵀ) =
      (Q t * σ t * (Q t)ᵀ) * Ω + Q t * (σ t * W) * (Q t)ᵀ := by
    rw [Matrix.mul_add]; congr 1
    calc Q t * σ t * (Q t)ᵀ * (Q t * W * (Q t)ᵀ)
        = Q t * σ t * ((Q t)ᵀ * Q t) * W * (Q t)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q t * (σ t * W) * (Q t)ᵀ := by rw [hQtQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, h2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]; abel

/-! ### 3. Viscous Stress and Rayleigh Shear Viscosity -/

/-- Kelvin–Voigt additive stress decomposition `σ = σe + σv` in the dense regime (`ρ > ρc`),
vanishing in the separated open state (`ρ ≤ ρc`). -/
noncomputable def totalCauchyStress (ρ ρc : ℝ) (σe σv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if ρ ≤ ρc then 0 else σe + σv

theorem totalCauchyStress_def (ρ ρc : ℝ) (σe σv : Matrix (Fin 3) (Fin 3) ℝ) :
    totalCauchyStress ρ ρc σe σv = if ρ ≤ ρc then 0 else σe + σv := by rfl

@[simp]
theorem totalCauchyStress_apply (ρ ρc : ℝ) (σe σv : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    totalCauchyStress ρ ρc σe σv i j = if ρ ≤ ρc then 0 else σe i j + σv i j := by
  rw [totalCauchyStress_def]
  split_ifs <;> simp

/-- Kelvin–Voigt continuum viscous stress `ϑ tr(Dve) I + 2 η dev(Dve)`. -/
noncomputable def viscousStress (ϑ η : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (ϑ * Dve.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * η) • Elasticity.deviatoric Dve

theorem viscousStress_def (ϑ η : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    viscousStress ϑ η Dve =
      (ϑ * Dve.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 * η) • Elasticity.deviatoric Dve := by rfl

@[simp]
theorem viscousStress_apply (ϑ η : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    viscousStress ϑ η Dve i j =
      ϑ * Dve.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        2 * η * (Dve i j - (3 : ℝ)⁻¹ * Dve.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  simp [viscousStress_def]

/-- The viscous stress tensor is symmetric whenever `Dve` is symmetric. -/
theorem isSymm_viscousStress (ϑ η : ℝ) {Dve : Matrix (Fin 3) (Fin 3) ℝ} (hDve : Dve.IsSymm) :
    (viscousStress ϑ η Dve).IsSymm := by
  rw [viscousStress_def]
  exact ((Matrix.isSymm_one).smul _).add ((Elasticity.isSymm_deviatoric hDve).smul _)

/-- Trace of the 3D viscous stress tensor: `tr(σv) = 3 ϑ tr(Dve)`. -/
theorem trace_viscousStress (ϑ η : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    (viscousStress ϑ η Dve).trace = 3 * ϑ * Dve.trace := by
  rw [viscousStress_def, trace_add, trace_smul, trace_smul, trace_one, Fintype.card_fin,
    Nat.cast_ofNat, Elasticity.trace_deviatoric, smul_eq_mul, smul_eq_mul]
  ring

/-- Deviatoric part of the viscous stress tensor: `dev(σv) = 2 η dev(Dve)`. -/
theorem deviatoric_viscousStress (ϑ η : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.deviatoric (viscousStress ϑ η Dve) = (2 * η) • Elasticity.deviatoric Dve := by
  rw [viscousStress_def, Elasticity.deviatoric_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_one, Elasticity.deviatoric_deviatoric,
    smul_zero, zero_add]

/-- Orthogonal frame equivariance of `viscousStress` under `Q ∈ O(3)`. -/
theorem viscousStress_conj_orthogonal (ϑ η : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    viscousStress ϑ η (Q * Dve * Qᵀ) = Q * viscousStress ϑ η Dve * Qᵀ := by
  have htr : (Q * Dve * Qᵀ).trace = Dve.trace :=
    Elasticity.tensorInvariant1_conj_orthogonal hQ Dve
  have hQQ : Q * Qᵀ = 1 := orthogonal_mul_transpose_self hQ
  rw [viscousStress_def, viscousStress_def, htr, Elasticity.deviatoric_conj_orthogonal hQ,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Exact Frobenius viscous dissipation identity:
`⟪viscousStress ϑ η Dve, Dve⟫_ℝ = ϑ tr(Dve)^2 + 2 η ‖dev(Dve)‖_F^2`. -/
theorem frobenius_inner_viscousStress_self (ϑ η : ℝ) (Dve : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪viscousStress ϑ η Dve, Dve⟫_ℝ =
      ϑ * Dve.trace ^ 2 + 2 * η * ‖Elasticity.deviatoric Dve‖ ^ 2 := by
  rw [viscousStress_def, inner_add_left]
  have h1 : ⟪(ϑ * Dve.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ), Dve⟫_ℝ = ϑ * Dve.trace ^ 2 := by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, Matrix.one_mul]
    ring
  have h2 : ⟪(2 * η) • Elasticity.deviatoric Dve, Dve⟫_ℝ =
      2 * η * ‖Elasticity.deviatoric Dve‖ ^ 2 := by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real,
      Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
  rw [h1, h2]

/-- Thermodynamic nonnegativity of viscous dissipation for `ϑ ≥ 0` and `η ≥ 0`. -/
theorem viscousDissipation_nonneg {ϑ η : ℝ} (hϑ : 0 ≤ ϑ) (hη : 0 ≤ η)
    (Dve : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ ⟪viscousStress ϑ η Dve, Dve⟫_ℝ := by
  rw [frobenius_inner_viscousStress_self ϑ η Dve]
  positivity

/-- Rayleigh stiffness-proportional shear viscosity `η = (G / K) ϑ`. -/
noncomputable def rayleighShearViscosity (K G ϑ : ℝ) : ℝ := (G / K) * ϑ

theorem rayleighShearViscosity_def (K G ϑ : ℝ) :
    rayleighShearViscosity K G ϑ = (G / K) * ϑ := by rfl

@[simp]
theorem rayleighShearViscosity_apply (K G ϑ : ℝ) :
    rayleighShearViscosity K G ϑ = G / K * ϑ := by rfl

/-- Equivalence between equal viscous-to-elastic damping ratios `η / G = ϑ / K` and the Rayleigh
shear viscosity relation `η = (G / K) ϑ` for `K ≠ 0` and `G ≠ 0`. -/
theorem rayleighShearViscosity_ratio_iff {K G ϑ η : ℝ} (hK : K ≠ 0) (hG : G ≠ 0) :
    η / G = ϑ / K ↔ η = rayleighShearViscosity K G ϑ := by
  rw [rayleighShearViscosity_def]
  constructor <;> intro h
  · field_simp [hK, hG] at h ⊢; linarith
  · rw [h]; field_simp [hK, hG]

/-- For isotropic elasticity with `E > 0` and Poisson's ratio `1 / 8 < ν < 1 / 2` (in particular
granular assemblies with `0.15 ≤ ν ≤ 0.3`), the shear modulus is strictly smaller than the bulk
modulus. -/
theorem shearModulus_lt_bulkModulus_of_poisson {E ν : ℝ} (hE : 0 < E) (hlo : 1 / 8 < ν)
    (hhi : ν < 1 / 2) : E / (2 * (1 + ν)) < Elasticity.bulkModulus E ν := by
  rw [Elasticity.bulkModulus_def]
  exact div_lt_div_of_pos_left hE (by linarith) (by linarith)

/-! ### 4. Inertia-Based Frictional Viscoplasticity (`μ(I)` Rheology) -/

/-- Mean compressive pressure `p = -(1 / 3) I₁(σ)` (positive in compression). -/
noncomputable def meanPressure (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(1 / 3 : ℝ) * Elasticity.tensorInvariant1 σ

theorem meanPressure_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    meanPressure σ = -(1 / 3 : ℝ) * Elasticity.tensorInvariant1 σ := by rfl

@[simp]
theorem meanPressure_apply (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    meanPressure σ = -((3 : ℝ)⁻¹ * Elasticity.tensorInvariant1 σ) := by
  rw [meanPressure_def, neg_mul, one_div]

/-- Equivalent deviatoric (von Mises–type) shear stress `τ = √(J₂(σ))`. -/
noncomputable def equivDeviatoricStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (Elasticity.deviatoricInvariant2 σ)

theorem equivDeviatoricStress_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    equivDeviatoricStress σ = Real.sqrt (Elasticity.deviatoricInvariant2 σ) := by rfl

@[simp]
theorem equivDeviatoricStress_apply (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    equivDeviatoricStress σ = Real.sqrt (Elasticity.deviatoricInvariant2 σ) := by rfl

/-- Orthogonal frame invariance of the mean compressive pressure under `Q ∈ O(3)`. -/
theorem meanPressure_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    meanPressure (Q * σ * Qᵀ) = meanPressure σ := by
  rw [meanPressure_def, meanPressure_def, Elasticity.tensorInvariant1_conj_orthogonal hQ σ]

/-- Orthogonal frame invariance of the equivalent deviatoric stress under `Q ∈ O(3)`. -/
theorem equivDeviatoricStress_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    equivDeviatoricStress (Q * σ * Qᵀ) = equivDeviatoricStress σ := by
  rw [equivDeviatoricStress_def, equivDeviatoricStress_def,
    Elasticity.deviatoricInvariant2_conj_orthogonal hQ σ]

/-- Exact Frobenius-norm identity for a symmetric stress tensor: `‖dev(σ)‖_F = √2 τ`. -/
theorem norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) :
    ‖Elasticity.deviatoric σ‖ = Real.sqrt 2 * equivDeviatoricStress σ := by
  rw [equivDeviatoricStress_def, Elasticity.deviatoricInvariant2_eq_half_frobenius_norm_sq hσ,
    ← Real.sqrt_mul (by norm_num)]
  have hmul : (2 : ℝ) * ((1 / 2 : ℝ) * ‖Elasticity.deviatoric σ‖ ^ 2) =
      ‖Elasticity.deviatoric σ‖ ^ 2 := by ring
  rw [hmul, Real.sqrt_sq (norm_nonneg _)]

/-- Granular inertial number `I = γDot √(d^2 ρs / p)` for `p > 0` (and `0` for `p ≤ 0`). -/
noncomputable def inertialNumber (d ρs p γDot : ℝ) : ℝ :=
  if p ≤ 0 then 0 else γDot * Real.sqrt (d ^ 2 * ρs / p)

theorem inertialNumber_def (d ρs p γDot : ℝ) :
    inertialNumber d ρs p γDot = if p ≤ 0 then 0 else γDot * Real.sqrt (d ^ 2 * ρs / p) := by rfl

@[simp]
theorem inertialNumber_apply (d ρs p γDot : ℝ) :
    inertialNumber d ρs p γDot = if p ≤ 0 then 0 else γDot * Real.sqrt (d ^ 2 * ρs / p) := by rfl

/-- Inertial friction coefficient `μ(I) = μs + (μ2 - μs) / (1 + I0 / I)` for `I > 0` (and `μs`
for `I ≤ 0`). -/
noncomputable def muOfI (μs μ2 I0 I : ℝ) : ℝ :=
  if I ≤ 0 then μs else μs + (μ2 - μs) / (1 + I0 / I)

theorem muOfI_def (μs μ2 I0 I : ℝ) :
    muOfI μs μ2 I0 I = if I ≤ 0 then μs else μs + (μ2 - μs) / (1 + I0 / I) := by rfl

@[simp]
theorem muOfI_apply (μs μ2 I0 I : ℝ) :
    muOfI μs μ2 I0 I = if I ≤ 0 then μs else μs + (μ2 - μs) / (1 + I0 / I) := by rfl

/-- Rational form `μs + (μ2 - μs) * I / (I + I0)` of `muOfI` for positive `I` and `I0`. -/
theorem muOfI_eq_div_add (μs μ2 : ℝ) {I0 I : ℝ} (hI : 0 < I) (hI0 : 0 < I0) :
    muOfI μs μ2 I0 I = μs + (μ2 - μs) * I / (I + I0) := by
  rw [muOfI_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hI)]
  field_simp [hI.ne', (add_pos hI hI0).ne']

/-- For `μs < μ2` and `0 < I, I0`, the `μ(I)` friction coefficient lies strictly in `(μs, μ2)`. -/
theorem muOfI_mem_Ioo {μs μ2 I0 I : ℝ} (hμ : μs < μ2) (hI : 0 < I) (hI0 : 0 < I0) :
    muOfI μs μ2 I0 I ∈ Set.Ioo μs μ2 := by
  rw [muOfI_eq_div_add μs μ2 hI hI0]
  have hpos : 0 < (μ2 - μs) * I / (I + I0) := div_pos (mul_pos (sub_pos.mpr hμ) hI) (by linarith)
  have hlt : (μ2 - μs) * I / (I + I0) < μ2 - μs := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `I ↦ muOfI μs μ2 I0 I` on `(0, ∞)` when `μs < μ2` and `0 < I0`. -/
theorem strictMonoOn_muOfI {μs μ2 I0 : ℝ} (hμ : μs < μ2) (hI0 : 0 < I0) :
    StrictMonoOn (muOfI μs μ2 I0) (Set.Ioi 0) := by
  intro I₁ hI₁ I₂ hI₂ h12
  rw [Set.mem_Ioi] at hI₁ hI₂
  rw [muOfI_eq_div_add μs μ2 hI₁ hI0, muOfI_eq_div_add μs μ2 hI₂ hI0]
  have hsub :
      (μs + (μ2 - μs) * I₂ / (I₂ + I0)) - (μs + (μ2 - μs) * I₁ / (I₁ + I0)) =
        (μ2 - μs) * I0 * (I₂ - I₁) / ((I₁ + I0) * (I₂ + I0)) := by
    field_simp [(add_pos hI₁ hI0).ne', (add_pos hI₂ hI0).ne']; ring
  have hpos : 0 < (μ2 - μs) * I0 * (I₂ - I₁) / ((I₁ + I0) * (I₂ + I0)) :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hμ) hI0) (sub_pos.mpr h12))
      (mul_pos (add_pos hI₁ hI0) (add_pos hI₂ hI0))
  linarith

/-- Karush–Kuhn–Tucker complementarity conditions for the Drucker–Prager / `μ(I)` frictional
yield criterion. -/
def IsYieldKKT (μ p τ γDot : ℝ) : Prop :=
  γDot * (τ - μ * p) = 0 ∧ 0 ≤ γDot ∧ τ ≤ μ * p

theorem isYieldKKT_def (μ p τ γDot : ℝ) :
    IsYieldKKT μ p τ γDot = (γDot * (τ - μ * p) = 0 ∧ 0 ≤ γDot ∧ τ ≤ μ * p) := by rfl

@[simp]
theorem isYieldKKT_iff {μ p τ γDot : ℝ} :
    IsYieldKKT μ p τ γDot ↔ γDot * (τ - μ * p) = 0 ∧ 0 ≤ γDot ∧ τ ≤ μ * p := by rfl

/-- Karush–Kuhn–Tucker complementarity conditions for rigid-plastic granular separation. -/
def IsRigidSeparationKKT (ρ ρc p : ℝ) : Prop :=
  (ρ - ρc) * p = 0 ∧ 0 ≤ p ∧ ρ ≤ ρc

theorem isRigidSeparationKKT_def (ρ ρc p : ℝ) :
    IsRigidSeparationKKT ρ ρc p = ((ρ - ρc) * p = 0 ∧ 0 ≤ p ∧ ρ ≤ ρc) := by rfl

@[simp]
theorem isRigidSeparationKKT_iff {ρ ρc p : ℝ} :
    IsRigidSeparationKKT ρ ρc p ↔ (ρ - ρc) * p = 0 ∧ 0 ≤ p ∧ ρ ≤ ρc := by rfl

/-- Viscoelastic regularization of the granular separation pressure condition. -/
noncomputable def viscoelasticSeparationPressure (K ϑ ρ ρc ρDot : ℝ) : ℝ :=
  if ρ ≤ ρc then 0 else K * ((ρ - ρc) / ρ) + ϑ * (ρDot / ρ)

theorem viscoelasticSeparationPressure_def (K ϑ ρ ρc ρDot : ℝ) :
    viscoelasticSeparationPressure K ϑ ρ ρc ρDot =
      if ρ ≤ ρc then 0 else K * ((ρ - ρc) / ρ) + ϑ * (ρDot / ρ) := by rfl

@[simp]
theorem viscoelasticSeparationPressure_apply (K ϑ ρ ρc ρDot : ℝ) :
    viscoelasticSeparationPressure K ϑ ρ ρc ρDot =
      if ρ ≤ ρc then 0 else K * ((ρ - ρc) / ρ) + ϑ * (ρDot / ρ) := by rfl

/-- Consistency between `totalCauchyStress`, `meanPressure`, continuum mass conservation
`ρDot + ρ * Dve.trace = 0` (under isochoric plastic flow `Dp.trace = 0`), and
`viscoelasticSeparationPressure`. -/
theorem viscoelasticSeparationPressure_eq_meanPressure {K ϑ η ρ ρc ρDot : ℝ}
    {σe Dve : Matrix (Fin 3) (Fin 3) ℝ} (hρc : 0 ≤ ρc)
    (hmass : ρDot + ρ * Dve.trace = 0)
    (hpe : ρc < ρ → meanPressure σe = K * ((ρ - ρc) / ρ)) :
    meanPressure (totalCauchyStress ρ ρc σe (viscousStress ϑ η Dve)) =
      viscoelasticSeparationPressure K ϑ ρ ρc ρDot := by
  rw [totalCauchyStress_def, viscoelasticSeparationPressure_def]
  split_ifs with hsep
  · rw [meanPressure_def, Elasticity.tensorInvariant1_def, trace_zero, mul_zero]
  · have hgt : ρc < ρ := not_le.mp hsep
    have hρpos : 0 < ρ := lt_of_le_of_lt hρc hgt
    have htr_dve : Dve.trace = -(ρDot / ρ) := by
      field_simp [hρpos.ne']
      linarith
    rw [meanPressure_def, Elasticity.tensorInvariant1_def, trace_add, trace_viscousStress]
    have hpe' := hpe hgt
    rw [meanPressure_def, Elasticity.tensorInvariant1_def] at hpe'
    calc -(1 / 3 : ℝ) * (σe.trace + 3 * ϑ * Dve.trace)
        = -(1 / 3 : ℝ) * σe.trace - ϑ * Dve.trace := by ring
      _ = K * ((ρ - ρc) / ρ) + ϑ * (ρDot / ρ) := by rw [hpe', htr_dve]; ring

/-- Isochoric plastic flow rule `Dp = (γDot / (2 τ)) dev(σ)` (taking value `0` when `τ = 0`). -/
noncomputable def plasticFlowRateTensor (σ : Matrix (Fin 3) (Fin 3) ℝ) (γDot : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let τ := equivDeviatoricStress σ
  if τ = 0 then 0 else (γDot / (2 * τ)) • Elasticity.deviatoric σ

theorem plasticFlowRateTensor_def (σ : Matrix (Fin 3) (Fin 3) ℝ) (γDot : ℝ) :
    plasticFlowRateTensor σ γDot =
      let τ := equivDeviatoricStress σ
      if τ = 0 then 0 else (γDot / (2 * τ)) • Elasticity.deviatoric σ := by rfl

@[simp]
theorem plasticFlowRateTensor_apply (σ : Matrix (Fin 3) (Fin 3) ℝ) (γDot : ℝ) (i j : Fin 3) :
    plasticFlowRateTensor σ γDot i j =
      if Real.sqrt (Elasticity.deviatoricInvariant2 σ) = 0 then 0
      else (γDot / (2 * Real.sqrt (Elasticity.deviatoricInvariant2 σ))) *
        (σ i j - (3 : ℝ)⁻¹ * σ.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  rw [plasticFlowRateTensor_def]
  dsimp only
  simp only [equivDeviatoricStress_apply]
  split_ifs <;> simp

/-- The plastic flow rate tensor is trace-free (isochoric plastic flow). -/
theorem trace_plasticFlowRateTensor_eq_zero (σ : Matrix (Fin 3) (Fin 3) ℝ) (γDot : ℝ) :
    (plasticFlowRateTensor σ γDot).trace = 0 := by
  rw [plasticFlowRateTensor_def]; dsimp only
  split_ifs
  · exact trace_zero (Fin 3) ℝ
  · rw [trace_smul, Elasticity.trace_deviatoric, smul_zero]

/-- The plastic flow rate tensor is symmetric whenever the Cauchy stress `σ` is symmetric. -/
theorem isSymm_plasticFlowRateTensor {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) (γDot : ℝ) :
    (plasticFlowRateTensor σ γDot).IsSymm := by
  rw [plasticFlowRateTensor_def]; dsimp only
  split_ifs
  · exact Matrix.isSymm_zero
  · exact (Elasticity.isSymm_deviatoric hσ).smul _

/-- Since `plasticFlowRateTensor` is trace-free, it equals its own deviatoric part. -/
theorem deviatoric_plasticFlowRateTensor (σ : Matrix (Fin 3) (Fin 3) ℝ) (γDot : ℝ) :
    Elasticity.deviatoric (plasticFlowRateTensor σ γDot) = plasticFlowRateTensor σ γDot :=
  Elasticity.deviatoric_eq_self_iff.mpr (trace_plasticFlowRateTensor_eq_zero σ γDot)

/-- Consistency of the equivalent plastic shear rate:
`√2 ‖dev(Dp)‖_F = γDot` for symmetric `σ` with `τ > 0` and `γDot ≥ 0`. -/
theorem equivShearRate_plasticFlowRateTensor {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm)
    {γDot : ℝ} (hγ : 0 ≤ γDot) (hτ : 0 < equivDeviatoricStress σ) :
    Real.sqrt 2 * ‖Elasticity.deviatoric (plasticFlowRateTensor σ γDot)‖ = γDot := by
  rw [deviatoric_plasticFlowRateTensor, plasticFlowRateTensor_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ.ne', norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hγ (by positivity)),
    norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress hσ]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sqrt 2 * (γDot / (2 * equivDeviatoricStress σ) *
        (Real.sqrt 2 * equivDeviatoricStress σ))
      = (Real.sqrt 2 * Real.sqrt 2) / 2 *
          (equivDeviatoricStress σ / equivDeviatoricStress σ) * γDot := by ring
    _ = 2 / 2 * 1 * γDot := by rw [hsq, div_self hτ.ne']
    _ = γDot := by ring

/-- Exact plastic dissipation pairing identity:
`⟪σ, plasticFlowRateTensor σ γDot⟫_ℝ = equivDeviatoricStress σ * γDot` for symmetric `σ`. -/
theorem frobenius_inner_stress_plasticFlowRateTensor {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) (γDot : ℝ) :
    ⟪σ, plasticFlowRateTensor σ γDot⟫_ℝ = equivDeviatoricStress σ * γDot := by
  rw [plasticFlowRateTensor_def]; dsimp only
  by_cases hτ : equivDeviatoricStress σ = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ h, inner_zero_right, hτ, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ, real_inner_comm, frobenius_inner_smul_left,
      RCLike.conj_to_real, real_inner_comm, Elasticity.frobenius_inner_deviatoric_right,
      real_inner_self_eq_norm_sq, norm_deviatoric_eq_sqrt_two_mul_equivDeviatoricStress hσ,
      mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hτ]

/-- Intended-domain non-vacuity check on a realistic glass-bead viscoelastic–viscoplastic state:
simultaneously exhibits positive moduli `0 < G < K`, positive Rayleigh viscosities `0 < η < ϑ`,
strictly positive viscous dissipation on a symmetric strain rate, and an explicit `3 × 3`
symmetric compressive-shear stress matrix satisfying `τ = μ(I) p`, `IsYieldKKT`, and positive
plastic dissipation `⟪σ, Dp⟫_ℝ = τ γDot > 0`. -/
theorem constitutive_glassBead_nonvacuous :
    ∃ (E ν K G ϑ η d ρs μs μ2 I0 γDot : ℝ) (σ Dve : Matrix (Fin 3) (Fin 3) ℝ),
      K = Elasticity.bulkModulus E ν ∧ G = E / (2 * (1 + ν)) ∧
      0 < K ∧ 0 < G ∧ G < K ∧
      η = rayleighShearViscosity K G ϑ ∧ 0 < ϑ ∧ 0 < η ∧ η < ϑ ∧
      Dve.IsSymm ∧ 0 < ⟪viscousStress ϑ η Dve, Dve⟫_ℝ ∧
      σ.IsSymm ∧ 0 < meanPressure σ ∧ 0 < equivDeviatoricStress σ ∧ 0 < γDot ∧
      μs < muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure σ) γDot) ∧
      muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure σ) γDot) < μ2 ∧
      IsYieldKKT (muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure σ) γDot))
        (meanPressure σ) (equivDeviatoricStress σ) γDot ∧
      Real.sqrt 2 * ‖Elasticity.deviatoric (plasticFlowRateTensor σ γDot)‖ = γDot ∧
      0 < ⟪σ, plasticFlowRateTensor σ γDot⟫_ℝ ∧
      ⟪σ, plasticFlowRateTensor σ γDot⟫_ℝ = equivDeviatoricStress σ * γDot := by
  let E : ℝ := 20; let ν : ℝ := 3 / 10
  let K : ℝ := Elasticity.bulkModulus E ν; let G : ℝ := E / (2 * (1 + ν))
  let ϑ : ℝ := 1; let η : ℝ := rayleighShearViscosity K G ϑ
  let d : ℝ := 1 / 1000; let ρs : ℝ := 2500
  let μs : ℝ := 38 / 100; let μ2 : ℝ := 65 / 100; let I0 : ℝ := 3 / 10
  let γDot : ℝ := 60; let s : ℝ := 103 / 2
  let σ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-100, s, 0], ![s, -100, 0], ![0, 0, -100]]
  let Dve : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  have hK : K = 50 / 3 := by dsimp [K, E, ν]; rw [Elasticity.bulkModulus_def]; norm_num
  have hG : G = 100 / 13 := by dsimp [G, E, ν]; norm_num
  have hKpos : 0 < K := by rw [hK]; norm_num
  have hGpos : 0 < G := by rw [hG]; norm_num
  have hGK : G < K :=
    shearModulus_lt_bulkModulus_of_poisson (by norm_num) (by norm_num) (by norm_num)
  have hη_pos : 0 < η := by
    dsimp [η]; rw [rayleighShearViscosity_def]; exact mul_pos (div_pos hGpos hKpos) (by norm_num)
  have hη_lt : η < ϑ := by
    dsimp [η, ϑ]; rw [rayleighShearViscosity_def, mul_one, div_lt_one hKpos]; exact hGK
  have hDve_symm : Dve.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Dve]
  have hDve_diss : 0 < ⟪viscousStress ϑ η Dve, Dve⟫_ℝ := by
    rw [frobenius_inner_viscousStress_self ϑ η Dve]
    have htr : Dve.trace = 1 := by simp [Dve, Matrix.trace, Fin.sum_univ_three]
    have hnn : 0 ≤ 2 * η * ‖Elasticity.deviatoric Dve‖ ^ 2 := by positivity
    have h1 : 0 < ϑ * Dve.trace ^ 2 := by rw [htr]; dsimp [ϑ]; norm_num
    linarith
  have hσ_symm : σ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
  have hp : meanPressure σ = 100 := by
    rw [meanPressure_def, Elasticity.tensorInvariant1_def]
    have htr : σ.trace = -300 := by simp [σ, Matrix.trace, Fin.sum_univ_three]; norm_num
    rw [htr]; norm_num
  have hJ2 : Elasticity.deviatoricInvariant2 σ = s ^ 2 := by
    rw [Elasticity.deviatoricInvariant2_def]
    have hdev : Elasticity.deviatoric σ = Matrix.of ![![0, s, 0], ![s, 0, 0], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Elasticity.deviatoric_apply, σ, Matrix.trace, Fin.sum_univ_three] <;> norm_num
    rw [hdev]; simp [Matrix.trace, Fin.sum_univ_three, s]; norm_num
  have hτ : equivDeviatoricStress σ = s := by
    rw [equivDeviatoricStress_def, hJ2, Real.sqrt_sq (by dsimp [s]; norm_num)]
  have hτpos : 0 < equivDeviatoricStress σ := by rw [hτ]; dsimp [s]; norm_num
  have hI : inertialNumber d ρs (meanPressure σ) γDot = 3 / 10 := by
    rw [hp, inertialNumber_def, ite_eq_right_iff.mpr (by norm_num)]
    have hrad : d ^ 2 * ρs / 100 = (1 / 200 : ℝ) ^ 2 := by dsimp [d, ρs]; norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]; dsimp [γDot]; norm_num
  have hμ : muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure σ) γDot) = 103 / 200 := by
    rw [hI, muOfI_eq_div_add μs μ2 (by norm_num) (by dsimp [I0]; norm_num)]
    dsimp [μs, μ2, I0]; norm_num
  have hKKT :
      IsYieldKKT (muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure σ) γDot))
        (meanPressure σ) (equivDeviatoricStress σ) γDot := by
    rw [isYieldKKT_def, hμ, hp, hτ]; dsimp [s, γDot]; norm_num
  have hflow_rate :
      Real.sqrt 2 * ‖Elasticity.deviatoric (plasticFlowRateTensor σ γDot)‖ = γDot :=
    equivShearRate_plasticFlowRateTensor hσ_symm (by dsimp [γDot]; norm_num) hτpos
  have hflow_pair : ⟪σ, plasticFlowRateTensor σ γDot⟫_ℝ = equivDeviatoricStress σ * γDot :=
    frobenius_inner_stress_plasticFlowRateTensor hσ_symm γDot
  have hflow_pos : 0 < ⟪σ, plasticFlowRateTensor σ γDot⟫_ℝ := by
    rw [hflow_pair]; exact mul_pos hτpos (by dsimp [γDot]; norm_num)
  exact ⟨E, ν, K, G, ϑ, η, d, ρs, μs, μ2, I0, γDot, σ, Dve,
    rfl, rfl, hKpos, hGpos, hGK, rfl, by norm_num, hη_pos, hη_lt,
    hDve_symm, hDve_diss, hσ_symm, by rw [hp]; norm_num, hτpos, by dsimp [γDot]; norm_num,
    by rw [hμ]; dsimp [μs]; norm_num, by rw [hμ]; dsimp [μ2]; norm_num,
    hKKT, hflow_rate, hflow_pos, hflow_pair⟩

end Papers.arxiv_2604_21448
