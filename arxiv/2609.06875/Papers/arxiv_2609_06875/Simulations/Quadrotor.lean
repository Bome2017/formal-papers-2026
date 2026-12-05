module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import Papers.arxiv_2609_06875.Setting

/-!
# Planar Quadrotor Benchmark and Mass Identification Margin

This module formalizes Section IV-B (Example 2: Planar Quadrotor,
Eq. `\label{eq:quadrotor_dynamics}`) of Sutavani and Vaidya,
*"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"* (`arXiv:2609.06875v1`,
`arxiv_final.tex`), using the shared `QuadrotorState`,
`QuadrotorParams`, and `QuadrotorInput` carriers from `Papers.arxiv_2609_06875.Defs`:

* Continuous-time planar quadrotor dynamics `quadrotorVectorField`, component formulas, strict
  mass injectivity of both horizontal acceleration $\ddot p_y$ and vertical acceleration
  $\ddot p_z$ under nonzero net force, and mass-independence of rotational acceleration
  $\ddot\phi = u_2 / J$.
* The three vertical-motion observable dictionaries `quadrotorObsLin`
  ($\psi_{\mathrm{lin}}(x) = [p_z, \dot p_z]^\top$), `quadrotorObsElem`
  ($\psi_{\mathrm{elem}}(x) = [p_z, \dot p_z, p_z^2, \dot p_z^2]^\top$), and `quadrotorObsFull`
  ($\psi_{\mathrm{full}}(x) = [p_z, \dot p_z, p_z^2, p_z \dot p_z, \dot p_z^2]^\top$), together
  with their isometric coordinate embeddings (`quadrotorLinToElem`, `quadrotorElemToFull`),
  orthogonal adjoint projections (`quadrotorElemProjLin`, `quadrotorFullProjElem`), and norm
  monotonicity (`norm_quadrotorObs_mono`).
* The 5-mass reference bank `quadrotorReferenceMassBank` ($\{0.6, 0.8, 1.0, 1.2, 1.4\}$ kg) and
  3-mass interior query bank `quadrotorQueryMassBank` ($\{0.8, 1.0, 1.2\}$ kg).
* The nearest-bank chordal distance margin $\mu = d_{\mathrm{true}} - d_{\mathrm{wrong}}$
  (`queryRefChordalDist`, `trueMassDist`, `wrongMassDist`, `identificationMargin`), its exact
  negative-margin characterization (`identificationMargin_lt_zero_iff`), and exact-match
  separation (`identificationMargin_exact_match_lt_zero`).

All declarations live in `namespace Papers.arxiv_2609_06875` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_06875

/-! ### 1. Planar Quadrotor Dynamics -/

section QuadrotorDynamics

/-- Continuous-time planar quadrotor dynamics vector field
$\dot x = [ \dot p_y, \dot p_z, \dot\phi, (-u_1 \sin\phi + \eta_y)/m,
(u_1 \cos\phi + \eta_z)/m - g, u_2 / J ]^\top$
(Eq. `\label{eq:quadrotor_dynamics}`). -/
noncomputable def quadrotorVectorField (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) : QuadrotorState :=
  WithLp.toLp 2 ![x.vy, x.vz, x.omega, (-u.u1 * Real.sin x.phi + u.etaY) / p.mass,
    (u.u1 * Real.cos x.phi + u.etaZ) / p.mass - p.gravity, u.u2 / p.inertia]

/-- Unfolding lemma for `quadrotorVectorField`. -/
theorem quadrotorVectorField_def (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) :
    quadrotorVectorField p u x =
      WithLp.toLp 2 ![x.vy, x.vz, x.omega, (-u.u1 * Real.sin x.phi + u.etaY) / p.mass,
        (u.u1 * Real.cos x.phi + u.etaZ) / p.mass - p.gravity, u.u2 / p.inertia] :=
  (rfl)

/-- Lateral position derivative component $\dot p_y$. -/
@[simp, grind =]
theorem quadrotorVectorField_py (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) :
    quadrotorVectorField p u x 0 = x.vy :=
  (rfl)

/-- Vertical position derivative component $\dot p_z$. -/
@[simp, grind =]
theorem quadrotorVectorField_pz (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) :
    quadrotorVectorField p u x 1 = x.vz :=
  (rfl)

/-- Roll angle derivative component $\dot\phi$. -/
@[simp, grind =]
theorem quadrotorVectorField_phi (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) :
    quadrotorVectorField p u x 2 = x.omega :=
  (rfl)

/-- Lateral acceleration component $\ddot p_y = (-u_1 \sin\phi + \eta_y) / m$
(Eq. `\label{eq:quadrotor_dynamics}`). -/
@[simp, grind =]
theorem quadrotorVectorField_ddy (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) :
    quadrotorVectorField p u x 3 = (-u.u1 * Real.sin x.phi + u.etaY) / p.mass :=
  (rfl)

/-- Vertical acceleration component $\ddot p_z = (u_1 \cos\phi + \eta_z) / m - g$
(Eq. `\label{eq:quadrotor_dynamics}`). -/
@[simp, grind =]
theorem quadrotorVectorField_ddz (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) :
    quadrotorVectorField p u x 4 = (u.u1 * Real.cos x.phi + u.etaZ) / p.mass - p.gravity :=
  (rfl)

/-- Angular acceleration component $\ddot\phi = u_2 / J$
(Eq. `\label{eq:quadrotor_dynamics}`). -/
@[simp, grind =]
theorem quadrotorVectorField_ddphi (p : QuadrotorParams) (u : QuadrotorInput)
    (x : QuadrotorState) :
    quadrotorVectorField p u x 5 = u.u2 / p.inertia :=
  (rfl)

/-- Sensitivity of lateral acceleration to mass $m$: for positive masses `m₁, m₂ > 0` and
nonzero net lateral force `-u.u1 * Real.sin x.phi + u.etaY ≠ 0`, lateral accelerations match
if and only if the masses coincide. -/
theorem quadrotorVectorField_ddy_injective_of_mass {m₁ m₂ J g : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (u : QuadrotorInput) (x : QuadrotorState)
    (hforce : -u.u1 * Real.sin x.phi + u.etaY ≠ 0) :
    quadrotorVectorField ⟨m₁, J, g⟩ u x 3 = quadrotorVectorField ⟨m₂, J, g⟩ u x 3 ↔
      m₁ = m₂ := by
  rw [quadrotorVectorField_ddy, quadrotorVectorField_ddy]
  constructor
  · intro heq
    have hmul : (-u.u1 * Real.sin x.phi + u.etaY) * m₂ =
        (-u.u1 * Real.sin x.phi + u.etaY) * m₁ :=
      (div_eq_div_iff hm₁.ne' hm₂.ne').mp heq
    exact (mul_left_cancel₀ hforce hmul).symm
  · intro heq
    subst heq
    rfl

/-- Sensitivity of vertical acceleration to mass $m$: for positive masses `m₁, m₂ > 0` and
nonzero net vertical force `u.u1 * Real.cos x.phi + u.etaZ ≠ 0`, vertical accelerations match
if and only if the masses coincide. -/
theorem quadrotorVectorField_ddz_injective_of_mass {m₁ m₂ J g : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (u : QuadrotorInput) (x : QuadrotorState)
    (hforce : u.u1 * Real.cos x.phi + u.etaZ ≠ 0) :
    quadrotorVectorField ⟨m₁, J, g⟩ u x 4 = quadrotorVectorField ⟨m₂, J, g⟩ u x 4 ↔
      m₁ = m₂ := by
  rw [quadrotorVectorField_ddz, quadrotorVectorField_ddz]
  constructor
  · intro heq
    have hdiv : (u.u1 * Real.cos x.phi + u.etaZ) / m₁ =
        (u.u1 * Real.cos x.phi + u.etaZ) / m₂ :=
      sub_left_injective heq
    have hmul : (u.u1 * Real.cos x.phi + u.etaZ) * m₂ =
        (u.u1 * Real.cos x.phi + u.etaZ) * m₁ :=
      (div_eq_div_iff hm₁.ne' hm₂.ne').mp hdiv
    exact (mul_left_cancel₀ hforce hmul).symm
  · intro heq
    subst heq
    rfl

/-- Rotational acceleration $\ddot\phi = u_2 / J$ is independent of vehicle mass $m$. -/
theorem quadrotorVectorField_ddphi_independent_of_mass (m₁ m₂ J g : ℝ)
    (u : QuadrotorInput) (x : QuadrotorState) :
    quadrotorVectorField ⟨m₁, J, g⟩ u x 5 = quadrotorVectorField ⟨m₂, J, g⟩ u x 5 :=
  (rfl)

end QuadrotorDynamics

/-! ### 2. Vertical-Motion Observable Dictionaries and Isometric Hierarchy -/

section ObservableDictionaries

/-- Linear vertical-motion observable dictionary $\psi_{\mathrm{lin}}(x) = [p_z, \dot p_z]^\top$
(Section IV-B, Example 2). -/
def quadrotorObsLin (x : QuadrotorState) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.pz, x.vz]

/-- Unfolding lemma for `quadrotorObsLin`. -/
theorem quadrotorObsLin_def (x : QuadrotorState) :
    quadrotorObsLin x = WithLp.toLp 2 ![x.pz, x.vz] :=
  (rfl)

/-- Zeroth coordinate of `quadrotorObsLin` is altitude $p_z$. -/
@[simp, grind =]
theorem quadrotorObsLin_zero (x : QuadrotorState) : quadrotorObsLin x 0 = x.pz :=
  (rfl)

/-- First coordinate of `quadrotorObsLin` is vertical velocity $\dot p_z$. -/
@[simp, grind =]
theorem quadrotorObsLin_one (x : QuadrotorState) : quadrotorObsLin x 1 = x.vz :=
  (rfl)

/-- Quadratic elementwise vertical-motion observable dictionary
$\psi_{\mathrm{elem}}(x) = [p_z, \dot p_z, p_z^2, \dot p_z^2]^\top$
(Section IV-B, Example 2). -/
def quadrotorObsElem (x : QuadrotorState) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x.pz, x.vz, x.pz ^ 2, x.vz ^ 2]

/-- Unfolding lemma for `quadrotorObsElem`. -/
theorem quadrotorObsElem_def (x : QuadrotorState) :
    quadrotorObsElem x = WithLp.toLp 2 ![x.pz, x.vz, x.pz ^ 2, x.vz ^ 2] :=
  (rfl)

/-- Zeroth coordinate of `quadrotorObsElem` is altitude $p_z$. -/
@[simp, grind =]
theorem quadrotorObsElem_zero (x : QuadrotorState) : quadrotorObsElem x 0 = x.pz :=
  (rfl)

/-- First coordinate of `quadrotorObsElem` is vertical velocity $\dot p_z$. -/
@[simp, grind =]
theorem quadrotorObsElem_one (x : QuadrotorState) : quadrotorObsElem x 1 = x.vz :=
  (rfl)

/-- Second coordinate of `quadrotorObsElem` is $p_z^2$. -/
@[simp, grind =]
theorem quadrotorObsElem_two (x : QuadrotorState) : quadrotorObsElem x 2 = x.pz ^ 2 :=
  (rfl)

/-- Third coordinate of `quadrotorObsElem` is $\dot p_z^2$. -/
@[simp, grind =]
theorem quadrotorObsElem_three (x : QuadrotorState) : quadrotorObsElem x 3 = x.vz ^ 2 :=
  (rfl)

/-- Full degree-2 polynomial vertical-motion observable dictionary
$\psi_{\mathrm{full}}(x) = [p_z, \dot p_z, p_z^2, p_z \dot p_z, \dot p_z^2]^\top$
(Section IV-B, Example 2). -/
def quadrotorObsFull (x : QuadrotorState) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![x.pz, x.vz, x.pz ^ 2, x.pz * x.vz, x.vz ^ 2]

/-- Unfolding lemma for `quadrotorObsFull`. -/
theorem quadrotorObsFull_def (x : QuadrotorState) :
    quadrotorObsFull x = WithLp.toLp 2 ![x.pz, x.vz, x.pz ^ 2, x.pz * x.vz, x.vz ^ 2] :=
  (rfl)

/-- Zeroth coordinate of `quadrotorObsFull` is altitude $p_z$. -/
@[simp, grind =]
theorem quadrotorObsFull_zero (x : QuadrotorState) : quadrotorObsFull x 0 = x.pz :=
  (rfl)

/-- First coordinate of `quadrotorObsFull` is vertical velocity $\dot p_z$. -/
@[simp, grind =]
theorem quadrotorObsFull_one (x : QuadrotorState) : quadrotorObsFull x 1 = x.vz :=
  (rfl)

/-- Second coordinate of `quadrotorObsFull` is $p_z^2$. -/
@[simp, grind =]
theorem quadrotorObsFull_two (x : QuadrotorState) : quadrotorObsFull x 2 = x.pz ^ 2 :=
  (rfl)

/-- Third coordinate of `quadrotorObsFull` is the cross-term $p_z \dot p_z$. -/
@[simp, grind =]
theorem quadrotorObsFull_three (x : QuadrotorState) : quadrotorObsFull x 3 = x.pz * x.vz :=
  (rfl)

/-- Fourth coordinate of `quadrotorObsFull` is $\dot p_z^2$. -/
@[simp, grind =]
theorem quadrotorObsFull_four (x : QuadrotorState) : quadrotorObsFull x 4 = x.vz ^ 2 :=
  (rfl)

/-- Isometric coordinate embedding of `EuclideanSpace ℝ (Fin 2)` into the first two coordinates
of `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def quadrotorLinToElem :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 ![v 0, v 1, 0, 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp

/-- Coordinate evaluation of `quadrotorLinToElem`. -/
@[simp, grind =]
theorem quadrotorLinToElem_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    quadrotorLinToElem v i = ![v 0, v 1, 0, 0] i :=
  (rfl)

/-- First-2-coordinate orthogonal projection from `EuclideanSpace ℝ (Fin 4)` to
`EuclideanSpace ℝ (Fin 2)`. -/
def quadrotorElemProjLin :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Zeroth coordinate of `quadrotorElemProjLin`. -/
@[simp, grind =]
theorem quadrotorElemProjLin_apply_zero (v : EuclideanSpace ℝ (Fin 4)) :
    quadrotorElemProjLin v 0 = v 0 :=
  (rfl)

/-- First coordinate of `quadrotorElemProjLin`. -/
@[simp, grind =]
theorem quadrotorElemProjLin_apply_one (v : EuclideanSpace ℝ (Fin 4)) :
    quadrotorElemProjLin v 1 = v 1 :=
  (rfl)

/-- `quadrotorObsLin` is the first-2-coordinate projection of `quadrotorObsElem`. -/
theorem quadrotorElemProjLin_quadrotorObsElem (x : QuadrotorState) :
    quadrotorElemProjLin (quadrotorObsElem x) = quadrotorObsLin x := by
  ext i
  fin_cases i <;> simp

/-- `quadrotorElemProjLin` is left inverse to `quadrotorLinToElem`. -/
theorem quadrotorElemProjLin_comp_quadrotorLinToElem :
    quadrotorElemProjLin.comp quadrotorLinToElem.toLinearMap = LinearMap.id := by
  ext v i
  fin_cases i <;> simp

/-- `quadrotorElemProjLin` is the Hilbert-space adjoint of `quadrotorLinToElem`. -/
theorem adjoint_quadrotorLinToElem :
    LinearMap.adjoint quadrotorLinToElem.toLinearMap = quadrotorElemProjLin := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

/-- The projection `quadrotorElemProjLin` is nonexpansive, so
`‖quadrotorObsLin x‖ ≤ ‖quadrotorObsElem x‖`. -/
theorem norm_quadrotorElemProjLin_le (v : EuclideanSpace ℝ (Fin 4)) :
    ‖quadrotorElemProjLin v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [quadrotorElemProjLin_apply_zero, quadrotorElemProjLin_apply_one, Real.norm_eq_abs,
    sq_abs]
  linarith [sq_nonneg (v 2), sq_nonneg (v 3)]

/-- Isometric coordinate embedding of `EuclideanSpace ℝ (Fin 4)` into `EuclideanSpace ℝ (Fin 5)`
omitting the cross-term coordinate index `3`. -/
noncomputable def quadrotorElemToFull :
    EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun v := WithLp.toLp 2 ![v 0, v 1, v 2, 0, v 3]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, Fin.sum_univ_four]
    simp

/-- Coordinate evaluation of `quadrotorElemToFull`. -/
@[simp, grind =]
theorem quadrotorElemToFull_apply (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 5) :
    quadrotorElemToFull v i = ![v 0, v 1, v 2, 0, v 3] i :=
  (rfl)

/-- The 4-coordinate projection from `EuclideanSpace ℝ (Fin 5)` to `EuclideanSpace ℝ (Fin 4)`
omitting coordinate index `3` (corresponding to the cross-term $p_z \dot p_z$). -/
def quadrotorFullProjElem :
    EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 ![v 0, v 1, v 2, v 4]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Zeroth coordinate of `quadrotorFullProjElem`. -/
@[simp, grind =]
theorem quadrotorFullProjElem_apply_zero (v : EuclideanSpace ℝ (Fin 5)) :
    quadrotorFullProjElem v 0 = v 0 :=
  (rfl)

/-- First coordinate of `quadrotorFullProjElem`. -/
@[simp, grind =]
theorem quadrotorFullProjElem_apply_one (v : EuclideanSpace ℝ (Fin 5)) :
    quadrotorFullProjElem v 1 = v 1 :=
  (rfl)

/-- Second coordinate of `quadrotorFullProjElem`. -/
@[simp, grind =]
theorem quadrotorFullProjElem_apply_two (v : EuclideanSpace ℝ (Fin 5)) :
    quadrotorFullProjElem v 2 = v 2 :=
  (rfl)

/-- Third coordinate of `quadrotorFullProjElem` (selects index `4` of the input). -/
@[simp, grind =]
theorem quadrotorFullProjElem_apply_three (v : EuclideanSpace ℝ (Fin 5)) :
    quadrotorFullProjElem v 3 = v 4 :=
  (rfl)

/-- `quadrotorObsElem` is the 4-coordinate projection of `quadrotorObsFull` omitting the cross-term
$p_z \dot p_z$. -/
theorem quadrotorFullProjElem_quadrotorObsFull (x : QuadrotorState) :
    quadrotorFullProjElem (quadrotorObsFull x) = quadrotorObsElem x := by
  ext i
  fin_cases i <;> simp

/-- `quadrotorFullProjElem` is left inverse to `quadrotorElemToFull`. -/
theorem quadrotorFullProjElem_comp_quadrotorElemToFull :
    quadrotorFullProjElem.comp quadrotorElemToFull.toLinearMap = LinearMap.id := by
  ext v i
  fin_cases i <;> simp

/-- `quadrotorFullProjElem` is the Hilbert-space adjoint of `quadrotorElemToFull`. -/
theorem adjoint_quadrotorElemToFull :
    LinearMap.adjoint quadrotorElemToFull.toLinearMap = quadrotorFullProjElem := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_five, Fin.sum_univ_four]

/-- The orthogonal complement of `quadrotorElemToFull (quadrotorObsElem x)` inside
`quadrotorObsFull x` is solely the cross-term $p_z \dot p_z$ at coordinate `3`. -/
theorem quadrotorObsFull_sub_quadrotorElemToFull (x : QuadrotorState) :
    quadrotorObsFull x - quadrotorElemToFull (quadrotorObsElem x) =
      EuclideanSpace.single 3 (x.pz * x.vz) := by
  ext i
  fin_cases i <;> simp

/-- The projection `quadrotorFullProjElem` is nonexpansive, so
`‖quadrotorObsElem x‖ ≤ ‖quadrotorObsFull x‖`. -/
theorem norm_quadrotorFullProjElem_le (v : EuclideanSpace ℝ (Fin 5)) :
    ‖quadrotorFullProjElem v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_five]
  simp only [quadrotorFullProjElem_apply_zero, quadrotorFullProjElem_apply_one,
    quadrotorFullProjElem_apply_two, quadrotorFullProjElem_apply_three, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (v 3)]

/-- Norm monotonicity across the three quadrotor observable dictionaries:
`‖quadrotorObsLin x‖ ≤ ‖quadrotorObsElem x‖` and `‖quadrotorObsElem x‖ ≤ ‖quadrotorObsFull x‖`.
-/
theorem norm_quadrotorObs_mono (x : QuadrotorState) :
    ‖quadrotorObsLin x‖ ≤ ‖quadrotorObsElem x‖ ∧
      ‖quadrotorObsElem x‖ ≤ ‖quadrotorObsFull x‖ :=
  ⟨quadrotorElemProjLin_quadrotorObsElem x ▸ norm_quadrotorElemProjLin_le _,
   quadrotorFullProjElem_quadrotorObsFull x ▸ norm_quadrotorFullProjElem_le _⟩

end ObservableDictionaries

/-! ### 3. Reference and Query Mass Banks -/

section MassBanks

/-- Reference mass bank $\{0.6, 0.8, 1.0, 1.2, 1.4\}$ kg of Example 2 (Section IV-B). -/
noncomputable def quadrotorReferenceMassBank : Finset ℝ :=
  {0.6, 0.8, 1.0, 1.2, 1.4}

/-- Unfolding lemma for `quadrotorReferenceMassBank`. -/
theorem quadrotorReferenceMassBank_def :
    quadrotorReferenceMassBank = ({0.6, 0.8, 1.0, 1.2, 1.4} : Finset ℝ) :=
  (rfl)

/-- Interior query mass bank $\{0.8, 1.0, 1.2\}$ kg of Example 2 (Section IV-B). -/
noncomputable def quadrotorQueryMassBank : Finset ℝ :=
  {0.8, 1.0, 1.2}

/-- Unfolding lemma for `quadrotorQueryMassBank`. -/
theorem quadrotorQueryMassBank_def :
    quadrotorQueryMassBank = ({0.8, 1.0, 1.2} : Finset ℝ) :=
  (rfl)

/-- Every interior query mass belongs to the 5-mass reference bank. -/
theorem quadrotorQueryMassBank_subset_referenceMassBank :
    quadrotorQueryMassBank ⊆ quadrotorReferenceMassBank := by
  intro m hm
  simp only [quadrotorQueryMassBank_def, quadrotorReferenceMassBank_def,
    Finset.mem_insert, Finset.mem_singleton] at hm ⊢
  tauto

/-- The reference mass bank has cardinality `5`. -/
theorem card_quadrotorReferenceMassBank :
    quadrotorReferenceMassBank.card = 5 := by
  rw [quadrotorReferenceMassBank_def]
  rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  simp

/-- The query mass bank has cardinality `3`. -/
theorem card_quadrotorQueryMassBank :
    quadrotorQueryMassBank.card = 3 := by
  rw [quadrotorQueryMassBank_def]
  rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  simp

/-- Removing any candidate mass `m_q` from `quadrotorReferenceMassBank` leaves a nonempty set of
competing reference masses. -/
theorem quadrotorReferenceMassBank_erase_nonempty (m_q : ℝ) :
    (quadrotorReferenceMassBank.erase m_q).Nonempty := by
  rw [← Finset.card_pos]
  have hle := Finset.pred_card_le_card_erase (s := quadrotorReferenceMassBank) (a := m_q)
  rw [card_quadrotorReferenceMassBank] at hle
  omega

/-- Every mass in `quadrotorReferenceMassBank` is strictly positive. -/
theorem quadrotorReferenceMassBank_pos {m : ℝ} (hm : m ∈ quadrotorReferenceMassBank) :
    0 < m := by
  simp only [quadrotorReferenceMassBank_def, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Every mass in `quadrotorQueryMassBank` is strictly positive. -/
theorem quadrotorQueryMassBank_pos {m : ℝ} (hm : m ∈ quadrotorQueryMassBank) :
    0 < m :=
  quadrotorReferenceMassBank_pos (quadrotorQueryMassBank_subset_referenceMassBank hm)

end MassBanks

/-! ### 4. Nearest-Bank Mass Identification Margin -/

section MassIdentificationMargin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Query-to-reference chordal distance
$d(m_q, m) := d_{\mathrm{ch}}(\mathcal{B}_{L,r}^{\mathrm{q}}(m_q),
\mathcal{B}_{L,r}^{\mathrm{ref}}(m))$ (Section IV-B, Example 2). -/
noncomputable def queryRefChordalDist (B_q B_ref : ℝ → Submodule ℝ F) (m_q m : ℝ) : ℝ :=
  chordalDistance (B_q m_q) (B_ref m)

/-- Unfolding lemma for `queryRefChordalDist`. -/
theorem queryRefChordalDist_def (B_q B_ref : ℝ → Submodule ℝ F) (m_q m : ℝ) :
    queryRefChordalDist B_q B_ref m_q m = chordalDistance (B_q m_q) (B_ref m) :=
  (rfl)

/-- Nonnegativity of `queryRefChordalDist`. -/
theorem queryRefChordalDist_nonneg (B_q B_ref : ℝ → Submodule ℝ F) (m_q m : ℝ) :
    0 ≤ queryRefChordalDist B_q B_ref m_q m :=
  chordalDistance_nonneg _ _

/-- Specialization of `queryRefChordalDist` to dominant rank-$r$ behavior subspaces coincides with
the chordal truncated Koopman-behavioral distance. -/
theorem queryRefChordalDist_dominantBehavior {n N L r : ℕ} {ι_q ι_ref : Type*}
    [Fintype ι_q] [Fintype ι_ref]
    (D_q : ℝ → RolloutDataset n ι_q) (D_ref : ℝ → RolloutDataset n ι_ref)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (m_q m : ℝ) :
    queryRefChordalDist (fun c ↦ dominantBehavior (D_q c) ψ L r)
      (fun c ↦ dominantBehavior (D_ref c) ψ L r) m_q m =
      truncatedKoopmanBehavioralDistance .chordal (D_q m_q) ψ (D_ref m) ψ L r := by
  rw [queryRefChordalDist_def, truncatedKoopmanBehavioralDistance_def, grassmannDistance_def]

/-- True-mass chordal distance $d_{\mathrm{true}} := d(m_q, m_q)$ (Section IV-B, Example 2). -/
noncomputable def trueMassDist (B_q B_ref : ℝ → Submodule ℝ F) (m_q : ℝ) : ℝ :=
  queryRefChordalDist B_q B_ref m_q m_q

/-- Unfolding lemma for `trueMassDist`. -/
theorem trueMassDist_def (B_q B_ref : ℝ → Submodule ℝ F) (m_q : ℝ) :
    trueMassDist B_q B_ref m_q = queryRefChordalDist B_q B_ref m_q m_q :=
  (rfl)

/-- Nonnegativity of `trueMassDist`. -/
theorem trueMassDist_nonneg (B_q B_ref : ℝ → Submodule ℝ F) (m_q : ℝ) :
    0 ≤ trueMassDist B_q B_ref m_q :=
  queryRefChordalDist_nonneg B_q B_ref m_q m_q

/-- Minimum wrong-mass chordal distance $d_{\mathrm{wrong}} := \min_{m \ne m_q} d(m_q, m)$ over
a reference bank `bank` with `(bank.erase m_q).Nonempty` (Section IV-B, Example 2). -/
noncomputable def wrongMassDist (B_q B_ref : ℝ → Submodule ℝ F) (bank : Finset ℝ)
    (m_q : ℝ) (hne : (bank.erase m_q).Nonempty) : ℝ :=
  (bank.erase m_q).inf' hne (fun m ↦ queryRefChordalDist B_q B_ref m_q m)

/-- Unfolding lemma for `wrongMassDist`. -/
theorem wrongMassDist_def (B_q B_ref : ℝ → Submodule ℝ F) (bank : Finset ℝ)
    (m_q : ℝ) (hne : (bank.erase m_q).Nonempty) :
    wrongMassDist B_q B_ref bank m_q hne =
      (bank.erase m_q).inf' hne (fun m ↦ queryRefChordalDist B_q B_ref m_q m) :=
  (rfl)

/-- Nonnegativity of `wrongMassDist`. -/
theorem wrongMassDist_nonneg (B_q B_ref : ℝ → Submodule ℝ F) (bank : Finset ℝ)
    (m_q : ℝ) (hne : (bank.erase m_q).Nonempty) :
    0 ≤ wrongMassDist B_q B_ref bank m_q hne := by
  rw [wrongMassDist_def, Finset.le_inf'_iff]
  intro m _
  exact queryRefChordalDist_nonneg B_q B_ref m_q m

/-- Nearest-bank mass identification margin $\mu := d_{\mathrm{true}} - d_{\mathrm{wrong}}$
(Section IV-B, Example 2). -/
noncomputable def identificationMargin (B_q B_ref : ℝ → Submodule ℝ F) (bank : Finset ℝ)
    (m_q : ℝ) (hne : (bank.erase m_q).Nonempty) : ℝ :=
  trueMassDist B_q B_ref m_q - wrongMassDist B_q B_ref bank m_q hne

/-- Unfolding lemma for `identificationMargin`. -/
theorem identificationMargin_def (B_q B_ref : ℝ → Submodule ℝ F) (bank : Finset ℝ)
    (m_q : ℝ) (hne : (bank.erase m_q).Nonempty) :
    identificationMargin B_q B_ref bank m_q hne =
      trueMassDist B_q B_ref m_q - wrongMassDist B_q B_ref bank m_q hne :=
  (rfl)

/-- Negative margin characterization (Section IV-B, Example 2): $\mu < 0$ if and only if the
matching mass $m_q$ is strictly closer in chordal distance than every incorrect candidate
$m \in \mathrm{bank}$ with $m \ne m_q$. -/
theorem identificationMargin_lt_zero_iff (B_q B_ref : ℝ → Submodule ℝ F) (bank : Finset ℝ)
    (m_q : ℝ) (hne : (bank.erase m_q).Nonempty) :
    identificationMargin B_q B_ref bank m_q hne < 0 ↔
      ∀ m ∈ bank, m ≠ m_q →
        queryRefChordalDist B_q B_ref m_q m_q < queryRefChordalDist B_q B_ref m_q m := by
  rw [identificationMargin_def, trueMassDist_def, wrongMassDist_def, sub_lt_zero,
    Finset.lt_inf'_iff]
  constructor
  · intro h m hm hne_m
    exact h m (Finset.mem_erase.mpr ⟨hne_m, hm⟩)
  · intro h m hm
    rcases Finset.mem_erase.mp hm with ⟨hne_m, hm_bank⟩
    exact h m hm_bank hne_m

/-- Exact-match nearest-bank discrimination: when the query subspace matches the true reference
subspace (`B_q m_q = B_ref m_q`) and every distinct bank candidate produces a distinct subspace
(`B_ref m ≠ B_ref m_q`), the true-mass distance vanishes, the wrong-mass distance is strictly
positive, and the identification margin $\mu$ is strictly negative. -/
theorem identificationMargin_exact_match_lt_zero (B_q B_ref : ℝ → Submodule ℝ F)
    (bank : Finset ℝ) (m_q : ℝ) (hne : (bank.erase m_q).Nonempty)
    (hmatch : B_q m_q = B_ref m_q)
    (hsep : ∀ m ∈ bank, m ≠ m_q → B_ref m ≠ B_ref m_q) :
    trueMassDist B_q B_ref m_q = 0 ∧
      0 < wrongMassDist B_q B_ref bank m_q hne ∧
      identificationMargin B_q B_ref bank m_q hne < 0 := by
  have htrue : trueMassDist B_q B_ref m_q = 0 := by
    rw [trueMassDist_def, queryRefChordalDist_def, hmatch, chordalDistance_self]
  have hwrong : 0 < wrongMassDist B_q B_ref bank m_q hne := by
    rw [wrongMassDist_def]
    obtain ⟨m_min, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_inf' hne
      (fun m ↦ queryRefChordalDist B_q B_ref m_q m)
    rw [hm_eq, queryRefChordalDist_def]
    rcases Finset.mem_erase.mp hm_mem with ⟨hne_m, hm_bank⟩
    have hsub_ne : B_q m_q ≠ B_ref m_min := by
      rw [hmatch]
      exact (hsep m_min hm_bank hne_m).symm
    refine lt_of_le_of_ne (chordalDistance_nonneg _ _) (fun h0 ↦ ?_)
    exact hsub_ne (chordalDistance_eq_zero_iff.mp h0.symm)
  have hmargin : identificationMargin B_q B_ref bank m_q hne < 0 := by
    rw [identificationMargin_def, htrue, zero_sub]
    exact neg_lt_zero.mpr hwrong
  exact ⟨htrue, hwrong, hmargin⟩

end MassIdentificationMargin

end Papers.arxiv_2609_06875
