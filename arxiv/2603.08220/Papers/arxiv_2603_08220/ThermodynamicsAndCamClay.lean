module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Pretti, Robert E. Bird, William M.
   Coombs, Charles E. Augarde, "Caveats on formulating finite elasto-plasticity in curvilinear
   coordinates", arXiv:2603.08220 (v1), https://arxiv.org/abs/2603.08220. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08220.Defs
public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Elasticity.J2Plasticity
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermodynamic Framework, Hencky Hardening, and Modified Cam-Clay (`arXiv:2603.08220v1`)

Formalization of finite-strain elasto-plastic thermodynamics (Appendix A), stress-free
intermediate configuration for semi-Kirchhoff Hencky elasticity (Section 4.2), and
Hencky-hardening energy and Modified Cam-Clay yield model (Section 6) of `arXiv:2603.08220v1`.

## Main declarations

* Kinematics & Jacobians: `logarithmicStrain_exp_two_smul`, `logarithmicStrain_one`,
  `elasticJacobian_one`, `elasticJacobian_exp_two_smul`, `frobeniusPairingCLM`,
  `mass_conservation_intermediate`, `hasDerivAt_intermediate_energy_density`,
  `velocityGradFromRate`, `plasticVelGradIntermediate`, `hasDerivAt_defGrad_mul`,
  `velocity_gradient_additive_decomposition`, `plasticVelGrad_symm_skew_split`,
  `isSymm_of_plasticSpin_eq_zero`, `trace_conj_of_isUnit_det`, `trace_plasticVelGradIntermediate`,
  `hasDerivAt_plasticJacobian`, `plasticJacobian_rate_eq_frobenius`,
  `jacobi_rate_erratum_counterexample`.
* Clausius-Duhem, Coleman-Noll & maximum dissipation: `frobenius_inner_firstPiolaKirchhoff`,
  `stress_power_semiKirchhoff`, `clausiusDuhem_intermediate`, `frobenius_inner_eshelbyZeta`,
  `clausiusDuhem_eshelbyZeta`, `cd_intermediate_erratum_counterexample`,
  `frobenius_inner_symm_mul_add_mul_transpose`, `hasDerivAt_leftCauchyGreen_rate`,
  `plasticDissipation`, `clausiusDuhem_colemanNoll_dissipation`, `isotropicInvariantGrad`,
  `isSymm_isotropicInvariantGrad`, `two_smul_isotropicInvariantGrad_mul`,
  `hasFDerivAt_tensorInvariant1`, `hasFDerivAt_tensorInvariant2`, `hasFDerivAt_det_frobenius`,
  `hasFDerivAt_isotropicInvariantFun`, `maximum_dissipation_of_kkt`,
  `plasticDissipation_nonneg_of_kkt`.
* Hencky-hardening & Modified Cam-Clay: `henckyHardeningEnergy`, `henckyHardeningEnergy_eq`,
  `henckyHardeningEnergy_nonneg`, `henckyHardeningEnergy_zero`,
  `hasFDerivAt_henckyHardeningEnergy_strain`,
  `hasFDerivAt_henckyHardeningEnergy_strain_of_isSymm`,
  `hasDerivAt_henckyHardeningEnergy_hardening`,
  `intermediate_stress_free_of_logarithmicStrain_eq_zero`,
  `modifiedCamClayYield_eq_j2YieldFunction`, `modifiedCamClayYield_hydrostatic`, `mccStressGrad`,
  `hasFDerivAt_modifiedCamClayYield`, `trace_mccStressGrad`,
  `modifiedCamClayYield_criticalState_iff`.

## Source correspondence & errata

* `MainArxiv.tex`: Sec. 4.2 (L1181–1205), Sec. 6 (L2389–2455), App. A (L2610–2887).
* Errata: (1) L2737, L2740 omit `\partial/\partial t` on `X^p` (and transpose `(X^p)^{-1}`),
  giving `D * J^p` (`jacobi_rate_erratum_counterexample`); (2) L2755–2761 drop `J^p (ζ : l - ⋯)`
  and write `\partial(\bar{\rho}\psi)/\partial t + \bar{\rho}\psi tr(l^p) ≥ 0`, which can be
  negative (`cd_intermediate_erratum_counterexample`) vs `\label{eq:CD_2}`.
-/

public section
namespace Papers.arxiv_2603_08220
open Matrix

section OperatorDetBridge
open scoped Matrix.Norms.Operator
private noncomputable def opExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :=
  NormedSpace.exp A
private lemma opExp_series {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (opExp A i j) :=
  Matrix.exp_series_hasSum_exp_apply A i j
private lemma det_opExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (opExp A).det = Real.exp A.trace := by rw [opExp, Matrix.det_exp, Real.exp_eq_exp_ℝ]
private lemma hasFDerivAt_det_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    HasFDerivAt (fun M : ι → ι → ℝ ↦ (Matrix.of M).det)
      (A.det • (⟨traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A⁻¹).comp
          (Matrix.ofLinearEquiv ℝ).toContinuousLinearMap)) (fun i j ↦ A i j) := by
  let ofCLM : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  refine ((Matrix.hasFDerivAt_det (n := ι) (𝕜 := ℝ) hA).comp
    (fun i j ↦ A i j) ofCLM.hasFDerivAt).congr_fderiv ?_
  ext M; rfl
end OperatorDetBridge

section ExponentialLogBridge
open scoped Matrix.Norms.L2Operator
private lemma l2Op_exp_eq_opExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    NormedSpace.exp A = opExp A := by
  ext i j; exact (Matrix.exp_series_hasSum_exp_apply A i j).unique (opExp_series A i j)
/-- Logarithmic strain recovers `εe` from `b^e = exp(2 ε^e)` for symmetric `εe`. -/
theorem logarithmicStrain_exp_two_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {εe : Matrix ι ι ℝ} (hε : εe.IsSymm) :
    logarithmicStrain (NormedSpace.exp ((2 : ℝ) • εe)) = εe := by
  have hHerm : ((2 : ℝ) • εe).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact (hε.smul 2).eq
  rw [logarithmicStrain_def, Matrix.IsHermitian.cfc_log_exp hHerm, smul_smul]; norm_num
/-- At `b^e = 1`, the logarithmic elastic strain vanishes. -/
@[simp] theorem logarithmicStrain_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    logarithmicStrain (1 : Matrix ι ι ℝ) = 0 := by
  simpa only [smul_zero, NormedSpace.exp_zero] using
    logarithmicStrain_exp_two_smul (εe := (0 : Matrix ι ι ℝ)) Matrix.isSymm_zero
/-- At `b^e = 1`, the elastic Jacobian equals `1`. -/
@[simp] theorem elasticJacobian_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    elasticJacobian (1 : Matrix ι ι ℝ) = 1 := by
  rw [elasticJacobian_def, Matrix.det_one, Real.sqrt_one]
/-- Elastic Jacobian formula `J^e = √(det(exp(2 ε^e))) = exp(tr ε^e)`. -/
theorem elasticJacobian_exp_two_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (εe : Matrix ι ι ℝ) :
    elasticJacobian (NormedSpace.exp ((2 : ℝ) • εe)) = Real.exp εe.trace := by
  have hdet : (NormedSpace.exp ((2 : ℝ) • εe)).det = Real.exp (2 * εe.trace) := by
    rw [l2Op_exp_eq_opExp, det_opExp, Matrix.trace_smul, smul_eq_mul]
  rw [elasticJacobian_def, hdet, show Real.exp (2 * εe.trace) = (Real.exp εe.trace) ^ 2 by
    rw [two_mul, Real.exp_add, sq], Real.sqrt_sq (Real.exp_pos _).le]
end ExponentialLogBridge

section FrobeniusThermodynamics
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Mass Conservation and Rate Kinematics (Appendix A) -/

section MassAndKinematics
/-- Continuous linear functional `H ↦ ⟪A, H⟫_ℝ` on real matrices under the Frobenius norm. -/
noncomputable def frobeniusPairingCLM {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :=
  LinearMap.mkContinuous (E := Matrix ι ι ℝ) (F := ℝ)
    { toFun := fun H ↦ ⟪A, H⟫_ℝ, map_add' := inner_add_right A
      map_smul' := fun c H ↦ by rw [RingHom.id_apply, smul_eq_mul, real_inner_comm,
        frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm] }
    ‖A‖ (abs_real_inner_le_norm A)
theorem frobeniusPairingCLM_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobeniusPairingCLM A = LinearMap.mkContinuous (E := Matrix ι ι ℝ) (F := ℝ)
      { toFun := fun H ↦ ⟪A, H⟫_ℝ, map_add' := inner_add_right A
        map_smul' := fun c H ↦ by rw [RingHom.id_apply, smul_eq_mul, real_inner_comm,
          frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm] }
      ‖A‖ (abs_real_inner_le_norm A) := by rfl
@[simp, grind =]
theorem frobeniusPairingCLM_apply {ι : Type*} [Fintype ι] (A H : Matrix ι ι ℝ) :
    frobeniusPairingCLM A H = ⟪A, H⟫_ℝ := by rfl
private noncomputable def matrixToPiCLM {ι : Type*} [Fintype ι] :=
  LinearMap.mkContinuous (E := Matrix ι ι ℝ) (F := ι → ι → ℝ)
    ({ toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix ι ι ℝ →ₗ[ℝ] (ι → ι → ℝ))
    1 (fun M ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]; intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]; intro j; rw [Real.norm_eq_abs]
      have hle := Matrix.abs_apply_le_sqrt_trace_mul_transpose M i j
      have htr : (M * Mᵀ).trace = ‖M‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
          conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
      rwa [htr, Real.sqrt_sq (norm_nonneg M)] at hle)
private noncomputable def entryCLM {ι : Type*} [Fintype ι] (i j : ι) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → ℝ) i).comp matrixToPiCLM)
private lemma entryCLM_apply {ι : Type*} [Fintype ι] (i j : ι) (H : Matrix ι ι ℝ) :
    entryCLM i j H = H i j := by rfl
/-- Mass conservation (`eq:densities`): `ρₜ * J = ρ₀ = ρBar * Jp` gives `ρₜ * Je = ρBar`. -/
theorem mass_conservation_intermediate {ρₜ ρ₀ ρBar J Je Jp : ℝ}
    (hJ : J = Je * Jp) (h1 : ρₜ * J = ρ₀) (h2 : ρ₀ = ρBar * Jp) (hJp : Jp ≠ 0) :
    ρₜ * Je = ρBar := mul_right_cancel₀ hJp (by rw [mul_assoc, ← hJ, h1, h2])
/-- Rate identity for intermediate energy density under constant mass `ρBar * Jp = ρ₀`. -/
theorem hasDerivAt_intermediate_energy_density {ρBar ψ Jp : ℝ → ℝ} {t ρBar' ψ' Jp' ρ₀ : ℝ}
    (hρ : HasDerivAt ρBar ρBar' t) (hψ : HasDerivAt ψ ψ' t)
    (hJp : HasDerivAt Jp Jp' t) (hmass : ∀ s, ρBar s * Jp s = ρ₀) (hJp_ne : Jp t ≠ 0) :
    HasDerivAt (fun s ↦ ρBar s * ψ s) (ρBar t * ψ' - Jp' * (ρBar t / Jp t) * ψ t) t ∧
      ρBar t * ψ' = (ρBar' * ψ t + ρBar t * ψ') + Jp' * (ρBar t / Jp t) * ψ t := by
  have hconst : HasDerivAt (fun s ↦ ρBar s * Jp s) 0 t := by
    simpa only [hmass] using hasDerivAt_const t ρ₀
  have hzero := (hρ.mul hJp).unique hconst
  have hρ' : ρBar' = -(Jp' * (ρBar t / Jp t)) := by field_simp [hJp_ne]; linarith [hzero]
  refine ⟨?_, by rw [hρ']; ring⟩; convert hρ.mul hψ using 1; rw [hρ']; ring
/-- Spatial velocity gradient `l = Xdot * X⁻¹`. -/
noncomputable def velocityGradFromRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Xdot : Matrix ι ι ℝ) : Matrix ι ι ℝ := Xdot * X⁻¹
theorem velocityGradFromRate_def {ι : Type*} [Fintype ι] [DecidableEq ι] (X Xdot : Matrix ι ι ℝ) :
    velocityGradFromRate X Xdot = Xdot * X⁻¹ := by rfl
@[simp, grind =]
theorem velocityGradFromRate_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Xdot : Matrix ι ι ℝ) (i j : ι) :
    velocityGradFromRate X Xdot i j = ∑ k : ι, Xdot i k * X⁻¹ k j := by
  rw [velocityGradFromRate_def, Matrix.mul_apply]
/-- Spatial plastic velocity gradient `l^p = Xe * (Xpdot * Xp⁻¹) * Xe⁻¹`. -/
noncomputable def plasticVelGradIntermediate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Xe Xp Xpdot : Matrix ι ι ℝ) : Matrix ι ι ℝ := Xe * (Xpdot * Xp⁻¹) * Xe⁻¹
theorem plasticVelGradIntermediate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Xe Xp Xpdot : Matrix ι ι ℝ) :
    plasticVelGradIntermediate Xe Xp Xpdot = Xe * (Xpdot * Xp⁻¹) * Xe⁻¹ := by rfl
private lemma hasDerivAt_matrix_iff_entrywise {ι : Type*} [Finite ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ} :
    HasDerivAt A A' t ↔ ∀ i j : ι, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hA i j ↦ (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hA, fun h ↦ ?_⟩
  have hfun : A = fun s ↦ ∑ i : ι, ∑ j : ι, A s i j • Matrix.single i j (1 : ℝ) := by
    funext s; ext p q; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hA' : A' = ∑ i : ι, ∑ j : ι, A' i j • Matrix.single i j (1 : ℝ) := by
    ext p q; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, ∑ j : ι, A s i j • Matrix.single i j (1 : ℝ))
      (∑ i : ι, ∑ j : ι, A' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [← hfun, ← hA'] at hsum
/-- Product rule for time-differentiable matrix curves `s ↦ Xe s * Xp s`. -/
theorem hasDerivAt_defGrad_mul {ι : Type*} [Fintype ι]
    {Xe Xp : ℝ → Matrix ι ι ℝ} {Xe' Xp' : Matrix ι ι ℝ} {t : ℝ}
    (hXe : HasDerivAt Xe Xe' t) (hXp : HasDerivAt Xp Xp' t) :
    HasDerivAt (fun s ↦ Xe s * Xp s) (Xe' * Xp t + Xe t * Xp') t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hXe hXp ⊢; intro i j
  have hfun : (fun s ↦ (Xe s * Xp s) i j) = fun s ↦ ∑ k : ι, Xe s i k * Xp s k j := by
    funext s; rw [Matrix.mul_apply]
  rw [hfun]; convert HasDerivAt.fun_sum fun k _ ↦ (hXe i k).mul (hXp k j) using 1
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
/-- Additive decomposition of spatial velocity gradient (`l = l^e + l^p`). -/
theorem velocity_gradient_additive_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xe Xp Xe' Xp' : Matrix ι ι ℝ} (hXp : IsUnit Xp.det) :
    velocityGradFromRate (Xe * Xp) (Xe' * Xp + Xe * Xp') =
      velocityGradFromRate Xe Xe' + plasticVelGradIntermediate Xe Xp Xp' := by
  rw [velocityGradFromRate_def, velocityGradFromRate_def, plasticVelGradIntermediate_def,
    Matrix.mul_inv_rev Xe Xp, add_mul, Matrix.mul_assoc Xe' Xp, ← Matrix.mul_assoc Xp,
    Matrix.mul_nonsing_inv Xp hXp, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
/-- Symmetric/skew-symmetric decomposition `L^p = D^p + W^p` (Eq. (2704)–(2709)). -/
theorem plasticVelGrad_symm_skew_split {ι : Type*} (Lp : Matrix ι ι ℝ) :
    Matrix.infinitesimalStrain Lp + Matrix.infinitesimalRotation Lp = Lp ∧
      (Matrix.infinitesimalStrain Lp).IsSymm ∧
      (Matrix.infinitesimalRotation Lp)ᵀ = -Matrix.infinitesimalRotation Lp :=
  ⟨Matrix.infinitesimalStrain_add_infinitesimalRotation Lp,
    Matrix.isSymm_infinitesimalStrain Lp, Matrix.transpose_infinitesimalRotation Lp⟩
/-- When plastic spin vanishes (`W^p = 0`, isotropic plasticity), `L^p` is symmetric. -/
theorem isSymm_of_plasticSpin_eq_zero {ι : Type*} {Lp : Matrix ι ι ℝ}
    (hW : Matrix.infinitesimalRotation Lp = 0) :
    Lp = Matrix.infinitesimalStrain Lp ∧ Lp.IsSymm := by
  have h : Lp = Matrix.infinitesimalStrain Lp := by
    simpa only [hW, add_zero] using (Matrix.infinitesimalStrain_add_infinitesimalRotation Lp).symm
  exact ⟨h, h ▸ Matrix.isSymm_infinitesimalStrain Lp⟩
/-- Trace invariance under conjugation by an invertible elastic deformation gradient. -/
theorem trace_conj_of_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xe Lp : Matrix ι ι ℝ} (hXe : IsUnit Xe.det) : (Xe * Lp * Xe⁻¹).trace = Lp.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul Xe hXe, Matrix.one_mul]
/-- Trace of the spatial plastic velocity gradient equals `tr(L^p)` (Eq. (2746)–(2751)). -/
theorem trace_plasticVelGradIntermediate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xe Xp Xpdot : Matrix ι ι ℝ} (hXe : IsUnit Xe.det) :
    (plasticVelGradIntermediate Xe Xp Xpdot).trace = (velocityGradFromRate Xp Xpdot).trace := by
  rw [plasticVelGradIntermediate_def, velocityGradFromRate_def]
  exact trace_conj_of_isUnit_det hXe
/-- Jacobi's rate formula for `J^p = det(X^p)`. -/
theorem hasDerivAt_plasticJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xp : ℝ → Matrix ι ι ℝ} {Xp' : Matrix ι ι ℝ} {t : ℝ}
    (hXp : HasDerivAt Xp Xp' t) (hdet : IsUnit (Xp t).det) :
    HasDerivAt (fun s ↦ plasticJacobian (Xp s))
      (plasticJacobian (Xp t) * (Xp' * (Xp t)⁻¹).trace) t := by
  have hfun : (fun s ↦ plasticJacobian (Xp s)) =
      (fun M : ι → ι → ℝ ↦ (Matrix.of M).det) ∘ (fun s ↦ matrixToPiCLM (Xp s)) := by
    funext s; rw [Function.comp_apply, plasticJacobian_def]; rfl
  rw [hfun]; refine ((hasFDerivAt_det_pi hdet).comp_hasDerivAt t
    (matrixToPiCLM.hasFDerivAt.comp_hasDerivAt t hXp)).congr_deriv ?_
  change (Xp t).det * ((Xp t)⁻¹ * ((Matrix.ofLinearEquiv ℝ) (matrixToPiCLM Xp'))).trace = _
  have hof : (Matrix.ofLinearEquiv ℝ) (matrixToPiCLM Xp') = Xp' := rfl
  rw [hof, Matrix.trace_mul_comm, plasticJacobian_def]
/-- Equivalent forms of the Jacobi plastic Jacobian rate (Eq. (2733), (2742), (2751)). -/
theorem plasticJacobian_rate_eq_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xe Xp Xp' : Matrix ι ι ℝ} (hXe : IsUnit Xe.det) :
    plasticJacobian Xp * (Xp' * Xp⁻¹).trace = plasticJacobian Xp * ⟪Xp⁻¹ᵀ, Xp'⟫_ℝ ∧
    plasticJacobian Xp * (Xp' * Xp⁻¹).trace =
      plasticJacobian Xp * (plasticVelGradIntermediate Xe Xp Xp').trace :=
  ⟨by rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose, Matrix.trace_mul_comm],
   by rw [trace_plasticVelGradIntermediate hXe, velocityGradFromRate_def]⟩
/-- Counterexample confirming the erratum in `MainArxiv.tex` lines 2737 and 2740 (`∂/∂t` omitted
on `X^p`): at `Xp = 1, Xp' = 0` in 3D, `J^p * ⟪(X^p)⁻¹ᵀ, X^p⟫_ℝ = 3 ≠ 0`. -/
theorem jacobi_rate_erratum_counterexample :
    let Xp : Matrix (Fin 3) (Fin 3) ℝ := 1; let Xp' : Matrix (Fin 3) (Fin 3) ℝ := 0
    plasticJacobian Xp * ⟪Xp⁻¹ᵀ, Xp⟫_ℝ = 3 ∧ plasticJacobian Xp * (Xp' * Xp⁻¹).trace = 0 := by
  dsimp only
  simp only [plasticJacobian_def, Matrix.det_one, one_mul, inv_one, Matrix.transpose_one,
    frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
  norm_num
end MassAndKinematics

/-! ### 2. Clausius-Duhem Chain, Coleman-Noll, and Isotropic Invariants (Appendix A) -/

section ClausiusDuhemAndColemanNoll
/-- Stress power identity (`eq:CD_1`): `⟪P, Xdot⟫_ℝ = J * ⟪σ, Xdot * X⁻¹⟫_ℝ` for symmetric `σ`. -/
theorem frobenius_inner_firstPiolaKirchhoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ) {X σ Xdot : Matrix ι ι ℝ} (hσ : σ.IsSymm) :
    ⟪firstPiolaKirchhoff J X σ, Xdot⟫_ℝ = J * ⟪σ, velocityGradFromRate X Xdot⟫_ℝ := by
  rw [firstPiolaKirchhoff_def, velocityGradFromRate_def, frobenius_inner_smul_left,
    RCLike.conj_to_real, frobenius_inner_eq_trace_conjTranspose_mul,
    frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, hσ.eq,
    Matrix.mul_assoc X⁻¹ σ Xdot, Matrix.trace_mul_comm X⁻¹ (σ * Xdot), Matrix.mul_assoc]
/-- Scaling relation between Cauchy and semi-Kirchhoff stress powers (`eq:CD_1`). -/
theorem stress_power_semiKirchhoff {ι : Type*} [Fintype ι]
    {J Je Jp : ℝ} {σ l : Matrix ι ι ℝ} (hJ : J = Je * Jp) :
    J * ⟪σ, l⟫_ℝ = Jp * ⟪semiKirchhoffStress Je σ, l⟫_ℝ := by
  rw [semiKirchhoffStress_def, frobenius_inner_smul_left, RCLike.conj_to_real, hJ]; ring
/-- Clausius-Duhem transformation (`eq:CD_0` ↔ `eq:CD_1`). -/
theorem clausiusDuhem_intermediate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J Je Jp ρₜ ρ₀ ρBar ψ' : ℝ} {X σ Xdot : Matrix ι ι ℝ} (hσ : σ.IsSymm)
    (hJ : J = Je * Jp) (h1 : ρₜ * J = ρ₀) (h2 : ρ₀ = ρBar * Jp) :
    ⟪firstPiolaKirchhoff J X σ, Xdot⟫_ℝ - ρ₀ * ψ' =
      J * (⟪σ, velocityGradFromRate X Xdot⟫_ℝ - ρₜ * ψ') ∧
    ⟪firstPiolaKirchhoff J X σ, Xdot⟫_ℝ - ρ₀ * ψ' =
      Jp * (⟪semiKirchhoffStress Je σ, velocityGradFromRate X Xdot⟫_ℝ - ρBar * ψ') := by
  have hP := frobenius_inner_firstPiolaKirchhoff J (X := X) (Xdot := Xdot) hσ
  have hS := stress_power_semiKirchhoff (σ := σ) (l := velocityGradFromRate X Xdot) hJ
  exact ⟨by rw [hP, ← h1]; ring, by rw [hP, hS, h2]; ring⟩
/-- Pairing of the Eshelby-zeta stress `ξ^ζ = ζ - E • 1` with `l^p`. -/
theorem frobenius_inner_eshelbyZeta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ lp : Matrix ι ι ℝ) (E : ℝ) : ⟪eshelbyZetaStress ζ E, lp⟫_ℝ = ⟪ζ, lp⟫_ℝ - E * lp.trace := by
  rw [eshelbyZetaStress_def, inner_sub_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    frobenius_inner_eq_trace_conjTranspose_mul (1 : Matrix ι ι ℝ) lp,
    conjTranspose_one, Matrix.one_mul]
/-- Intermediate Clausius-Duhem identity (`eq:CD_1` ↔ `eq:CD_2`). -/
theorem clausiusDuhem_eshelbyZeta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jp ρBar ψ ψ' ρBarPsi' Jp' : ℝ} {ζ l le lp : Matrix ι ι ℝ}
    (hl : l = le + lp) (hJp_ne : Jp ≠ 0)
    (hrate : ρBar * ψ' = ρBarPsi' + Jp' * (ρBar / Jp) * ψ) (hjac : Jp' = Jp * lp.trace) :
    Jp * (⟪ζ, l⟫_ℝ - ρBar * ψ') =
      Jp * (⟪ζ, le⟫_ℝ + ⟪eshelbyZetaStress ζ (ρBar * ψ), lp⟫_ℝ - ρBarPsi') := by
  rw [hl, inner_add_right, hrate, hjac, frobenius_inner_eshelbyZeta]
  have hcancel : Jp * lp.trace * (ρBar / Jp) * ψ = ρBar * ψ * lp.trace := by field_simp [hJp_ne]
  rw [hcancel]; ring
/-- Counterexample confirming the erratum in `MainArxiv.tex` lines 2755–2761:
`∂(ρBar ψ)/∂t + ρBar ψ tr(l^p)` can be negative (`-3 < 0`) while `\label{eq:CD_2}` is `3 ≥ 0`. -/
theorem cd_intermediate_erratum_counterexample :
    let Jp : ℝ := 1; let ρBar : ℝ := 1; let ψ : ℝ := 1; let ρBarPsi' : ℝ := 0
    let ζ : Matrix (Fin 3) (Fin 3) ℝ := 0; let le : Matrix (Fin 3) (Fin 3) ℝ := 0
    let lp : Matrix (Fin 3) (Fin 3) ℝ := -1
    ρBarPsi' + ρBar * ψ * lp.trace < 0 ∧
      0 ≤ Jp * (⟪ζ, le⟫_ℝ + ⟪eshelbyZetaStress ζ (ρBar * ψ), lp⟫_ℝ - ρBarPsi') := by
  dsimp only
  simp only [eshelbyZetaStress_def, zero_sub, one_mul, inner_neg_left, inner_neg_right,
    neg_neg, inner_zero_left, zero_add, sub_zero, one_smul, Matrix.trace_neg, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_one]
  norm_num
/-- Trace-product identity `⟪S, L * B + B * Lᵀ⟫_ℝ = 2 * ⟪S * B, L⟫_ℝ` for symmetric `S, B`. -/
theorem frobenius_inner_symm_mul_add_mul_transpose {ι : Type*} [Fintype ι]
    {S B L : Matrix ι ι ℝ} (hS : S.IsSymm) (hB : B.IsSymm) :
    ⟪S, L * B + B * Lᵀ⟫_ℝ = 2 * ⟪S * B, L⟫_ℝ := by
  have h1 : ⟪S, L * B⟫_ℝ = ⟪S * B, L⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      hS.eq, transpose_mul, hB.eq, hS.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h2 : ⟪S, B * Lᵀ⟫_ℝ = ⟪S * B, L⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      hS.eq, transpose_mul, hB.eq, hS.eq, ← Matrix.trace_transpose (S * (B * Lᵀ)),
      transpose_mul, transpose_mul, transpose_transpose, hB.eq, hS.eq,
      Matrix.mul_assoc L B S, Matrix.trace_mul_comm]
  rw [inner_add_right, h1, h2, two_mul]
/-- Time derivative of `b^e = X^e * M * (X^e)ᵀ` is `l^e * b^e + b^e * (l^e)ᵀ` (Eq. (2811)). -/
theorem hasDerivAt_leftCauchyGreen_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xe : ℝ → Matrix ι ι ℝ} {Xe' M : Matrix ι ι ℝ} {t : ℝ}
    (hXe : HasDerivAt Xe Xe' t) (hdet : IsUnit (Xe t).det) :
    let be := Xe t * M * (Xe t)ᵀ; let le := velocityGradFromRate (Xe t) Xe'
    HasDerivAt (fun s ↦ Xe s * M * (Xe s)ᵀ) (le * be + be * leᵀ) t := by
  have hXeT : HasDerivAt (fun s ↦ (Xe s)ᵀ) Xe'ᵀ t := by
    rw [hasDerivAt_matrix_iff_entrywise] at hXe ⊢; exact fun i j ↦ hXe j i
  have hM : HasDerivAt (fun s ↦ Xe s * M) (Xe' * M) t := by
    simpa only [mul_zero, add_zero] using hasDerivAt_defGrad_mul hXe (hasDerivAt_const t M)
  have hId : (Xe t)⁻¹ * Xe t = 1 := Matrix.nonsing_inv_mul (Xe t) hdet
  have hIdT : (Xe t)ᵀ * ((Xe t)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hId, Matrix.transpose_one]
  convert hasDerivAt_defGrad_mul hM hXeT using 1
  simp only [velocityGradFromRate_def, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Xe t)⁻¹), hId, Matrix.one_mul, ← Matrix.mul_assoc ((Xe t)ᵀ), hIdT,
    Matrix.one_mul]
/-- Plastic dissipation `D = J^p * (⟪ξ^ζ, d^p⟫_ℝ - β^ζ * ż)` (`eq:CD_23`). -/
noncomputable def plasticDissipation {ι : Type*} [Fintype ι]
    (Jp : ℝ) (ξ : Matrix ι ι ℝ) (β : ℝ) (dp : Matrix ι ι ℝ) (zdot : ℝ) : ℝ :=
  Jp * (⟪ξ, dp⟫_ℝ - β * zdot)
theorem plasticDissipation_def {ι : Type*} [Fintype ι]
    (Jp : ℝ) (ξ : Matrix ι ι ℝ) (β : ℝ) (dp : Matrix ι ι ℝ) (zdot : ℝ) :
    plasticDissipation Jp ξ β dp zdot = Jp * (⟪ξ, dp⟫_ℝ - β * zdot) := by rfl
/-- Reduction from `eq:CD_3` to `eq:CD_23` under Coleman-Noll relations. -/
theorem clausiusDuhem_colemanNoll_dissipation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jp E β dΨtilde_dz zdot : ℝ} {ζ dΨ_dbe be le lp : Matrix ι ι ℝ}
    (hS : dΨ_dbe.IsSymm) (hB : be.IsSymm) (hζ_symm : ζ.IsSymm)
    (hCN_stress : ζ = (2 : ℝ) • (dΨ_dbe * be)) (hCN_int : β = dΨtilde_dz) :
    Jp * (⟪ζ, le⟫_ℝ + ⟪eshelbyZetaStress ζ E, lp⟫_ℝ -
        (⟪dΨ_dbe, le * be + be * leᵀ⟫_ℝ + dΨtilde_dz * zdot)) =
      plasticDissipation Jp (eshelbyZetaStress ζ E) β (Matrix.infinitesimalStrain lp) zdot := by
  have hξ : (eshelbyZetaStress ζ E).IsSymm := by
    rw [eshelbyZetaStress_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hζ_symm.eq]
  have hrate : ⟪dΨ_dbe, le * be + be * leᵀ⟫_ℝ = ⟪ζ, le⟫_ℝ := by
    rw [frobenius_inner_symm_mul_add_mul_transpose hS hB, hCN_stress,
      frobenius_inner_smul_left, RCLike.conj_to_real]
  rw [hrate, Elasticity.frobenius_inner_eq_infinitesimalStrain (H := lp) hξ, hCN_int,
    plasticDissipation_def]; ring_nf
/-- Isotropic invariant gradient (`eq:Colemann_Noll_1`). -/
noncomputable def isotropicInvariantGrad (d₁ d₂ d₃ : ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  d₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    d₂ • (Elasticity.tensorInvariant1 B • (1 : Matrix (Fin 3) (Fin 3) ℝ) - B) +
    d₃ • (B.det • B⁻¹)
theorem isotropicInvariantGrad_def (d₁ d₂ d₃ : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicInvariantGrad d₁ d₂ d₃ B = d₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      d₂ • (Elasticity.tensorInvariant1 B • (1 : Matrix (Fin 3) (Fin 3) ℝ) - B) +
      d₃ • (B.det • B⁻¹) := by rfl
/-- Symmetry of `isotropicInvariantGrad` whenever `B` is symmetric. -/
theorem isSymm_isotropicInvariantGrad (d₁ d₂ d₃ : ℝ) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsSymm) : (isotropicInvariantGrad d₁ d₂ d₃ B).IsSymm := by
  have hBinv : B⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hB.eq]
  rw [isotropicInvariantGrad_def]
  exact ((Matrix.isSymm_one.smul d₁).add
    (((Matrix.isSymm_one.smul _).sub hB).smul d₂)).add ((hBinv.smul B.det).smul d₃)
/-- Coleman-Noll representation (`eq:Colemann_Noll_1`). -/
theorem two_smul_isotropicInvariantGrad_mul (d₁ d₂ d₃ : ℝ)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit B.det) :
    (2 : ℝ) • (isotropicInvariantGrad d₁ d₂ d₃ B * B) =
      (2 : ℝ) • (d₁ • B + d₂ • (Elasticity.tensorInvariant1 B • B - B * B) +
        d₃ • (B.det • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  rw [isotropicInvariantGrad_def]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.nonsing_inv_mul B hB]
/-- Fréchet derivative of `I₁(B) = tr(B)` in the Frobenius inner product. -/
theorem hasFDerivAt_tensorInvariant1 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    HasFDerivAt (Elasticity.tensorInvariant1 : Matrix ι ι ℝ → ℝ)
      (frobeniusPairingCLM (1 : Matrix ι ι ℝ)) B := by
  have hlin : (Elasticity.tensorInvariant1 : Matrix ι ι ℝ → ℝ) =
      frobeniusPairingCLM (1 : Matrix ι ι ℝ) := by
    funext M; rw [Elasticity.tensorInvariant1_def, frobeniusPairingCLM_apply,
      frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, Matrix.one_mul]
  rw [hlin]; exact (frobeniusPairingCLM (1 : Matrix ι ι ℝ)).hasFDerivAt
private lemma hasFDerivAt_trace_mul_self {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ (M * M).trace)
      (frobeniusPairingCLM ((2 : ℝ) • Bᵀ)) B := by
  have hfun : (fun M : Matrix ι ι ℝ ↦ (M * M).trace) =
      fun M ↦ ∑ i : ι, ∑ j : ι, M i j * M j i := by
    funext M; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hsum : HasFDerivAt (fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, M i j * M j i)
      (∑ i : ι, ∑ j : ι, (B i j • entryCLM j i + B j i • entryCLM i j)) B :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (entryCLM i j).hasFDerivAt.mul (entryCLM j i).hasFDerivAt
  rw [hfun]; refine hsum.congr_fderiv ?_; ext H
  change (∑ i : ι, ∑ j : ι, (B i j • entryCLM j i + B j i • entryCLM i j)) H =
    ⟪(2 : ℝ) • Bᵀ, H⟫_ℝ
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, entryCLM_apply,
    frobenius_real_inner_eq_sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ B i j * H j i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, transpose_apply]; ring
/-- Fréchet derivative of `I₂(B) = ½(tr(B)² - tr(B²))` in the Frobenius inner product. -/
theorem hasFDerivAt_tensorInvariant2 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    HasFDerivAt (Elasticity.tensorInvariant2 : Matrix ι ι ℝ → ℝ)
      (frobeniusPairingCLM (Elasticity.tensorInvariant1 B • (1 : Matrix ι ι ℝ) - Bᵀ)) B := by
  have hfun : (Elasticity.tensorInvariant2 : Matrix ι ι ℝ → ℝ) =
      fun M ↦ (1 / 2 : ℝ) * (Elasticity.tensorInvariant1 M ^ 2 - (M * M).trace) := by
    funext M; rw [Elasticity.tensorInvariant2_def, Elasticity.tensorInvariant1_def]
  rw [hfun]
  refine ((((hasFDerivAt_tensorInvariant1 B).pow 2).fun_sub
    (hasFDerivAt_trace_mul_self B)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_; ext H
  simp only [smul_apply, sub_apply, frobeniusPairingCLM_apply, smul_eq_mul, nsmul_eq_mul]
  rw [inner_sub_left, frobenius_inner_smul_left, frobenius_inner_smul_left]
  simp only [starRingEnd_apply, star_trivial, Nat.cast_ofNat]; ring
/-- Fréchet derivative of `det` in the Frobenius inner product via `Matrix.hasFDerivAt_det`. -/
theorem hasFDerivAt_det_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : IsUnit B.det) :
    HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ) (frobeniusPairingCLM (B.det • B⁻¹ᵀ)) B := by
  refine ((hasFDerivAt_det_pi hB).comp B matrixToPiCLM.hasFDerivAt).congr_fderiv ?_; ext H
  change B.det * (B⁻¹ * ((Matrix.ofLinearEquiv ℝ) (matrixToPiCLM H))).trace = ⟪B.det • B⁻¹ᵀ, H⟫_ℝ
  have hof : (Matrix.ofLinearEquiv ℝ) (matrixToPiCLM H) = H := rfl
  rw [hof, frobenius_inner_smul_left, RCLike.conj_to_real,
    frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]
/-- Exact chain-rule verification of Eq. `\label{eq:Colemann_Noll_1}`. -/
theorem hasFDerivAt_isotropicInvariantFun
    {f : ℝ × ℝ × ℝ → ℝ} {d₁ d₂ d₃ : ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB_symm : B.IsSymm) (hB_det : IsUnit B.det)
    (hf : HasFDerivAt f
      (d₁ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        d₂ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        d₃ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (Elasticity.tensorInvariant1 B, Elasticity.tensorInvariant2 B, B.det)) :
    HasFDerivAt
      (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        f (Elasticity.tensorInvariant1 M, Elasticity.tensorInvariant2 M, M.det))
      (frobeniusPairingCLM (isotropicInvariantGrad d₁ d₂ d₃ B)) B := by
  have htuple := (hasFDerivAt_tensorInvariant1 B).prodMk
    ((hasFDerivAt_tensorInvariant2 B).prodMk (hasFDerivAt_det_frobenius hB_det))
  refine (hf.comp B htuple).congr_fderiv ?_; ext H
  have hBinv : B⁻¹ᵀ = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, hB_symm.eq]
  change d₁ * ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), H⟫_ℝ +
      d₂ * ⟪Elasticity.tensorInvariant1 B • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Bᵀ, H⟫_ℝ +
      d₃ * ⟪B.det • B⁻¹ᵀ, H⟫_ℝ = ⟪isotropicInvariantGrad d₁ d₂ d₃ B, H⟫_ℝ
  rw [hB_symm.eq, hBinv, isotropicInvariantGrad_def, inner_add_left, inner_add_left]
  simp only [frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
end ClausiusDuhemAndColemanNoll

/-! ### 3. Principle of Maximum Dissipation and KKT Optimality (Appendix A) -/

section MaximumDissipation
private lemma subgradient_le_of_convexOn_hasFDerivAt {ι : Type*} [Fintype ι]
    {s : Set (Matrix ι ι ℝ × ℝ)} {Φ : Matrix ι ι ℝ × ℝ → ℝ}
    {ξ ξstar : Matrix ι ι ℝ × ℝ} {dΦ_ξ : Matrix ι ι ℝ} {dΦ_β : ℝ}
    (hconv : ConvexOn ℝ s Φ) (hx : ξ ∈ s) (hxstar : ξstar ∈ s)
    (hΦ : HasFDerivAt Φ
      ((frobeniusPairingCLM dΦ_ξ).comp (ContinuousLinearMap.fst ℝ (Matrix ι ι ℝ) ℝ) +
        dΦ_β • ContinuousLinearMap.snd ℝ (Matrix ι ι ℝ) ℝ) ξ) :
    ⟪dΦ_ξ, ξstar.1 - ξ.1⟫_ℝ + dΦ_β * (ξstar.2 - ξ.2) ≤ Φ ξstar - Φ ξ := by
  let v : Matrix ι ι ℝ × ℝ := ξstar - ξ; let line : ℝ → Matrix ι ι ℝ × ℝ := fun t ↦ ξ + t • v
  have hline : HasDerivAt line v 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h1; exact h1.const_add ξ
  have htend := (hΦ.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp [line])).tendsto_slope_zero_right
  rw [show (Φ ∘ line) 0 = Φ ξ by simp [line]] at htend
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [Function.comp_apply, zero_add, smul_eq_mul]
  have hcomb : line t = (1 - t) • ξ + t • ξstar := by ext <;> simp [line, v] <;> ring
  have hineq := hconv.2 hx hxstar (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
  rw [← hcomb] at hineq; simp only [smul_eq_mul] at hineq
  calc t⁻¹ * (Φ (line t) - Φ ξ) ≤ t⁻¹ * (t * (Φ ξstar - Φ ξ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 ht.1.le)
    _ = Φ ξstar - Φ ξ := by field_simp [ht.1.ne']
/-- Principle of maximum plastic dissipation under convex differentiable yield function `Φ` and
KKT complementarity (`eq:evolution_laws_1`–`2`). -/
theorem maximum_dissipation_of_kkt {ι : Type*} [Fintype ι]
    {s : Set (Matrix ι ι ℝ × ℝ)} {Φ : Matrix ι ι ℝ × ℝ → ℝ}
    {ξ ξstar dp dΦ_ξ : Matrix ι ι ℝ} {β βstar zdot γdot dΦ_β : ℝ}
    (hconv : ConvexOn ℝ s Φ) (hx : (ξ, β) ∈ s) (hxstar : (ξstar, βstar) ∈ s)
    (hΦ : HasFDerivAt Φ
      ((frobeniusPairingCLM dΦ_ξ).comp (ContinuousLinearMap.fst ℝ (Matrix ι ι ℝ) ℝ) +
        dΦ_β • ContinuousLinearMap.snd ℝ (Matrix ι ι ℝ) ℝ) (ξ, β))
    (hdp : dp = γdot • dΦ_ξ) (hzdot : zdot = -(γdot * dΦ_β))
    (hKT : Elasticity.IsKuhnTuckerPlastic γdot (Φ (ξ, β))) (hΦstar : Φ (ξstar, βstar) ≤ 0) :
    0 ≤ ⟪ξ - ξstar, dp⟫_ℝ - (β - βstar) * zdot := by
  obtain ⟨hγ, _, hcomp⟩ := (Elasticity.isKuhnTuckerPlastic_iff γdot (Φ (ξ, β))).1 hKT
  have hγ_ineq := mul_le_mul_of_nonneg_left (subgradient_le_of_convexOn_hasFDerivAt
    (ξ := (ξ, β)) (ξstar := (ξstar, βstar)) hconv hx hxstar hΦ) hγ
  have hrhs : γdot * (Φ (ξstar, βstar) - Φ (ξ, β)) ≤ 0 := by
    rw [mul_sub, hcomp, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hγ hΦstar
  have hlhs : ⟪ξ - ξstar, dp⟫_ℝ - (β - βstar) * zdot =
      -(γdot * (⟪dΦ_ξ, ξstar - ξ⟫_ℝ + dΦ_β * (βstar - β))) := by
    rw [hdp, hzdot, real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
      show ξ - ξstar = -(ξstar - ξ) by abel, inner_neg_right]; ring
  linarith
/-- Nonnegativity of plastic dissipation (`eq:CD_23`) under KKT complementarity when
`Φ (0, 0) ≤ 0` and `0 ≤ Jp`. -/
theorem plasticDissipation_nonneg_of_kkt {ι : Type*} [Fintype ι]
    {s : Set (Matrix ι ι ℝ × ℝ)} {Φ : Matrix ι ι ℝ × ℝ → ℝ}
    {ξ dp dΦ_ξ : Matrix ι ι ℝ} {Jp β zdot γdot dΦ_β : ℝ}
    (hconv : ConvexOn ℝ s Φ) (hx : (ξ, β) ∈ s) (h0 : (0, 0) ∈ s)
    (hΦ : HasFDerivAt Φ
      ((frobeniusPairingCLM dΦ_ξ).comp (ContinuousLinearMap.fst ℝ (Matrix ι ι ℝ) ℝ) +
        dΦ_β • ContinuousLinearMap.snd ℝ (Matrix ι ι ℝ) ℝ) (ξ, β))
    (hdp : dp = γdot • dΦ_ξ) (hzdot : zdot = -(γdot * dΦ_β))
    (hKT : Elasticity.IsKuhnTuckerPlastic γdot (Φ (ξ, β)))
    (hΦ0 : Φ (0, 0) ≤ 0) (hJp : 0 ≤ Jp) : 0 ≤ plasticDissipation Jp ξ β dp zdot := by
  have hmax := maximum_dissipation_of_kkt hconv hx h0 hΦ hdp hzdot hKT hΦ0
  simp only [sub_zero] at hmax; rw [plasticDissipation_def]; exact mul_nonneg hJp hmax
end MaximumDissipation

/-! ### 4. Section 6 Hencky-Hardening Energy and Modified Cam-Clay Model -/

section HenckyAndCamClay
/-- Section 6 compressible decoupled Hencky-hardening stored energy (`eq:strain_energy`). -/
noncomputable def henckyHardeningEnergy
    (K G H κ α : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) : ℝ :=
  (K / 2) * (εe.trace) ^ 2 + (3 / 2 : ℝ) * G * (Real.sqrt (2 / 3) * deviatoricNorm εe) ^ 2 +
    (H / 2) * (z ^ 2 + (κ / α) * (Real.exp (-α * z) - 1) ^ 2)
theorem henckyHardeningEnergy_def (K G H κ α : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) :
    henckyHardeningEnergy K G H κ α εe z = (K / 2) * (εe.trace) ^ 2 +
      (3 / 2 : ℝ) * G * (Real.sqrt (2 / 3) * deviatoricNorm εe) ^ 2 +
      (H / 2) * (z ^ 2 + (κ / α) * (Real.exp (-α * z) - 1) ^ 2) := by rfl
/-- Simplified quadratic-plus-hardening expression of `henckyHardeningEnergy`. -/
theorem henckyHardeningEnergy_eq (K G H κ α : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) :
    henckyHardeningEnergy K G H κ α εe z =
      (K / 2) * (εe.trace) ^ 2 + G * (deviatoricNorm εe) ^ 2 +
        (H / 2) * (z ^ 2 + (κ / α) * (Real.exp (-α * z) - 1) ^ 2) := by
  rw [henckyHardeningEnergy_def, mul_pow, Real.sq_sqrt (by norm_num)]; ring
/-- Nonnegativity of `henckyHardeningEnergy` for `K, G, H, κ ≥ 0`, `α > 0`. -/
theorem henckyHardeningEnergy_nonneg {K G H κ α : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hH : 0 ≤ H) (hκ : 0 ≤ κ) (hα : 0 < α) (εe : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) :
    0 ≤ henckyHardeningEnergy K G H κ α εe z := by
  rw [henckyHardeningEnergy_eq]; positivity
/-- Vanishing of `henckyHardeningEnergy` at `εe = 0, z = 0`. -/
@[simp] theorem henckyHardeningEnergy_zero (K G H κ α : ℝ) :
    henckyHardeningEnergy K G H κ α 0 0 = 0 := by
  simp [henckyHardeningEnergy_eq, deviatoricNorm_def]
private noncomputable def devFin3CLM :=
  LinearMap.mkContinuous
    ({ toFun := Elasticity.deviatoric, map_add' := Elasticity.deviatoric_add,
       map_smul' := fun c A ↦ Elasticity.deviatoric_smul c A } :
      Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    1 (fun A ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖Elasticity.deviatoric A‖ ^ 2 ≤ ‖A‖ ^ 2
      have hsq := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric A
      have htr_nn : 0 ≤ (Fintype.card (Fin 3) : ℝ)⁻¹ * A.trace ^ 2 := by positivity
      linarith)
private lemma devFin3CLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) :
    devFin3CLM M = Elasticity.deviatoric M := by rfl
private lemma hasFDerivAt_norm_sq_frob (X : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun Y : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖Y‖ ^ 2)
      (frobeniusPairingCLM ((2 : ℝ) • X)) X := by
  have hfun : (fun Y : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖Y‖ ^ 2) =
      fun Y ↦ ∑ i : Fin 3, ∑ j : Fin 3, Y i j * Y i j := by
    funext Y; rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  have hsum : HasFDerivAt
      (fun Y : Matrix (Fin 3) (Fin 3) ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, Y i j * Y i j)
      (∑ i : Fin 3, ∑ j : Fin 3, (X i j • entryCLM i j + X i j • entryCLM i j)) X :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (entryCLM i j).hasFDerivAt.mul (entryCLM i j).hasFDerivAt
  rw [hfun]; refine hsum.congr_fderiv ?_; ext H
  change (∑ i : Fin 3, ∑ j : Fin 3, (X i j • entryCLM i j + X i j • entryCLM i j)) H =
    ⟪(2 : ℝ) • X, H⟫_ℝ
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, entryCLM_apply,
    frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]; ring
/-- Exact Fréchet derivative of `henckyHardeningEnergy` with respect to `εe`. -/
theorem hasFDerivAt_henckyHardeningEnergy_strain
    (K G H κ α : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) :
    HasFDerivAt (fun ε ↦ henckyHardeningEnergy K G H κ α ε z)
      (frobeniusPairingCLM ((K * εe.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 * G) • Elasticity.deviatoric εe)) εe := by
  have hfun : (fun ε ↦ henckyHardeningEnergy K G H κ α ε z) =
      fun ε ↦ (K / 2) * Elasticity.tensorInvariant1 ε ^ 2 + G * ‖devFin3CLM ε‖ ^ 2 +
        (H / 2) * (z ^ 2 + (κ / α) * (Real.exp (-α * z) - 1) ^ 2) := by
    funext ε; rw [henckyHardeningEnergy_eq, Elasticity.tensorInvariant1_def, deviatoricNorm_def]
    rfl
  rw [hfun]
  have htr := ((hasFDerivAt_tensorInvariant1 εe).pow 2).const_mul (K / 2)
  have hdev := ((hasFDerivAt_norm_sq_frob (Elasticity.deviatoric εe)).comp εe
    devFin3CLM.hasFDerivAt).const_mul G
  refine ((htr.fun_add hdev).add_const _).congr_fderiv ?_; ext M
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, devFin3CLM_apply,
    frobeniusPairingCLM_apply, smul_eq_mul, nsmul_eq_mul]
  rw [inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    frobenius_inner_smul_left, Elasticity.tensorInvariant1_def,
    ← Elasticity.frobenius_inner_deviatoric_left]
  simp only [starRingEnd_apply, star_trivial, Nat.cast_ofNat]; ring
/-- For symmetric `εe`, the Hencky strain-energy derivative equals
`isotropicElasticity K G : εe`. -/
theorem hasFDerivAt_henckyHardeningEnergy_strain_of_isSymm
    (K G H κ α : ℝ) {εe : Matrix (Fin 3) (Fin 3) ℝ} (hε : εe.IsSymm) (z : ℝ) :
    HasFDerivAt (fun ε ↦ henckyHardeningEnergy K G H κ α ε z)
      (frobeniusPairingCLM (Elasticity.applyMatrix (Elasticity.isotropicElasticity K G) εe))
      εe := by
  rw [Elasticity.isotropicElasticity_apply_symm_eq K G hε]
  exact hasFDerivAt_henckyHardeningEnergy_strain K G H κ α εe z
/-- Hardening conjugate stress law `β^ζ = ∂Ψtilde / ∂z` for `henckyHardeningEnergy` (`α ≠ 0`). -/
theorem hasDerivAt_henckyHardeningEnergy_hardening
    (K G H κ α : ℝ) (hα : α ≠ 0) (εe : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) :
    HasDerivAt (fun s ↦ henckyHardeningEnergy K G H κ α εe s)
      (H * (z - κ * (Real.exp (-α * z) - 1) * Real.exp (-α * z))) z := by
  have hfun : (fun s ↦ henckyHardeningEnergy K G H κ α εe s) =
      fun s ↦ ((K / 2) * εe.trace ^ 2 + G * deviatoricNorm εe ^ 2) +
        (H / 2) * (s ^ 2 + (κ / α) * (Real.exp (-α * s) - 1) ^ 2) := by
    funext s; rw [henckyHardeningEnergy_eq]
  rw [hfun]
  have hz2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * z) z := by
    convert hasDerivAt_pow 2 z using 1; norm_num
  have hexp : HasDerivAt (fun s ↦ Real.exp (-α * s) - 1) (-α * Real.exp (-α * z)) z := by
    simpa only [mul_one, mul_comm] using ((hasDerivAt_id' z).const_mul (-α)).exp.sub_const 1
  have hall := ((hz2.fun_add ((hexp.pow 2).const_mul (κ / α))).const_mul (H / 2)).const_add
    ((K / 2) * εe.trace ^ 2 + G * deviatoricNorm εe ^ 2)
  convert hall using 1; field_simp [hα]; ring
/-- Stress-free intermediate configuration property (Section 4.2, lines 1181–1186). -/
theorem intermediate_stress_free_of_logarithmicStrain_eq_zero (K G : ℝ) :
    let be : Matrix (Fin 3) (Fin 3) ℝ := 1
    let ζ := Elasticity.applyMatrix (Elasticity.isotropicElasticity K G) (logarithmicStrain be)
    ζ = 0 ∧ (elasticJacobian be)⁻¹ • ζ = 0 ∧
      semiKirchhoffStress (elasticJacobian be) (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simp [logarithmicStrain_one, Elasticity.applyMatrix_zero_right, semiKirchhoffStress_def]
/-- Equivalence between `modifiedCamClayYield` (`eq:MCC`) and `Elasticity.j2YieldFunction`. -/
theorem modifiedCamClayYield_eq_j2YieldFunction
    (m p₀c : ℝ) {ξ : Matrix (Fin 3) (Fin 3) ℝ} (hξ : ξ.IsSymm) (β : ℝ) :
    modifiedCamClayYield m p₀c ξ β =
      (Elasticity.j2YieldFunction ξ 0 / m) ^ 2 + meanStress ξ * (meanStress ξ - (p₀c + β)) := by
  rw [modifiedCamClayYield_def, Elasticity.j2YieldFunction_eq_sqrt_frobenius hξ 0, sub_zero,
    vonMisesStress_def, deviatoricNorm_def]
/-- Hydrostatic specialization `Φ(p • 1, β) = p * (p - (p₀c + β))` (`dev ξ = 0`). -/
theorem modifiedCamClayYield_hydrostatic (m p₀c p β : ℝ) :
    modifiedCamClayYield m p₀c (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) β = p * (p - (p₀c + β)) := by
  have hp : meanStress (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = p := by
    rw [meanStress_def, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; ring
  have hq : vonMisesStress (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    rw [vonMisesStress_def, deviatoricNorm_def, Elasticity.deviatoric_smul,
      Elasticity.deviatoric_one, smul_zero, norm_zero, mul_zero]
  rw [modifiedCamClayYield_def, hp, hq, zero_div, sq, mul_zero, zero_add]
/-- Critical-state gradient `∂Φ/∂ξ` of `modifiedCamClayYield m p₀c · β`. -/
noncomputable def mccStressGrad
    (m p₀c : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (3 / m ^ 2) • Elasticity.deviatoric ξ +
    ((1 / 3 : ℝ) * (2 * meanStress ξ - (p₀c + β))) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem mccStressGrad_def (m p₀c : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) :
    mccStressGrad m p₀c ξ β = (3 / m ^ 2) • Elasticity.deviatoric ξ +
      ((1 / 3 : ℝ) * (2 * meanStress ξ - (p₀c + β))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Exact Fréchet derivative of `modifiedCamClayYield` with respect to `ξ`. -/
theorem hasFDerivAt_modifiedCamClayYield (m p₀c : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) :
    HasFDerivAt (fun τ ↦ modifiedCamClayYield m p₀c τ β)
      (frobeniusPairingCLM (mccStressGrad m p₀c ξ β)) ξ := by
  have hfun : (fun τ ↦ modifiedCamClayYield m p₀c τ β) = fun τ ↦
      (3 / (2 * m ^ 2)) * ‖devFin3CLM τ‖ ^ 2 + ((1 / 3 : ℝ) * Elasticity.tensorInvariant1 τ) *
        ((1 / 3 : ℝ) * Elasticity.tensorInvariant1 τ - (p₀c + β)) := by
    funext τ
    rw [modifiedCamClayYield_def, vonMisesStress_def, deviatoricNorm_def, meanStress_def,
      Elasticity.tensorInvariant1_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    change _ = (3 / (2 * m ^ 2)) * ‖Elasticity.deviatoric τ‖ ^ 2 + _; ring
  rw [hfun]
  have hdev := ((hasFDerivAt_norm_sq_frob (Elasticity.deviatoric ξ)).comp ξ
    devFin3CLM.hasFDerivAt).const_mul (3 / (2 * m ^ 2))
  have hp := (hasFDerivAt_tensorInvariant1 ξ).const_mul (1 / 3 : ℝ)
  refine (hdev.fun_add (hp.fun_mul (hp.sub_const (p₀c + β)))).congr_fderiv ?_; ext M
  change (3 / (2 * m ^ 2)) * ⟪(2 : ℝ) • Elasticity.deviatoric ξ, Elasticity.deviatoric M⟫_ℝ +
      ((1 / 3 * Elasticity.tensorInvariant1 ξ) *
          (1 / 3 * ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), M⟫_ℝ) +
        (1 / 3 * Elasticity.tensorInvariant1 ξ - (p₀c + β)) *
          (1 / 3 * ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), M⟫_ℝ)) =
    ⟪mccStressGrad m p₀c ξ β, M⟫_ℝ
  rw [mccStressGrad_def, inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    frobenius_inner_smul_left, ← Elasticity.frobenius_inner_deviatoric_left, meanStress_def,
    Elasticity.tensorInvariant1_def]
  simp only [starRingEnd_apply, star_trivial]; ring
/-- Volumetric part `tr(∂Φ/∂ξ) = 2p - (p₀c + β)` of the MCC stress gradient. -/
theorem trace_mccStressGrad (m p₀c : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) :
    (mccStressGrad m p₀c ξ β).trace = 2 * meanStress ξ - (p₀c + β) := by
  rw [mccStressGrad_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Elasticity.trace_deviatoric, Matrix.trace_one, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  simp only [Fintype.card_fin, Nat.cast_ofNat]; ring
/-- Critical-state line characterization for Modified Cam-Clay: at `p = (p₀c + β) / 2` with
`0 < m`, `Φ = 0 ↔ q = m * |(p₀c + β) / 2|` and `tr(∂Φ/∂ξ) = 0`. -/
theorem modifiedCamClayYield_criticalState_iff {m p₀c β : ℝ} (hm : 0 < m)
    {ξ : Matrix (Fin 3) (Fin 3) ℝ} (hp : meanStress ξ = (p₀c + β) / 2) :
    (modifiedCamClayYield m p₀c ξ β = 0 ↔ vonMisesStress ξ = m * |(p₀c + β) / 2|) ∧
      (mccStressGrad m p₀c ξ β).trace = 0 := by
  have hq_nn : 0 ≤ vonMisesStress ξ := by
    rw [vonMisesStress_def, deviatoricNorm_def]; positivity
  refine ⟨?_, by rw [trace_mccStressGrad, hp]; ring⟩
  rw [modifiedCamClayYield_def, hp, show ((p₀c + β) / 2) * ((p₀c + β) / 2 - (p₀c + β)) =
    -(((p₀c + β) / 2) ^ 2) by ring, ← sub_eq_add_neg, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs,
    abs_of_nonneg (div_nonneg hq_nn hm.le)]
  exact ⟨fun h ↦ by calc vonMisesStress ξ = m * (vonMisesStress ξ / m) := by field_simp [hm.ne']
      _ = m * |(p₀c + β) / 2| := by rw [h], fun h ↦ by rw [h]; field_simp [hm.ne']⟩
end HenckyAndCamClay

end FrobeniusThermodynamics
end Papers.arxiv_2603_08220
