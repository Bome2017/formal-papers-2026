module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Goodman, Leonardo Colombo, Juan
   Giribet, "Observer-Based Estimation and Hydrostatic Inertia Modeling for Cooperative
   Transport of Variable-Inertia Loads with Quadrotors", arXiv:2602.24260 (v1),
   https://arxiv.org/abs/2602.24260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_24260.HydrostaticInertia
public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Body-Frame Navier–Stokes Transformation and Hydrostatic Equilibrium

Formalizes the multivariable PDE transformation from inertial to body-frame Navier–Stokes
equations and the hydrostatic equilibrium reduction from Section III-B (compiled LaTeX
Eqs. (30)–(34), accounting for the unlabelled Eq. (8) for $\Xi_j$ and the unnumbered `equation*`
parallel-axis theorem) of `arXiv:2602.24260v1` under standard Lean axioms on the canonical
Euclidean carrier `Vec3 := EuclideanSpace ℝ (Fin 3)` reusing `TauCeti.PDE.directionalConvection`,
`TauCeti.PDE.pointwiseDiv`, and `EuclideanSpace.divergence`:

1. **Euclidean carriers and rigid-body isometries**: `Vec3`, `matToVec3`, `e3Vec3`,
   `crossProduct3D`, `rotLinearIsometryEquiv`, and `bodyToInertialAffineIsometryEquiv`.
2. **Body-frame fields and PDE transformation lemmas**: `bodyPressure`, `bodyRelativeVel`,
   `SatisfiesInertialNavierStokesAt`, `gradient_bodyPressure_eq`,
   `divergence_bodyRelativeVel_eq`, `pointwiseDiv_bodyRelativeVel_eq`,
   `laplacian_bodyRelativeVel_eq`, and `materialDeriv_bodyRelativeVel_eq`.
3. **Body-frame Navier–Stokes, hydrostatic balance, and planar isobars**:
   `navierStokes_bodyFrame_eq`, `hydrostatic_pressure_balance_of_rest`,
   `hydrostatic_pressure_eq_affine_of_gravityDominated`, and `isobaric_sublevel_eq_fluidRegion`.
4. **Gravity-factor discrepancy counterexample and joint intended-domain witness**:
   `errata_ns_gravity_factor_counterexample`, `witnessAttachmentPoints`, and
   `cooperative_transport_intended_domain_witness`. -/

public section

noncomputable section

namespace Papers.arxiv_2602_24260

open Filter Matrix MeasureTheory Topology
open scoped Matrix RealInnerProductSpace

/-! ## 1. Euclidean 3-Space Helpers and Rigid-Body Isometries -/

/-- Canonical three-dimensional Euclidean inner product space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_vec3_eq_dotProduct (x y : Vec3) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Matrix action $M x$ on `Vec3`. -/
def matToVec3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)

theorem matToVec3_def (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    matToVec3 M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by rfl

@[simp]
theorem ofLp_matToVec3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    (matToVec3 M x).ofLp = M *ᵥ x.ofLp := by rfl

@[simp]
theorem matToVec3_zero_vec (M : Matrix (Fin 3) (Fin 3) ℝ) : matToVec3 M 0 = 0 := by
  rw [matToVec3_def, WithLp.ofLp_zero, mulVec_zero]
  rfl

@[simp]
theorem matToVec3_one (x : Vec3) : matToVec3 1 x = x := by
  rw [matToVec3_def, one_mulVec]

theorem matToVec3_add (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Vec3) :
    matToVec3 M (x + y) = matToVec3 M x + matToVec3 M y := by
  rw [matToVec3_def, matToVec3_def, matToVec3_def, WithLp.ofLp_add, mulVec_add]
  rfl

theorem matToVec3_sub (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Vec3) :
    matToVec3 M (x - y) = matToVec3 M x - matToVec3 M y := by
  rw [matToVec3_def, matToVec3_def, matToVec3_def, WithLp.ofLp_sub, mulVec_sub]
  rfl

theorem matToVec3_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (x : Vec3) :
    matToVec3 M (c • x) = c • matToVec3 M x := by
  rw [matToVec3_def, matToVec3_def, WithLp.ofLp_smul, mulVec_smul]
  rfl

theorem matToVec3_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    matToVec3 (A * B) x = matToVec3 A (matToVec3 B x) := by
  rw [matToVec3_def, matToVec3_def, matToVec3_def, mulVec_mulVec]

/-- Vertical unit basis vector $e_3 \in \mathbb{R}^3$ as an element of `Vec3`. -/
def e3Vec3 : Vec3 :=
  WithLp.toLp 2 e3Vec

theorem e3Vec3_def : e3Vec3 = WithLp.toLp 2 e3Vec := by rfl

theorem matToVec3_transpose_e3Vec3 (RL : Matrix (Fin 3) (Fin 3) ℝ) :
    matToVec3 RLᵀ e3Vec3 = -bodyGravityDirVec3 RL := by
  rw [matToVec3_def, e3Vec3_def, bodyGravityDirVec3_def, bodyGravityDir_def]
  ext i
  simp

/-- Three-dimensional Euclidean cross product $a \times b$ on `Vec3`. -/
def crossProduct3D (a b : Vec3) : Vec3 :=
  WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)

@[local simp]
private lemma crossProduct3D_apply_zero (a b : Vec3) :
    crossProduct3D a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [crossProduct3D, cross_apply]

@[local simp]
private lemma crossProduct3D_apply_one (a b : Vec3) :
    crossProduct3D a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [crossProduct3D, cross_apply]

@[local simp]
private lemma crossProduct3D_apply_two (a b : Vec3) :
    crossProduct3D a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [crossProduct3D, cross_apply]

@[local simp]
private lemma crossProduct3D_zero_right (a : Vec3) : crossProduct3D a 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[local simp]
private lemma crossProduct3D_zero_left (b : Vec3) : crossProduct3D 0 b = 0 := by
  ext i
  fin_cases i <;> simp

private def matToVec3CLM (M : Matrix (Fin 3) (Fin 3) ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := matToVec3 M
      map_add' := matToVec3_add M
      map_smul' := fun c x ↦ by simp [matToVec3_smul] }

private lemma matToVec3CLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    matToVec3CLM M x = matToVec3 M x := rfl

private def crossProduct3DCLM (Ω : Vec3) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := crossProduct3D Ω
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private lemma crossProduct3DCLM_apply (Ω x : Vec3) :
    crossProduct3DCLM Ω x = crossProduct3D Ω x := rfl

private lemma inner_matToVec3_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Vec3) :
    ⟪matToVec3 Mᵀ x, y⟫ = ⟪x, matToVec3 M y⟫ := by
  rw [inner_vec3_eq_dotProduct, inner_vec3_eq_dotProduct, ofLp_matToVec3, ofLp_matToVec3,
    mulVec_transpose, dotProduct_mulVec]

/-- For $R_L \in \mathrm{SO}(3)$, $r \mapsto R_L r$ is a linear isometry equivalence of `Vec3`. -/
def rotLinearIsometryEquiv (RL : Matrix (Fin 3) (Fin 3) ℝ)
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  LinearIsometryEquiv.mk
    { toFun := matToVec3 RL
      invFun := matToVec3 RLᵀ
      map_add' := matToVec3_add RL
      map_smul' := fun c x ↦ by simp [matToVec3_smul]
      left_inv := fun x ↦ by
        have hRtR : RLᵀ * RL = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hRL.1
        rw [← matToVec3_mul, hRtR, matToVec3_one]
      right_inv := fun x ↦ by
        have hRRt : RL * RLᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hRL.1
        rw [← matToVec3_mul, hRRt, matToVec3_one] }
    (fun x ↦ by
      have hRtR : RLᵀ * RL = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hRL.1
      change ‖matToVec3 RL x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← inner_matToVec3_transpose, ← matToVec3_mul, hRtR,
        matToVec3_one])

@[simp]
theorem rotLinearIsometryEquiv_apply (RL : Matrix (Fin 3) (Fin 3) ℝ)
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (r : Vec3) :
    rotLinearIsometryEquiv RL hRL r = matToVec3 RL r := by rfl

/-- For $x_L \in \mathbb{R}^3$ and $R_L \in \mathrm{SO}(3)$, the rigid-body coordinate map
$r \mapsto x_L + R_L r$ is an affine isometry equivalence of `Vec3`. -/
def bodyToInertialAffineIsometryEquiv (xL : Vec3) (RL : Matrix (Fin 3) (Fin 3) ℝ)
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Vec3 ≃ᵃⁱ[ℝ] Vec3 :=
  (rotLinearIsometryEquiv RL hRL).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ xL)

@[simp]
theorem bodyToInertialAffineIsometryEquiv_apply (xL : Vec3) (RL : Matrix (Fin 3) (Fin 3) ℝ)
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (r : Vec3) :
    bodyToInertialAffineIsometryEquiv xL RL hRL r = xL + matToVec3 RL r := by
  change matToVec3 RL r + xL = xL + matToVec3 RL r
  exact add_comm _ _

/-! ## 2. Body-Frame Fields and Multivariable PDE Transformation Lemmas -/

/-- Body-frame pressure field $\tilde{P}(r, t) := P(x_L(t) + R_L(t) r, t)$ (Section III-B). -/
def bodyPressure (P : Vec3 → ℝ → ℝ) (xL : ℝ → Vec3) (RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (r : Vec3) (t : ℝ) : ℝ :=
  P (xL t + matToVec3 (RL t) r) t

theorem bodyPressure_def (P : Vec3 → ℝ → ℝ) (xL : ℝ → Vec3)
    (RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (r : Vec3) (t : ℝ) :
    bodyPressure P xL RL r t = P (xL t + matToVec3 (RL t) r) t := by rfl

/-- Body-frame relative fluid velocity
$u(r, t) := R_L(t)^T (v(x_L(t) + R_L(t) r, t) - \dot{x}_L(t)) - \Omega_L(t) \times r$
(Section III-B, Eq. (32)). -/
def bodyRelativeVel (v : Vec3 → ℝ → Vec3) (xL xL' ΩL : ℝ → Vec3)
    (RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (r : Vec3) (t : ℝ) : Vec3 :=
  matToVec3 (RL t)ᵀ (v (xL t + matToVec3 (RL t) r) t - xL' t) -
    crossProduct3D (ΩL t) r

theorem bodyRelativeVel_def (v : Vec3 → ℝ → Vec3) (xL xL' ΩL : ℝ → Vec3)
    (RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (r : Vec3) (t : ℝ) :
    bodyRelativeVel v xL xL' ΩL RL r t =
      matToVec3 (RL t)ᵀ (v (xL t + matToVec3 (RL t) r) t - xL' t) -
        crossProduct3D (ΩL t) r := by rfl

/-- Incompressible inertial-frame Navier–Stokes momentum equation at $(x, t)$:
$\partial_t v + (v \cdot \nabla) v = -\frac{1}{\rho}\nabla P + \nu \Delta v - g e_3$
(Section III-B, Eq. (31)). -/
def SatisfiesInertialNavierStokesAt (ρ ν g : ℝ) (v : Vec3 → ℝ → Vec3) (P : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ) : Prop :=
  deriv (fun s ↦ v x s) t +
      TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t) x =
    -(1 / ρ) • gradient (fun y ↦ P y t) x +
      ν • Laplacian.laplacian (fun y ↦ v y t) x - g • e3Vec3

theorem satisfiesInertialNavierStokesAt_iff (ρ ν g : ℝ) (v : Vec3 → ℝ → Vec3) (P : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ) :
    SatisfiesInertialNavierStokesAt ρ ν g v P x t ↔
      deriv (fun s ↦ v x s) t +
          TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t) x =
        -(1 / ρ) • gradient (fun y ↦ P y t) x +
          ν • Laplacian.laplacian (fun y ↦ v y t) x - g • e3Vec3 := by
  rfl

/-- Gradient transformation of the body-frame pressure field:
$\nabla_r \tilde{P}(r, t) = R_L(t)^T \nabla_x P(x_L(t) + R_L(t) r, t)$. -/
theorem gradient_bodyPressure_eq {P : Vec3 → ℝ → ℝ} {xL : ℝ → Vec3}
    {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r : Vec3} {t : ℝ}
    (hP : DifferentiableAt ℝ (fun y ↦ P y t) (xL t + matToVec3 (RL t) r)) :
    gradient (fun r' ↦ bodyPressure P xL RL r' t) r =
      matToVec3 (RL t)ᵀ (gradient (fun y ↦ P y t) (xL t + matToVec3 (RL t) r)) := by
  let x := xL t + matToVec3 (RL t) r
  let g : Vec3 → Vec3 := fun r' ↦ xL t + matToVec3 (RL t) r'
  have hg : HasFDerivAt g (matToVec3CLM (RL t)) r := by
    simpa [g, matToVec3CLM_apply] using
      (hasFDerivAt_const (xL t) r).fun_add (matToVec3CLM (RL t)).hasFDerivAt
  have hP_fderiv :
      HasFDerivAt (fun y ↦ P y t)
        (InnerProductSpace.toDual ℝ Vec3 (gradient (fun y ↦ P y t) x)) x :=
    hP.hasGradientAt.hasFDerivAt
  have hcomp :
      HasFDerivAt (fun r' ↦ bodyPressure P xL RL r' t)
        ((InnerProductSpace.toDual ℝ Vec3 (gradient (fun y ↦ P y t) x)).comp
          (matToVec3CLM (RL t))) r := by
    simpa [bodyPressure, Function.comp_def, g, x] using hP_fderiv.comp r hg
  have hgrad_at :
      HasGradientAt (fun r' ↦ bodyPressure P xL RL r' t)
        (matToVec3 (RL t)ᵀ (gradient (fun y ↦ P y t) x)) r := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply, matToVec3CLM_apply, inner_matToVec3_transpose]
  exact hgrad_at.gradient

/-- Incompressibility / spatial-divergence preservation under the rigid-body coordinate
transformation $u(r, t) = R_L(t)^T (v(x_L(t) + R_L(t) r, t) - \dot{x}_L(t)) - \Omega_L(t) \times r$:
$\nabla_r \cdot u(r, t) =
  \nabla_x \cdot v(x_L(t) + R_L(t) r, t)$ (Section III-B, Eqs. (31)–(33)). -/
theorem divergence_bodyRelativeVel_eq {v : Vec3 → ℝ → Vec3} {xL xL' ΩL : ℝ → Vec3}
    {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r : Vec3} {t : ℝ}
    (hRL : RL t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hv : DifferentiableAt ℝ (fun y ↦ v y t) (xL t + matToVec3 (RL t) r)) :
    EuclideanSpace.divergence (fun r' ↦ bodyRelativeVel v xL xL' ΩL RL r' t) r =
      EuclideanSpace.divergence (fun y ↦ v y t) (xL t + matToVec3 (RL t) r) := by
  let x := xL t + matToVec3 (RL t) r
  let Lv : Vec3 →L[ℝ] Vec3 := fderiv ℝ (fun y ↦ v y t) x
  have haff : HasFDerivAt (fun r' ↦ xL t + matToVec3 (RL t) r') (matToVec3CLM (RL t)) r := by
    simpa [matToVec3CLM_apply] using
      (hasFDerivAt_const (xL t) r).fun_add (matToVec3CLM (RL t)).hasFDerivAt
  have hv_comp :
      HasFDerivAt (fun r' ↦ v (xL t + matToVec3 (RL t) r') t - xL' t)
        (Lv.comp (matToVec3CLM (RL t))) r := by
    simpa [Lv, x] using (hv.hasFDerivAt.comp r haff).fun_sub (hasFDerivAt_const (xL' t) r)
  have hu_fderiv :
      HasFDerivAt (fun r' ↦ bodyRelativeVel v xL xL' ΩL RL r' t)
        ((matToVec3CLM (RL t)ᵀ).comp (Lv.comp (matToVec3CLM (RL t))) -
          crossProduct3DCLM (ΩL t)) r := by
    have h1 := (matToVec3CLM (RL t)ᵀ).hasFDerivAt.comp r hv_comp
    have hfun :
        (fun r' ↦ bodyRelativeVel v xL xL' ΩL RL r' t) =
          fun r' ↦ matToVec3CLM (RL t)ᵀ (v (xL t + matToVec3 (RL t) r') t - xL' t) -
            crossProduct3DCLM (ΩL t) r' := by
      ext r'
      simp [bodyRelativeVel_def, matToVec3CLM_apply, crossProduct3DCLM_apply]
    rw [hfun]
    exact h1.fun_sub (crossProduct3DCLM (ΩL t)).hasFDerivAt
  have hcross_trace : LinearMap.trace ℝ Vec3 (crossProduct3DCLM (ΩL t)).toLinearMap = 0 := by
    have hf : fderiv ℝ (crossProduct3DCLM (ΩL t)) 0 = crossProduct3DCLM (ΩL t) :=
      (crossProduct3DCLM (ΩL t)).fderiv
    rw [← hf, ← EuclideanSpace.divergence_eq_linearMap_trace, EuclideanSpace.divergence_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [EuclideanSpace.coordPartialDeriv_def, hf, crossProduct3DCLM_apply]
    fin_cases i <;> simp
  have hconj_trace :
      LinearMap.trace ℝ Vec3
          ((matToVec3CLM (RL t)ᵀ).comp (Lv.comp (matToVec3CLM (RL t)))).toLinearMap =
        LinearMap.trace ℝ Vec3 Lv.toLinearMap := by
    have hRRt : (matToVec3CLM (RL t)).toLinearMap.comp (matToVec3CLM (RL t)ᵀ).toLinearMap =
        LinearMap.id := by
      ext z
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, matToVec3CLM_apply,
        ← matToVec3_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp hRL.1, matToVec3_one,
        LinearMap.id_apply]
    change LinearMap.trace ℝ Vec3
        ((matToVec3CLM (RL t)ᵀ).toLinearMap.comp (Lv.comp (matToVec3CLM (RL t))).toLinearMap) =
      LinearMap.trace ℝ Vec3 Lv.toLinearMap
    rw [LinearMap.trace_comp_comm' (Lv.comp (matToVec3CLM (RL t))).toLinearMap
      (matToVec3CLM (RL t)ᵀ).toLinearMap]
    change LinearMap.trace ℝ Vec3
        (Lv.toLinearMap.comp
          ((matToVec3CLM (RL t)).toLinearMap.comp (matToVec3CLM (RL t)ᵀ).toLinearMap)) =
      LinearMap.trace ℝ Vec3 Lv.toLinearMap
    rw [hRRt, LinearMap.comp_id]
  rw [EuclideanSpace.divergence_eq_linearMap_trace,
    EuclideanSpace.divergence_eq_linearMap_trace, hu_fderiv.fderiv]
  change LinearMap.trace ℝ Vec3
      (((matToVec3CLM (RL t)ᵀ).comp (Lv.comp (matToVec3CLM (RL t)))).toLinearMap -
        (crossProduct3DCLM (ΩL t)).toLinearMap) =
    LinearMap.trace ℝ Vec3 Lv.toLinearMap
  rw [map_sub, hcross_trace, sub_zero, hconj_trace]

/-- Pointwise divergence preservation under the rigid-body coordinate transformation, expressed via
`TauCeti.PDE.pointwiseDiv` (Section III-B, Eqs. (31)–(33)). -/
theorem pointwiseDiv_bodyRelativeVel_eq {v : Vec3 → ℝ → Vec3} {xL xL' ΩL : ℝ → Vec3}
    {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r : Vec3} {t : ℝ}
    (hRL : RL t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hv : DifferentiableAt ℝ (fun y ↦ v y t) (xL t + matToVec3 (RL t) r)) :
    TauCeti.PDE.pointwiseDiv (fun r' ↦ bodyRelativeVel v xL xL' ΩL RL r' t) r =
      TauCeti.PDE.pointwiseDiv (fun y ↦ v y t) (xL t + matToVec3 (RL t) r) := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    ← EuclideanSpace.divergence_eq_linearMap_trace,
    ← EuclideanSpace.divergence_eq_linearMap_trace]
  exact divergence_bodyRelativeVel_eq hRL hv

private lemma laplacian_clm_comp {L : Vec3 →L[ℝ] Vec3} {g : Vec3 → Vec3} {r : Vec3}
    (hg : ContDiffAt ℝ 2 g r) :
    Laplacian.laplacian (fun y ↦ L (g y)) r = L (Laplacian.laplacian g r) := by
  have hg_diff_ev : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ g y :=
    (hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))).mono fun y hy ↦
      hy.differentiableAt (by decide)
  have hfderiv_ev :
      (fderiv ℝ (fun y ↦ L (g y))) =ᶠ[𝓝 r]
        fun y ↦ (ContinuousLinearMap.compL ℝ Vec3 Vec3 Vec3 L) (fderiv ℝ g y) :=
    hg_diff_ev.mono fun y hy ↦ (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) r :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h2 :
      fderiv ℝ (fderiv ℝ (fun y ↦ L (g y))) r =
        (ContinuousLinearMap.compL ℝ Vec3 Vec3 Vec3 L).comp (fderiv ℝ (fderiv ℝ g) r) := by
    rw [hfderiv_ev.fderiv_eq]
    exact ((ContinuousLinearMap.compL ℝ Vec3 Vec3 Vec3 L).hasFDerivAt.comp r
      hdf.hasFDerivAt).fderiv
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply,
    TauCeti.traceL_apply, h2, map_sum]
  rfl

private lemma laplacian_add_of_contDiffAt {g₁ g₂ : Vec3 → Vec3} {r : Vec3}
    (hg₁ : ContDiffAt ℝ 2 g₁ r) (hg₂ : ContDiffAt ℝ 2 g₂ r) :
    Laplacian.laplacian (fun y ↦ g₁ y + g₂ y) r =
      Laplacian.laplacian g₁ r + Laplacian.laplacian g₂ r := by
  have h1_ev : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ g₁ y :=
    (hg₁.eventually (by decide : (2 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))).mono fun y hy ↦
      hy.differentiableAt (by decide)
  have h2_ev : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ g₂ y :=
    (hg₂.eventually (by decide : (2 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))).mono fun y hy ↦
      hy.differentiableAt (by decide)
  have hfderiv_ev :
      (fderiv ℝ (fun y ↦ g₁ y + g₂ y)) =ᶠ[𝓝 r] fun y ↦ fderiv ℝ g₁ y + fderiv ℝ g₂ y :=
    (h1_ev.and h2_ev).mono fun y ⟨hy₁, hy₂⟩ ↦ (hy₁.hasFDerivAt.add hy₂.hasFDerivAt).fderiv
  have hd1 : DifferentiableAt ℝ (fderiv ℝ g₁) r :=
    (hg₁.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g₂) r :=
    (hg₂.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h2 :
      fderiv ℝ (fderiv ℝ (fun y ↦ g₁ y + g₂ y)) r =
        fderiv ℝ (fderiv ℝ g₁) r + fderiv ℝ (fderiv ℝ g₂) r := by
    rw [hfderiv_ev.fderiv_eq]
    exact (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    h2, map_add]

private lemma laplacian_const_sub_clm (c : Vec3) (M : Vec3 →L[ℝ] Vec3) (r : Vec3) :
    Laplacian.laplacian (fun y ↦ c - M y) r = 0 := by
  have hfderiv : (fderiv ℝ (fun y ↦ c - M y)) = fun _ ↦ -M := by
    ext y w
    simp [((hasFDerivAt_const c y).fun_sub M.hasFDerivAt).fderiv]
  rw [TauCeti.laplacian_eq_traceL, hfderiv, fderiv_const_apply, map_zero]

/-- Laplacian transformation of the body-frame relative velocity field:
$\Delta_r u(r, t) = R_L(t)^T \Delta_x v(x_L(t) + R_L(t) r, t)$. -/
theorem laplacian_bodyRelativeVel_eq {v : Vec3 → ℝ → Vec3} {xL xL' ΩL : ℝ → Vec3}
    {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r : Vec3} {t : ℝ}
    (hRL : RL t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hv : ContDiffAt ℝ 2 (fun y ↦ v y t) (xL t + matToVec3 (RL t) r)) :
    Laplacian.laplacian (fun r' ↦ bodyRelativeVel v xL xL' ΩL RL r' t) r =
      matToVec3 (RL t)ᵀ
        (Laplacian.laplacian (fun y ↦ v y t) (xL t + matToVec3 (RL t) r)) := by
  let A := bodyToInertialAffineIsometryEquiv (xL t) (RL t) hRL
  let L := matToVec3CLM (RL t)ᵀ
  let g₁ : Vec3 → Vec3 := fun r' ↦ L (v (A r') t)
  let g₂ : Vec3 → Vec3 := fun r' ↦ (-L (xL' t)) - crossProduct3DCLM (ΩL t) r'
  have hfun : (fun r' ↦ bodyRelativeVel v xL xL' ΩL RL r' t) = fun r' ↦ g₁ r' + g₂ r' := by
    ext r'
    simp only [bodyRelativeVel_def, g₁, g₂, L, A, matToVec3CLM_apply, crossProduct3DCLM_apply,
      bodyToInertialAffineIsometryEquiv_apply, matToVec3_sub]
    abel_nf
  have hA_cd : ContDiffAt ℝ 2 (fun r' ↦ A r') r := by
    have hEq : (fun r' ↦ A r') = fun r' ↦ xL t + matToVec3CLM (RL t) r' := by
      ext r'; simp [A, matToVec3CLM_apply]
    rw [hEq]
    exact contDiffAt_const.add (matToVec3CLM (RL t)).contDiff.contDiffAt
  have hvA : ContDiffAt ℝ 2 (fun r' ↦ v (A r') t) r := by
    have hAr : A r = xL t + matToVec3 (RL t) r := bodyToInertialAffineIsometryEquiv_apply _ _ _ _
    exact (hAr ▸ hv).comp r hA_cd
  have hg₁ : ContDiffAt ℝ 2 g₁ r := L.contDiff.contDiffAt.comp r hvA
  have hg₂ : ContDiffAt ℝ 2 g₂ r :=
    contDiffAt_const.sub (crossProduct3DCLM (ΩL t)).contDiff.contDiffAt
  rw [hfun, laplacian_add_of_contDiffAt hg₁ hg₂, laplacian_const_sub_clm, add_zero,
    laplacian_clm_comp hvA]
  have hlapA :
      Laplacian.laplacian (fun r' ↦ v (A r') t) r =
        Laplacian.laplacian (fun y ↦ v y t) (A r) :=
    congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right A (fun y ↦ v y t)) r
  rw [hlapA, bodyToInertialAffineIsometryEquiv_apply]
  rfl

private lemma hasDerivAt_ofLp {f : ℝ → Vec3} {f' : Vec3} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).ofLp) f'.ofLp t :=
  (EuclideanSpace.equiv (Fin 3) ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_toLp {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hf

/-- Multivariable material-derivative transformation between inertial and body frames:
$\partial_t u + (u \cdot \nabla_r) u = R_L^T (\partial_t v + (v \cdot \nabla_x) v - \ddot{x}_L)
- \dot{\Omega}_L \times r - \Omega_L \times (\Omega_L \times r) - 2 \Omega_L \times u$
(Section III-B, Eqs. (31)–(33)). -/
theorem materialDeriv_bodyRelativeVel_eq {v : Vec3 → ℝ → Vec3}
    {xL xL' xL'' ΩL ΩL' : ℝ → Vec3} {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r : Vec3} {t : ℝ}
    (hRL : RL t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRL_deriv :
      ∀ i j : Fin 3, HasDerivAt (fun s ↦ RL s i j) ((RL t * hatMat (ΩL t).ofLp) i j) t)
    (hxL : HasDerivAt xL (xL' t) t) (hxL' : HasDerivAt xL' (xL'' t) t)
    (hΩL : HasDerivAt ΩL (ΩL' t) t)
    (hv : DifferentiableAt ℝ (Function.uncurry v) (xL t + matToVec3 (RL t) r, t)) :
    let u := bodyRelativeVel v xL xL' ΩL RL
    let x := xL t + matToVec3 (RL t) r
    deriv (fun s ↦ u r s) t +
        TauCeti.PDE.directionalConvection (fun r' ↦ u r' t) (fun r' ↦ u r' t) r =
      matToVec3 (RL t)ᵀ
        (deriv (fun s ↦ v x s) t +
          TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t) x - xL'' t) -
        crossProduct3D (ΩL' t) r -
        crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r) -
        (2 : ℝ) • crossProduct3D (ΩL t) (u r t) := by
  intro u x
  have hRRt : RL t * (RL t)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hRL.1
  let F : Vec3 × ℝ → Vec3 := fun p ↦ v p.1 p.2
  let DF : (Vec3 × ℝ) →L[ℝ] Vec3 := fderiv ℝ F (x, t)
  have hF : HasFDerivAt F DF (x, t) := hv.hasFDerivAt
  have hRLr :
      HasDerivAt (fun s ↦ matToVec3 (RL s) r)
        (matToVec3 (RL t) (crossProduct3D (ΩL t) r)) t := by
    refine (hasDerivAt_toLp
      (Dynamics.hasDerivAt_mulVec_frame hRL_deriv (hasDerivAt_const t r.ofLp))).congr_deriv ?_
    rw [mulVec_zero, zero_add, ← mulVec_mulVec, hatMat_mulVec]
    rfl
  let γ' : Vec3 := xL' t + matToVec3 (RL t) (crossProduct3D (ΩL t) r)
  have hγ : HasDerivAt (fun s ↦ (xL s + matToVec3 (RL s) r, s)) (γ', 1) t :=
    (hxL.add hRLr).prodMk (hasDerivAt_id t)
  have hv_comp : HasDerivAt (fun s ↦ v (xL s + matToVec3 (RL s) r) s) (DF (γ', 1)) t :=
    hF.comp_hasDerivAt t (f := fun s ↦ (xL s + matToVec3 (RL s) r, s)) hγ
  have hv_time : HasDerivAt (fun s ↦ v x s) (DF (0, 1)) t :=
    hF.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hv_space : HasFDerivAt (fun y ↦ v y t) (DF.comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) x := by
    have h1 : HasFDerivAt (fun y : Vec3 ↦ (y, t)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) x :=
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).congr_fderiv (by ext w <;> simp)
    exact hF.comp x h1
  have hDF_split : DF (γ', 1) = deriv (fun s ↦ v x s) t + fderiv ℝ (fun y ↦ v y t) x γ' := by
    have hpair : (γ', (1 : ℝ)) = (γ', (0 : ℝ)) + ((0 : Vec3), (1 : ℝ)) := by simp
    rw [hpair, map_add, hv_time.deriv, hv_space.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, add_comm]
  have hw :
      HasDerivAt (fun s ↦ v (xL s + matToVec3 (RL s) r) s - xL' s)
        (deriv (fun s ↦ v x s) t + fderiv ℝ (fun y ↦ v y t) x γ' - xL'' t) t := by
    rw [← hDF_split]
    exact hv_comp.sub hxL'
  have hRLT_deriv :
      ∀ i j : Fin 3,
        HasDerivAt (fun s ↦ (RL s)ᵀ i j) ((-(hatMat (ΩL t).ofLp * (RL t)ᵀ)) i j) t := by
    intro i j
    have htrans : (RL t * hatMat (ΩL t).ofLp)ᵀ = -(hatMat (ΩL t).ofLp * (RL t)ᵀ) := by
      rw [Matrix.transpose_mul, transpose_hatMat, neg_mul]
    exact (hRL_deriv j i).congr_deriv (congrFun (congrFun htrans i) j)
  have hterm1 :
      HasDerivAt (fun s ↦ matToVec3 (RL s)ᵀ (v (xL s + matToVec3 (RL s) r) s - xL' s))
        (matToVec3 (-(hatMat (ΩL t).ofLp * (RL t)ᵀ)) (v x t - xL' t) +
          matToVec3 (RL t)ᵀ
            (deriv (fun s ↦ v x s) t + fderiv ℝ (fun y ↦ v y t) x γ' - xL'' t)) t := by
    refine (hasDerivAt_toLp
      (Dynamics.hasDerivAt_mulVec_frame hRLT_deriv (hasDerivAt_ofLp hw))).congr_deriv ?_
    rw [WithLp.toLp_add, add_comm]
    rfl
  have hterm2 :
      HasDerivAt (fun s ↦ crossProduct3D (ΩL s) r)
        (crossProduct3D (ΩL' t) r) t := by
    have h := hasDerivAt_toLp
      (Dynamics.hasDerivAt_cross (hasDerivAt_ofLp hΩL) (hasDerivAt_const t r.ofLp))
    simpa [crossProduct3D] using h
  have hu_time :
      deriv (fun s ↦ u r s) t =
        matToVec3 (-(hatMat (ΩL t).ofLp * (RL t)ᵀ)) (v x t - xL' t) +
          matToVec3 (RL t)ᵀ
            (deriv (fun s ↦ v x s) t + fderiv ℝ (fun y ↦ v y t) x γ' - xL'' t) -
          crossProduct3D (ΩL' t) r :=
    (hterm1.sub hterm2).deriv
  have hfirst_simp :
      matToVec3 (-(hatMat (ΩL t).ofLp * (RL t)ᵀ)) (v x t - xL' t) =
        -(crossProduct3D (ΩL t) (u r t) +
          crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r)) := by
    have hrel :
        matToVec3 (RL t)ᵀ (v x t - xL' t) =
          u r t + crossProduct3D (ΩL t) r := by
      simp [u, x, bodyRelativeVel_def]
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    change -(hatMat (ΩL t).ofLp * (RL t)ᵀ) *ᵥ (v x t - xL' t).ofLp =
      -((ΩL t).ofLp ⨯₃ (u r t).ofLp + (ΩL t).ofLp ⨯₃ ((ΩL t).ofLp ⨯₃ r.ofLp))
    rw [neg_mulVec, ← mulVec_mulVec, hatMat_mulVec]
    have hrel' :
        (RL t)ᵀ *ᵥ (v x t - xL' t).ofLp = (u r t).ofLp + (ΩL t).ofLp ⨯₃ r.ofLp :=
      congrArg WithLp.ofLp hrel
    rw [hrel', map_add]
  have hu_space :
      HasFDerivAt (fun r' ↦ u r' t)
        ((matToVec3CLM (RL t)ᵀ).comp
            ((DF.comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)).comp (matToVec3CLM (RL t))) -
          crossProduct3DCLM (ΩL t)) r := by
    have haff : HasFDerivAt (fun r' ↦ xL t + matToVec3 (RL t) r') (matToVec3CLM (RL t)) r := by
      simpa [matToVec3CLM_apply] using
        (hasFDerivAt_const (xL t) r).fun_add (matToVec3CLM (RL t)).hasFDerivAt
    have h1 : HasFDerivAt (fun r' ↦ v (xL t + matToVec3 (RL t) r') t - xL' t)
        ((DF.comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)).comp (matToVec3CLM (RL t))) r := by
      simpa using (hv_space.comp r haff).fun_sub (hasFDerivAt_const (xL' t) r)
    have h2 : HasFDerivAt (fun r' ↦ matToVec3 (RL t)ᵀ (v (xL t + matToVec3 (RL t) r') t - xL' t))
        ((matToVec3CLM (RL t)ᵀ).comp
          ((DF.comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)).comp (matToVec3CLM (RL t)))) r :=
      (matToVec3CLM (RL t)ᵀ).hasFDerivAt.comp r h1
    exact h2.fun_sub (crossProduct3DCLM (ΩL t)).hasFDerivAt
  have hu_conv :
      TauCeti.PDE.directionalConvection (fun r' ↦ u r' t) (fun r' ↦ u r' t) r =
        matToVec3 (RL t)ᵀ (fderiv ℝ (fun y ↦ v y t) x (matToVec3 (RL t) (u r t))) -
          crossProduct3D (ΩL t) (u r t) := by
    rw [TauCeti.PDE.directionalConvection_apply, hu_space.fderiv, hv_space.fderiv]
    simp [matToVec3CLM_apply, crossProduct3DCLM_apply]
  have hvel_sum : γ' + matToVec3 (RL t) (u r t) = v x t := by
    have hrel :
        matToVec3 (RL t)ᵀ (v x t - xL' t) =
          u r t + crossProduct3D (ΩL t) r := by
      simp [u, x, bodyRelativeVel_def]
    calc
      γ' + matToVec3 (RL t) (u r t)
          = xL' t + matToVec3 (RL t) (u r t + crossProduct3D (ΩL t) r) := by
            simp only [γ', matToVec3_add]; abel
      _ = xL' t + matToVec3 (RL t) (matToVec3 (RL t)ᵀ (v x t - xL' t)) := by rw [← hrel]
      _ = xL' t + (v x t - xL' t) := by rw [← matToVec3_mul, hRRt, matToVec3_one]
      _ = v x t := by abel
  have hcomb :
      matToVec3 (RL t)ᵀ (deriv (fun s ↦ v x s) t + fderiv ℝ (fun y ↦ v y t) x γ' - xL'' t) +
          matToVec3 (RL t)ᵀ (fderiv ℝ (fun y ↦ v y t) x (matToVec3 (RL t) (u r t))) =
        matToVec3 (RL t)ᵀ
          (deriv (fun s ↦ v x s) t +
            TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t) x - xL'' t) := by
    have hlin :
        fderiv ℝ (fun y ↦ v y t) x γ' +
            fderiv ℝ (fun y ↦ v y t) x (matToVec3 (RL t) (u r t)) =
          TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t) x := by
      rw [TauCeti.PDE.directionalConvection_apply, ← map_add, hvel_sum]
    rw [← matToVec3_add]
    congr 1
    rw [← hlin]
    simp only [sub_eq_add_neg]
    abel
  rw [hu_time, hfirst_simp, hu_conv]
  have h2smul :
      (2 : ℝ) • crossProduct3D (ΩL t) (u r t) =
        crossProduct3D (ΩL t) (u r t) +
          crossProduct3D (ΩL t) (u r t) :=
    two_smul ℝ _
  rw [h2smul]
  calc
    -(crossProduct3D (ΩL t) (u r t) +
          crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r)) +
          matToVec3 (RL t)ᵀ
            (deriv (fun s ↦ v x s) t + fderiv ℝ (fun y ↦ v y t) x γ' - xL'' t) -
          crossProduct3D (ΩL' t) r +
        (matToVec3 (RL t)ᵀ (fderiv ℝ (fun y ↦ v y t) x (matToVec3 (RL t) (u r t))) -
          crossProduct3D (ΩL t) (u r t))
        = (matToVec3 (RL t)ᵀ
              (deriv (fun s ↦ v x s) t + fderiv ℝ (fun y ↦ v y t) x γ' - xL'' t) +
            matToVec3 (RL t)ᵀ (fderiv ℝ (fun y ↦ v y t) x (matToVec3 (RL t) (u r t)))) -
          crossProduct3D (ΩL' t) r -
          crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r) -
          (crossProduct3D (ΩL t) (u r t) +
            crossProduct3D (ΩL t) (u r t)) := by abel
    _ = matToVec3 (RL t)ᵀ
          (deriv (fun s ↦ v x s) t +
            TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t) x - xL'' t) -
        crossProduct3D (ΩL' t) r -
        crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r) -
        (crossProduct3D (ΩL t) (u r t) +
          crossProduct3D (ΩL t) (u r t)) := by rw [hcomb]

/-! ## 3. Body-Frame Navier–Stokes, Hydrostatic Balance, and Isobaric Planes -/

/-- **Body-Frame Incompressible Navier–Stokes Transformation** (Section III-B, Eqs. (31)–(33)):
derived from the inertial PDE Eq. (31) via `materialDeriv_bodyRelativeVel_eq`,
`gradient_bodyPressure_eq`, and `laplacian_bodyRelativeVel_eq`, preserving the exact gravitational
acceleration factor $g g_L = -g R_L^T e_3$. -/
theorem navierStokes_bodyFrame_eq {ρ ν g : ℝ} {v : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ}
    {xL xL' xL'' ΩL ΩL' : ℝ → Vec3} {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r : Vec3} {t : ℝ}
    (hRL : RL t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRL_deriv :
      ∀ i j : Fin 3, HasDerivAt (fun s ↦ RL s i j) ((RL t * hatMat (ΩL t).ofLp) i j) t)
    (hxL : HasDerivAt xL (xL' t) t) (hxL' : HasDerivAt xL' (xL'' t) t)
    (hΩL : HasDerivAt ΩL (ΩL' t) t)
    (hv_st : DifferentiableAt ℝ (Function.uncurry v) (xL t + matToVec3 (RL t) r, t))
    (hv_c2 : ContDiffAt ℝ 2 (fun y ↦ v y t) (xL t + matToVec3 (RL t) r))
    (hP : DifferentiableAt ℝ (fun y ↦ P y t) (xL t + matToVec3 (RL t) r))
    (hNS : SatisfiesInertialNavierStokesAt ρ ν g v P (xL t + matToVec3 (RL t) r) t) :
    let u := bodyRelativeVel v xL xL' ΩL RL
    deriv (fun s ↦ u r s) t +
        TauCeti.PDE.directionalConvection (fun r' ↦ u r' t) (fun r' ↦ u r' t) r =
      -(1 / ρ) • gradient (fun r' ↦ bodyPressure P xL RL r' t) r +
        ν • Laplacian.laplacian (fun r' ↦ u r' t) r +
        g • bodyGravityDirVec3 (RL t) - matToVec3 (RL t)ᵀ (xL'' t) -
        crossProduct3D (ΩL' t) r -
        crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r) -
        (2 : ℝ) • crossProduct3D (ΩL t) (u r t) := by
  intro u
  rw [materialDeriv_bodyRelativeVel_eq hRL hRL_deriv hxL hxL' hΩL hv_st]
  rw [satisfiesInertialNavierStokesAt_iff] at hNS
  rw [hNS, gradient_bodyPressure_eq hP, laplacian_bodyRelativeVel_eq hRL hv_c2]
  have hlin :
      matToVec3 (RL t)ᵀ
          (-(1 / ρ) • gradient (fun y ↦ P y t) (xL t + matToVec3 (RL t) r) +
            ν • Laplacian.laplacian (fun y ↦ v y t) (xL t + matToVec3 (RL t) r) -
            g • e3Vec3 - xL'' t) =
        -(1 / ρ) • matToVec3 (RL t)ᵀ (gradient (fun y ↦ P y t) (xL t + matToVec3 (RL t) r)) +
          ν • matToVec3 (RL t)ᵀ
            (Laplacian.laplacian (fun y ↦ v y t) (xL t + matToVec3 (RL t) r)) +
          g • bodyGravityDirVec3 (RL t) - matToVec3 (RL t)ᵀ (xL'' t) := by
    rw [matToVec3_sub, matToVec3_sub, matToVec3_add, matToVec3_smul, matToVec3_smul,
      matToVec3_smul, matToVec3_transpose_e3Vec3, smul_neg, sub_neg_eq_add]
  rw [hlin]

/-- **Hydrostatic Equilibrium Pressure Balance** (Section III-B, Eq. (34)): when the relative
body-frame velocity $u$ vanishes on a neighborhood of $(r, t)$, its time derivative, convective
derivative, and Laplacian all vanish, yielding
$\nabla_r \tilde{P}(r, t) = \rho (g g_L - R_L^T \ddot{x}_L - \dot{\Omega}_L \times r -
\Omega_L \times (\Omega_L \times r))$. -/
theorem hydrostatic_pressure_balance_of_rest {ρ ν g : ℝ} (hρ : ρ ≠ 0)
    {v : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ}
    {xL xL' xL'' ΩL ΩL' : ℝ → Vec3} {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r : Vec3} {t : ℝ}
    (hRL : RL t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRL_deriv :
      ∀ i j : Fin 3, HasDerivAt (fun s ↦ RL s i j) ((RL t * hatMat (ΩL t).ofLp) i j) t)
    (hxL : HasDerivAt xL (xL' t) t) (hxL' : HasDerivAt xL' (xL'' t) t)
    (hΩL : HasDerivAt ΩL (ΩL' t) t)
    (hv_st : DifferentiableAt ℝ (Function.uncurry v) (xL t + matToVec3 (RL t) r, t))
    (hv_c2 : ContDiffAt ℝ 2 (fun y ↦ v y t) (xL t + matToVec3 (RL t) r))
    (hP : DifferentiableAt ℝ (fun y ↦ P y t) (xL t + matToVec3 (RL t) r))
    (hNS : SatisfiesInertialNavierStokesAt ρ ν g v P (xL t + matToVec3 (RL t) r) t)
    (hrest : ∀ᶠ p : Vec3 × ℝ in 𝓝 (r, t), bodyRelativeVel v xL xL' ΩL RL p.1 p.2 = 0) :
    gradient (fun r' ↦ bodyPressure P xL RL r' t) r =
      ρ • (g • bodyGravityDirVec3 (RL t) - matToVec3 (RL t)ᵀ (xL'' t) -
        crossProduct3D (ΩL' t) r -
        crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r)) := by
  let u := bodyRelativeVel v xL xL' ΩL RL
  have hbody := navierStokes_bodyFrame_eq hRL hRL_deriv hxL hxL' hΩL hv_st hv_c2 hP hNS
  have hu0 : u r t = 0 := hrest.self_of_nhds
  have hu_time_ev : (fun s ↦ u r s) =ᶠ[𝓝 t] fun _ ↦ (0 : Vec3) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hrest
  have hu_space_ev : (fun r' ↦ u r' t) =ᶠ[𝓝 r] fun _ ↦ (0 : Vec3) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hrest
  have hdt : deriv (fun s ↦ u r s) t = 0 := by
    rw [hu_time_ev.deriv_eq, deriv_const]
  have hconv : TauCeti.PDE.directionalConvection (fun r' ↦ u r' t) (fun r' ↦ u r' t) r = 0 := by
    rw [TauCeti.PDE.directionalConvection_apply, hu0, map_zero]
  have hlap : Laplacian.laplacian (fun r' ↦ u r' t) r = 0 := by
    have hfderiv_ev : (fderiv ℝ (fun r' ↦ u r' t)) =ᶠ[𝓝 r] fun _ ↦ (0 : Vec3 →L[ℝ] Vec3) :=
      hu_space_ev.fderiv.mono fun y hy ↦ by rw [hy]; exact fderiv_const_apply 0
    rw [TauCeti.laplacian_eq_traceL, hfderiv_ev.fderiv_eq, fderiv_const_apply, map_zero]
  have hbody' :
      deriv (fun s ↦ u r s) t +
          TauCeti.PDE.directionalConvection (fun r' ↦ u r' t) (fun r' ↦ u r' t) r =
        -(1 / ρ) • gradient (fun r' ↦ bodyPressure P xL RL r' t) r +
          ν • Laplacian.laplacian (fun r' ↦ u r' t) r +
          g • bodyGravityDirVec3 (RL t) - matToVec3 (RL t)ᵀ (xL'' t) -
          crossProduct3D (ΩL' t) r -
          crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r) -
          (2 : ℝ) • crossProduct3D (ΩL t) (u r t) := hbody
  rw [hdt, hconv, hlap, hu0, add_zero, smul_zero, add_zero,
    crossProduct3D_zero_right, smul_zero, sub_zero] at hbody'
  have hgrad_eq :
      (1 / ρ) • gradient (fun r' ↦ bodyPressure P xL RL r' t) r =
        g • bodyGravityDirVec3 (RL t) - matToVec3 (RL t)ᵀ (xL'' t) -
          crossProduct3D (ΩL' t) r -
          crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r) := by
    rw [neg_smul] at hbody'
    rw [← add_zero ((1 / ρ) • gradient (fun r' ↦ bodyPressure P xL RL r' t) r), hbody']
    abel
  calc
    gradient (fun r' ↦ bodyPressure P xL RL r' t) r
        = ρ • ((1 / ρ) • gradient (fun r' ↦ bodyPressure P xL RL r' t) r) := by
          rw [smul_smul, mul_one_div_cancel hρ, one_smul]
    _ = ρ • (g • bodyGravityDirVec3 (RL t) - matToVec3 (RL t)ᵀ (xL'' t) -
          crossProduct3D (ΩL' t) r -
          crossProduct3D (ΩL t) (crossProduct3D (ΩL t) r)) := by
          rw [hgrad_eq]

/-- In the gravity-dominated hydrostatic limit on a convex cavity $\mathcal{T}$,
$\nabla \tilde{P} = \rho g g_L$ integrates by the fundamental theorem of calculus to the
exact affine pressure field $\tilde{P}(r) = \tilde{P}(r_0) + \rho g \langle g_L, r - r_0 \rangle$
(Section III-B). -/
theorem hydrostatic_pressure_eq_affine_of_gravityDominated {Ptilde : Vec3 → ℝ}
    {Tcav : Set Vec3} (hconv : Convex ℝ Tcav) {ρ g : ℝ} {gL r₀ r : Vec3}
    (hr₀ : r₀ ∈ Tcav) (hr : r ∈ Tcav)
    (hdiff : ∀ x ∈ Tcav, DifferentiableAt ℝ Ptilde x)
    (hgrad : ∀ x ∈ Tcav, gradient Ptilde x = (ρ * g) • gL) :
    Ptilde r = Ptilde r₀ + ρ * g * ⟪gL, r - r₀⟫ := by
  let φ : ℝ → ℝ := fun s ↦ Ptilde (r₀ + s • (r - r₀)) - (ρ * g * ⟪gL, r - r₀⟫) * s
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ 0 s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hmem : r₀ + s • (r - r₀) ∈ Tcav := by
      have hcomb : r₀ + s • (r - r₀) = (1 - s) • r₀ + s • r := by module
      rw [hcomb]
      exact hconv hr₀ hr (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hline : HasDerivAt (fun τ : ℝ ↦ r₀ + τ • (r - r₀)) (r - r₀) s := by
      simpa using (hasDerivAt_const s r₀).fun_add ((hasDerivAt_id s).smul_const (r - r₀))
    have hP_at :
        HasFDerivAt Ptilde (InnerProductSpace.toDual ℝ Vec3 ((ρ * g) • gL))
          (r₀ + s • (r - r₀)) := by
      rw [← hgrad _ hmem]
      exact (hdiff _ hmem).hasGradientAt.hasFDerivAt
    have hcomp :
        HasDerivAt (fun τ : ℝ ↦ Ptilde (r₀ + τ • (r - r₀))) (ρ * g * ⟪gL, r - r₀⟫) s := by
      refine (hP_at.comp_hasDerivAt s
        (f := fun τ : ℝ ↦ r₀ + τ • (r - r₀)) hline).congr_deriv ?_
      simp [InnerProductSpace.toDual_apply_apply]
    have hlin :
        HasDerivAt (fun τ : ℝ ↦ (ρ * g * ⟪gL, r - r₀⟫) * τ) (ρ * g * ⟪gL, r - r₀⟫) s := by
      simpa using (hasDerivAt_id s).const_mul (ρ * g * ⟪gL, r - r₀⟫)
    exact (hcomp.fun_sub hlin).congr_deriv (sub_self _)
  have hint : (∫ _s in (0 : ℝ)..1, (0 : ℝ)) = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, φ, one_smul, add_sub_cancel, mul_one, zero_smul,
    add_zero, mul_zero, sub_zero] at hint
  linarith

/-- Isobaric sublevel set equality with the planar hydrostatic fluid region $\mathcal{F}_h$
(Section III-B, Eq. (30)). -/
theorem isobaric_sublevel_eq_fluidRegion {Ptilde : Vec3 → ℝ} {Tcav : Set Vec3}
    (hconv : Convex ℝ Tcav) {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) {gL r₀ : Vec3}
    (hr₀ : r₀ ∈ Tcav) (Psurf : ℝ)
    (hdiff : ∀ x ∈ Tcav, DifferentiableAt ℝ Ptilde x)
    (hgrad : ∀ x ∈ Tcav, gradient Ptilde x = (ρ * g) • gL) :
    Tcav ∩ {r : Vec3 | Ptilde r ≤ Psurf} =
      fluidRegion Tcav gL ((Psurf - Ptilde r₀) / (ρ * g) + ⟪gL, r₀⟫) := by
  ext r
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, fluidRegion_def]
  refine and_congr_right fun hr ↦ ?_
  have haff := hydrostatic_pressure_eq_affine_of_gravityDominated hconv hr₀ hr hdiff hgrad
  rw [haff, inner_sub_right]
  have hpos : 0 < ρ * g := mul_pos hρ hg
  constructor
  · intro hPr
    have h1 : ρ * g * (⟪gL, r⟫ - ⟪gL, r₀⟫) ≤ Psurf - Ptilde r₀ := by linarith
    have h2 : ⟪gL, r⟫ - ⟪gL, r₀⟫ ≤ (Psurf - Ptilde r₀) / (ρ * g) :=
      (le_div_iff₀' hpos).mpr h1
    linarith
  · intro hdot
    have h1 : ⟪gL, r⟫ - ⟪gL, r₀⟫ ≤ (Psurf - Ptilde r₀) / (ρ * g) := by linarith
    have h2 : ρ * g * (⟪gL, r⟫ - ⟪gL, r₀⟫) ≤ Psurf - Ptilde r₀ :=
      (le_div_iff₀' hpos).mp h1
    linarith

/-! ## 4. Gravity-Factor Discrepancy Counterexample and Intended-Domain Witness -/

private lemma hasGradientAt_neg_mul_coord2 (c : ℝ) (x : Vec3) :
    HasGradientAt (fun y : Vec3 ↦ -(c * y 2)) (-(c • e3Vec3)) x := by
  let φ : Vec3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Vec3 (-(c • e3Vec3))
  have hfun : (fun y : Vec3 ↦ -(c * y 2)) = fun y ↦ φ y := by
    ext y
    simp only [φ, InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_smul_left,
      inner_vec3_eq_dotProduct, e3Vec3_def, dotProduct, Fin.sum_univ_three,
      e3Vec_zero, e3Vec_one, e3Vec_two]
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  exact φ.hasFDerivAt

/-- **Source Discrepancy counterexample for the omitted gravitational constant $g$ in
Eqs. (33)–(34)**: with $g = 2 \ne 1$, $\rho = 1$, $\nu = 1$, $R_L \equiv I_3$, $x_L \equiv 0$,
$\Omega_L \equiv 0$, $v \equiv 0$, and $P(x, t) = -2 x_2$, the pair $(v, P)$ satisfies the
inertial Navier–Stokes equation Eq. (31) everywhere, and the body-frame pressure gradient equals
$\rho g g_L = 1 \cdot (2 g_L) = [0, 0, -2]^T$, which differs from the literal unscaled
$\rho g_L = [0, 0, -1]^T$ written in Eq. (34). -/
theorem errata_ns_gravity_factor_counterexample (r : Vec3) (t : ℝ) :
    let v : Vec3 → ℝ → Vec3 := fun _ _ ↦ 0
    let P : Vec3 → ℝ → ℝ := fun x _ ↦ -(2 * x 2)
    let xL : ℝ → Vec3 := fun _ ↦ 0
    let RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    SatisfiesInertialNavierStokesAt 1 1 2 v P (xL t + matToVec3 (RL t) r) t ∧
      gradient (fun r' ↦ bodyPressure P xL RL r' t) r =
        (1 : ℝ) • ((2 : ℝ) • bodyGravityDirVec3 (RL t)) ∧
      gradient (fun r' ↦ bodyPressure P xL RL r' t) r ≠
        (1 : ℝ) • bodyGravityDirVec3 (RL t) := by
  intro v P xL RL
  have hgradP : ∀ y : Vec3, gradient (fun z ↦ P z t) y = -((2 : ℝ) • e3Vec3) := fun y ↦
    (hasGradientAt_neg_mul_coord2 2 y).gradient
  have hNS : SatisfiesInertialNavierStokesAt 1 1 2 v P (xL t + matToVec3 (RL t) r) t := by
    rw [satisfiesInertialNavierStokesAt_iff]
    have hdt : deriv (fun s ↦ v (xL t + matToVec3 (RL t) r) s) t = 0 := deriv_const t 0
    have hconv :
        TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t)
          (xL t + matToVec3 (RL t) r) = 0 := by
      simp [v]
    have hlap :
        Laplacian.laplacian (fun y ↦ v y t) (xL t + matToVec3 (RL t) r) = 0 := by
      simp [v]
    rw [hdt, hconv, hlap, hgradP]
    simp
  have hgradBody :
      gradient (fun r' ↦ bodyPressure P xL RL r' t) r =
        (1 : ℝ) • ((2 : ℝ) • bodyGravityDirVec3 (RL t)) := by
    have hPdiff : DifferentiableAt ℝ (fun y ↦ P y t) (xL t + matToVec3 (RL t) r) :=
      (hasGradientAt_neg_mul_coord2 2 _).differentiableAt
    rw [gradient_bodyPressure_eq hPdiff, hgradP]
    simp [RL, bodyGravityDirVec3_def, bodyGravityDir_def, e3Vec3_def, matToVec3_def]
  have hneq :
      gradient (fun r' ↦ bodyPressure P xL RL r' t) r ≠ (1 : ℝ) • bodyGravityDirVec3 (RL t) := by
    rw [hgradBody]
    intro heq
    have h2 := congrFun (congrArg WithLp.ofLp heq) 2
    simp [RL, bodyGravityDirVec3_def, bodyGravityDir_def] at h2
  exact ⟨hNS, hgradBody, hneq⟩

/-- Attachment points $r_0, r_1, r_2, r_3$ for an $N = 4$ quadrotor cooperative transport system. -/
def witnessAttachmentPoints : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![-1, 0, 0]
  | 3 => ![0, -1, 0]

/-- Joint intended-domain non-vacuity witness for $N = 4$ cooperative transport with an open
bounded connected cubical tank cavity $(-1, 1)^3 \subset \mathbb{R}^3$, verifying second-moment
integrability, positive semidefiniteness of `Dynamics.setInertiaTensor` via
`posSemidef_fluidRegion_inertiaTensor`, unique hydrostatic fill-level existence via
`existsUnique_fluidRegionVol_eq_open`, and a genuine hydrostatic Navier–Stokes equilibrium with
strictly positive fluid parameters ($\rho = 1$, $\nu = 1$, $g = 10$) satisfying
`SatisfiesInertialNavierStokesAt` and `hydrostatic_pressure_balance_of_rest`. -/
theorem cooperative_transport_intended_domain_witness :
    let r := witnessAttachmentPoints
    let q : Fin 4 → Fin 3 → ℝ := fun _ ↦ e3Vec
    let RL : Matrix (Fin 3) (Fin 3) ℝ := 1
    let JL : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Tcav : Set Vec3 := {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioo (-1 : ℝ) 1}
    let v : Vec3 → ℝ → Vec3 := fun _ _ ↦ 0
    let P : Vec3 → ℝ → ℝ := fun x _ ↦ -(10 * x 2)
    r 0 ⨯₃ r 1 ≠ 0 ∧
      RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ‖bodyGravityDirVec3 RL‖ ^ 2 = 1 ∧
      (∀ j : Fin 4, q j ⬝ᵥ q j = 1) ∧
      0 < effectiveMass 4 1 4 ∧
      (effectiveInertia 1 r JL).PosDef ∧
      (directionalMassMatrix 1 4 q).PosDef ∧
      IsOpen Tcav ∧ IsConnected Tcav ∧ Bornology.IsBounded Tcav ∧
      IntegrableOn (fun x ↦ ‖x‖ ^ 2) Tcav ∧
      (Dynamics.setInertiaTensor 1 (fluidRegion Tcav (bodyGravityDirVec3 RL) 0)).PosSemidef ∧
      (∃! hstar : ℝ,
        fluidRegionVol Tcav (bodyGravityDirVec3 RL) hstar =
          fluidVolume (fillLevel 6 2 1 8) (volume.real Tcav)) ∧
      (∀ (r₀ : Vec3) (t : ℝ),
        SatisfiesInertialNavierStokesAt 1 1 10 v P (0 + matToVec3 RL r₀) t ∧
          gradient (fun r' ↦ bodyPressure P (fun _ ↦ 0) (fun _ ↦ RL) r' t) r₀ =
            (1 : ℝ) • ((10 : ℝ) • bodyGravityDirVec3 RL - matToVec3 RLᵀ 0 -
              crossProduct3D 0 r₀ -
              crossProduct3D 0 (crossProduct3D 0 r₀))) := by
  intro r q RL JL Tcav v P
  have hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := Submonoid.one_mem _
  have hTcav_eq : Tcav = ⋂ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp [Tcav]
  have hopen : IsOpen Tcav := by
    rw [hTcav_eq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hconv : Convex ℝ Tcav := by
    intro x hx y hy a b ha hb hab i
    exact convex_Ioo (-1 : ℝ) 1 (hx i) (hy i) ha hb hab
  have hne : Tcav.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hconn : IsConnected Tcav := ⟨hne, hconv.isPreconnected⟩
  have hsub_ball : Tcav ⊆ Metric.closedBall (0 : Vec3) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hi : ∀ i : Fin 3, x.ofLp i ^ 2 ≤ 1 := fun i ↦ by
        have hxi := hx i
        have habs : |x.ofLp i| ≤ 1 := abs_le.mpr ⟨hxi.1.le, hxi.2.le⟩
        nlinarith [sq_abs (x.ofLp i), abs_nonneg (x.ofLp i)]
      calc
        ∑ i : Fin 3, x.ofLp i ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hi i
        _ = 3 := by simp
        _ ≤ 2 ^ 2 := by norm_num
    nlinarith [norm_nonneg x]
  have hbdd : Bornology.IsBounded Tcav :=
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, hsub_ball⟩
  have hint_sq : IntegrableOn (fun x ↦ ‖x‖ ^ 2) Tcav :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Vec3) 2)).mono_set hsub_ball
  have hpsd_fluid :
      (Dynamics.setInertiaTensor 1 (fluidRegion Tcav (bodyGravityDirVec3 RL) 0)).PosSemidef :=
    posSemidef_fluidRegion_inertiaTensor (by norm_num : (0 : ℝ) ≤ 1) hbdd
      (bodyGravityDirVec3 RL) 0
  have hσ : fillLevel 6 2 1 8 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [fillLevel_def]
    constructor <;> norm_num
  have huniq :
      ∃! hstar : ℝ,
        fluidRegionVol Tcav (bodyGravityDirVec3 RL) hstar =
          fluidVolume (fillLevel 6 2 1 8) (volume.real Tcav) :=
    existsUnique_fluidRegionVol_eq_open hopen hconn hbdd hRL hσ
  have hNS_all :
      ∀ (r₀ : Vec3) (t : ℝ),
        SatisfiesInertialNavierStokesAt 1 1 10 v P (0 + matToVec3 RL r₀) t ∧
          gradient (fun r' ↦ bodyPressure P (fun _ ↦ 0) (fun _ ↦ RL) r' t) r₀ =
            (1 : ℝ) • ((10 : ℝ) • bodyGravityDirVec3 RL - matToVec3 RLᵀ 0 -
              crossProduct3D 0 r₀ -
              crossProduct3D 0 (crossProduct3D 0 r₀)) := by
    intro r₀ t
    have hgradP : ∀ y : Vec3, gradient (fun z ↦ P z t) y = -((10 : ℝ) • e3Vec3) := fun y ↦
      (hasGradientAt_neg_mul_coord2 10 y).gradient
    have hNS : SatisfiesInertialNavierStokesAt 1 1 10 v P (0 + matToVec3 RL r₀) t := by
      rw [satisfiesInertialNavierStokesAt_iff]
      have hdt : deriv (fun s ↦ v (0 + matToVec3 RL r₀) s) t = 0 := deriv_const t 0
      have hconv_u :
          TauCeti.PDE.directionalConvection (fun y ↦ v y t) (fun y ↦ v y t)
            (0 + matToVec3 RL r₀) = 0 := by
        simp [v]
      have hlap :
          Laplacian.laplacian (fun y ↦ v y t) (0 + matToVec3 RL r₀) = 0 := by
        simp [v]
      rw [hdt, hconv_u, hlap, hgradP]
      simp
    have hRL_deriv :
        ∀ i j : Fin 3,
          HasDerivAt (fun _ : ℝ ↦ RL i j) ((RL * hatMat (0 : Vec3).ofLp) i j) t := by
      intro i j
      have hz : hatMat (0 : Vec3).ofLp = 0 := by
        rw [WithLp.ofLp_zero]
        exact map_zero _
      rw [hz, mul_zero, Matrix.zero_apply]
      exact hasDerivAt_const t _
    have hrest :
        ∀ᶠ p : Vec3 × ℝ in 𝓝 (r₀, t),
          bodyRelativeVel v (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ RL) p.1 p.2 = 0 :=
      Filter.Eventually.of_forall fun p ↦ by simp [bodyRelativeVel_def, v]
    have hbal := hydrostatic_pressure_balance_of_rest (by norm_num : (1 : ℝ) ≠ 0)
      (xL'' := fun _ ↦ 0) (ΩL' := fun _ ↦ 0) hRL hRL_deriv
      (hasDerivAt_const t (0 : Vec3)) (hasDerivAt_const t (0 : Vec3))
      (hasDerivAt_const t (0 : Vec3)) (differentiableAt_const (0 : Vec3))
      (contDiffAt_const (c := (0 : Vec3)))
      (hasGradientAt_neg_mul_coord2 10 _).differentiableAt hNS hrest
    exact ⟨hNS, hbal⟩
  refine ⟨?_, hRL, norm_sq_bodyGravityDirVec3 hRL, fun _ ↦ dotProduct_e3Vec_self,
    effectiveMass_pos (by norm_num) (by norm_num),
    posDef_effectiveInertia (by norm_num) witnessAttachmentPoints PosDef.one,
    posDef_directionalMassMatrix (by norm_num) (by norm_num) (fun _ ↦ e3Vec),
    hopen, hconn, hbdd, hint_sq, hpsd_fluid, huniq, hNS_all⟩
  intro h
  have h2 := congrFun h 2
  norm_num [r, witnessAttachmentPoints, cross_apply] at h2

end Papers.arxiv_2602_24260

end

end
