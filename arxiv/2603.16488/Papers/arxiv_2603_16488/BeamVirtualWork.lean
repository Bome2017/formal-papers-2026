module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics", arXiv:2603.16488 (v1),
   https://arxiv.org/abs/2603.16488v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16488.Exterior4D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Euler-Bernoulli Beam Virtual Work via 4D Exterior Algebra

Formalizes the geometric formulation of the Principle of Virtual Work for Euler-Bernoulli beam
flexure in 4D exterior algebra from Allan McRobie's *A Complete Graphic Statics for Rigid-Jointed
3D Frames. Part 3: Loops for Kinematics* (`arXiv:2603.16488v1`).

## Main declarations

- `BeamCompatibility`: Euler-Bernoulli kinematic compatibility system `(v, θ, κ)` on `[0, L]` with
  `dv/dx = θ`, `dθ/dx = κ`, and continuous curvature `κ`, together with endpoint values
  `vJ`, `vK`, `θJ`, `θK`, `slopeBivector`, `curvatureWedge`, and `ofQuadratic`.
- `BeamEquilibrium`: beam bending-moment equilibrium system `(S, M_J, M_K, M)` on `[0, L]` with
  `M(x) = -M_J - S * x` and `M(L) = M_K`, together with end shears `S_J`, `S_K`, balance laws
  `shear_sum_eq_zero` and `moment_balance_eq_zero`, and `ofShearMoment`.
- `slopeBivector_sub_eq_integral`: bivector slope increment as the `Ext4` integral of
  `curvatureWedge`.
- `beamVirtualWork3D`, `beamVirtualWork3D_eq`, `beamVirtualWork4D`, `beamVirtualWork4D_eq`,
  `e4_zero_mul_beamVirtualWork3D`: 3D and 4D oriented volume integrals for internal bending
  virtual work.
- `shear_slice_integral_eq`, `shear_slice_volume_3D`, `shear_slice_volume_4D`,
  `beam_integral_M_mul_kappa`, `beamVirtualWork4D_ibp_decomp`,
  `beam_principle_of_virtual_work_4D`, `beam_principle_of_virtual_work_scalar`: geometric
  integration-by-parts decomposition and the Principle of Virtual Work equating external end work
  to internal flexural virtual work.

## Source correspondence

- Section 2.2.1 (`BeamEquilibrium`, `S_J`, `S_K`, `shear_sum_eq_zero`, `moment_balance_eq_zero`):
  straight beam equilibrium under constant shear and applied end moments.
- Section 2.2.2, Equation (11) (`BeamCompatibility`, `slopeBivector`, `curvatureWedge`,
  `slopeBivector_sub_eq_integral`): slope bivector field as the integral of curvature.
- Section 2.2.3, Equations (12)–(16) and Figures 11–12 (`beamVirtualWork3D_eq`,
  `beamVirtualWork4D_eq`, `e4_zero_mul_beamVirtualWork3D`, `shear_slice_integral_eq`,
  `shear_slice_volume_3D`, `shear_slice_volume_4D`, `beam_integral_M_mul_kappa`,
  `beamVirtualWork4D_ibp_decomp`, `beam_principle_of_virtual_work_4D`,
  `beam_principle_of_virtual_work_scalar`): 3D/4D virtual work volume integrals, shear-slice
  volume integrals, and geometric integration by parts.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2603_16488

/-! ### 1. Euler-Bernoulli Beam Compatibility and Equilibrium Systems -/

/-- Euler-Bernoulli beam kinematic compatibility system on `[0, L]`, carrying lateral deflection
`v`, slope `θ = dv/dx`, and continuous curvature `κ = dθ/dx`. -/
@[ext]
structure BeamCompatibility (L : ℝ) where
  /-- Nonnegativity of beam span `L`. -/
  hL : 0 ≤ L
  /-- Lateral displacement field `v(x)` along the beam. -/
  v : ℝ → ℝ
  /-- Slope field `θ(x) = dv/dx` along the beam. -/
  θ : ℝ → ℝ
  /-- Curvature field `κ(x) = dθ/dx` along the beam. -/
  κ : ℝ → ℝ
  /-- Kinematic relation `dv/dx = θ(x)` on `[0, L]`. -/
  hasDeriv_v : ∀ x ∈ Set.Icc 0 L, HasDerivAt v (θ x) x
  /-- Kinematic relation `dθ/dx = κ(x)` on `[0, L]`. -/
  hasDeriv_θ : ∀ x ∈ Set.Icc 0 L, HasDerivAt θ (κ x) x
  /-- Continuity of curvature `κ` on `[0, L]`. -/
  cont_κ : ContinuousOn κ (Set.Icc 0 L)

namespace BeamCompatibility

variable {L : ℝ} (C : BeamCompatibility L)

/-- Lateral displacement at start node `J` (`x = 0`). -/
def vJ : ℝ :=
  C.v 0

@[simp]
theorem vJ_def : C.vJ = C.v 0 :=
  rfl

/-- Lateral displacement at end node `K` (`x = L`). -/
def vK : ℝ :=
  C.v L

@[simp]
theorem vK_def : C.vK = C.v L :=
  rfl

/-- Beam slope at start node `J` (`x = 0`). -/
def θJ : ℝ :=
  C.θ 0

@[simp]
theorem θJ_def : C.θJ = C.θ 0 :=
  rfl

/-- Beam slope at end node `K` (`x = L`). -/
def θK : ℝ :=
  C.θ L

@[simp]
theorem θK_def : C.θK = C.θ L :=
  rfl

/-- Continuity of lateral displacement `v` on `[0, L]`. -/
theorem continuousOn_v : ContinuousOn C.v (Set.Icc 0 L) :=
  fun x hx ↦ (C.hasDeriv_v x hx).continuousAt.continuousWithinAt

/-- Continuity of beam slope `θ` on `[0, L]`. -/
theorem continuousOn_θ : ContinuousOn C.θ (Set.Icc 0 L) :=
  fun x hx ↦ (C.hasDeriv_θ x hx).continuousAt.continuousWithinAt

/-- Slope bivector field `θ(x) • (e4 1 * e4 2)` in the bending plane. -/
noncomputable def slopeBivector (x : ℝ) : Ext4 :=
  C.θ x • (e4 1 * e4 2)

theorem slopeBivector_def (x : ℝ) :
    C.slopeBivector x = C.θ x • (e4 1 * e4 2) :=
  rfl

/-- Curvature wedge integrand `e4 1 * ι(κ(x) • b4 2)`. -/
noncomputable def curvatureWedge (x : ℝ) : Ext4 :=
  e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2)

theorem curvatureWedge_def (x : ℝ) :
    C.curvatureWedge x = e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2) :=
  rfl

/-- Curvature wedge integrand `C.curvatureWedge x` expressed as `C.κ x • (e4 1 * e4 2)`. -/
theorem curvatureWedge_eq (x : ℝ) :
    C.curvatureWedge x = C.κ x • (e4 1 * e4 2) := by
  rw [curvatureWedge_def, map_smul, ← e4_def 2, mul_smul_comm]

/-- Canonical quadratic-deflection witness inhabiting `BeamCompatibility L` for arbitrary `0 ≤ L`
and parameters `(v₀, θ₀, κ₀)` representing initial displacement, initial slope, and constant
curvature. -/
noncomputable def ofQuadratic {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ : ℝ) : BeamCompatibility L where
  hL := hL
  v := fun x ↦ v₀ + θ₀ * x + κ₀ * x ^ 2 / 2
  θ := fun x ↦ θ₀ + κ₀ * x
  κ := fun _ ↦ κ₀
  hasDeriv_v := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ v₀ + θ₀ * t) (0 + θ₀ * 1) x :=
      (hasDerivAt_const x v₀).add ((hasDerivAt_id x).const_mul θ₀)
    have h2 := ((hasDerivAt_pow 2 x).const_mul κ₀).div_const 2
    exact (h1.add h2).congr_deriv (by norm_num; ring)
  hasDeriv_θ := fun x _ ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ θ₀ + κ₀ * t) (0 + κ₀ * 1) x :=
      (hasDerivAt_const x θ₀).add ((hasDerivAt_id x).const_mul κ₀)
    exact h.congr_deriv (by ring)
  cont_κ := continuousOn_const

@[simp]
theorem ofQuadratic_v {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ x : ℝ) :
    (ofQuadratic hL v₀ θ₀ κ₀).v x = v₀ + θ₀ * x + κ₀ * x ^ 2 / 2 :=
  rfl

@[simp]
theorem ofQuadratic_θ {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ x : ℝ) :
    (ofQuadratic hL v₀ θ₀ κ₀).θ x = θ₀ + κ₀ * x :=
  rfl

@[simp]
theorem ofQuadratic_κ {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ x : ℝ) :
    (ofQuadratic hL v₀ θ₀ κ₀).κ x = κ₀ :=
  rfl

/-- Lateral displacement `vJ` at start node `J` of `ofQuadratic hL v₀ θ₀ κ₀`. -/
theorem ofQuadratic_vJ {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ : ℝ) :
    (ofQuadratic hL v₀ θ₀ κ₀).vJ = v₀ := by
  simp

/-- Lateral displacement `vK` at end node `K` of `ofQuadratic hL v₀ θ₀ κ₀`. -/
theorem ofQuadratic_vK {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ : ℝ) :
    (ofQuadratic hL v₀ θ₀ κ₀).vK = v₀ + θ₀ * L + κ₀ * L ^ 2 / 2 :=
  rfl

/-- Beam slope `θJ` at start node `J` of `ofQuadratic hL v₀ θ₀ κ₀`. -/
theorem ofQuadratic_θJ {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ : ℝ) :
    (ofQuadratic hL v₀ θ₀ κ₀).θJ = θ₀ := by
  simp

/-- Beam slope `θK` at end node `K` of `ofQuadratic hL v₀ θ₀ κ₀`. -/
theorem ofQuadratic_θK {L : ℝ} (hL : 0 ≤ L) (v₀ θ₀ κ₀ : ℝ) :
    (ofQuadratic hL v₀ θ₀ κ₀).θK = θ₀ + κ₀ * L :=
  rfl

end BeamCompatibility

/-- Euler-Bernoulli beam equilibrium system on `[0, L]` under constant shear force `S` and
applied external end moments `M_J` at `x = 0` and `M_K` at `x = L`. -/
@[ext]
structure BeamEquilibrium (L : ℝ) where
  /-- Nonnegativity of beam span `L`. -/
  hL : 0 ≤ L
  /-- Constant internal shear force `S` along the beam. -/
  S : ℝ
  /-- Applied external end moment `M_J` at start node `J` (`x = 0`). -/
  M_J : ℝ
  /-- Applied external end moment `M_K` at end node `K` (`x = L`). -/
  M_K : ℝ
  /-- Internal bending moment distribution `M(x)` along the beam. -/
  M : ℝ → ℝ
  /-- Linear bending moment variation `M(x) = -M_J - S * x` on `[0, L]`. -/
  M_eq : ∀ x ∈ Set.Icc 0 L, M x = -M_J - S * x
  /-- Boundary moment condition `M(L) = M_K` at end node `K`. -/
  M_K_eq : M L = M_K

namespace BeamEquilibrium

variable {L : ℝ} (E : BeamEquilibrium L)

/-- Applied external shear force `S_J = -S` at start node `J` (`x = 0`). -/
def S_J : ℝ :=
  -E.S

@[simp]
theorem S_J_def : E.S_J = -E.S :=
  rfl

/-- Applied external shear force `S_K = S` at end node `K` (`x = L`). -/
def S_K : ℝ :=
  E.S

@[simp]
theorem S_K_def : E.S_K = E.S :=
  rfl

/-- Vertical force equilibrium `S_J + S_K = 0`. -/
theorem shear_sum_eq_zero : E.S_J + E.S_K = 0 := by
  simp [S_J_def, S_K_def]

/-- Moment equilibrium `M_J + M_K + S_K * L = 0` about node `J`. -/
theorem moment_balance_eq_zero : E.M_J + E.M_K + E.S_K * L = 0 := by
  have hML : E.M L = -E.M_J - E.S * L := E.M_eq L (Set.right_mem_Icc.2 E.hL)
  rw [E.M_K_eq] at hML
  simp only [S_K_def]
  linarith

/-- Boundary bending moment `M(0) = -M_J` at start node `J`. -/
theorem M_zero_eq : E.M 0 = -E.M_J := by
  have hM0 : E.M 0 = -E.M_J - E.S * 0 := E.M_eq 0 (Set.left_mem_Icc.2 E.hL)
  linarith

/-- Continuity of internal bending moment `M` on `[0, L]`. -/
theorem continuousOn_M : ContinuousOn E.M (Set.Icc 0 L) := by
  have hlin : ContinuousOn (fun x : ℝ ↦ -E.M_J - E.S * x) (Set.Icc 0 L) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  exact hlin.congr E.M_eq

/-- Canonical equilibrium witness inhabiting `BeamEquilibrium L` for arbitrary `0 ≤ L`, shear
force `S`, and start-node external moment `M_J`. -/
def ofShearMoment {L : ℝ} (hL : 0 ≤ L) (S M_J : ℝ) : BeamEquilibrium L where
  hL := hL
  S := S
  M_J := M_J
  M_K := -M_J - S * L
  M := fun x ↦ -M_J - S * x
  M_eq := fun _ _ ↦ rfl
  M_K_eq := rfl

@[simp]
theorem ofShearMoment_S {L : ℝ} (hL : 0 ≤ L) (S M_J : ℝ) :
    (ofShearMoment hL S M_J).S = S :=
  rfl

@[simp]
theorem ofShearMoment_M_J {L : ℝ} (hL : 0 ≤ L) (S M_J : ℝ) :
    (ofShearMoment hL S M_J).M_J = M_J :=
  rfl

@[simp]
theorem ofShearMoment_M_K {L : ℝ} (hL : 0 ≤ L) (S M_J : ℝ) :
    (ofShearMoment hL S M_J).M_K = -M_J - S * L :=
  rfl

@[simp]
theorem ofShearMoment_M {L : ℝ} (hL : 0 ≤ L) (S M_J x : ℝ) :
    (ofShearMoment hL S M_J).M x = -M_J - S * x :=
  rfl

/-- Applied external shear force `S_J` at start node `J` of `ofShearMoment hL S M_J`. -/
theorem ofShearMoment_S_J {L : ℝ} (hL : 0 ≤ L) (S M_J : ℝ) :
    (ofShearMoment hL S M_J).S_J = -S :=
  rfl

/-- Applied external shear force `S_K` at end node `K` of `ofShearMoment hL S M_J`. -/
theorem ofShearMoment_S_K {L : ℝ} (hL : 0 ≤ L) (S M_J : ℝ) :
    (ofShearMoment hL S M_J).S_K = S :=
  rfl

end BeamEquilibrium

/-! ### 2. Bivector Slope Integral and 3D/4D Virtual Work Volume Integrals -/

private theorem e4_12_mul_03 : (e4 1 * e4 2) * (e4 0 * e4 3) = unitVol4 := by
  calc
    (e4 1 * e4 2) * (e4 0 * e4 3)
      = e4 1 * (e4 2 * e4 0) * e4 3 := by simp only [mul_assoc]
    _ = e4 1 * (-(e4 0 * e4 2)) * e4 3 := by rw [e4_mul_comm 2 0]
    _ = -((e4 1 * e4 0) * e4 2 * e4 3) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-(e4 0 * e4 1)) * e4 2 * e4 3) := by rw [e4_mul_comm 1 0]
    _ = unitVol4 := by simp only [neg_mul, neg_neg, unitVol4_def, mul_assoc]

/-- Evaluation of the `Ext4` interval integral of `C.curvatureWedge` on `[0, x]` as a scalar
multiple of the bending-plane bivector `e4 1 * e4 2`. -/
theorem extIntegral_curvatureWedge {L : ℝ} (C : BeamCompatibility L) (x : ℝ) :
    extIntegral 0 x C.curvatureWedge = (∫ t in (0 : ℝ)..x, C.κ t) • (e4 1 * e4 2) := by
  have hcongr : Set.EqOn C.curvatureWedge (fun t ↦ C.κ t • (e4 1 * e4 2)) (Set.uIcc 0 x) :=
    fun t _ ↦ C.curvatureWedge_eq t
  rw [extIntegral_congr hcongr, extIntegral_smul_const]

/-- Bivector slope increment `C.slopeBivector x - C.slopeBivector 0` on `[0, L]` as the `Ext4`
integral of `C.curvatureWedge`. -/
theorem slopeBivector_sub_eq_integral {L : ℝ} (C : BeamCompatibility L)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    C.slopeBivector x - C.slopeBivector 0 = extIntegral 0 x C.curvatureWedge := by
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt C.θ (C.κ t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    exact C.hasDeriv_θ t (Set.Icc_subset_Icc_right hx.2 ht)
  have hint : IntervalIntegrable C.κ volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
    exact (C.cont_κ.mono (Set.Icc_subset_Icc_right hx.2)).integrableOn_Icc
  have hftc : (∫ t in (0 : ℝ)..x, C.κ t) = C.θ x - C.θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [extIntegral_curvatureWedge, hftc, sub_smul, BeamCompatibility.slopeBivector_def,
    BeamCompatibility.slopeBivector_def]

/-- Bivector slope increment `C.slopeBivector x - C.slopeBivector 0` on `[0, L]` expressed as the
scalar curvature integral multiplying `e4 1 * e4 2`. -/
theorem slopeBivector_sub_eq_smul {L : ℝ} (C : BeamCompatibility L)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    C.slopeBivector x - C.slopeBivector 0 = (∫ t in (0 : ℝ)..x, C.κ t) • (e4 1 * e4 2) := by
  rw [slopeBivector_sub_eq_integral C hx, extIntegral_curvatureWedge]

/-- 3D oriented volume integral representing internal bending virtual work along `[0, L]`. -/
noncomputable def beamVirtualWork3D {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) : Ext4 :=
  extIntegral 0 L (fun x ↦
    e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2) * ExteriorAlgebra.ι ℝ (E.M x • b4 3))

theorem beamVirtualWork3D_def {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    beamVirtualWork3D E C = extIntegral 0 L (fun x ↦
      e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2) * ExteriorAlgebra.ι ℝ (E.M x • b4 3)) :=
  rfl

/-- Evaluation of the 3D beam virtual work integral as `(∫ x in 0..L, E.M x * C.κ x) • unitVol3`. -/
theorem beamVirtualWork3D_eq {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    beamVirtualWork3D E C = (∫ x in (0 : ℝ)..L, E.M x * C.κ x) • unitVol3 := by
  have hcongr : Set.EqOn
      (fun x ↦ e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2) * ExteriorAlgebra.ι ℝ (E.M x • b4 3))
      (fun x ↦ (E.M x * C.κ x) • unitVol3) (Set.uIcc 0 L) := by
    intro x _
    dsimp only
    simp only [map_smul, ← e4_def, mul_smul_comm, smul_mul_assoc, smul_smul, ← unitVol3_def]
  rw [beamVirtualWork3D_def, extIntegral_congr hcongr, extIntegral_smul_const]

/-- 4D oriented volume integral representing internal bending virtual work along `[0, L]`. -/
noncomputable def beamVirtualWork4D {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) : Ext4 :=
  extIntegral 0 L (fun x ↦
    e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2) * (e4 0 * ExteriorAlgebra.ι ℝ (E.M x • b4 3)))

theorem beamVirtualWork4D_def {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    beamVirtualWork4D E C = extIntegral 0 L (fun x ↦
      e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2) * (e4 0 * ExteriorAlgebra.ι ℝ (E.M x • b4 3))) :=
  rfl

/-- Evaluation of the 4D beam virtual work integral as `(∫ x in 0..L, E.M x * C.κ x) • unitVol4`. -/
theorem beamVirtualWork4D_eq {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    beamVirtualWork4D E C = (∫ x in (0 : ℝ)..L, E.M x * C.κ x) • unitVol4 := by
  have hcongr : Set.EqOn
      (fun x ↦
        e4 1 * ExteriorAlgebra.ι ℝ (C.κ x • b4 2) * (e4 0 * ExteriorAlgebra.ι ℝ (E.M x • b4 3)))
      (fun x ↦ (E.M x * C.κ x) • unitVol4) (Set.uIcc 0 L) := by
    intro x _
    dsimp only
    simp only [map_smul, ← e4_def, mul_smul_comm, smul_mul_assoc, smul_smul, e4_12_mul_03]
  rw [beamVirtualWork4D_def, extIntegral_congr hcongr, extIntegral_smul_const]

/-- Pre-multiplying the 3D beam virtual work integral by `e4 0` yields the 4D beam virtual work
integral. -/
theorem e4_zero_mul_beamVirtualWork3D {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) :
    e4 0 * beamVirtualWork3D E C = beamVirtualWork4D E C := by
  rw [beamVirtualWork3D_eq, beamVirtualWork4D_eq, mul_smul_comm, e4_zero_mul_unitVol3]

/-! ### 3. Geometric Integration by Parts & Principle of Virtual Work -/

/-- Evaluation of the shear-slice volume integral `∫ x in 0..L, C.θ x * (-E.S)` via the
Fundamental Theorem of Calculus. -/
theorem shear_slice_integral_eq {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    (∫ x in (0 : ℝ)..L, C.θ x * (-E.S)) = -E.S * (C.vK - C.vJ) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt C.v (C.θ x) x := by
    intro x hx
    rw [Set.uIcc_of_le C.hL] at hx
    exact C.hasDeriv_v x hx
  have hint : IntervalIntegrable C.θ volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le C.hL]
    exact C.continuousOn_θ.integrableOn_Icc
  have hftc : (∫ x in (0 : ℝ)..L, C.θ x) = C.v L - C.v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const, hftc, BeamCompatibility.vK_def,
    BeamCompatibility.vJ_def, mul_comm]

/-- Evaluation of the 3D `Ext4`-valued shear-slice volume integral
`extIntegral 0 L (fun x ↦ C.slopeBivector x * ExteriorAlgebra.ι ℝ ((-E.S) • b4 3))` as
`(-E.S * (C.vK - C.vJ)) • unitVol3`. -/
theorem shear_slice_volume_3D {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    extIntegral 0 L (fun x ↦ C.slopeBivector x * ExteriorAlgebra.ι ℝ ((-E.S) • b4 3)) =
      (-E.S * (C.vK - C.vJ)) • unitVol3 := by
  have hcongr : Set.EqOn
      (fun x ↦ C.slopeBivector x * ExteriorAlgebra.ι ℝ ((-E.S) • b4 3))
      (fun x ↦ (C.θ x * (-E.S)) • unitVol3) (Set.uIcc 0 L) := by
    intro x _
    dsimp only
    rw [BeamCompatibility.slopeBivector_def, map_smul, ← e4_def 3, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← unitVol3_def]
  rw [extIntegral_congr hcongr, extIntegral_smul_const, shear_slice_integral_eq]

/-- Evaluation of the 4D `Ext4`-valued shear-slice volume integral
`extIntegral 0 L (fun x ↦ C.slopeBivector x * (e4 0 * ExteriorAlgebra.ι ℝ ((-E.S) • b4 3)))` as
`(-E.S * (C.vK - C.vJ)) • unitVol4`. -/
theorem shear_slice_volume_4D {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    extIntegral 0 L (fun x ↦
        C.slopeBivector x * (e4 0 * ExteriorAlgebra.ι ℝ ((-E.S) • b4 3))) =
      (-E.S * (C.vK - C.vJ)) • unitVol4 := by
  have hcongr : Set.EqOn
      (fun x ↦ C.slopeBivector x * (e4 0 * ExteriorAlgebra.ι ℝ ((-E.S) • b4 3)))
      (fun x ↦ (C.θ x * (-E.S)) • unitVol4) (Set.uIcc 0 L) := by
    intro x _
    dsimp only
    rw [BeamCompatibility.slopeBivector_def, map_smul, ← e4_def 3, mul_smul_comm (-E.S),
      smul_mul_assoc, mul_smul_comm, smul_smul, e4_12_mul_03]
  rw [extIntegral_congr hcongr, extIntegral_smul_const, shear_slice_integral_eq]

/-- Negated shear-slice integral expressed in terms of applied end shears `E.S_K` and `E.S_J`. -/
theorem neg_shear_slice_integral_eq {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) :
    -(∫ x in (0 : ℝ)..L, C.θ x * (-E.S)) = E.S_K * C.vK + E.S_J * C.vJ := by
  rw [shear_slice_integral_eq]
  simp only [BeamEquilibrium.S_K_def, BeamEquilibrium.S_J_def]
  ring

/-- Identity `E.S * (C.vK - C.vJ) = E.S_K * C.vK + E.S_J * C.vJ` relating internal shear to
applied end shears. -/
theorem shear_end_work_eq {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    E.S * (C.vK - C.vJ) = E.S_K * C.vK + E.S_J * C.vJ := by
  simp only [BeamEquilibrium.S_K_def, BeamEquilibrium.S_J_def]
  ring

/-- Integration-by-parts evaluation of the moment-curvature work integral
`∫ x in 0..L, E.M x * C.κ x` in terms of end moments, slopes, shear, and end deflections. -/
theorem beam_integral_M_mul_kappa {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    (∫ x in (0 : ℝ)..L, E.M x * C.κ x) =
      E.M_K * C.θK + E.M_J * C.θJ + E.S * (C.vK - C.vJ) := by
  let u : ℝ → ℝ := fun x ↦ -E.M_J - E.S * x
  let u' : ℝ → ℝ := fun _ ↦ -E.S
  have hu : ContinuousOn u (Set.uIcc 0 L) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hv : ContinuousOn C.θ (Set.uIcc 0 L) := by
    rw [Set.uIcc_of_le C.hL]
    exact C.continuousOn_θ
  have huu' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt u (u' x) x := fun x _ ↦ by
    have h : HasDerivAt u (0 - E.S * 1) x :=
      (hasDerivAt_const x (-E.M_J)).sub ((hasDerivAt_id x).const_mul E.S)
    exact h.congr_deriv (by dsimp [u']; ring)
  have hvv' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt C.θ (C.κ x) x := by
    intro x hx
    rw [min_eq_left C.hL, max_eq_right C.hL] at hx
    exact C.hasDeriv_θ x (Set.Ioo_subset_Icc_self hx)
  have hu' : IntervalIntegrable u' volume 0 L := intervalIntegrable_const
  have hv' : IntervalIntegrable C.κ volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le C.hL]
    exact C.cont_κ.integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hv huu' hvv' hu' hv'
  have hcongr : Set.EqOn (fun x ↦ E.M x * C.κ x) (fun x ↦ u x * C.κ x) (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le E.hL] at hx
    dsimp only
    rw [E.M_eq x hx]
  have hshear : (∫ x in (0 : ℝ)..L, u' x * C.θ x) = -E.S * (C.vK - C.vJ) := by
    have hmul : (fun x ↦ u' x * C.θ x) = fun x ↦ C.θ x * (-E.S) := by
      ext x
      exact mul_comm (-E.S) (C.θ x)
    rw [hmul, shear_slice_integral_eq]
  have huL : u L = E.M_K := by
    dsimp [u]
    rw [← E.M_eq L (Set.right_mem_Icc.2 E.hL), E.M_K_eq]
  have hu0 : u 0 = -E.M_J := by
    dsimp [u]
    ring
  rw [intervalIntegral.integral_congr hcongr, hibp, hshear, huL, hu0,
    BeamCompatibility.θK_def, BeamCompatibility.θJ_def]
  ring

/-- Integration-by-parts evaluation of `∫ x in 0..L, E.M x * C.κ x` expressed purely in terms of
applied end actions `M_K, M_J, S_K, S_J` and end kinematics `θK, θJ, vK, vJ`. -/
theorem beam_integral_M_mul_kappa_eq_end_work {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) :
    (∫ x in (0 : ℝ)..L, E.M x * C.κ x) =
      E.M_K * C.θK + E.M_J * C.θJ + E.S_K * C.vK + E.S_J * C.vJ := by
  rw [beam_integral_M_mul_kappa, shear_end_work_eq]
  ring

/-- Geometric decomposition of the 3D virtual work volume into end-moment, internal flexural,
and shear-displacement sub-volumes. -/
theorem beamVirtualWork3D_ibp_decomp {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    (E.M_K * C.θK) • unitVol3 =
      (-(E.M_J * C.θJ) + (∫ x in (0 : ℝ)..L, E.M x * C.κ x) -
        E.S * (C.vK - C.vJ)) • unitVol3 := by
  congr 1
  rw [beam_integral_M_mul_kappa]
  ring

/-- Principle of Virtual Work for Euler-Bernoulli beam flexure in 3D exterior algebra: the 3D
external virtual work equals the 3D internal flexural virtual work `beamVirtualWork3D E C`. -/
theorem beam_principle_of_virtual_work_3D {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) :
    (E.M_K * C.θK + E.M_J * C.θJ + E.S_K * C.vK + E.S_J * C.vJ) • unitVol3 =
      beamVirtualWork3D E C := by
  rw [beamVirtualWork3D_eq, beam_integral_M_mul_kappa_eq_end_work]

/-- Geometric decomposition of the 4D virtual work volume into end-moment, internal flexural,
and shear-displacement sub-volumes. -/
theorem beamVirtualWork4D_ibp_decomp {L : ℝ} (E : BeamEquilibrium L) (C : BeamCompatibility L) :
    (E.M_K * C.θK) • unitVol4 =
      (-(E.M_J * C.θJ) + (∫ x in (0 : ℝ)..L, E.M x * C.κ x) -
        E.S * (C.vK - C.vJ)) • unitVol4 := by
  congr 1
  rw [beam_integral_M_mul_kappa]
  ring

/-- Principle of Virtual Work for Euler-Bernoulli beam flexure in 4D exterior algebra: the 4D
external virtual work equals the 4D internal flexural virtual work `beamVirtualWork4D E C`. -/
theorem beam_principle_of_virtual_work_4D {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) :
    (E.M_K * C.θK + E.M_J * C.θJ + E.S_K * C.vK + E.S_J * C.vJ) • unitVol4 =
      beamVirtualWork4D E C := by
  rw [beamVirtualWork4D_eq, beam_integral_M_mul_kappa_eq_end_work]

/-- Scalar Principle of Virtual Work for Euler-Bernoulli beam flexure: external virtual work of
end moments and end shears equals the internal moment-curvature work integral. -/
theorem beam_principle_of_virtual_work_scalar {L : ℝ} (E : BeamEquilibrium L)
    (C : BeamCompatibility L) :
    E.M_K * C.θK + E.M_J * C.θJ + E.S_K * C.vK + E.S_J * C.vJ =
      ∫ x in (0 : ℝ)..L, E.M x * C.κ x :=
  (beam_integral_M_mul_kappa_eq_end_work E C).symm

/-- Non-vacuity witness showing that for any positive beam span `0 < L`, there exist an
equilibrium system `E : BeamEquilibrium L` and a compatibility system `C : BeamCompatibility L`
with non-zero 4D virtual work `beamVirtualWork4D E C ≠ 0`. -/
theorem exists_nondegenerate_beam_virtualWork4D {L : ℝ} (hL : 0 < L) :
    ∃ (E : BeamEquilibrium L) (C : BeamCompatibility L), beamVirtualWork4D E C ≠ 0 := by
  refine ⟨BeamEquilibrium.ofShearMoment hL.le 0 (-1),
    BeamCompatibility.ofQuadratic hL.le 0 0 1, ?_⟩
  rw [beamVirtualWork4D_eq]
  simp only [BeamEquilibrium.ofShearMoment_M, BeamCompatibility.ofQuadratic_κ, neg_neg, zero_mul,
    sub_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  intro hzero
  have hcoeff := congrArg vol4Coeff hzero
  rw [vol4Coeff_smul_unitVol4, map_zero] at hcoeff
  exact hL.ne' hcoeff

end Papers.arxiv_2603_16488
