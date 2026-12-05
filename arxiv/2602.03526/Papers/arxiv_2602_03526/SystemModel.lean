module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Rizwana Ahmad, Iman
   Tavakkolnia, Harald Haas, "Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
   Systems", arXiv:2602.03526, https://arxiv.org/abs/2602.03526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# VCSEL Optical Wireless System Model

This module formalizes the geometric transmitter array configuration, Gaussian beam irradiance
propagation, and receiver front-end optical power model for indoor vertical-cavity surface-emitting
laser (VCSEL) optical wireless communication systems.

## Main declarations
- `Papers.arxiv_2602_03526.beamDir`, `Papers.arxiv_2602_03526.norm_beamDir_eq_one`: unit
  steering direction vector from polar and azimuthal angles.
- `Papers.arxiv_2602_03526.gridVec`, `Papers.arxiv_2602_03526.gridDist`,
  `Papers.arxiv_2602_03526.gridDist_sq_eq`: 3D transmitter-to-receiver displacement vector and
  Euclidean link distance.
- `Papers.arxiv_2602_03526.angularDiff`, `Papers.arxiv_2602_03526.angularDiff_eq_arccos`,
  `Papers.arxiv_2602_03526.angularDiff_eq_zero_of_smul`: angular deviation between the main
  beam axis and the link vector.
- `Papers.arxiv_2602_03526.gaussianIrradiance`,
  `Papers.arxiv_2602_03526.farFieldIrradiance`,
  `Papers.arxiv_2602_03526.gaussianIrradiance_mul_eq_farFieldIrradiance`: Gaussian beam
  irradiance and its far-field divergence approximation.
- `Papers.arxiv_2602_03526.farFieldIrradiance_zero_strictAntiOn`,
  `Papers.arxiv_2602_03526.farFieldIrradiance_strictMonoOn_Ioc`,
  `Papers.arxiv_2602_03526.farFieldIrradiance_strictAntiOn_Ici`,
  `Papers.arxiv_2602_03526.isMaxOn_farFieldIrradiance_sqrt_two_mul`: unimodality and unique
  global maximizer of off-axis far-field irradiance in the divergence angle, demonstrating the
  power-concentration versus spatial-spread trade-off.
- `Papers.arxiv_2602_03526.integral_gaussianIrradiance_plane_eq`: total optical power
  conservation of the 2D transverse Gaussian irradiance profile over `ℝ × ℝ`.
- `Papers.arxiv_2602_03526.fovGate`, `Papers.arxiv_2602_03526.upwardNormal`,
  `Papers.arxiv_2602_03526.incidenceAngle`,
  `Papers.arxiv_2602_03526.incidenceAngle_le_iff_mem_directionalCone`,
  `Papers.arxiv_2602_03526.concentratorGain`, `Papers.arxiv_2602_03526.receivedPower`,
  `Papers.arxiv_2602_03526.VCSELArray`, `Papers.arxiv_2602_03526.ReceiverOptics`,
  `Papers.arxiv_2602_03526.receivedPowerFarField`: receiver front-end model, field-of-view
  directional cone equivalence, and composite far-field received optical power.

## Source correspondence
- `Div_Angle_VCSEL_Final.tex`, Section II:
  - Eq. (1): `beamDir`
  - Eq. (2): `gridVec`, `gridDist`
  - Eq. (3): `angularDiff`, `angularDiff_eq_arccos`
  - Eq. (4): `gaussianIrradiance`
  - Eq. (5): `farFieldIrradiance`,
    `gaussianIrradiance_mul_eq_farFieldIrradiance`
  - Eq. (6): `fovGate`, `incidenceAngle`, `receivedPower`, `receivedPowerFarField`

## Formalization Notes
None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_03526

section TransmitterGeometry

/-- Unit main beam direction vector in `ℝ³` determined by polar angle `θMain` and azimuthal
angle `φMain`. -/
noncomputable def beamDir (θMain φMain : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.sin θMain * Real.cos φMain, Real.sin θMain * Real.sin φMain, Real.cos θMain]

/-- Definitional unfolding of `beamDir`. -/
theorem beamDir_def (θMain φMain : ℝ) :
    beamDir θMain φMain =
      WithLp.toLp 2
        ![Real.sin θMain * Real.cos φMain, Real.sin θMain * Real.sin φMain, Real.cos θMain] := by
  rfl

/-- Zeroth coordinate (`x`-component) of `beamDir θMain φMain`. -/
@[simp, grind =]
theorem beamDir_apply_zero (θMain φMain : ℝ) :
    beamDir θMain φMain 0 = Real.sin θMain * Real.cos φMain := by
  rfl

/-- First coordinate (`y`-component) of `beamDir θMain φMain`. -/
@[simp, grind =]
theorem beamDir_apply_one (θMain φMain : ℝ) :
    beamDir θMain φMain 1 = Real.sin θMain * Real.sin φMain := by
  rfl

/-- Second coordinate (`z`-component) of `beamDir θMain φMain`. -/
@[simp, grind =]
theorem beamDir_apply_two (θMain φMain : ℝ) :
    beamDir θMain φMain 2 = Real.cos θMain := by
  rfl

/-- Every steering vector `beamDir θMain φMain` has unit Euclidean norm. -/
@[simp]
theorem norm_beamDir_eq_one (θMain φMain : ℝ) : ‖beamDir θMain φMain‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, beamDir_apply_zero, beamDir_apply_one, beamDir_apply_two]
  have h1 :
      (Real.sin θMain * Real.cos φMain) ^ 2 + (Real.sin θMain * Real.sin φMain) ^ 2 =
        Real.sin θMain ^ 2 * (Real.cos φMain ^ 2 + Real.sin φMain ^ 2) := by
    ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq, one_pow]

/-- Every steering vector `beamDir θMain φMain` is nonzero. -/
@[simp]
theorem beamDir_ne_zero (θMain φMain : ℝ) : beamDir θMain φMain ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_beamDir_eq_one]
  exact one_ne_zero

/-- Spatial displacement vector from transmitter position `txPos` to receiver position
`rxPos`. -/
def gridVec (rxPos txPos : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rxPos - txPos

/-- Definitional unfolding of `gridVec`. -/
theorem gridVec_def (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    gridVec rxPos txPos = rxPos - txPos := by
  rfl

/-- Coordinatewise evaluation of `gridVec`. -/
@[simp, grind =]
theorem gridVec_apply (rxPos txPos : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    gridVec rxPos txPos i = rxPos i - txPos i := by
  rfl

/-- Euclidean distance between transmitter position `txPos` and receiver position `rxPos`. -/
noncomputable def gridDist (rxPos txPos : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖gridVec rxPos txPos‖

/-- Definitional unfolding of `gridDist`. -/
theorem gridDist_def (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    gridDist rxPos txPos = ‖gridVec rxPos txPos‖ := by
  rfl

/-- Link distance `gridDist rxPos txPos` is nonnegative. -/
theorem gridDist_nonneg (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gridDist rxPos txPos :=
  norm_nonneg _

/-- Link distance `gridDist rxPos txPos` vanishes when receiver and transmitter coincide. -/
@[simp]
theorem gridDist_self (pos : EuclideanSpace ℝ (Fin 3)) : gridDist pos pos = 0 := by
  simp [gridDist, gridVec]

/-- Link distance `gridDist rxPos txPos` is strictly positive if and only if `rxPos ≠ txPos`. -/
theorem gridDist_pos_iff (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    0 < gridDist rxPos txPos ↔ rxPos ≠ txPos := by
  rw [gridDist_def, gridVec_def, norm_pos_iff, sub_ne_zero]

/-- Explicit 3D coordinate sum-of-squares formula for `gridDist rxPos txPos ^ 2`. -/
theorem gridDist_sq_eq (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    gridDist rxPos txPos ^ 2 =
      (rxPos 0 - txPos 0) ^ 2 + (rxPos 1 - txPos 1) ^ 2 + (rxPos 2 - txPos 2) ^ 2 := by
  rw [gridDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, gridVec_apply]

end TransmitterGeometry

section GaussianBeamIrradiance

/-- Angular deviation between the beam steering axis `beamDir θMain φMain` and the
transmitter-to-receiver displacement `gridVec rxPos txPos`. -/
noncomputable def angularDiff (θMain φMain : ℝ)
    (rxPos txPos : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle (beamDir θMain φMain) (gridVec rxPos txPos)

/-- Definitional unfolding of `angularDiff`. -/
theorem angularDiff_def (θMain φMain : ℝ) (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    angularDiff θMain φMain rxPos txPos =
      InnerProductGeometry.angle (beamDir θMain φMain) (gridVec rxPos txPos) := by
  rfl

/-- Explicit inverse-cosine dot-product formula for `angularDiff`, simplified using the unit norm
of `beamDir θMain φMain`. -/
theorem angularDiff_eq_arccos (θMain φMain : ℝ) (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    angularDiff θMain φMain rxPos txPos =
      Real.arccos (⟪beamDir θMain φMain, gridVec rxPos txPos⟫ / gridDist rxPos txPos) := by
  rw [angularDiff_def, InnerProductGeometry.angle, norm_beamDir_eq_one, one_mul, gridDist_def]

/-- Angular deviation `angularDiff` is nonnegative. -/
theorem angularDiff_nonneg (θMain φMain : ℝ) (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ angularDiff θMain φMain rxPos txPos :=
  InnerProductGeometry.angle_nonneg _ _

/-- Angular deviation `angularDiff` is at most `π`. -/
theorem angularDiff_le_pi (θMain φMain : ℝ) (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    angularDiff θMain φMain rxPos txPos ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- When the receiver lies strictly along the forward beam axis (`gridVec = c • beamDir` with
`0 < c`), the angular deviation vanishes. -/
theorem angularDiff_eq_zero_of_smul {θMain φMain c : ℝ}
    {rxPos txPos : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (h : gridVec rxPos txPos = c • beamDir θMain φMain) :
    angularDiff θMain φMain rxPos txPos = 0 := by
  rw [angularDiff_def, h, InnerProductGeometry.angle_smul_right_of_pos _ _ hc,
    InnerProductGeometry.angle_self (beamDir_ne_zero θMain φMain)]

/-- Gaussian beam irradiance at link distance `d`, beam radius `w`, transmitted optical power
`Pt`, and angular deviation `θDiff`. -/
noncomputable def gaussianIrradiance (Pt w d θDiff : ℝ) : ℝ :=
  (2 * Pt / (Real.pi * w ^ 2)) * Real.exp (-2 * (d * θDiff / w) ^ 2)

/-- Definitional unfolding of `gaussianIrradiance`. -/
theorem gaussianIrradiance_def (Pt w d θDiff : ℝ) :
    gaussianIrradiance Pt w d θDiff =
      (2 * Pt / (Real.pi * w ^ 2)) * Real.exp (-2 * (d * θDiff / w) ^ 2) := by
  rfl

/-- Far-field Gaussian beam irradiance at link distance `d`, beam divergence angle `θDiv`,
transmitted optical power `Pt`, and angular deviation `θDiff`. -/
noncomputable def farFieldIrradiance (Pt θDiv d θDiff : ℝ) : ℝ :=
  (2 * Pt / (Real.pi * (θDiv * d) ^ 2)) * Real.exp (-2 * (θDiff / θDiv) ^ 2)

/-- Definitional unfolding of `farFieldIrradiance`. -/
theorem farFieldIrradiance_def (Pt θDiv d θDiff : ℝ) :
    farFieldIrradiance Pt θDiv d θDiff =
      (2 * Pt / (Real.pi * (θDiv * d) ^ 2)) * Real.exp (-2 * (θDiff / θDiv) ^ 2) := by
  rfl

/-- Substituting the far-field beam radius `w = d * θDiv` (`d ≠ 0`) into `gaussianIrradiance`
yields `farFieldIrradiance`. -/
theorem gaussianIrradiance_mul_eq_farFieldIrradiance {Pt θDiv d θDiff : ℝ} (hd : d ≠ 0) :
    gaussianIrradiance Pt (d * θDiv) d θDiff = farFieldIrradiance Pt θDiv d θDiff := by
  simp only [gaussianIrradiance_def, farFieldIrradiance_def]
  have harg : d * θDiff / (d * θDiv) = θDiff / θDiv := mul_div_mul_left _ _ hd
  rw [harg, mul_comm d θDiv]

/-- `gaussianIrradiance` is nonnegative whenever `0 ≤ Pt`. -/
theorem gaussianIrradiance_nonneg {Pt : ℝ} (hPt : 0 ≤ Pt) (w d θDiff : ℝ) :
    0 ≤ gaussianIrradiance Pt w d θDiff := by
  rw [gaussianIrradiance_def]
  positivity

/-- `farFieldIrradiance` is nonnegative whenever `0 ≤ Pt`. -/
theorem farFieldIrradiance_nonneg {Pt : ℝ} (hPt : 0 ≤ Pt) (θDiv d θDiff : ℝ) :
    0 ≤ farFieldIrradiance Pt θDiv d θDiff := by
  rw [farFieldIrradiance_def]
  positivity

/-- `farFieldIrradiance` is strictly positive for `0 < Pt`, `θDiv ≠ 0`, and `d ≠ 0`. -/
theorem farFieldIrradiance_pos {Pt θDiv d : ℝ} (hPt : 0 < Pt) (hθ : θDiv ≠ 0) (hd : d ≠ 0)
    (θDiff : ℝ) :
    0 < farFieldIrradiance Pt θDiv d θDiff := by
  rw [farFieldIrradiance_def]
  have hden : 0 < Real.pi * (θDiv * d) ^ 2 := by positivity
  exact mul_pos (div_pos (by positivity) hden) (Real.exp_pos _)

/-- As a function of the beam divergence angle `θDiv`, `farFieldIrradiance` is continuous on
`(0, ∞)`. -/
theorem continuousOn_farFieldIrradiance_thetaDiv (Pt d θDiff : ℝ) :
    ContinuousOn (fun θDiv => farFieldIrradiance Pt θDiv d θDiff) (Set.Ioi 0) := by
  by_cases hd : d = 0
  · subst hd
    simp only [farFieldIrradiance, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, zero_mul]
    exact continuousOn_const
  · intro θDiv hθ
    have hθne : θDiv ≠ 0 := ne_of_gt hθ
    have hden : Real.pi * (θDiv * d) ^ 2 ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    unfold farFieldIrradiance
    fun_prop (disch := assumption)

/-- On-axis (`θDiff = 0`), the far-field irradiance is strictly decreasing in the beam
divergence angle `θDiv` on `(0, ∞)` when `0 < Pt` and `d ≠ 0`. -/
theorem farFieldIrradiance_zero_strictAntiOn {Pt d : ℝ} (hPt : 0 < Pt) (hd : d ≠ 0) :
    StrictAntiOn (fun θDiv => farFieldIrradiance Pt θDiv d 0) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  simp only [farFieldIrradiance_def, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Real.exp_zero, mul_one]
  have h₁ : 0 < θ₁ := hθ₁
  have hsq : (θ₁ * d) ^ 2 < (θ₂ * d) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_lt_mul_of_pos_right (sq_lt_sq' (by linarith) hlt) (sq_pos_of_ne_zero hd)
  have hden₁ : 0 < Real.pi * (θ₁ * d) ^ 2 := by positivity
  have hden₂ : Real.pi * (θ₁ * d) ^ 2 < Real.pi * (θ₂ * d) ^ 2 :=
    mul_lt_mul_of_pos_left hsq Real.pi_pos
  exact div_lt_div_of_pos_left (by positivity) hden₁ hden₂

private lemma farFieldIrradiance_eq_scale_mul {Pt θDiv d θDiff : ℝ} (hθ : θDiv ≠ 0)
    (hd : d ≠ 0) (hDiff : θDiff ≠ 0) :
    farFieldIrradiance Pt θDiv d θDiff =
      (2 * Pt / (Real.pi * d ^ 2 * θDiff ^ 2)) *
        ((θDiff / θDiv) ^ 2 * Real.exp (-2 * (θDiff / θDiv) ^ 2)) := by
  rw [farFieldIrradiance_def]
  field_simp

private lemma unit_profile_strictMono_left {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hv : v ≤ 1 / 2) :
    u * Real.exp (-2 * u) < v * Real.exp (-2 * v) := by
  have hne : 2 * (u - v) ≠ 0 := by linarith
  have hexp : 1 + 2 * (u - v) < Real.exp (2 * (u - v)) := by
    linarith [Real.add_one_lt_exp hne]
  have hrat : u / v ≤ 1 + 2 * (u - v) := by
    have hvpos : 0 < v := hu.trans huv
    rw [div_le_iff₀ hvpos]
    nlinarith
  have hlt : u / v < Real.exp (2 * (u - v)) := hrat.trans_lt hexp
  have hvpos : 0 < v := hu.trans huv
  have hmul : u < v * Real.exp (2 * (u - v)) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hvpos).mp hlt
  have hexp_split : Real.exp (2 * (u - v)) = Real.exp (2 * u) * Real.exp (-2 * v) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp_split] at hmul
  have hexp2u : 0 < Real.exp (2 * u) := Real.exp_pos _
  calc
    u * Real.exp (-2 * u)
        = u * (Real.exp (2 * u))⁻¹ := by
          rw [show (-2 : ℝ) * u = -(2 * u) by ring, Real.exp_neg]
    _ < (v * (Real.exp (2 * u) * Real.exp (-2 * v))) * (Real.exp (2 * u))⁻¹ := by
      exact mul_lt_mul_of_pos_right hmul (inv_pos.mpr hexp2u)
    _ = v * Real.exp (-2 * v) := by
      rw [mul_assoc, mul_comm (Real.exp (2 * u)), mul_assoc, mul_inv_cancel₀ hexp2u.ne',
        mul_one]

private lemma unit_profile_strictAnti_right {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u < v) :
    v * Real.exp (-2 * v) < u * Real.exp (-2 * u) := by
  have hupos : 0 < u := by linarith
  have hne : 2 * (v - u) ≠ 0 := by linarith
  have hexp : 1 + 2 * (v - u) < Real.exp (2 * (v - u)) := by
    linarith [Real.add_one_lt_exp hne]
  have hrat : v / u ≤ 1 + 2 * (v - u) := by
    rw [div_le_iff₀ hupos]
    nlinarith
  have hlt : v / u < Real.exp (2 * (v - u)) := hrat.trans_lt hexp
  have hmul : v < u * Real.exp (2 * (v - u)) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hupos).mp hlt
  have hexp_split : Real.exp (2 * (v - u)) = Real.exp (2 * v) * Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp_split] at hmul
  have hexp2v : 0 < Real.exp (2 * v) := Real.exp_pos _
  calc
    v * Real.exp (-2 * v)
        = v * (Real.exp (2 * v))⁻¹ := by
          rw [show (-2 : ℝ) * v = -(2 * v) by ring, Real.exp_neg]
    _ < (u * (Real.exp (2 * v) * Real.exp (-2 * u))) * (Real.exp (2 * v))⁻¹ := by
      exact mul_lt_mul_of_pos_right hmul (inv_pos.mpr hexp2v)
    _ = u * Real.exp (-2 * u) := by
      rw [mul_assoc, mul_comm (Real.exp (2 * v)), mul_assoc, mul_inv_cancel₀ hexp2v.ne',
        mul_one]

/-- Off-axis (`0 < θDiff`), for `0 < Pt` and `d ≠ 0`, the far-field irradiance is strictly
increasing in the divergence angle `θDiv` on `(0, √2 * θDiff]`. -/
theorem farFieldIrradiance_strictMonoOn_Ioc {Pt d θDiff : ℝ} (hPt : 0 < Pt) (hd : d ≠ 0)
    (hθ : 0 < θDiff) :
    StrictMonoOn (fun θDiv => farFieldIrradiance Pt θDiv d θDiff)
      (Set.Ioc 0 (√2 * θDiff)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  have h₁pos : 0 < θ₁ := hθ₁.1
  have h₂pos : 0 < θ₂ := hθ₂.1
  rw [farFieldIrradiance_eq_scale_mul h₁pos.ne' hd hθ.ne',
    farFieldIrradiance_eq_scale_mul h₂pos.ne' hd hθ.ne']
  have hscale : 0 < 2 * Pt / (Real.pi * d ^ 2 * θDiff ^ 2) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hscale
  have hu : 1 / 2 ≤ (θDiff / θ₂) ^ 2 := by
    have hle : θ₂ ≤ √2 * θDiff := hθ₂.2
    have hdiv : 1 / √2 ≤ θDiff / θ₂ := by
      rw [div_le_div_iff₀ (by positivity) h₂pos]
      linarith
    have hsq : (1 / √2 : ℝ) ^ 2 ≤ (θDiff / θ₂) ^ 2 := by
      nlinarith [div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)]
    have hhalf : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    linarith
  have huv : (θDiff / θ₂) ^ 2 < (θDiff / θ₁) ^ 2 := by
    have hdiv : θDiff / θ₂ < θDiff / θ₁ := div_lt_div_of_pos_left hθ h₁pos hlt
    have hpos : 0 < θDiff / θ₂ := div_pos hθ h₂pos
    nlinarith
  exact unit_profile_strictAnti_right hu huv

/-- Off-axis (`0 < θDiff`), for `0 < Pt` and `d ≠ 0`, the far-field irradiance is strictly
decreasing in the divergence angle `θDiv` on `[√2 * θDiff, ∞)`. -/
theorem farFieldIrradiance_strictAntiOn_Ici {Pt d θDiff : ℝ} (hPt : 0 < Pt) (hd : d ≠ 0)
    (hθ : 0 < θDiff) :
    StrictAntiOn (fun θDiv => farFieldIrradiance Pt θDiv d θDiff)
      (Set.Ici (√2 * θDiff)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  have hopt_pos : 0 < √2 * θDiff := by positivity
  have h₁pos : 0 < θ₁ := hopt_pos.trans_le hθ₁
  have h₂pos : 0 < θ₂ := h₁pos.trans hlt
  rw [farFieldIrradiance_eq_scale_mul h₁pos.ne' hd hθ.ne',
    farFieldIrradiance_eq_scale_mul h₂pos.ne' hd hθ.ne']
  have hscale : 0 < 2 * Pt / (Real.pi * d ^ 2 * θDiff ^ 2) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hscale
  have hu : 0 < (θDiff / θ₂) ^ 2 := sq_pos_of_pos (div_pos hθ h₂pos)
  have huv : (θDiff / θ₂) ^ 2 < (θDiff / θ₁) ^ 2 := by
    have hdiv : θDiff / θ₂ < θDiff / θ₁ := div_lt_div_of_pos_left hθ h₁pos hlt
    have hpos : 0 < θDiff / θ₂ := div_pos hθ h₂pos
    nlinarith
  have hv : (θDiff / θ₁) ^ 2 ≤ 1 / 2 := by
    have hle : √2 * θDiff ≤ θ₁ := hθ₁
    have hdiv : θDiff / θ₁ ≤ 1 / √2 := by
      rw [div_le_div_iff₀ h₁pos (by positivity)]
      linarith
    have hsq : (θDiff / θ₁) ^ 2 ≤ (1 / √2 : ℝ) ^ 2 := by
      have hpos : 0 ≤ θDiff / θ₁ := (div_pos hθ h₁pos).le
      nlinarith
    have hhalf : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    linarith
  exact unit_profile_strictMono_left hu huv hv

/-- Off-axis (`0 < θDiff`), for `0 < Pt` and `d ≠ 0`, any divergence angle `θDiv > 0` distinct
from `√2 * θDiff` achieves strictly smaller far-field irradiance than `√2 * θDiff`. -/
theorem farFieldIrradiance_lt_sqrt_two_mul {Pt d θDiff θDiv : ℝ} (hPt : 0 < Pt) (hd : d ≠ 0)
    (hθ : 0 < θDiff) (hpos : 0 < θDiv) (hne : θDiv ≠ √2 * θDiff) :
    farFieldIrradiance Pt θDiv d θDiff <
      farFieldIrradiance Pt (√2 * θDiff) d θDiff := by
  have hopt_pos : 0 < √2 * θDiff := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact farFieldIrradiance_strictMonoOn_Ioc hPt hd hθ ⟨hpos, hlt.le⟩
      ⟨hopt_pos, le_rfl⟩ hlt
  · exact farFieldIrradiance_strictAntiOn_Ici hPt hd hθ le_rfl hgt.le hgt

/-- Off-axis (`0 < θDiff`), for `0 < Pt` and `d ≠ 0`, the far-field irradiance attains its
unique global maximum over `θDiv ∈ (0, ∞)` at `θDiv = √2 * θDiff`. -/
theorem isMaxOn_farFieldIrradiance_sqrt_two_mul {Pt d θDiff : ℝ} (hPt : 0 < Pt) (hd : d ≠ 0)
    (hθ : 0 < θDiff) :
    IsMaxOn (fun θDiv => farFieldIrradiance Pt θDiv d θDiff) (Set.Ioi 0)
      (√2 * θDiff) := by
  intro θDiv hθDiv
  by_cases heq : θDiv = √2 * θDiff
  · subst heq
    exact le_rfl
  · exact (farFieldIrradiance_lt_sqrt_two_mul hPt hd hθ hθDiv heq).le

/-- Total optical power conservation over `ℝ × ℝ`: integrating the 2D Gaussian beam irradiance
profile of width `w > 0` across the transverse receiver plane yields the transmitted power
`Pt`. -/
theorem integral_gaussianIrradiance_plane_eq (Pt : ℝ) {w : ℝ} (hw : 0 < w) :
    ∫ p : ℝ × ℝ,
        (2 * Pt / (Real.pi * w ^ 2)) * Real.exp (-2 * (p.1 ^ 2 + p.2 ^ 2) / w ^ 2) = Pt := by
  let b : ℝ := 2 / w ^ 2
  have hb : 0 < b := by positivity
  have hfun :
      (fun p : ℝ × ℝ =>
        (2 * Pt / (Real.pi * w ^ 2)) * Real.exp (-2 * (p.1 ^ 2 + p.2 ^ 2) / w ^ 2)) =
      fun p : ℝ × ℝ =>
        (2 * Pt / (Real.pi * w ^ 2)) *
          (Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2)) := by
    ext p
    congr 1
    rw [← Real.exp_add]
    congr 1
    simp only [b]
    ring
  rw [hfun, MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (fun x : ℝ => Real.exp (-b * x ^ 2))
      (fun y : ℝ => Real.exp (-b * y ^ 2)),
    integral_gaussian b, ← sq, Real.sq_sqrt (div_pos Real.pi_pos hb).le]
  simp only [b]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw.ne'
  field_simp

end GaussianBeamIrradiance

section ReceiverFrontEnd

/-- Field-of-view indicator gate: equals `1` if `|ψ| ≤ ψFoV` and `0` otherwise. -/
noncomputable def fovGate (ψ ψFoV : ℝ) : ℝ :=
  if |ψ| ≤ ψFoV then 1 else 0

/-- Definitional unfolding of `fovGate`. -/
theorem fovGate_def (ψ ψFoV : ℝ) :
    fovGate ψ ψFoV = if |ψ| ≤ ψFoV then 1 else 0 := by
  rfl

/-- Evaluation of `fovGate` inside the field of view (`|ψ| ≤ ψFoV`). -/
@[simp, grind =]
theorem fovGate_of_abs_le {ψ ψFoV : ℝ} (h : |ψ| ≤ ψFoV) : fovGate ψ ψFoV = 1 := by
  simp [fovGate, h]

/-- Evaluation of `fovGate` outside the field of view (`ψFoV < |ψ|`). -/
@[simp, grind =]
theorem fovGate_of_lt_abs {ψ ψFoV : ℝ} (h : ψFoV < |ψ|) : fovGate ψ ψFoV = 0 := by
  simp [fovGate, not_le.mpr h]

/-- `fovGate` is always nonnegative. -/
theorem fovGate_nonneg (ψ ψFoV : ℝ) : 0 ≤ fovGate ψ ψFoV := by
  unfold fovGate
  split_ifs <;> norm_num

/-- `fovGate` is always at most `1`. -/
theorem fovGate_le_one (ψ ψFoV : ℝ) : fovGate ψ ψFoV ≤ 1 := by
  unfold fovGate
  split_ifs <;> norm_num

/-- Upward unit normal vector `(0, 0, 1)` of a horizontally mounted receiver. -/
noncomputable def upwardNormal : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- Definitional unfolding of `upwardNormal`. -/
theorem upwardNormal_def : upwardNormal = WithLp.toLp 2 ![0, 0, 1] := by
  rfl

/-- Zeroth coordinate of `upwardNormal`. -/
@[simp, grind =]
theorem upwardNormal_apply_zero : upwardNormal 0 = 0 := by
  rfl

/-- First coordinate of `upwardNormal`. -/
@[simp, grind =]
theorem upwardNormal_apply_one : upwardNormal 1 = 0 := by
  rfl

/-- Second coordinate of `upwardNormal`. -/
@[simp, grind =]
theorem upwardNormal_apply_two : upwardNormal 2 = 1 := by
  rfl

/-- `upwardNormal` has unit Euclidean norm. -/
@[simp]
theorem norm_upwardNormal_eq_one : ‖upwardNormal‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- `upwardNormal` is nonzero. -/
@[simp]
theorem upwardNormal_ne_zero : upwardNormal ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_upwardNormal_eq_one]
  exact one_ne_zero

/-- Angle of incidence at a horizontally mounted receiver at `rxPos` from a transmitter at
`txPos`. -/
noncomputable def incidenceAngle (rxPos txPos : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle upwardNormal (txPos - rxPos)

/-- Definitional unfolding of `incidenceAngle`. -/
theorem incidenceAngle_def (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    incidenceAngle rxPos txPos = InnerProductGeometry.angle upwardNormal (txPos - rxPos) := by
  rfl

/-- `incidenceAngle` is nonnegative. -/
theorem incidenceAngle_nonneg (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ incidenceAngle rxPos txPos :=
  InnerProductGeometry.angle_nonneg _ _

/-- `incidenceAngle` is at most `π`. -/
theorem incidenceAngle_le_pi (rxPos txPos : EuclideanSpace ℝ (Fin 3)) :
    incidenceAngle rxPos txPos ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- When `rxPos ≠ txPos` and `ψFoV ∈ [0, π]`, the incidence angle lies within `ψFoV` if and
only if the transmitter position lies in the closed upward directional cone at `rxPos`. -/
theorem incidenceAngle_le_iff_mem_directionalCone
    {rxPos txPos : EuclideanSpace ℝ (Fin 3)} (hne : rxPos ≠ txPos)
    {ψFoV : ℝ} (hψ₀ : 0 ≤ ψFoV) (hψπ : ψFoV ≤ Real.pi) :
    incidenceAngle rxPos txPos ≤ ψFoV ↔
      txPos ∈ EuclideanGeometry.directionalCone rxPos upwardNormal ψFoV := by
  rw [EuclideanGeometry.mem_directionalCone_iff]
  have hnorm : 0 < ‖txPos - rxPos‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hinner :
      ⟪upwardNormal, txPos - rxPos⟫ =
        ‖txPos - rxPos‖ * Real.cos (incidenceAngle rxPos txPos) := by
    rw [incidenceAngle_def, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
      norm_upwardNormal_eq_one, one_mul, mul_comm]
  rw [hinner, mul_le_mul_iff_right₀ hnorm]
  have hinc_mem : incidenceAngle rxPos txPos ∈ Set.Icc 0 Real.pi :=
    ⟨incidenceAngle_nonneg rxPos txPos, incidenceAngle_le_pi rxPos txPos⟩
  have hψ_mem : ψFoV ∈ Set.Icc 0 Real.pi := ⟨hψ₀, hψπ⟩
  refine ⟨fun h => Real.strictAntiOn_cos.antitoneOn hinc_mem hψ_mem h, fun h => ?_⟩
  by_contra! hlt
  exact (Real.strictAntiOn_cos hψ_mem hinc_mem hlt).not_ge h

/-- Optical concentrator gain `n ^ 2 / (sin ψFoV) ^ 2` for refractive index `n` and
field-of-view half-angle `ψFoV`. -/
noncomputable def concentratorGain (n ψFoV : ℝ) : ℝ :=
  n ^ 2 / Real.sin ψFoV ^ 2

/-- Definitional unfolding of `concentratorGain`. -/
theorem concentratorGain_def (n ψFoV : ℝ) :
    concentratorGain n ψFoV = n ^ 2 / Real.sin ψFoV ^ 2 := by
  rfl

/-- `concentratorGain` is always nonnegative. -/
theorem concentratorGain_nonneg (n ψFoV : ℝ) : 0 ≤ concentratorGain n ψFoV := by
  rw [concentratorGain_def]
  positivity

/-- `concentratorGain` is strictly positive for nonzero refractive index `n ≠ 0` and
`0 < ψFoV < π`. -/
theorem concentratorGain_pos {n ψFoV : ℝ} (hn : n ≠ 0) (hψ₀ : 0 < ψFoV)
    (hψπ : ψFoV < Real.pi) :
    0 < concentratorGain n ψFoV := by
  rw [concentratorGain_def]
  exact div_pos (sq_pos_of_ne_zero hn) (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hψ₀ hψπ))

/-- Received optical power from a single transmitter given irradiance `I`, effective detector
area `Ad`, angle of incidence `ψ`, concentrator gain `Gconc`, and receiver field-of-view
half-angle `ψFoV`. -/
noncomputable def receivedPower (I Ad ψ Gconc ψFoV : ℝ) : ℝ :=
  I * Ad * Real.cos ψ * Gconc * fovGate ψ ψFoV

/-- Definitional unfolding of `receivedPower`. -/
theorem receivedPower_def (I Ad ψ Gconc ψFoV : ℝ) :
    receivedPower I Ad ψ Gconc ψFoV =
      I * Ad * Real.cos ψ * Gconc * fovGate ψ ψFoV := by
  rfl

/-- `receivedPower` vanishes whenever the incidence angle exceeds the field of view
(`ψFoV < |ψ|`). -/
theorem receivedPower_eq_zero_of_fov_lt (I Ad ψ Gconc ψFoV : ℝ) (h : ψFoV < |ψ|) :
    receivedPower I Ad ψ Gconc ψFoV = 0 := by
  simp [receivedPower_def, fovGate_of_lt_abs h]

/-- `receivedPower` is nonnegative whenever `0 ≤ I`, `0 ≤ Ad`, `0 ≤ Gconc`, and
`ψFoV ≤ π / 2`. -/
theorem receivedPower_nonneg {I Ad ψ Gconc ψFoV : ℝ} (hI : 0 ≤ I) (hAd : 0 ≤ Ad)
    (hG : 0 ≤ Gconc) (hFoV : ψFoV ≤ Real.pi / 2) :
    0 ≤ receivedPower I Ad ψ Gconc ψFoV := by
  by_cases h : |ψ| ≤ ψFoV
  · have hcos : 0 ≤ Real.cos ψ :=
      Real.cos_nonneg_of_mem_Icc (abs_le.mp (h.trans hFoV))
    rw [receivedPower_def, fovGate_of_abs_le h, mul_one]
    positivity
  · rw [receivedPower_eq_zero_of_fov_lt _ _ _ _ _ (not_le.mp h)]

/-- Geometric and optical configuration of an indoor `nTx`-element VCSEL transmitter array in a
rectangular room of dimensions `roomL × roomW × roomH`. -/
@[ext]
structure VCSELArray (nTx : ℕ) where
  /-- Room length along the `x`-axis. -/
  roomL : ℝ
  /-- Room width along the `y`-axis. -/
  roomW : ℝ
  /-- Room height along the `z`-axis. -/
  roomH : ℝ
  /-- 3D source positions of the `nTx` VCSEL emitters. -/
  txPos : Fin nTx → EuclideanSpace ℝ (Fin 3)
  /-- Polar steering angles of the `nTx` VCSEL beams. -/
  θMain : Fin nTx → ℝ
  /-- Azimuthal steering angles of the `nTx` VCSEL beams. -/
  φMain : Fin nTx → ℝ
  /-- Transmitted optical power per VCSEL element. -/
  txPower : ℝ

/-- Optical front-end parameters of a horizontally mounted photodetector receiver. -/
@[ext]
structure ReceiverOptics where
  /-- Effective photodetector area. -/
  detectorArea : ℝ
  /-- Optical concentrator gain factor. -/
  concentratorGain : ℝ
  /-- Receiver field-of-view half-angle. -/
  fovAngle : ℝ

/-- Composite far-field received optical power at position `rxPos` from the `k`-th transmitter
in `arr` using receiver front-end `rxOpt` and beam divergence angle `θDiv`. -/
noncomputable def receivedPowerFarField {nTx : ℕ} (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (rxPos : EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ)
    (k : Fin nTx) : ℝ :=
  receivedPower
    (farFieldIrradiance arr.txPower θDiv (gridDist rxPos (arr.txPos k))
      (angularDiff (arr.θMain k) (arr.φMain k) rxPos (arr.txPos k)))
    rxOpt.detectorArea
    (incidenceAngle rxPos (arr.txPos k))
    rxOpt.concentratorGain
    rxOpt.fovAngle

/-- Definitional unfolding of `receivedPowerFarField`. -/
theorem receivedPowerFarField_def {nTx : ℕ} (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (rxPos : EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ)
    (k : Fin nTx) :
    receivedPowerFarField arr rxOpt rxPos θDiv k =
      receivedPower
        (farFieldIrradiance arr.txPower θDiv (gridDist rxPos (arr.txPos k))
          (angularDiff (arr.θMain k) (arr.φMain k) rxPos (arr.txPos k)))
        rxOpt.detectorArea
        (incidenceAngle rxPos (arr.txPos k))
        rxOpt.concentratorGain
        rxOpt.fovAngle := by
  rfl

/-- Composite far-field received power `receivedPowerFarField` is nonnegative whenever
`0 ≤ arr.txPower`, `0 ≤ rxOpt.detectorArea`, `0 ≤ rxOpt.concentratorGain`, and
`rxOpt.fovAngle ≤ π / 2`. -/
theorem receivedPowerFarField_nonneg {nTx : ℕ} (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (rxPos : EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ)
    (k : Fin nTx) (hPt : 0 ≤ arr.txPower) (hAd : 0 ≤ rxOpt.detectorArea)
    (hG : 0 ≤ rxOpt.concentratorGain) (hFoV : rxOpt.fovAngle ≤ Real.pi / 2) :
    0 ≤ receivedPowerFarField arr rxOpt rxPos θDiv k :=
  receivedPower_nonneg (farFieldIrradiance_nonneg hPt _ _ _) hAd hG hFoV

/-- For every nonzero divergence angle `θDiv ≠ 0`, `receivedPowerFarField` is continuous in the
divergence angle at `θDiv`. -/
theorem continuousAt_receivedPowerFarField_thetaDiv {nTx : ℕ} (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (rxPos : EuclideanSpace ℝ (Fin 3)) (k : Fin nTx)
    {θDiv : ℝ} (hθ : θDiv ≠ 0) :
    ContinuousAt (fun θ => receivedPowerFarField arr rxOpt rxPos θ k) θDiv := by
  let d := gridDist rxPos (arr.txPos k)
  let θDiff := angularDiff (arr.θMain k) (arr.φMain k) rxPos (arr.txPos k)
  let ψ := incidenceAngle rxPos (arr.txPos k)
  have hI : ContinuousAt (fun θ => farFieldIrradiance arr.txPower θ d θDiff) θDiv := by
    by_cases hd : d = 0
    · simp only [farFieldIrradiance, hd, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, zero_mul]
      exact continuousAt_const
    · have hden : Real.pi * (θDiv * d) ^ 2 ≠ 0 := by positivity
      unfold farFieldIrradiance
      fun_prop (disch := assumption)
  have hmul :
      ContinuousAt
        (fun θ =>
          farFieldIrradiance arr.txPower θ d θDiff * rxOpt.detectorArea * Real.cos ψ *
            rxOpt.concentratorGain * fovGate ψ rxOpt.fovAngle)
        θDiv :=
    (((hI.mul continuousAt_const).mul continuousAt_const).mul continuousAt_const).mul
      continuousAt_const
  simpa only [receivedPowerFarField_def, receivedPower_def] using hmul

/-- Non-vacuity benchmark: there exist a 1-transmitter VCSEL array, receiver optics, and
receiver position directly beneath the downward-pointing transmitter where the far-field
received optical power is strictly positive. -/
theorem exists_vcselArray_pos_receivedPowerFarField :
    ∃ (arr : VCSELArray 1) (rxOpt : ReceiverOptics) (rxPos : EuclideanSpace ℝ (Fin 3)),
      0 < receivedPowerFarField arr rxOpt rxPos (Real.pi / 12) 0 := by
  let arr : VCSELArray 1 :=
    { roomL := 8
      roomW := 8
      roomH := 3
      txPos := fun _ => WithLp.toLp 2 ![0, 0, 3]
      θMain := fun _ => Real.pi
      φMain := fun _ => 0
      txPower := 10⁻¹ ^ 2 }
  let rxOpt : ReceiverOptics :=
    { detectorArea := 10⁻¹ ^ 4
      concentratorGain := concentratorGain (3 / 2) (5 * Real.pi / 12)
      fovAngle := 5 * Real.pi / 12 }
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  refine ⟨arr, rxOpt, rxPos, ?_⟩
  have hd : gridDist rxPos (arr.txPos 0) ≠ 0 := by
    refine ne_of_gt ((gridDist_pos_iff _ _).mpr ?_)
    intro heq
    have h2 : rxPos 2 = arr.txPos 0 2 := by rw [heq]
    simp [rxPos, arr] at h2
  have hI : 0 < farFieldIrradiance arr.txPower (Real.pi / 12) (gridDist rxPos (arr.txPos 0))
      (angularDiff (arr.θMain 0) (arr.φMain 0) rxPos (arr.txPos 0)) :=
    farFieldIrradiance_pos (by simp [arr]) (by positivity) hd _
  have hψ : incidenceAngle rxPos (arr.txPos 0) = 0 := by
    have hvec : arr.txPos 0 - rxPos = (2 : ℝ) • upwardNormal := by
      ext i
      fin_cases i <;> simp [arr, rxPos, upwardNormal]; norm_num
    rw [incidenceAngle_def, hvec, InnerProductGeometry.angle_smul_right_of_pos _ _ zero_lt_two,
      InnerProductGeometry.angle_self upwardNormal_ne_zero]
  have hG : 0 < rxOpt.concentratorGain :=
    concentratorGain_pos (by norm_num) (by positivity) (by linarith [Real.pi_pos])
  rw [receivedPowerFarField_def, receivedPower_def, hψ, Real.cos_zero,
    fovGate_of_abs_le (by rw [abs_zero]; dsimp [rxOpt]; positivity), mul_one, mul_one]
  have hAd : 0 < rxOpt.detectorArea := by simp [rxOpt]
  exact mul_pos (mul_pos hI hAd) hG

end ReceiverFrontEnd

end Papers.arxiv_2602_03526
