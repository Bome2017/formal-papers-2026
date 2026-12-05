module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "Robust sensor
   coverage in the presence of spatial obstacles and exclusion zones", arXiv:2607.11449,
   https://arxiv.org/abs/2607.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Polygon.Quadrilateral

/-!
# Camera Sensing Geometry, Surveillance Constraints, 3D Occlusion, and Sector Clipping

Formalization of Sections 3.1, 3.2, 3.3, 4.1, and 4.2 of Vanshika Datta and C. Nahak,
*Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
(`main.tex`, `arXiv:2607.11449`).

## Main declarations

* **Section 3.1**: `PTZCamera`, `PTZCamera.IsPhysical`, `PTZCamera.samplePTZCamera`,
  `PTZCamera.horizFOV`, `PTZCamera.vertFOV`, `PTZCamera.tan_half_horizFOV`,
  `PTZCamera.tan_half_vertFOV`, `PTZCamera.minRange`, `PTZCamera.two_mul_minRange`,
  `PTZCamera.horizField`, `PTZCamera.imagingResolution`, `PTZCamera.maxRange`,
  `PTZCamera.horizField_similarTriangle`, `PTZCamera.maxRange_similarTriangle`,
  `PTZCamera.imagingResolution_maxRange`, `PTZCamera.reqResolution_le_imagingResolution_iff`,
  `PTZCamera.horizFOV_anti_focalLength`, `PTZCamera.vertFOV_anti_focalLength`,
  `PTZCamera.imagingResolution_mono_focalLength`, `PTZCamera.maxRange_mono_focalLength`,
  `PTZCamera.adjustOrientation`.
* **Section 3.2**: `relTargetVec`, `dist_eq_sqrt_coords`, `rangeIndicator`, `coneAngleIndicator`,
  `inclinationIndicator`, `surveillanceIndicator`, `surveillanceIndicator_eq_one_iff`,
  `ptzSurveillanceIndicator`, `ptzSurveillanceIndicator_eq_one_iff`, `erratum_eqn1_onAxis_false`.
* **Section 3.3**: `CuboidObstacle`, `CuboidObstacle.IsPhysical`, `CuboidObstacle.sampleCuboid`,
  `cuboidBox3D`, `cuboidGroundShadow`, `trapezoidO1`, `trapezoidO2`,
  `cuboidGroundShadow_ae_eq_union`, `measureReal_trapezoidO1`, `measureReal_trapezoidO2`,
  `measureReal_cuboidGroundShadow`, `clippedSensingRegion`, `measurableSet_clippedSensingRegion`,
  `measureReal_clippedSensingRegion_le`, `measureReal_annularSector_sub_le_clippedSensingRegion`,
  `measureReal_clippedSensingRegion_cuboid`.
* **Sections 4.1 & 4.2**: `paperInterP1`–`paperInterP6`, `repairedInterP2`, `repairedInterP3`,
  `paperInterP1_P4_mem_annularSector`, `repairedInterP2_mem_sidelines_iff`,
  `repairedInterP2_mem_sidelines_of_case2`, `repairedInterP3_mem_sidelines_iff`,
  `repairedInterP3_mem_sidelines_of_case3`, `paperInterP5_mem_sidelines_iff`,
  `paperInterP5_mem_sidelines_of_case5`, `paperInterP6_mem_sidelines_iff`,
  `paperInterP6_mem_sidelines_of_case6`, `erratum_P2_P3_sign_counterexample`,
  `erratum_P2_P3_notMem_annularSector`, `triangleArea_eq_heron`, `mem_sideline_coord_iff_rays`,
  `mem_innerArc_iff_coords_of_first_quadrant`, `mem_outerArc_iff_coords_of_first_quadrant`,
  `erratum_arc_coord_interval_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2607.11449`): Sections 3.1–3.3 and 4.1–4.2.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2607_11449

/-! ### Section 3.1: 3D PTZ Camera Sensing Model -/

/-- Three-dimensional pan-tilt-zoom (PTZ) camera parameters. -/
@[ext]
structure PTZCamera where
  /-- Focal length $f_i$ (zoom parameter). -/
  focalLength : ℝ
  /-- Width $w_i$ of the image sensor. -/
  sensorWidth : ℝ
  /-- Length $l_i$ of the image sensor. -/
  sensorLength : ℝ
  /-- Number of horizontal pixels $n_h$ of the image sensor. -/
  horizPixels : ℝ
  /-- Required minimum imaging resolution $\mathrm{Resolution}$. -/
  reqResolution : ℝ
  /-- Pan orientation angle $\theta_i^H$. -/
  panAngle : ℝ
  /-- Tilt orientation angle $\theta_i^V$. -/
  tiltAngle : ℝ

namespace PTZCamera
/-- Physical admissibility of a PTZ camera: all five optical/resolution parameters are positive. -/
def IsPhysical (cam : PTZCamera) : Prop :=
  0 < cam.focalLength ∧ 0 < cam.sensorWidth ∧ 0 < cam.sensorLength ∧
    0 < cam.horizPixels ∧ 0 < cam.reqResolution
@[simp, grind =]
theorem isPhysical_iff (cam : PTZCamera) : cam.IsPhysical ↔ 0 < cam.focalLength ∧
    0 < cam.sensorWidth ∧ 0 < cam.sensorLength ∧ 0 < cam.horizPixels ∧ 0 < cam.reqResolution :=
  Iff.rfl
/-- Concrete physical PTZ camera witnessing `IsPhysical` and `minRange < maxRange`. -/
noncomputable def samplePTZCamera : PTZCamera where
  focalLength := 10; sensorWidth := 6; sensorLength := 4
  horizPixels := 1920; reqResolution := 20; panAngle := 0; tiltAngle := Real.pi / 4
/-- `samplePTZCamera` satisfies `PTZCamera.IsPhysical`. -/
theorem samplePTZCamera_isPhysical : samplePTZCamera.IsPhysical := by
  simp [isPhysical_iff, samplePTZCamera]
/-- Focal length of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_focalLength : samplePTZCamera.focalLength = 10 := rfl
/-- Sensor width of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_sensorWidth : samplePTZCamera.sensorWidth = 6 := rfl
/-- Sensor length of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_sensorLength : samplePTZCamera.sensorLength = 4 := rfl
/-- Horizontal pixel count of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_horizPixels : samplePTZCamera.horizPixels = 1920 := rfl
/-- Required resolution of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_reqResolution : samplePTZCamera.reqResolution = 20 := rfl

/-- Horizontal field-of-view angle $\theta_i^H = 2 \arctan(w_i / (2 f_i))$. -/
noncomputable def horizFOV (cam : PTZCamera) : ℝ :=
  2 * Real.arctan (cam.sensorWidth / (2 * cam.focalLength))
/-- Definitional unfolding of `PTZCamera.horizFOV`. -/
theorem horizFOV_def (cam : PTZCamera) :
    cam.horizFOV = 2 * Real.arctan (cam.sensorWidth / (2 * cam.focalLength)) := rfl
/-- Vertical field-of-view angle $\theta_i^V = 2 \arctan(l_i / (2 f_i))$. -/
noncomputable def vertFOV (cam : PTZCamera) : ℝ :=
  2 * Real.arctan (cam.sensorLength / (2 * cam.focalLength))
/-- Definitional unfolding of `PTZCamera.vertFOV`. -/
theorem vertFOV_def (cam : PTZCamera) :
    cam.vertFOV = 2 * Real.arctan (cam.sensorLength / (2 * cam.focalLength)) := rfl
/-- Exact horizontal FOV tangent identity $\tan(\theta_i^H / 2) = w_i / (2 f_i)$. -/
theorem tan_half_horizFOV (cam : PTZCamera) :
    Real.tan (cam.horizFOV / 2) = cam.sensorWidth / (2 * cam.focalLength) := by
  rw [horizFOV_def, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
/-- Exact vertical FOV tangent identity $\tan(\theta_i^V / 2) = l_i / (2 f_i)$. -/
theorem tan_half_vertFOV (cam : PTZCamera) :
    Real.tan (cam.vertFOV / 2) = cam.sensorLength / (2 * cam.focalLength) := by
  rw [vertFOV_def, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
/-- For a physical PTZ camera, `cam.horizFOV` lies strictly in `(0, π)`. -/
theorem horizFOV_mem_Ioo {cam : PTZCamera} (h : cam.IsPhysical) :
    cam.horizFOV ∈ Set.Ioo 0 Real.pi := by
  rw [horizFOV_def]
  exact ⟨mul_pos zero_lt_two (Real.arctan_pos.mpr (div_pos h.2.1 (by linarith [h.1]))),
    by linarith [Real.arctan_lt_pi_div_two (cam.sensorWidth / (2 * cam.focalLength))]⟩
/-- For a physical PTZ camera, `cam.vertFOV` lies strictly in `(0, π)`. -/
theorem vertFOV_mem_Ioo {cam : PTZCamera} (h : cam.IsPhysical) :
    cam.vertFOV ∈ Set.Ioo 0 Real.pi := by
  rw [vertFOV_def]
  exact ⟨mul_pos zero_lt_two (Real.arctan_pos.mpr (div_pos h.2.2.1 (by linarith [h.1]))),
    by linarith [Real.arctan_lt_pi_div_two (cam.sensorLength / (2 * cam.focalLength))]⟩
/-- Minimum sensing range $r_i = f_i / 2$, half of the focal length. -/
noncomputable def minRange (cam : PTZCamera) : ℝ := cam.focalLength / 2
/-- Definitional unfolding of `PTZCamera.minRange`. -/
theorem minRange_def (cam : PTZCamera) : cam.minRange = cam.focalLength / 2 := rfl
/-- Defining relation `2 * r_i = f_i` for the minimum sensing range. -/
theorem two_mul_minRange (cam : PTZCamera) : 2 * cam.minRange = cam.focalLength := by
  rw [minRange_def]; ring
/-- Horizontal field width $\mathcal{F}_h = d \cdot (w_i / f_i)$ at distance `d`. -/
noncomputable def horizField (cam : PTZCamera) (d : ℝ) : ℝ :=
  d * (cam.sensorWidth / cam.focalLength)
/-- Definitional unfolding of `PTZCamera.horizField`. -/
theorem horizField_def (cam : PTZCamera) (d : ℝ) :
    cam.horizField d = d * (cam.sensorWidth / cam.focalLength) := rfl
/-- Positivity of `cam.horizField d` for a physical camera at distance `d > 0`. -/
theorem horizField_pos {cam : PTZCamera} (h : cam.IsPhysical) {d : ℝ} (hd : 0 < d) :
    0 < cam.horizField d := by rw [horizField_def]; exact mul_pos hd (div_pos h.2.1 h.1)
/-- Imaging resolution $\mathrm{Resolution}(d) = n_h / \mathcal{F}_h$ at distance `d`. -/
noncomputable def imagingResolution (cam : PTZCamera) (d : ℝ) : ℝ :=
  cam.horizPixels / cam.horizField d
/-- Definitional unfolding of `PTZCamera.imagingResolution`. -/
theorem imagingResolution_def (cam : PTZCamera) (d : ℝ) :
    cam.imagingResolution d = cam.horizPixels / cam.horizField d := rfl
/-- Explicit rational formula for imaging resolution at distance `d`. -/
theorem imagingResolution_eq (cam : PTZCamera) (d : ℝ) :
    cam.imagingResolution d = cam.horizPixels * cam.focalLength / (d * cam.sensorWidth) := by
  rw [imagingResolution_def, horizField_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
/-- Maximum sensing range $R_i = (f_i / w_i) \cdot (n_h / \mathrm{Resolution})$. -/
noncomputable def maxRange (cam : PTZCamera) : ℝ :=
  (cam.focalLength / cam.sensorWidth) * (cam.horizPixels / cam.reqResolution)
/-- Definitional unfolding of `PTZCamera.maxRange`. -/
theorem maxRange_def (cam : PTZCamera) :
    cam.maxRange = (cam.focalLength / cam.sensorWidth) * (cam.horizPixels / cam.reqResolution) :=
  rfl
/-- Positivity of `cam.maxRange` for any physical PTZ camera. -/
theorem maxRange_pos {cam : PTZCamera} (h : cam.IsPhysical) : 0 < cam.maxRange := by
  rw [maxRange_def]; exact mul_pos (div_pos h.1 h.2.1) (div_pos h.2.2.2.1 h.2.2.2.2)
/-- Similar-triangle ratio $d / \mathcal{F}_h = f_i / w_i$ for a physical camera at `d > 0`. -/
theorem horizField_similarTriangle {cam : PTZCamera} (h : cam.IsPhysical) {d : ℝ} (hd : 0 < d) :
    d / cam.horizField d = cam.focalLength / cam.sensorWidth := by
  rw [horizField_def]; field_simp [hd.ne', h.1.ne', h.2.1.ne']
/-- Similar-triangle derivation of maximum sensing range. -/
theorem maxRange_similarTriangle {cam : PTZCamera} (h : cam.IsPhysical) {d R : ℝ} (hd : 0 < d)
    (hsim : R / cam.horizField d * cam.horizPixels =
      cam.focalLength / cam.sensorWidth * cam.horizPixels) :
    R = (cam.focalLength / cam.sensorWidth) * (cam.horizPixels / cam.imagingResolution d) := by
  have hF := (cam.horizField_pos h hd).ne'; have hpix := h.2.2.2.1.ne'
  rw [imagingResolution_def, ← div_mul_cancel₀ R hF, mul_right_cancel₀ hpix hsim]
  congr 1; field_simp [hpix, hF]
/-- At distance `cam.maxRange`, the achieved imaging resolution equals `cam.reqResolution`. -/
theorem imagingResolution_maxRange {cam : PTZCamera} (h : cam.IsPhysical) :
    cam.imagingResolution cam.maxRange = cam.reqResolution := by
  rw [imagingResolution_eq, maxRange_def]
  field_simp [h.1.ne', h.2.1.ne', h.2.2.2.1.ne', h.2.2.2.2.ne']
/-- For a physical camera and `d > 0`, `cam.reqResolution ≤ cam.imagingResolution d` iff
`d ≤ cam.maxRange`. -/
theorem reqResolution_le_imagingResolution_iff {cam : PTZCamera} (h : cam.IsPhysical) {d : ℝ}
    (hd : 0 < d) : cam.reqResolution ≤ cam.imagingResolution d ↔ d ≤ cam.maxRange := by
  rw [imagingResolution_eq, maxRange_def, le_div_iff₀ (mul_pos hd h.2.1),
    show cam.focalLength / cam.sensorWidth * (cam.horizPixels / cam.reqResolution) =
      cam.focalLength * cam.horizPixels / (cam.sensorWidth * cam.reqResolution) by ring,
    le_div_iff₀ (mul_pos h.2.1 h.2.2.2.2)]
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
/-- Non-degenerate range ordering on `samplePTZCamera`: `minRange = 5 < 160 = maxRange`. -/
theorem samplePTZCamera_minRange_lt_maxRange :
    samplePTZCamera.minRange < samplePTZCamera.maxRange := by
  rw [minRange_def, maxRange_def]; simp only [samplePTZCamera]; norm_num
/-- Horizontal FOV is antitone in `focalLength` when `sensorWidth` is held fixed. -/
theorem horizFOV_anti_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (h₂ : cam₂.IsPhysical) (hw : cam₁.sensorWidth = cam₂.sensorWidth)
    (hf : cam₁.focalLength ≤ cam₂.focalLength) : cam₂.horizFOV ≤ cam₁.horizFOV := by
  rw [horizFOV_def, horizFOV_def, hw]
  linarith [Real.arctan_mono (div_le_div_of_nonneg_left h₂.2.1.le (by linarith [h₁.1])
    (by linarith : 2 * cam₁.focalLength ≤ 2 * cam₂.focalLength))]
/-- Vertical FOV is antitone in `focalLength` when `sensorLength` is held fixed. -/
theorem vertFOV_anti_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (h₂ : cam₂.IsPhysical) (hl : cam₁.sensorLength = cam₂.sensorLength)
    (hf : cam₁.focalLength ≤ cam₂.focalLength) : cam₂.vertFOV ≤ cam₁.vertFOV := by
  rw [vertFOV_def, vertFOV_def, hl]
  linarith [Real.arctan_mono (div_le_div_of_nonneg_left h₂.2.2.1.le (by linarith [h₁.1])
    (by linarith : 2 * cam₁.focalLength ≤ 2 * cam₂.focalLength))]
/-- Imaging resolution at `d > 0` is monotone in `focalLength`. -/
theorem imagingResolution_mono_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (hw : cam₁.sensorWidth = cam₂.sensorWidth) (hpix : cam₁.horizPixels = cam₂.horizPixels)
    {d : ℝ} (hd : 0 < d) (hf : cam₁.focalLength ≤ cam₂.focalLength) :
    cam₁.imagingResolution d ≤ cam₂.imagingResolution d := by
  rw [imagingResolution_eq, imagingResolution_eq, hw, hpix]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by linarith [h₁.2.2.2.1, hpix]))
    (mul_pos hd (by linarith [h₁.2.1, hw])).le
/-- Maximum sensing range is monotone in `focalLength`. -/
theorem maxRange_mono_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (hw : cam₁.sensorWidth = cam₂.sensorWidth) (hpix : cam₁.horizPixels = cam₂.horizPixels)
    (hres : cam₁.reqResolution = cam₂.reqResolution) (hf : cam₁.focalLength ≤ cam₂.focalLength) :
    cam₁.maxRange ≤ cam₂.maxRange := by
  rw [maxRange_def, maxRange_def, hw, hpix, hres]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf (by linarith [h₁.2.1, hw]))
    (div_nonneg (by linarith [h₁.2.2.2.1, hpix]) (by linarith [h₁.2.2.2.2, hres]))
/-- Adjust the pan and tilt angles of `cam` by `deltaPan` and `deltaTilt`. -/
def adjustOrientation (cam : PTZCamera) (deltaPan deltaTilt : ℝ) : PTZCamera :=
  { cam with panAngle := cam.panAngle + deltaPan, tiltAngle := cam.tiltAngle + deltaTilt }
/-- Definitional unfolding of `PTZCamera.adjustOrientation`. -/
theorem adjustOrientation_def (cam : PTZCamera) (deltaPan deltaTilt : ℝ) :
    cam.adjustOrientation deltaPan deltaTilt =
      { cam with panAngle := cam.panAngle + deltaPan, tiltAngle := cam.tiltAngle + deltaTilt } :=
  rfl
@[simp, grind =] theorem adjustOrientation_panAngle (cam : PTZCamera) (dp dt : ℝ) :
    (cam.adjustOrientation dp dt).panAngle = cam.panAngle + dp := rfl
@[simp, grind =] theorem adjustOrientation_tiltAngle (cam : PTZCamera) (dp dt : ℝ) :
    (cam.adjustOrientation dp dt).tiltAngle = cam.tiltAngle + dt := rfl
/-- Orientation adjustment preserves `PTZCamera.IsPhysical`. -/
theorem adjustOrientation_isPhysical {cam : PTZCamera} (h : cam.IsPhysical) (dp dt : ℝ) :
    (cam.adjustOrientation dp dt).IsPhysical := h
@[simp] theorem adjustOrientation_zero (cam : PTZCamera) : cam.adjustOrientation 0 0 = cam := by
  ext <;> simp [adjustOrientation_def]
/-- Sequential pan/tilt adjustments compose additively. -/
theorem adjustOrientation_add (cam : PTZCamera) (dp₁ dt₁ dp₂ dt₂ : ℝ) :
    (cam.adjustOrientation dp₁ dt₁).adjustOrientation dp₂ dt₂ =
      cam.adjustOrientation (dp₁ + dp₂) (dt₁ + dt₂) := by
  ext <;> simp [adjustOrientation_def, add_assoc]

end PTZCamera

/-! ### Section 3.2: 3D Surveillance Constraints and Angular-Deviation Erratum -/

/-- Relative 3D position vector $\mathbf{r}_{ij} = t_j - s_i$ from sensor `s` to target `t`. -/
def relTargetVec (s t : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := t - s
/-- Definitional unfolding of `Papers.arxiv_2607_11449.relTargetVec`. -/
theorem relTargetVec_def (s t : EuclideanSpace ℝ (Fin 3)) : relTargetVec s t = t - s := rfl
@[simp, grind =] theorem norm_relTargetVec_eq_dist (s t : EuclideanSpace ℝ (Fin 3)) :
    ‖relTargetVec s t‖ = dist s t := by rw [relTargetVec_def, dist_comm, dist_eq_norm]
/-- Coordinate formula for the 3D Euclidean distance `dist s t`. -/
theorem dist_eq_sqrt_coords (s t : EuclideanSpace ℝ (Fin 3)) :
    dist s t = Real.sqrt ((t 0 - s 0) ^ 2 + (t 1 - s 1) ^ 2 + (t 2 - s 2) ^ 2) := by
  rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, add_assoc]
/-- Range indicator $\tau_{ij} \in \{0, 1\}$, equal to `1` iff `r ≤ dist s t ≤ R`. -/
noncomputable def rangeIndicator (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if r ≤ dist s t ∧ dist s t ≤ R then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.rangeIndicator`. -/
theorem rangeIndicator_def (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    rangeIndicator r R s t = if r ≤ dist s t ∧ dist s t ≤ R then 1 else 0 := rfl
/-- `rangeIndicator r R s t` takes values in `{0, 1}`. -/
theorem rangeIndicator_eq_zero_or_one (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    rangeIndicator r R s t = 0 ∨ rangeIndicator r R s t = 1 := by
  rw [rangeIndicator_def]; split_ifs <;> simp
@[simp, grind =] theorem rangeIndicator_eq_one_iff (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    rangeIndicator r R s t = 1 ↔ r ≤ dist s t ∧ dist s t ≤ R := by
  rw [rangeIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h
/-- Repaired 3D cone-angle indicator $\alpha_{ij} \in \{0, 1\}$. -/
noncomputable def coneAngleIndicator (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if o ≠ 0 ∧ s ≠ t ∧
      Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2 then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.coneAngleIndicator`. -/
theorem coneAngleIndicator_def (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    coneAngleIndicator o θ s t = if o ≠ 0 ∧ s ≠ t ∧
        Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2 then
      1 else 0 := rfl
/-- `coneAngleIndicator o θ s t` takes values in `{0, 1}`. -/
theorem coneAngleIndicator_eq_zero_or_one (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    coneAngleIndicator o θ s t = 0 ∨ coneAngleIndicator o θ s t = 1 := by
  rw [coneAngleIndicator_def]; split_ifs <;> simp
@[simp, grind =] theorem coneAngleIndicator_eq_one_iff (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    coneAngleIndicator o θ s t = 1 ↔ o ≠ 0 ∧ s ≠ t ∧
      Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2 := by
  rw [coneAngleIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h
/-- Inner-product equivalence for `coneAngleIndicator` when `‖o‖ = 1`, `s ≠ t`, and
`0 ≤ θ ≤ 2 * π`. -/
theorem coneAngleIndicator_eq_one_iff_inner {o s t : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (ho : ‖o‖ = 1) (hst : s ≠ t) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    coneAngleIndicator o θ s t = 1 ↔
      ‖relTargetVec s t‖ * Real.cos (θ / 2) ≤ ⟪o, relTargetVec s t⟫_ℝ := by
  have ho_ne : o ≠ 0 := by intro h0; rw [h0, norm_zero] at ho; norm_num at ho
  have hr_pos : 0 < ‖relTargetVec s t‖ := by rw [norm_relTargetVec_eq_dist]; exact dist_pos.mpr hst
  have hden_pos : 0 < ‖o‖ * ‖relTargetVec s t‖ := mul_pos (by rw [ho]; exact zero_lt_one) hr_pos
  have hmem₁ : ⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    exact abs_real_inner_le_norm o (relTargetVec s t)
  have hmem₂ : Real.cos (θ / 2) ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcos_eq : Real.arccos (Real.cos (θ / 2)) = θ / 2 :=
    Real.arccos_cos (by linarith) (by linarith)
  rw [coneAngleIndicator_eq_one_iff]; conv_lhs => rw [← hcos_eq]
  rw [Real.strictAntiOn_arccos.le_iff_ge hmem₁ hmem₂, ho, one_mul, le_div_iff₀ hr_pos]
  simp only [ho_ne, hst, ne_eq, not_false_eq_true, true_and, mul_comm]
/-- Inclination indicator $\beta_{ij} \in \{0, 1\}$, equal to `1` iff `s ≠ t` and
$\arccos((s_z - t_z) / d(s, t)) \le \beta^{\mathrm{req}}$. -/
noncomputable def inclinationIndicator (βReq : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.inclinationIndicator`. -/
theorem inclinationIndicator_def (βReq : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    inclinationIndicator βReq s t =
      if s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq then 1 else 0 := rfl
/-- `inclinationIndicator βReq s t` takes values in `{0, 1}`. -/
theorem inclinationIndicator_eq_zero_or_one (βReq : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    inclinationIndicator βReq s t = 0 ∨ inclinationIndicator βReq s t = 1 := by
  rw [inclinationIndicator_def]; split_ifs <;> simp
@[simp, grind =] theorem inclinationIndicator_eq_one_iff (βReq : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    inclinationIndicator βReq s t = 1 ↔ s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq := by
  rw [inclinationIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h
/-- Combined surveillance indicator $\gamma_{ij} = \tau_{ij} \cdot \alpha_{ij} \cdot \beta_{ij}$. -/
noncomputable def surveillanceIndicator (r R θ βReq : ℝ)
    (o s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rangeIndicator r R s t * coneAngleIndicator o θ s t * inclinationIndicator βReq s t
/-- Definitional unfolding of `Papers.arxiv_2607_11449.surveillanceIndicator`. -/
theorem surveillanceIndicator_def (r R θ βReq : ℝ) (o s t : EuclideanSpace ℝ (Fin 3)) :
    surveillanceIndicator r R θ βReq o s t =
      rangeIndicator r R s t * coneAngleIndicator o θ s t * inclinationIndicator βReq s t := rfl
private lemma zero_or_one_mul_eq_one_iff {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
/-- `surveillanceIndicator r R θ βReq o s t` takes values in `{0, 1}`. -/
theorem surveillanceIndicator_eq_zero_or_one (r R θ βReq : ℝ) (o s t : EuclideanSpace ℝ (Fin 3)) :
    surveillanceIndicator r R θ βReq o s t = 0 ∨
      surveillanceIndicator r R θ βReq o s t = 1 := by
  rw [surveillanceIndicator_def]
  rcases rangeIndicator_eq_zero_or_one r R s t with hτ | hτ <;>
    rcases coneAngleIndicator_eq_zero_or_one o θ s t with hα | hα <;>
    rcases inclinationIndicator_eq_zero_or_one βReq s t with hβ | hβ <;> simp [hτ, hα, hβ]
/-- Exact equivalence characterizing when `surveillanceIndicator r R θ βReq o s t = 1`. -/
@[simp, grind =]
theorem surveillanceIndicator_eq_one_iff (r R θ βReq : ℝ) (o s t : EuclideanSpace ℝ (Fin 3)) :
    surveillanceIndicator r R θ βReq o s t = 1 ↔ (r ≤ dist s t ∧ dist s t ≤ R) ∧
      (o ≠ 0 ∧ s ≠ t ∧
        Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2) ∧
      (s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq) := by
  rw [surveillanceIndicator_def]
  have h12 : rangeIndicator r R s t * coneAngleIndicator o θ s t = 0 ∨
      rangeIndicator r R s t * coneAngleIndicator o θ s t = 1 := by
    rcases rangeIndicator_eq_zero_or_one r R s t with hτ | hτ <;>
      rcases coneAngleIndicator_eq_zero_or_one o θ s t with hα | hα <;> simp [hτ, hα]
  rw [zero_or_one_mul_eq_one_iff h12 (inclinationIndicator_eq_zero_or_one βReq s t),
    zero_or_one_mul_eq_one_iff (rangeIndicator_eq_zero_or_one r R s t)
      (coneAngleIndicator_eq_zero_or_one o θ s t),
    rangeIndicator_eq_one_iff, coneAngleIndicator_eq_one_iff, inclinationIndicator_eq_one_iff]
  tauto
/-- PTZ-coupled 3D surveillance indicator enforcing `cam.minRange ≤ dist s t ≤ cam.maxRange`,
both angular aperture bounds `cam.horizFOV` and `cam.vertFOV` via `min cam.horizFOV cam.vertFOV`,
and the inclination bound `βReq`. -/
noncomputable def ptzSurveillanceIndicator (cam : PTZCamera) (βReq : ℝ)
    (o s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  surveillanceIndicator cam.minRange cam.maxRange (min cam.horizFOV cam.vertFOV) βReq o s t
/-- Definitional unfolding of `Papers.arxiv_2607_11449.ptzSurveillanceIndicator`. -/
theorem ptzSurveillanceIndicator_def (cam : PTZCamera) (βReq : ℝ)
    (o s t : EuclideanSpace ℝ (Fin 3)) :
    ptzSurveillanceIndicator cam βReq o s t =
      surveillanceIndicator cam.minRange cam.maxRange (min cam.horizFOV cam.vertFOV) βReq o s t :=
  rfl
/-- `ptzSurveillanceIndicator cam βReq o s t` equals `1` iff the range indicator, both the
horizontal and vertical PTZ cone indicators, and the inclination indicator all equal `1`. -/
@[simp, grind =]
theorem ptzSurveillanceIndicator_eq_one_iff (cam : PTZCamera) (βReq : ℝ)
    (o s t : EuclideanSpace ℝ (Fin 3)) :
    ptzSurveillanceIndicator cam βReq o s t = 1 ↔
      rangeIndicator cam.minRange cam.maxRange s t = 1 ∧
      coneAngleIndicator o cam.horizFOV s t = 1 ∧
      coneAngleIndicator o cam.vertFOV s t = 1 ∧
      inclinationIndicator βReq s t = 1 := by
  rw [ptzSurveillanceIndicator_def, surveillanceIndicator_eq_one_iff, rangeIndicator_eq_one_iff,
    coneAngleIndicator_eq_one_iff, coneAngleIndicator_eq_one_iff, inclinationIndicator_eq_one_iff]
  have hmin : (min cam.horizFOV cam.vertFOV) / 2 = min (cam.horizFOV / 2) (cam.vertFOV / 2) := by
    rcases le_total cam.horizFOV cam.vertFOV with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]
  rw [hmin, le_min_iff]
  tauto
/-- **Surveillance angular-interval counterexample**: at $o = \pi$ and $\theta_H = \pi / 3$, an
on-axis target yields relative angle $\delta = \arccos(1) = 0 \notin [5\pi / 6, 7\pi / 6]$. -/
theorem erratum_eqn1_onAxis_false :
    let oAngle : ℝ := Real.pi; let θH : ℝ := Real.pi / 3
    let oVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.cos oAngle, Real.sin oAngle, 0]
    let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]; let t := s + oVec
    ‖oVec‖ = 1 ∧ Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) = 0 ∧
      ¬ (oAngle - θH / 2 ≤ Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) ∧
          Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) ≤ oAngle + θH / 2) ∧
      coneAngleIndicator oVec θH s t = 1 := by
  dsimp only
  let oVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.cos Real.pi, Real.sin Real.pi, 0]
  let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]; let t := s + oVec
  have hnorm_sq : ‖oVec‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]; simp only [oVec, Real.cos_pi, Real.sin_pi, star_trivial]; norm_num
  have hnorm : ‖oVec‖ = 1 := by nlinarith [norm_nonneg oVec]
  have hr : relTargetVec s t = oVec := by rw [relTargetVec_def, add_sub_cancel_left]
  have harccos : Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) = 0 := by
    rw [hr, real_inner_self_eq_norm_sq, hnorm, one_pow, div_one, Real.arccos_one]
  have ho_ne : oVec ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hst : s ≠ t := fun h0 ↦
    ho_ne (by rw [← hr, relTargetVec_def, ← h0, sub_self])
  refine ⟨hnorm, harccos, fun ⟨hlo, _⟩ ↦ by rw [harccos] at hlo; linarith [Real.pi_pos], ?_⟩
  rw [coneAngleIndicator_eq_one_iff]; refine ⟨ho_ne, hst, ?_⟩
  rw [hnorm, one_mul, harccos]; linarith [Real.pi_pos]

/-! ### Section 3.3: 3D Cuboid Obstacles, Occluded Shadow Area, and Clipped Sensing Regions -/

/-- Axis-aligned 3D cuboid obstacle with offsets $(l, d)$, extents $(a, b)$, and height $c$. -/
@[ext]
structure CuboidObstacle where
  /-- Horizontal $x$-offset $l$ from the sensor pole. -/
  offsetX : ℝ
  /-- Horizontal $y$-offset $d$ from the sensor pole. -/
  offsetY : ℝ
  /-- Obstacle extent $a$ along the $x$-axis. -/
  lenX : ℝ
  /-- Obstacle extent $b$ along the $y$-axis. -/
  lenY : ℝ
  /-- Obstacle height $c$ along the $z$-axis. -/
  height : ℝ

namespace CuboidObstacle
/-- Physical admissibility of a cuboid obstacle: `l, d ≥ 0` and `a, b, c > 0`. -/
def IsPhysical (obs : CuboidObstacle) : Prop :=
  0 ≤ obs.offsetX ∧ 0 ≤ obs.offsetY ∧ 0 < obs.lenX ∧ 0 < obs.lenY ∧ 0 < obs.height
@[simp, grind =]
theorem isPhysical_iff (obs : CuboidObstacle) : obs.IsPhysical ↔ 0 ≤ obs.offsetX ∧
    0 ≤ obs.offsetY ∧ 0 < obs.lenX ∧ 0 < obs.lenY ∧ 0 < obs.height := Iff.rfl
/-- Concrete cuboid obstacle instance witnessing `CuboidObstacle.IsPhysical`. -/
def sampleCuboid : CuboidObstacle := ⟨2, 3, 4, 5, 2⟩
/-- `sampleCuboid` satisfies `CuboidObstacle.IsPhysical`. -/
theorem sampleCuboid_isPhysical : sampleCuboid.IsPhysical := by simp [isPhysical_iff, sampleCuboid]
end CuboidObstacle

/-- Closed 3D box `[l, l + a] × [d, d + b] × [0, c]` in `EuclideanSpace ℝ (Fin 3)`. -/
def cuboidBox3D (obs : CuboidObstacle) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
       q 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧ q 2 ∈ Set.Icc 0 obs.height}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.cuboidBox3D`. -/
theorem cuboidBox3D_def (obs : CuboidObstacle) :
    cuboidBox3D obs = {q | q 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
      q 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧ q 2 ∈ Set.Icc 0 obs.height} := rfl
@[simp, grind =]
theorem mem_cuboidBox3D_iff {obs : CuboidObstacle} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ cuboidBox3D obs ↔ q 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
      q 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧ q 2 ∈ Set.Icc 0 obs.height := Iff.rfl
/-- `cuboidBox3D obs` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_cuboidBox3D (obs : CuboidObstacle) : IsClosed (cuboidBox3D obs) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)))
/-- `cuboidBox3D obs` is Borel measurable. -/
theorem measurableSet_cuboidBox3D (obs : CuboidObstacle) : MeasurableSet (cuboidBox3D obs) :=
  (isClosed_cuboidBox3D obs).measurableSet
private noncomputable def rayPoint3D (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]
private lemma rayPoint3D_mem_cuboidBox3D_iff {obs : CuboidObstacle} {h t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    rayPoint3D h p t ∈ cuboidBox3D obs ↔
      t * p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
      t * p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧
      (1 - t) * h ∈ Set.Icc 0 obs.height := by
  have h0 : rayPoint3D h p t 0 = t * p 0 := by simp [rayPoint3D]
  have h1 : rayPoint3D h p t 1 = t * p 1 := by simp [rayPoint3D]
  have h2 : rayPoint3D h p t 2 = (1 - t) * h := by simp [rayPoint3D]
  rw [mem_cuboidBox3D_iff, h0, h1, h2]
/-- Ground shadow cast by `obs` from `(0, 0, h)` outside `[l, l + a] × [d, d + b]`. -/
noncomputable def cuboidGroundShadow (obs : CuboidObstacle) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
          p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)) ∧
       ∃ t ∈ Set.Icc (0 : ℝ) 1,
         ((1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]) ∈
           cuboidBox3D obs}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.cuboidGroundShadow`. -/
theorem cuboidGroundShadow_def (obs : CuboidObstacle) (h : ℝ) :
    cuboidGroundShadow obs h =
      {p | ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
              p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)) ∧
           ∃ t ∈ Set.Icc (0 : ℝ) 1,
             ((1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]) ∈
               cuboidBox3D obs} := rfl
@[simp, grind =]
theorem mem_cuboidGroundShadow_iff {obs : CuboidObstacle} {h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cuboidGroundShadow obs h ↔
      ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
         p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]) ∈
          cuboidBox3D obs := Iff.rfl

/-- Unconditional Borel measurability of `cuboidGroundShadow obs h`. -/
theorem measurableSet_cuboidGroundShadow (obs : CuboidObstacle) (h : ℝ) :
    MeasurableSet (cuboidGroundShadow obs h) := by
  let foot : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
         p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)}
  have hfoot : IsClosed foot :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let rayMap : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ (1 - (q.2 : ℝ)) • WithLp.toLp 2 ![0, 0, h] +
      (q.2 : ℝ) • WithLp.toLp 2 ![q.1 0, q.1 1, 0]
  have hgp : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> [exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0;
      exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1; exact continuous_const]
  have hray_cont : Continuous rayMap :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_snd).smul (hgp.comp continuous_fst))
  have hproj : IsClosed (Prod.fst '' (rayMap ⁻¹' cuboidBox3D obs)) :=
    isClosedMap_fst_of_compactSpace _ ((isClosed_cuboidBox3D obs).preimage hray_cont)
  rw [show cuboidGroundShadow obs h = footᶜ ∩ (Prod.fst '' (rayMap ⁻¹' cuboidBox3D obs)) from by
    ext p; simp only [mem_cuboidGroundShadow_iff, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
      mem_image, mem_preimage, rayMap, foot]
    exact and_congr_right fun _ ↦ ⟨fun ⟨t, ht, hb⟩ ↦ ⟨(p, ⟨t, ht⟩), hb, rfl⟩,
      fun ⟨⟨_, ⟨t, ht⟩⟩, hb, rfl⟩ ↦ ⟨t, ht, hb⟩⟩]
  exact hfoot.isOpen_compl.measurableSet.inter hproj.measurableSet

/-- First occluded trapezoidal region $O_1$ cast across the face $x = l + a$. -/
def trapezoidO1 (obs : CuboidObstacle) (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (obs.offsetX + obs.lenX) (h / (h - obs.height) * (obs.offsetX + obs.lenX)) ∧
       p 1 ∈ Set.Icc (obs.offsetY / (obs.offsetX + obs.lenX) * p 0)
               ((obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * p 0)}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.trapezoidO1`. -/
theorem trapezoidO1_def (obs : CuboidObstacle) (h : ℝ) : trapezoidO1 obs h =
    {p | p 0 ∈ Set.Icc (obs.offsetX + obs.lenX) (h / (h - obs.height) * (obs.offsetX + obs.lenX)) ∧
      p 1 ∈ Set.Icc (obs.offsetY / (obs.offsetX + obs.lenX) * p 0)
        ((obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * p 0)} := rfl
@[simp, grind =]
theorem mem_trapezoidO1_iff {obs : CuboidObstacle} {h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ trapezoidO1 obs h ↔
      p 0 ∈ Set.Icc (obs.offsetX + obs.lenX) (h / (h - obs.height) * (obs.offsetX + obs.lenX)) ∧
      p 1 ∈ Set.Icc (obs.offsetY / (obs.offsetX + obs.lenX) * p 0)
               ((obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * p 0) := Iff.rfl

/-- Second occluded trapezoidal region $O_2$ cast across the face $y = d + b$. -/
def trapezoidO2 (obs : CuboidObstacle) (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 ∈ Set.Icc (obs.offsetY + obs.lenY) (h / (h - obs.height) * (obs.offsetY + obs.lenY)) ∧
       p 0 ∈ Set.Icc (obs.offsetX / (obs.offsetY + obs.lenY) * p 1)
               ((obs.offsetX + obs.lenX) / (obs.offsetY + obs.lenY) * p 1)}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.trapezoidO2`. -/
theorem trapezoidO2_def (obs : CuboidObstacle) (h : ℝ) : trapezoidO2 obs h =
    {p | p 1 ∈ Set.Icc (obs.offsetY + obs.lenY) (h / (h - obs.height) * (obs.offsetY + obs.lenY)) ∧
      p 0 ∈ Set.Icc (obs.offsetX / (obs.offsetY + obs.lenY) * p 1)
        ((obs.offsetX + obs.lenX) / (obs.offsetY + obs.lenY) * p 1)} := rfl
@[simp, grind =]
theorem mem_trapezoidO2_iff {obs : CuboidObstacle} {h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ trapezoidO2 obs h ↔
      p 1 ∈ Set.Icc (obs.offsetY + obs.lenY) (h / (h - obs.height) * (obs.offsetY + obs.lenY)) ∧
      p 0 ∈ Set.Icc (obs.offsetX / (obs.offsetY + obs.lenY) * p 1)
               ((obs.offsetX + obs.lenX) / (obs.offsetY + obs.lenY) * p 1) := Iff.rfl

private noncomputable def swapPlanarLI :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planarPoint (p 1) (p 0); invFun p := planarPoint (p 1) (p 0)
  map_add' _ _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  left_inv _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  right_inv _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  norm_map' v := by
    have hsq : ‖planarPoint (v 1) (v 0)‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarPoint_apply_zero,
        planarPoint_apply_one, add_comm]
    change ‖planarPoint (v 1) (v 0)‖ = ‖v‖
    nlinarith [norm_nonneg (planarPoint (v 1) (v 0)), norm_nonneg v]

@[simp] private lemma swapPlanarLI_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    swapPlanarLI p 0 = p 1 := planarPoint_apply_zero _ _
@[simp] private lemma swapPlanarLI_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    swapPlanarLI p 1 = p 0 := planarPoint_apply_one _ _
private def swapObstacle (obs : CuboidObstacle) : CuboidObstacle :=
  ⟨obs.offsetY, obs.offsetX, obs.lenY, obs.lenX, obs.height⟩
private lemma isPhysical_swapObstacle {obs : CuboidObstacle} (hobs : obs.IsPhysical) :
    (swapObstacle obs).IsPhysical := by
  rcases hobs with ⟨hl, hd, ha, hb, hc⟩; exact ⟨hd, hl, hb, ha, hc⟩
private lemma mem_trapezoidO2_iff_swap {obs : CuboidObstacle} {h : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ trapezoidO2 obs h ↔ swapPlanarLI p ∈ trapezoidO1 (swapObstacle obs) h := by
  simp [swapObstacle, mem_trapezoidO2_iff, mem_trapezoidO1_iff]
private lemma swapPlanarLI_rayPoint3D_mem_iff {obs : CuboidObstacle} {h t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    rayPoint3D h (swapPlanarLI p) t ∈ cuboidBox3D (swapObstacle obs) ↔
      rayPoint3D h p t ∈ cuboidBox3D obs := by
  rw [rayPoint3D_mem_cuboidBox3D_iff, rayPoint3D_mem_cuboidBox3D_iff]
  simp only [swapObstacle, swapPlanarLI_apply_zero, swapPlanarLI_apply_one]; tauto
/-- `trapezoidO1 obs h` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_trapezoidO1 (obs : CuboidObstacle) (h : ℝ) : IsClosed (trapezoidO1 obs h) := by
  have hc0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_Icc.preimage hc0).inter ((isClosed_le (continuous_const.mul hc0) hc1).inter
    (isClosed_le hc1 (continuous_const.mul hc0)))
/-- `trapezoidO1 obs h` is Borel measurable. -/
theorem measurableSet_trapezoidO1 (obs : CuboidObstacle) (h : ℝ) :
    MeasurableSet (trapezoidO1 obs h) := (isClosed_trapezoidO1 obs h).measurableSet
/-- `trapezoidO2 obs h` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_trapezoidO2 (obs : CuboidObstacle) (h : ℝ) : IsClosed (trapezoidO2 obs h) := by
  rw [show trapezoidO2 obs h = swapPlanarLI ⁻¹' trapezoidO1 (swapObstacle obs) h from by
    ext p; exact mem_trapezoidO2_iff_swap]
  exact (isClosed_trapezoidO1 (swapObstacle obs) h).preimage swapPlanarLI.continuous
/-- `trapezoidO2 obs h` is Borel measurable. -/
theorem measurableSet_trapezoidO2 (obs : CuboidObstacle) (h : ℝ) :
    MeasurableSet (trapezoidO2 obs h) := (isClosed_trapezoidO2 obs h).measurableSet
private lemma mem_trapezoidO1_ray_hit {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ trapezoidO1 obs h) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint3D h p t ∈ cuboidBox3D obs := by
  rcases hobs with ⟨hl_nn, _, ha_pos, _, hc_pos⟩
  have hhc := sub_pos.mpr hh; have hh_pos := hc_pos.trans hh
  have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  rcases mem_trapezoidO1_iff.mp hp with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
  have hx_pos := lt_of_lt_of_le hla_pos hx_lo
  refine ⟨(obs.offsetX + obs.lenX) / p 0,
    ⟨div_nonneg hla_pos.le hx_pos.le, (div_le_one hx_pos).mpr hx_lo⟩, ?_⟩
  rw [rayPoint3D_mem_cuboidBox3D_iff]
  rw [div_mul_eq_mul_div, div_le_iff₀ hla_pos] at hy_lo
  rw [div_mul_eq_mul_div, le_div_iff₀ hla_pos] at hy_hi
  have ht_lo : (h - obs.height) / h ≤ (obs.offsetX + obs.lenX) / p 0 := by
    rw [div_le_div_iff₀ hh_pos hx_pos]; rw [div_mul_eq_mul_div, le_div_iff₀ hhc] at hx_hi; linarith
  exact ⟨⟨by rw [div_mul_cancel₀ _ hx_pos.ne']; linarith, by rw [div_mul_cancel₀ _ hx_pos.ne']⟩,
    ⟨by rw [div_mul_eq_mul_div, le_div_iff₀ hx_pos]; linarith,
      by rw [div_mul_eq_mul_div, div_le_iff₀ hx_pos]; linarith⟩,
    ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr hx_lo)) hh_pos.le,
      by have hmul := (div_le_iff₀ hh_pos).mp ht_lo; linarith⟩⟩

private lemma ray_hit_slope_mem_trapezoidO1 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) {p : EuclideanSpace ℝ (Fin 2)}
    (hnf : ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
        p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)))
    {t : ℝ} (ht_le1 : t ≤ 1) (hbox : rayPoint3D h p t ∈ cuboidBox3D obs)
    (hslope : (obs.offsetX + obs.lenX) * p 1 ≤ (obs.offsetY + obs.lenY) * p 0) :
    p ∈ trapezoidO1 obs h := by
  rcases hobs with ⟨hl_nn, hd_nn, ha_pos, hb_pos, hc_pos⟩
  have hhc := sub_pos.mpr hh; have hh_pos := hc_pos.trans hh
  have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  have hdb_pos := add_pos_of_nonneg_of_pos hd_nn hb_pos
  rw [rayPoint3D_mem_cuboidBox3D_iff] at hbox
  rcases hbox with ⟨⟨htx_lo, htx_hi⟩, ⟨hty_lo, hty_hi⟩, ⟨_, htz_hi⟩⟩
  have ht_lo : (h - obs.height) / h ≤ t := (div_le_iff₀ hh_pos).mpr (by linarith)
  have ht_pos := lt_of_lt_of_le (div_pos hhc hh_pos) ht_lo
  have hgt : obs.offsetX + obs.lenX < p 0 ∨ obs.offsetY + obs.lenY < p 1 := by
    by_contra hle; push Not at hle
    exact hnf ⟨⟨htx_lo.trans (mul_le_of_le_one_left (nonneg_of_mul_nonneg_right
      (hl_nn.trans htx_lo) ht_pos) ht_le1), hle.1⟩, ⟨hty_lo.trans (mul_le_of_le_one_left
      (nonneg_of_mul_nonneg_right (hd_nn.trans hty_lo) ht_pos) ht_le1), hle.2⟩⟩
  have hx_gt : obs.offsetX + obs.lenX < p 0 := by
    by_contra hx_le; push Not at hx_le; rcases hgt with hlt | hyt
    · linarith
    · linarith [mul_le_mul_of_nonneg_left hx_le hdb_pos.le, mul_lt_mul_of_pos_left hyt hla_pos]
  have hx_le : p 0 ≤ h / (h - obs.height) * (obs.offsetX + obs.lenX) := by
    have h1 := (mul_le_mul_of_nonneg_right ht_lo (hla_pos.le.trans hx_gt.le)).trans htx_hi
    rw [div_mul_eq_mul_div, div_le_iff₀ hh_pos] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ hhc]
    linarith
  have hy_lo : obs.offsetY / (obs.offsetX + obs.lenX) * p 0 ≤ p 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hla_pos]
    linarith [mul_le_mul_of_nonneg_right hty_lo (hla_pos.le.trans hx_gt.le),
      mul_le_mul_of_nonneg_right htx_hi (nonneg_of_mul_nonneg_right (hd_nn.trans hty_lo) ht_pos)]
  exact ⟨⟨hx_gt.le, hx_le⟩, ⟨hy_lo, by rw [div_mul_eq_mul_div, le_div_iff₀ hla_pos]; linarith⟩⟩
/-- Exact set characterization of `cuboidGroundShadow obs h`: `(trapezoidO1 ∪ trapezoidO2)`
minus the obstacle footprint `[l, l + a] × [d, d + b]`. -/
theorem cuboidGroundShadow_eq_union_sdiff {obs : CuboidObstacle} {h : ℝ}
    (hobs : obs.IsPhysical) (hh : obs.height < h) :
    cuboidGroundShadow obs h = (trapezoidO1 obs h ∪ trapezoidO2 obs h) \
      {p | p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
           p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)} := by
  ext p
  simp only [mem_cuboidGroundShadow_iff, mem_sdiff, mem_union, mem_ofPred_eq, and_comm (a := ¬ _)]
  refine and_congr_left fun hnf ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht01, hbox⟩; change rayPoint3D h p t ∈ cuboidBox3D obs at hbox
    by_cases hslope : (obs.offsetX + obs.lenX) * p 1 ≤ (obs.offsetY + obs.lenY) * p 0
    · exact Or.inl (ray_hit_slope_mem_trapezoidO1 hobs hh hnf ht01.2 hbox hslope)
    · right; rw [mem_trapezoidO2_iff_swap]
      exact ray_hit_slope_mem_trapezoidO1 (isPhysical_swapObstacle hobs) hh (by
        simpa [swapObstacle, and_comm] using hnf) ht01.2 (swapPlanarLI_rayPoint3D_mem_iff.mpr hbox)
        (by simp only [swapObstacle, swapPlanarLI_apply_zero, swapPlanarLI_apply_one]; linarith)
  · rintro (hp1 | hp2)
    · exact mem_trapezoidO1_ray_hit hobs hh hp1
    · obtain ⟨t, ht01, hbox'⟩ := mem_trapezoidO1_ray_hit (isPhysical_swapObstacle hobs) hh
        (mem_trapezoidO2_iff_swap.mp hp2)
      exact ⟨t, ht01, swapPlanarLI_rayPoint3D_mem_iff.mp hbox'⟩
/-- Almost-everywhere equality between `cuboidGroundShadow obs h` and `trapezoidO1 obs h ∪
trapezoidO2 obs h`. -/
theorem cuboidGroundShadow_ae_eq_union {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) :
    (cuboidGroundShadow obs h : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
      ↑(trapezoidO1 obs h ∪ trapezoidO2 obs h) := by
  have hsub : cuboidGroundShadow obs h ⊆ trapezoidO1 obs h ∪ trapezoidO2 obs h := by
    rw [cuboidGroundShadow_eq_union_sdiff hobs hh]; exact sdiff_subset
  have hdiff : (trapezoidO1 obs h ∪ trapezoidO2 obs h) \ cuboidGroundShadow obs h ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = obs.offsetX + obs.lenX} ∪
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = obs.offsetY + obs.lenY} := fun p hp ↦ by
    rw [cuboidGroundShadow_eq_union_sdiff hobs hh] at hp
    have hfoot : p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
        p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) := by
      by_contra hnf; exact hp.2 ⟨hp.1, hnf⟩
    rcases hp.1 with hp1 | hp2
    · exact Or.inl (le_antisymm hfoot.1.2 (mem_trapezoidO1_iff.mp hp1).1.1)
    · exact Or.inr (le_antisymm hfoot.2.2 (mem_trapezoidO2_iff.mp hp2).1.1)
  rw [MeasureTheory.ae_eq_set]
  exact ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp),
    measure_mono_null hdiff
      (measure_union_null (volume_vertical_line _) (volume_horizontal_line _))⟩

private lemma volume_trapezoidO1 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume (trapezoidO1 obs h) = ENNReal.ofReal
      (obs.lenY * obs.height * (obs.lenX + obs.offsetX) * (2 * h - obs.height) /
        (2 * (h - obs.height) ^ 2)) := by
  rcases hobs with ⟨hl_nn, _, ha_pos, hb_pos, _⟩
  have hhc := sub_pos.mpr hh; have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  set x₁ := obs.offsetX + obs.lenX; set x₂ := h / (h - obs.height) * x₁
  set m₁ := obs.offsetY / x₁; set m₂ := (obs.offsetY + obs.lenY) / x₁
  have hx₁₂ : x₁ ≤ x₂ := le_mul_of_one_le_left hla_pos.le ((one_le_div hhc).mpr (by linarith))
  let T : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc x₁ x₂ ∧ q.2 ∈ Set.Icc (m₁ * q.1) (m₂ * q.1)}
  have hT_meas : MeasurableSet T := (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le (measurable_const.mul measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst)))
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Set.Icc x₁ x₂).indicator (fun x ↦ ENNReal.ofReal ((obs.lenY / x₁) * x)) x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc x₁ x₂
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' T = Set.Icc (m₁ * x) (m₂ * x) from by
        ext y; simp only [mem_preimage, T, mem_ofPred_eq, hx, true_and], Real.volume_Icc]
      congr 1; simp only [m₁, m₂]; ring
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' T = ∅ from by
        ext y; simp only [mem_preimage, T, mem_ofPred_eq, hx, false_and, mem_empty_iff_false],
        measure_empty]
  rw [show trapezoidO1 obs h = planarMeasurableEquiv ⁻¹' T from by
      ext p; simp [T, mem_trapezoidO1_iff, planarMeasurableEquiv_apply, x₁, x₂, m₁, m₂],
    volume_preserving_planarMeasurableEquiv.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]; simp_rw [hsec]
  have hf_int : IntegrableOn (fun x : ℝ ↦ (obs.lenY / x₁) * x) (Set.Icc x₁ x₂) volume :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  have hf_nn : ∀ᵐ x ∂volume.restrict (Set.Icc x₁ x₂), 0 ≤ (obs.lenY / x₁) * x :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx ↦
      mul_nonneg (div_nonneg hb_pos.le hla_pos.le) (hla_pos.le.trans hx.1))
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  congr 1; rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₁₂,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [x₂, x₁]; field_simp [hhc.ne', hla_pos.ne']; ring
/-- Exact planar Lebesgue area of the first occluded trapezoid `trapezoidO1 obs h`. -/
theorem measureReal_trapezoidO1 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume.real (trapezoidO1 obs h) = obs.lenY * obs.height *
      (obs.lenX + obs.offsetX) * (2 * h - obs.height) / (2 * (h - obs.height) ^ 2) := by
  rcases hobs with ⟨hl, _, ha, hb, hc⟩
  rw [measureReal_def, volume_trapezoidO1 ⟨hl, by assumption, ha, hb, hc⟩ hh, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb.le hc.le) (by linarith))
    (by linarith)) (by positivity)
private lemma volume_trapezoidO2 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume (trapezoidO2 obs h) = ENNReal.ofReal
      (obs.lenX * obs.height * (obs.lenY + obs.offsetY) * (2 * h - obs.height) /
        (2 * (h - obs.height) ^ 2)) := by
  have hpre : swapPlanarLI ⁻¹' trapezoidO2 obs h = trapezoidO1 (swapObstacle obs) h := by
    ext p; rw [Set.mem_preimage]; simp [swapObstacle, mem_trapezoidO2_iff, mem_trapezoidO1_iff]
  rw [← (swapPlanarLI.measurePreserving.measure_preimage
    (measurableSet_trapezoidO2 obs h).nullMeasurableSet), hpre,
    volume_trapezoidO1 (isPhysical_swapObstacle hobs) hh]; rfl
/-- Exact planar Lebesgue area of the second occluded trapezoid `trapezoidO2 obs h`. -/
theorem measureReal_trapezoidO2 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume.real (trapezoidO2 obs h) = obs.lenX * obs.height *
      (obs.lenY + obs.offsetY) * (2 * h - obs.height) / (2 * (h - obs.height) ^ 2) := by
  rcases hobs with ⟨_, hd, ha, hb, hc⟩
  rw [measureReal_def, volume_trapezoidO2 ⟨by assumption, hd, ha, hb, hc⟩ hh, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha.le hc.le) (by linarith))
    (by linarith)) (by positivity)
/-- Intersection of `trapezoidO1 obs h` and `trapezoidO2 obs h` lies along a ray and has measure
zero. -/
theorem volume_trapezoidO1_inter_trapezoidO2 {obs : CuboidObstacle} (hobs : obs.IsPhysical)
    (h : ℝ) : volume (trapezoidO1 obs h ∩ trapezoidO2 obs h) = 0 := by
  rcases hobs with ⟨hl_nn, hd_nn, ha_pos, hb_pos, _⟩
  have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  have hdb_pos := add_pos_of_nonneg_of_pos hd_nn hb_pos
  let L : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | (obs.offsetY + obs.lenY) * p 0 = (obs.offsetX + obs.lenX) * p 1}
  have hsub : trapezoidO1 obs h ∩ trapezoidO2 obs h ⊆ L := fun p ⟨hp1, hp2⟩ ↦ by
    have h1 := (mem_trapezoidO1_iff.mp hp1).2.2; have h2 := (mem_trapezoidO2_iff.mp hp2).2.2
    rw [div_mul_eq_mul_div, le_div_iff₀ hla_pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hdb_pos] at h2
    exact le_antisymm (by linarith) (by linarith)
  let Lp : Set (ℝ × ℝ) := {q | (obs.offsetY + obs.lenY) * q.1 = (obs.offsetX + obs.lenX) * q.2}
  have hLp : MeasurableSet Lp := (isClosed_eq (continuous_const.mul continuous_fst)
    (continuous_const.mul continuous_snd)).measurableSet
  have hL0 : volume L = 0 := by
    have hpre : L = planarMeasurableEquiv ⁻¹' Lp := by
      ext p; simp [L, Lp, planarMeasurableEquiv_apply]
    rw [hpre, volume_preserving_planarMeasurableEquiv.measure_preimage hLp.nullMeasurableSet,
      Measure.prod_apply hLp]
    simp [fun x : ℝ ↦ show volume (Prod.mk x ⁻¹' Lp) = 0 by
      rw [show Prod.mk x ⁻¹' Lp =
          {(obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * x} from by
        ext y; simp only [mem_preimage, Lp, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun hxy ↦ by field_simp [hla_pos.ne']; linarith,
          fun hxy ↦ by rw [hxy]; field_simp [hla_pos.ne']⟩, Real.volume_singleton]]
  exact measure_mono_null hsub hL0
/-- Exact planar Lebesgue area of `cuboidGroundShadow obs h`. -/
theorem measureReal_cuboidGroundShadow {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume.real (cuboidGroundShadow obs h) =
      obs.height * (2 * h - obs.height) *
        (obs.lenX * obs.offsetY + obs.lenY * obs.offsetX + 2 * obs.lenX * obs.lenY) /
        (2 * (h - obs.height) ^ 2) := by
  have hae := measure_congr (cuboidGroundShadow_ae_eq_union hobs hh)
  have hunion := measure_union₀ (measurableSet_trapezoidO2 obs h).nullMeasurableSet
    (volume_trapezoidO1_inter_trapezoidO2 hobs h)
  have hO1 : volume (trapezoidO1 obs h) ≠ ⊤ := by
    rw [volume_trapezoidO1 hobs hh]; exact ENNReal.ofReal_ne_top
  have hO2 : volume (trapezoidO2 obs h) ≠ ⊤ := by
    rw [volume_trapezoidO2 hobs hh]; exact ENNReal.ofReal_ne_top
  rw [measureReal_def, hae, hunion, ENNReal.toReal_add hO1 hO2, ← measureReal_def,
    ← measureReal_def, measureReal_trapezoidO1 hobs hh, measureReal_trapezoidO2 hobs hh]; ring
/-- Concrete ground-shadow area witness on `sampleCuboid` at sensor height `h = 6`. -/
theorem sampleCuboid_shadow_area_witness :
    volume.real (cuboidGroundShadow CuboidObstacle.sampleCuboid 6) = 155 / 4 := by
  rw [measureReal_cuboidGroundShadow CuboidObstacle.sampleCuboid_isPhysical
    (by simp [CuboidObstacle.sampleCuboid]; norm_num)]
  simp only [CuboidObstacle.sampleCuboid]; norm_num
/-- Effective visible sensing region obtained by clipping `annularSector s r R o θ` against
`occluded` and `excl`. -/
def clippedSensingRegion (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  annularSector s r R o θ \ (occluded ∪ excl)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.clippedSensingRegion`. -/
theorem clippedSensingRegion_def (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) :
    clippedSensingRegion s r R o θ occluded excl = annularSector s r R o θ \ (occluded ∪ excl) :=
  rfl
@[simp, grind =]
theorem mem_clippedSensingRegion_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    {occluded excl : Set (EuclideanSpace ℝ (Fin 2))} :
    p ∈ clippedSensingRegion s r R o θ occluded excl ↔
      p ∈ annularSector s r R o θ ∧ p ∉ occluded ∧ p ∉ excl := by
  simp only [clippedSensingRegion_def, mem_sdiff, mem_union, not_or]
/-- `clippedSensingRegion` is always contained in the unclipped `annularSector`. -/
theorem clippedSensingRegion_subset_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) :
    clippedSensingRegion s r R o θ occluded excl ⊆ annularSector s r R o θ := sdiff_subset
/-- Borel measurability of `clippedSensingRegion`. -/
theorem measurableSet_clippedSensingRegion (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    {occluded excl : Set (EuclideanSpace ℝ (Fin 2))} (hoccl : MeasurableSet occluded)
    (hexcl : MeasurableSet excl) : MeasurableSet (clippedSensingRegion s r R o θ occluded excl) :=
  (measurableSet_annularSector s r R o θ).diff (hoccl.union hexcl)
/-- Upper area bound: `clippedSensingRegion` has planar area at most `θ / 2 * (R ^ 2 - r ^ 2)`. -/
theorem measureReal_clippedSensingRegion_le (s : EuclideanSpace ℝ (Fin 2)) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (clippedSensingRegion s r R o θ occluded excl) ≤ θ / 2 * (R ^ 2 - r ^ 2) := by
  have hfin : volume (annularSector s r R o θ) ≠ ⊤ := by
    rw [volume_annularSector s hr hrR hθ0 hθ2]; exact ENNReal.ofReal_ne_top
  rw [← measureReal_annularSector s hr hrR hθ0 hθ2]
  exact measureReal_mono (clippedSensingRegion_subset_annularSector s r R o θ occluded excl) hfin
/-- Lower area bound: removing finite-measure `occluded` and `excl` reduces the annular-sector
area by at most `volume.real occluded + volume.real excl`. -/
theorem measureReal_annularSector_sub_le_clippedSensingRegion (s : EuclideanSpace ℝ (Fin 2))
    {r R o θ : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    {occluded excl : Set (EuclideanSpace ℝ (Fin 2))} (hoccl_fin : volume occluded ≠ ⊤)
    (hexcl_fin : volume excl ≠ ⊤) :
    θ / 2 * (R ^ 2 - r ^ 2) - volume.real occluded - volume.real excl ≤
      volume.real (clippedSensingRegion s r R o θ occluded excl) := by
  have hsub : annularSector s r R o θ ⊆
      clippedSensingRegion s r R o θ occluded excl ∪ (occluded ∪ excl) := fun p hp ↦ by
    by_cases hbad : p ∈ occluded ∪ excl <;> [exact Or.inr hbad; exact Or.inl ⟨hp, hbad⟩]
  have hunion_le : volume (occluded ∪ excl) ≤ volume occluded + volume excl :=
    measure_union_le occluded excl
  have hvol_le : volume (annularSector s r R o θ) ≤
      volume (clippedSensingRegion s r R o θ occluded excl) + volume occluded + volume excl :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [add_assoc]; exact add_le_add_right hunion_le _))
  have hsec_fin : volume (annularSector s r R o θ) ≠ ⊤ := by
    rw [volume_annularSector s hr hrR hθ0 hθ2]; exact ENNReal.ofReal_ne_top
  have hclip_fin := ne_top_of_le_ne_top hsec_fin
    (measure_mono (clippedSensingRegion_subset_annularSector s r R o θ occluded excl))
  have hsum_fin := ENNReal.add_ne_top.mpr ⟨hclip_fin, hoccl_fin⟩
  have hreal : volume.real (annularSector s r R o θ) ≤
      volume.real (clippedSensingRegion s r R o θ occluded excl) +
        volume.real occluded + volume.real excl := by
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add hclip_fin hoccl_fin, ← ENNReal.toReal_add hsum_fin hexcl_fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsum_fin, hexcl_fin⟩) hvol_le
  rw [measureReal_annularSector s hr hrR hθ0 hθ2] at hreal; linarith

/-- Exact visible area when the cuboid ground shadow lies inside the sensing sector. -/
theorem measureReal_clippedSensingRegion_cuboid (s : EuclideanSpace ℝ (Fin 2)) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical) (hh : obs.height < h)
    (hsub : cuboidGroundShadow obs h ⊆ annularSector s r R o θ) :
    volume.real (clippedSensingRegion s r R o θ (cuboidGroundShadow obs h) ∅) =
      θ / 2 * (R ^ 2 - r ^ 2) - obs.height * (2 * h - obs.height) *
        (obs.lenX * obs.offsetY + obs.lenY * obs.offsetX + 2 * obs.lenX * obs.lenY) /
        (2 * (h - obs.height) ^ 2) := by
  have hsec_fin : volume (annularSector s r R o θ) ≠ ⊤ := by
    rw [volume_annularSector s hr hrR hθ0 hθ2]; exact ENNReal.ofReal_ne_top
  rw [show clippedSensingRegion s r R o θ (cuboidGroundShadow obs h) ∅ =
      annularSector s r R o θ \ cuboidGroundShadow obs h from by
    rw [clippedSensingRegion_def, union_empty],
    measureReal_sdiff hsub (measurableSet_cuboidGroundShadow obs h) hsec_fin,
    measureReal_annularSector s hr hrR hθ0 hθ2, measureReal_cuboidGroundShadow hobs hh]

/-! ### Sections 4.1 & 4.2: Sector-Grid Intersections, Sign Erratum, Heron Area, and Bridges -/

/-- Horizontal-line left outer-arc intersection coordinate `P₁`. -/
noncomputable def paperInterP1 (x_s R_s h : ℝ) : ℝ := outerArcInterLeft x_s R_s h
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP1`. -/
theorem paperInterP1_def (x_s R_s h : ℝ) :
    paperInterP1 x_s R_s h = outerArcInterLeft x_s R_s h := rfl
/-- Unrepaired horizontal-line intersection formula `P₂ = x_s - h / tan (β_s + θ_s / 2)`. -/
noncomputable def paperInterP2 (x_s h β_s θ_s : ℝ) : ℝ := x_s - h / Real.tan (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP2`. -/
theorem paperInterP2_def (x_s h β_s θ_s : ℝ) :
    paperInterP2 x_s h β_s θ_s = x_s - h / Real.tan (β_s + θ_s / 2) := rfl
/-- Unrepaired horizontal-line intersection formula `P₃ = x_s - h / tan (β_s + θ_s / 2)`. -/
noncomputable def paperInterP3 (x_s h β_s θ_s : ℝ) : ℝ := x_s - h / Real.tan (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP3`. -/
theorem paperInterP3_def (x_s h β_s θ_s : ℝ) :
    paperInterP3 x_s h β_s θ_s = x_s - h / Real.tan (β_s + θ_s / 2) := rfl
/-- Horizontal-line right outer-arc intersection coordinate `P₄`. -/
noncomputable def paperInterP4 (x_s R_s h : ℝ) : ℝ := outerArcInterRight x_s R_s h
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP4`. -/
theorem paperInterP4_def (x_s R_s h : ℝ) :
    paperInterP4 x_s R_s h = outerArcInterRight x_s R_s h := rfl
/-- Horizontal-line right-sideline intersection coordinate `P₅`. -/
noncomputable def paperInterP5 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s - θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP5`. -/
theorem paperInterP5_def (x_s h β_s θ_s : ℝ) :
    paperInterP5 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s - θ_s / 2) := rfl
/-- Horizontal-line right-sideline intersection coordinate `P₆`. -/
noncomputable def paperInterP6 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s - θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP6`. -/
theorem paperInterP6_def (x_s h β_s θ_s : ℝ) :
    paperInterP6 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s - θ_s / 2) := rfl
/-- Repaired left-sideline horizontal intersection coordinate `x_s + h / tan (β_s + θ_s / 2)`. -/
noncomputable def repairedInterP2 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.repairedInterP2`. -/
theorem repairedInterP2_def (x_s h β_s θ_s : ℝ) :
    repairedInterP2 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s + θ_s / 2) := rfl
/-- Repaired left-sideline horizontal intersection coordinate `x_s + h / tan (β_s + θ_s / 2)`. -/
noncomputable def repairedInterP3 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.repairedInterP3`. -/
theorem repairedInterP3_def (x_s h β_s θ_s : ℝ) :
    repairedInterP3 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s + θ_s / 2) := rfl
/-- Outer-arc membership in `annularSector` for `paperInterP1` and `paperInterP4`. -/
theorem paperInterP1_P4_mem_annularSector {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhR : h ≤ R_s) (hrR : r_s ≤ R_s) (hθ2 : θ_s ≤ 2 * Real.pi)
    (hα₁ : Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hα₂ : Real.pi - Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (paperInterP1 x_s R_s h) h ∈ annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      planarPoint (paperInterP4 x_s R_s h) h ∈ annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      Real.pi - 2 * Real.arcsin (h / R_s) ≤ θ_s :=
  outerArcInter_mem_annularSector hh hhR hrR hθ2 hα₁ hα₂
/-- Ray parameterization of `planarPoint (repairedInterP2 x_s h β_s θ_s) h`. -/
theorem planarPoint_repairedInterP2_eq_ray (x_s h : ℝ) {β_s θ_s : ℝ}
    (hlo : 0 < β_s + θ_s / 2) (hhi : β_s + θ_s / 2 < Real.pi) :
    planarPoint (repairedInterP2 x_s h β_s θ_s) h =
      planarPoint x_s 0 + (h / Real.sin (β_s + θ_s / 2)) • unitDir (β_s + θ_s / 2) :=
  planarPoint_sidelineHorizInter_eq_add_smul_unitDir x_s h hlo hhi
/-- Exact sideline membership characterization for `repairedInterP2`. -/
theorem repairedInterP2_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s + θ_s / 2) (hhi : β_s + θ_s / 2 < Real.pi) :
    planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s + θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s + θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inr rfl)
/-- Exact sideline membership characterization for `repairedInterP3`. -/
theorem repairedInterP3_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s + θ_s / 2) (hhi : β_s + θ_s / 2 < Real.pi) :
    planarPoint (repairedInterP3 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s + θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s + θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inr rfl)
/-- Exact sideline membership characterization for `paperInterP5`. -/
theorem paperInterP5_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s - θ_s / 2) (hhi : β_s - θ_s / 2 < Real.pi) :
    planarPoint (paperInterP5 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s - θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s - θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inl rfl)
/-- Exact sideline membership characterization for `paperInterP6`. -/
theorem paperInterP6_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s - θ_s / 2) (hhi : β_s - θ_s / 2 < Real.pi) :
    planarPoint (paperInterP6 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s - θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s - θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inl rfl)
private lemma sin_le_sin_of_mem_Icc_arcsin {x φ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlo : Real.arcsin x ≤ φ) (hhi : φ ≤ Real.pi - Real.arcsin x) : x ≤ Real.sin φ := by
  have ha_nn := Real.arcsin_nonneg.mpr hx0; have ha_le := Real.arcsin_le_pi_div_two x
  have hpi := Real.pi_pos; have hsin_a := Real.sin_arcsin (by linarith) hx1
  by_cases hmid : φ ≤ Real.pi / 2
  · exact hsin_a ▸ Real.strictMonoOn_sin.monotoneOn ⟨by linarith, ha_le⟩ ⟨by linarith, hmid⟩ hlo
  · push Not at hmid; rw [← Real.sin_pi_sub φ, ← hsin_a]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, ha_le⟩ ⟨by linarith, by linarith⟩
      (by linarith)
/-- When `β_s ∈ (arcsin (h / R_s), π - arcsin (h / R_s))`, `π - arcsin (h / R_s) ∉ [β_s - θ_s / 2,
β_s + θ_s / 2]`, `0 ≤ θ_s`, `β_s + θ_s / 2 < π`, and `r_s * sin (β_s + θ_s / 2) ≤ h`,
`planarPoint (repairedInterP2 ...) h` lies on `annularSectorSidelines`. -/
theorem repairedInterP2_mem_sidelines_of_case2 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhR : h ≤ R_s) (hθ0 : 0 ≤ θ_s) (hhi : β_s + θ_s / 2 < Real.pi)
    (hnot₂ : Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hβ_lo : Real.arcsin (h / R_s) < β_s) (hβ_hi : β_s < Real.pi - Real.arcsin (h / R_s))
    (hr_le : r_s * Real.sin (β_s + θ_s / 2) ≤ h) :
    planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hR_pos := hh.trans_le hhR
  have hα_nn := Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
  have hsin := sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
    ((div_le_one hR_pos).mpr hhR) (by linarith) (lt_of_not_ge fun hge ↦ hnot₂ ⟨by linarith, hge⟩).le
  rw [repairedInterP2_mem_sidelines_iff hh (by linarith) hhi]
  exact ⟨hr_le, by rwa [div_le_iff₀ hR_pos, mul_comm] at hsin⟩
/-- Under Case 3 conditions (`0 < h ≤ r_s ≤ R_s`, `β_s + θ_s / 2 < π`,
`π - arcsin (h / r_s) ∈ [β_s - θ_s / 2, β_s + θ_s / 2]`, and
`π - arcsin (h / R_s) ∉ [β_s - θ_s / 2, β_s + θ_s / 2]`), `planarPoint (repairedInterP3 ...) h`
lies on `annularSectorSidelines`. -/
theorem repairedInterP3_mem_sidelines_of_case3 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhr : h ≤ r_s) (hrR : r_s ≤ R_s) (hhi : β_s + θ_s / 2 < Real.pi)
    (hmem_r : Real.pi - Real.arcsin (h / r_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hnot_R : Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (repairedInterP3 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hr_pos := hh.trans_le hhr
  have hR_pos := hr_pos.trans_le hrR
  have ha_le : Real.arcsin (h / r_s) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hlo : 0 < β_s + θ_s / 2 := by linarith [hmem_r.2, Real.pi_pos]
  have ha_mono : Real.arcsin (h / R_s) ≤ Real.arcsin (h / r_s) :=
    Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hh.le hr_pos hrR)
  have hlt_R : β_s + θ_s / 2 < Real.pi - Real.arcsin (h / R_s) :=
    lt_of_not_ge fun hge ↦ hnot_R ⟨hmem_r.1.trans (by linarith), hge⟩
  have hle_R : h / R_s ≤ Real.sin (β_s + θ_s / 2) :=
    sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
      ((div_le_one hR_pos).mpr (hhr.trans hrR))
      (by
        have haR_nn := Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
        linarith [hmem_r.2, ha_le, Real.pi_pos])
      hlt_R.le
  have hle_r : Real.sin (β_s + θ_s / 2) ≤ h / r_s := by
    rw [← Real.sin_pi_sub (β_s + θ_s / 2),
      ← Real.sin_arcsin (by linarith [div_nonneg hh.le hr_pos.le]) ((div_le_one hr_pos).mpr hhr)]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hhi], by linarith [Real.pi_pos, hmem_r.2, ha_le]⟩
      ⟨by linarith [Real.arcsin_nonneg.mpr (div_nonneg hh.le hr_pos.le), Real.pi_pos], ha_le⟩
      (by linarith [hmem_r.2])
  rw [repairedInterP3_mem_sidelines_iff hh hlo hhi]
  exact ⟨by rwa [le_div_iff₀ hr_pos, mul_comm] at hle_r,
    by rwa [div_le_iff₀ hR_pos, mul_comm] at hle_R⟩
/-- Under Case 5 conditions (`0 < h ≤ R_s`, `0 ≤ θ_s`, `0 < β_s - θ_s / 2`,
`arcsin (h / R_s) ∉ [β_s - θ_s / 2, β_s + θ_s / 2]`,
`arcsin (h / R_s) < β_s < π - arcsin (h / R_s)`, and `r_s * sin (β_s - θ_s / 2) ≤ h`),
`planarPoint (paperInterP5 ...) h` lies on `annularSectorSidelines`. -/
theorem paperInterP5_mem_sidelines_of_case5 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhR : h ≤ R_s) (hθ0 : 0 ≤ θ_s) (hlo : 0 < β_s - θ_s / 2)
    (hnot₁ : Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hβ_lo : Real.arcsin (h / R_s) < β_s) (hβ_hi : β_s < Real.pi - Real.arcsin (h / R_s))
    (hr_le : r_s * Real.sin (β_s - θ_s / 2) ≤ h) :
    planarPoint (paperInterP5 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hR_pos := hh.trans_le hhR
  have ha_nn := Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
  have hhi : β_s - θ_s / 2 < Real.pi := by linarith
  have hsin := sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
    ((div_le_one hR_pos).mpr hhR) (lt_of_not_ge fun hle ↦ hnot₁ ⟨hle, by linarith⟩).le (by linarith)
  rw [paperInterP5_mem_sidelines_iff hh hlo hhi]
  exact ⟨hr_le, by rwa [div_le_iff₀ hR_pos, mul_comm] at hsin⟩
/-- Under Case 6 conditions (`0 < h ≤ r_s ≤ R_s`, `0 < β_s - θ_s / 2`,
`arcsin (h / r_s) ∈ [β_s - θ_s / 2, β_s + θ_s / 2]`, and
`arcsin (h / R_s) ∉ [β_s - θ_s / 2, β_s + θ_s / 2]`), `planarPoint (paperInterP6 ...) h` lies on
`annularSectorSidelines`. -/
theorem paperInterP6_mem_sidelines_of_case6 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhr : h ≤ r_s) (hrR : r_s ≤ R_s) (hlo : 0 < β_s - θ_s / 2)
    (hmem_r : Real.arcsin (h / r_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hnot_R : Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (paperInterP6 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hr_pos := hh.trans_le hhr
  have hR_pos := hr_pos.trans_le hrR
  have ha_mono : Real.arcsin (h / R_s) ≤ Real.arcsin (h / r_s) :=
    Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hh.le hr_pos hrR)
  have hlt_R : Real.arcsin (h / R_s) < β_s - θ_s / 2 :=
    lt_of_not_ge fun hge ↦ hnot_R ⟨hge, ha_mono.trans hmem_r.2⟩
  have ha_le : Real.arcsin (h / r_s) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hhi : β_s - θ_s / 2 < Real.pi := by linarith [hmem_r.1, ha_le, Real.pi_pos]
  have hle_R : h / R_s ≤ Real.sin (β_s - θ_s / 2) :=
    sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
      ((div_le_one hR_pos).mpr (hhr.trans hrR)) hlt_R.le
      (by linarith [hmem_r.1, ha_le, Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le),
        Real.pi_pos])
  have hle_r : Real.sin (β_s - θ_s / 2) ≤ h / r_s := by
    rw [← Real.sin_arcsin (by linarith [div_nonneg hh.le hr_pos.le]) ((div_le_one hr_pos).mpr hhr)]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hlo, hmem_r.1, Real.pi_pos], by linarith [hmem_r.1, ha_le]⟩
      ⟨by linarith [Real.arcsin_nonneg.mpr (div_nonneg hh.le hr_pos.le), Real.pi_pos], ha_le⟩
      hmem_r.1
  rw [paperInterP6_mem_sidelines_iff hh hlo hhi]
  exact ⟨by rwa [le_div_iff₀ hr_pos, mul_comm] at hle_r,
    by rwa [div_le_iff₀ hR_pos, mul_comm] at hle_R⟩
private lemma arcsin_one_tenth_lt_pi_div_six : Real.arcsin (1 / 10 : ℝ) < Real.pi / 6 := by
  rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
    (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2), Real.sin_pi_div_six]
  exact Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
/-- **Sign-flip counterexample for `P₂` and `P₃`**: at `x_s = 0`, `h = 1`, `R_s = 10`,
`β_s = π / 2`, `θ_s = π / 3`, the left-sideline intersection hypotheses hold, yet `paperInterP2`
and `paperInterP3` equal `1 / √3 > 0` (off the `β_s + θ_s / 2` ray), while
`repairedInterP2 = -(1 / √3) < 0` lies on `annularSectorSidelines`. -/
theorem erratum_P2_P3_sign_counterexample :
    let x_s : ℝ := 0; let h : ℝ := 1; let R_s : ℝ := 10
    let β_s : ℝ := Real.pi / 2; let θ_s : ℝ := Real.pi / 3
    (Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      θ_s < Real.pi - 2 * Real.arcsin (h / R_s) ∧
      Real.arcsin (h / R_s) < β_s ∧ β_s < Real.pi - Real.arcsin (h / R_s)) ∧
      paperInterP2 x_s h β_s θ_s = 1 / Real.sqrt 3 ∧
      paperInterP3 x_s h β_s θ_s = 1 / Real.sqrt 3 ∧
      repairedInterP2 x_s h β_s θ_s = -(1 / Real.sqrt 3) ∧
      0 < paperInterP2 x_s h β_s θ_s ∧ repairedInterP2 x_s h β_s θ_s < 0 ∧
      (¬ ∃ ρ : ℝ, planarPoint (paperInterP2 x_s h β_s θ_s) h =
        planarPoint x_s 0 + ρ • unitDir (β_s + θ_s / 2)) ∧
      planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) 1 R_s β_s θ_s := by
  dsimp only; have ha_nn := Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have ha_lt := arcsin_one_tenth_lt_pi_div_six; have hpi := Real.pi_pos
  have hang : Real.pi / 2 + Real.pi / 3 / 2 = 2 * Real.pi / 3 := by ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have htan : Real.tan (2 * Real.pi / 3) = -Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]; ring
  have hP2 : paperInterP2 0 1 (Real.pi / 2) (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [paperInterP2_def, hang, htan]; ring
  have hP3 : paperInterP3 0 1 (Real.pi / 2) (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [paperInterP3_def, hang, htan]; ring
  have hrep : repairedInterP2 0 1 (Real.pi / 2) (Real.pi / 3) = -(1 / Real.sqrt 3) := by
    rw [repairedInterP2_def, sidelineHorizInter_def, hang, htan]; ring
  have hinv := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  refine ⟨⟨fun hm ↦ by linarith [hm.1], fun hm ↦ by linarith [hm.2], by linarith, by linarith,
    by linarith⟩, hP2, hP3, hrep, by rw [hP2]; exact hinv, by rw [hrep]; linarith, ?_, ?_⟩
  · rintro ⟨ρ, hρ⟩
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hρ
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hρ
    simp only [planarPoint_apply_zero, planarPoint_apply_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_zero, unitDir_apply_one, hang, hsin, hcos, hP2, zero_add] at h0 h1
    have hρ_neg : ρ < 0 := by linarith
    nlinarith [Real.sqrt_nonneg 3]
  · rw [repairedInterP2_mem_sidelines_iff zero_lt_one (by linarith) (by linarith), hang, hsin]
    exact ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)],
      by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]⟩
/-- Strong sector-exclusion witness for the sign flip in `P₂` and `P₃`: at `x_s = 0`, `h = 1`,
`r_s = √2`, `R_s = 10`, `β_s = 3π / 4`, `θ_s = π / 6`, the inner-arc/outer-arc separation
conditions hold, yet `paperInterP2` and `paperInterP3` fall outside `annularSector`. -/
theorem erratum_P2_P3_notMem_annularSector :
    let x_s : ℝ := 0; let h : ℝ := 1; let r_s : ℝ := Real.sqrt 2; let R_s : ℝ := 10
    let β_s : ℝ := 3 * Real.pi / 4; let θ_s : ℝ := Real.pi / 6
    (Real.pi - Real.arcsin (h / r_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      θ_s < Real.pi - 2 * Real.arcsin (h / r_s)) ∧
      planarPoint (paperInterP2 x_s h β_s θ_s) h ∉
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      planarPoint (paperInterP3 x_s h β_s θ_s) h ∉
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  dsimp only; have ha_R := arcsin_one_tenth_lt_pi_div_six; have hpi := Real.pi_pos
  have ha_r : Real.arcsin (1 / Real.sqrt 2 : ℝ) = Real.pi / 4 := by
    rw [show (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 by
      rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero]
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith) (by linarith)]
  have h56 : 3 * Real.pi / 4 + Real.pi / 6 / 2 = Real.pi - Real.pi / 6 := by ring
  have htan56 : Real.tan (3 * Real.pi / 4 + Real.pi / 6 / 2) = -(1 / Real.sqrt 3) := by
    rw [h56, Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six,
      Real.cos_pi_div_six]; field_simp
  have hsin56 : Real.sin (3 * Real.pi / 4 + Real.pi / 6 / 2) = 1 / 2 := by
    rw [h56, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hP2 : paperInterP2 0 1 (3 * Real.pi / 4) (Real.pi / 6) = Real.sqrt 3 := by
    rw [paperInterP2_def, htan56]; field_simp; ring
  have hP3 : paperInterP3 0 1 (3 * Real.pi / 4) (Real.pi / 6) = Real.sqrt 3 := by
    rw [paperInterP3_def, htan56]; field_simp; ring
  have hnot : planarPoint (Real.sqrt 3) 1 ∉
      annularSector (planarPoint 0 0) (Real.sqrt 2) 10 (3 * Real.pi / 4) (Real.pi / 6) := by
    rintro hmem; rcases (mem_annularSector_iff.mp hmem) with ⟨_, _, hang⟩
    have hnorm : ‖planarPoint (Real.sqrt 3) 1 - planarPoint 0 0‖ = 2 := by
      have hsq : ‖planarPoint (Real.sqrt 3) 1 - planarPoint 0 0‖ ^ 2 = 4 := by
        rw [← dist_eq_norm, dist_sq_eq]; simp only [planarPoint_apply_zero, planarPoint_apply_one,
          sub_zero]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [norm_nonneg (planarPoint (Real.sqrt 3) 1 - planarPoint 0 0)]
    have hcos_12 := Real.cos_nonneg_of_mem_Icc (⟨by linarith, by linarith⟩ :
      Real.pi / 6 / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    have hinner_neg : ⟪unitDir (3 * Real.pi / 4), planarPoint (Real.sqrt 3) 1 - planarPoint 0 0⟫_ℝ <
        0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, unitDir_apply_zero, unitDir_apply_one, planarPoint_apply_zero,
        planarPoint_apply_one, sub_zero, star_trivial,
        show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hnorm] at hang; linarith
  refine ⟨⟨⟨by linarith, by linarith⟩, fun hm ↦ by linarith [hm.2], by linarith⟩,
    by rwa [hP2], by rwa [hP3], ?_⟩
  rw [repairedInterP2_mem_sidelines_iff zero_lt_one (by linarith) (by linarith), hsin56]
  exact ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2], by norm_num⟩
/-- **Heron's formula for planar triangles**: `volume.real (convexHull ℝ (Set.range t.points))`
equals `√(s * ∏ i : Fin 3, (s - t.toPolygon.edgeLength i))`. -/
theorem triangleArea_eq_heron (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real (convexHull ℝ (Set.range t.points)) =
      Real.sqrt (t.toPolygon.semiperimeter *
        ∏ i : Fin 3, (t.toPolygon.semiperimeter - t.toPolygon.edgeLength i)) := by
  have hvol : t.volume = volume.real (convexHull ℝ (Set.range t.points)) := by
    rw [t.measureReal_convexHull_eq_abs_signedArea,
      t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation]
  rw [← hvol, ← t.volume_sq_eq_heron, Real.sqrt_sq (hvol ▸ measureReal_nonneg)]
/-- Explicit three-side-length form of Heron's formula for a planar triangle. -/
theorem triangleArea_eq_heron_sides (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let e₁ := dist (t.points 0) (t.points 1); let e₂ := dist (t.points 1) (t.points 2)
    let e₃ := dist (t.points 2) (t.points 0); let d := (e₁ + e₂ + e₃) / 2
    volume.real (convexHull ℝ (Set.range t.points)) =
      Real.sqrt (d * (d - e₁) * (d - e₂) * (d - e₃)) := by
  rw [triangleArea_eq_heron t]
  have he0 : t.toPolygon.edgeLength 0 = dist (t.points 0) (t.points 1) := rfl
  have he1 : t.toPolygon.edgeLength 1 = dist (t.points 1) (t.points 2) := rfl
  have he2 : t.toPolygon.edgeLength 2 = dist (t.points 2) (t.points 0) := rfl
  have hs : t.toPolygon.semiperimeter = (dist (t.points 0) (t.points 1) +
      dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0)) / 2 := by
    rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_three, he0, he1, he2]; ring
  rw [Fin.prod_univ_three, hs, he0, he1, he2]; congr 1; ring
/-- **Sideline coordinate bridge**: the coordinate sideline equation together with
`r_s ≤ dist p s ≤ R_s` characterizes the two boundary rays of `annularSector`. -/
theorem mem_sideline_coord_iff_rays {x_s y_s a₀ b₀ r_s R_s β_s θ_H : ℝ}
    (hr : 0 ≤ r_s) (hθ0 : 0 ≤ θ_H) (hθ2 : θ_H ≤ 2 * Real.pi) :
    ((a₀ - x_s) * Real.cos β_s + (b₀ - y_s) * Real.sin β_s =
          Real.sqrt ((a₀ - x_s) ^ 2 + (b₀ - y_s) ^ 2) * Real.cos (θ_H / 2) ∧
        r_s ≤ dist (planarPoint a₀ b₀) (planarPoint x_s y_s) ∧
        dist (planarPoint a₀ b₀) (planarPoint x_s y_s) ≤ R_s) ↔
      ∃ ρ ∈ Set.Icc r_s R_s,
        planarPoint a₀ b₀ = planarPoint x_s y_s + ρ • unitDir (β_s - θ_H / 2) ∨
        planarPoint a₀ b₀ = planarPoint x_s y_s + ρ • unitDir (β_s + θ_H / 2) := by
  rw [← mem_annularSectorSidelines_iff_rays hr hθ0 hθ2, mem_annularSectorSidelines_iff,
    show ⟪unitDir β_s, planarPoint a₀ b₀ - planarPoint x_s y_s⟫_ℝ =
        (a₀ - x_s) * Real.cos β_s + (b₀ - y_s) * Real.sin β_s from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [planarPoint_apply_zero, planarPoint_apply_one, unitDir_apply_zero, unitDir_apply_one],
    show ‖planarPoint a₀ b₀ - planarPoint x_s y_s‖ =
        Real.sqrt ((a₀ - x_s) ^ 2 + (b₀ - y_s) ^ 2) from by
      rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
      simp [planarPoint_apply_zero, planarPoint_apply_one]]
  tauto
/-- **First-quadrant inner circular-arc coordinate bridge** for
`[β_s - θ_H / 2, β_s + θ_H / 2] ⊆ [0, π / 2]`. -/
theorem mem_innerArc_iff_coords_of_first_quadrant {x_s y_s a₀ b₀ r_s β_s θ_H : ℝ}
    (hr : 0 ≤ r_s) (hθ : 0 ≤ θ_H) (hlo : 0 ≤ β_s - θ_H / 2) (hhi : β_s + θ_H / 2 ≤ Real.pi / 2) :
    planarPoint a₀ b₀ ∈ annularSector (planarPoint x_s y_s) r_s r_s β_s θ_H ↔
      dist (planarPoint a₀ b₀) (planarPoint x_s y_s) = r_s ∧
      a₀ ∈ Set.Icc (r_s * Real.cos (β_s + θ_H / 2) + x_s)
        (r_s * Real.cos (β_s - θ_H / 2) + x_s) ∧
      b₀ ∈ Set.Icc (r_s * Real.sin (β_s - θ_H / 2) + y_s)
        (r_s * Real.sin (β_s + θ_H / 2) + y_s) := by
  rw [mem_arc_iff_coords_of_first_quadrant hr hθ hlo hhi]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, add_comm x_s, add_comm y_s]
/-- **First-quadrant outer circular-arc coordinate bridge** for
`[β_s - θ_H / 2, β_s + θ_H / 2] ⊆ [0, π / 2]`. -/
theorem mem_outerArc_iff_coords_of_first_quadrant {x_s y_s a₀ b₀ R_s β_s θ_H : ℝ}
    (hR : 0 ≤ R_s) (hθ : 0 ≤ θ_H) (hlo : 0 ≤ β_s - θ_H / 2) (hhi : β_s + θ_H / 2 ≤ Real.pi / 2) :
    planarPoint a₀ b₀ ∈ annularSector (planarPoint x_s y_s) R_s R_s β_s θ_H ↔
      dist (planarPoint a₀ b₀) (planarPoint x_s y_s) = R_s ∧
      a₀ ∈ Set.Icc (R_s * Real.cos (β_s + θ_H / 2) + x_s)
        (R_s * Real.cos (β_s - θ_H / 2) + x_s) ∧
      b₀ ∈ Set.Icc (R_s * Real.sin (β_s - θ_H / 2) + y_s)
        (R_s * Real.sin (β_s + θ_H / 2) + y_s) := by
  rw [mem_arc_iff_coords_of_first_quadrant hR hθ hlo hhi]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, add_comm x_s, add_comm y_s]
/-- **Arc coordinate-interval counterexample**: outside the first quadrant, at
`s = planarPoint 0 0`, `ρ = 1`, `β_s = π / 2`, `θ_H = π / 2`, `planarPoint 0 1` lies on the unit
arc yet fails the Cartesian coordinate bounding-box characterization. -/
theorem erratum_arc_coord_interval_counterexample :
    let s := planarPoint 0 0; let p := planarPoint 0 1
    let ρ : ℝ := 1; let β_s : ℝ := Real.pi / 2; let θ_H : ℝ := Real.pi / 2
    p ∈ annularSector s ρ ρ β_s θ_H ∧ dist p s = ρ ∧
      ¬ (p 0 ∈ Set.Icc (ρ * Real.cos (β_s + θ_H / 2) + s 0)
                 (ρ * Real.cos (β_s - θ_H / 2) + s 0) ∧
         p 1 ∈ Set.Icc (ρ * Real.sin (β_s - θ_H / 2) + s 1)
                 (ρ * Real.sin (β_s + θ_H / 2) + s 1)) := by
  dsimp only; have h := unitDir_pi_div_two_mem_arc_not_coords_bounds
  rw [show planarPoint 0 1 = unitDir (Real.pi / 2) from by
      ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one],
    show planarPoint 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) from by
      ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]]
  refine ⟨h.1, by simp, ?_⟩
  simpa only [PiLp.zero_apply, add_zero] using h.2
end Papers.arxiv_2607_11449
