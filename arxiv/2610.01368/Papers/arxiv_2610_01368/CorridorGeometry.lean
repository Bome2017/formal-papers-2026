module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Konstantinos Maliatsos, Christos Masouros, Athanasios G. Kanatas, "Communication and Sensing
   Coverage of UAV Corridor under Beam Misalignment Error", arXiv:2610.01368 (v1),
   https://arxiv.org/abs/2610.01368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01368.Defs
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Cylindrical UAV Corridor Geometry and Measure-Theoretic Foundations

Formalizes Lemma 1 (cylindrical corridor geometry, volume, PDF integral, and uniform probability
measure), geometric/antenna/channel bounds, measurability, probability-measure instances, support
positivity, and Nakagami MGF identities for `Papers.arxiv-2610.01368.Defs`.
-/

namespace Papers.arxiv_2610_01368
open MeasureTheory ProbabilityTheory
public section
noncomputable section

/-- Discrete measurable space on `LinkState`. -/
instance instMeasurableSpaceLinkState : MeasurableSpace LinkState := ⊤

/-! ### Section 1: Cylindrical UAV Corridor Geometry and Uniform Measure (Lemma 1) -/

/-- Cartesian coordinate characterization of `corridorSet L R h` (Lemma 1). -/
theorem mem_corridorSet_cartesian_iff {L R h : ℝ} (hR : 0 ≤ R) {w : Vec3} :
    w ∈ corridorSet L R h ↔
      w.1 ∈ Set.Icc (-L / 2) (L / 2) ∧ w.2.2 ∈ Set.Icc (h - R) (h + R) ∧
      w.2.1 ∈ Set.Icc (-Real.sqrt (R ^ 2 - (w.2.2 - h) ^ 2))
        (Real.sqrt (R ^ 2 - (w.2.2 - h) ^ 2)) := by
  rw [mem_corridorSet_iff]; refine ⟨fun ⟨hx, hyz⟩ ↦ ?_, fun ⟨hx, hz, hy⟩ ↦ ?_⟩
  · have hz_abs : |w.2.2 - h| ≤ R := by
      rw [← Real.sqrt_sq hR, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.2.1])
    have hy_abs : |w.2.1| ≤ Real.sqrt (R ^ 2 - (w.2.2 - h) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    rw [abs_le] at hz_abs; exact ⟨hx, ⟨by linarith, by linarith⟩, abs_le.mp hy_abs⟩
  · have h1 : w.2.1 ^ 2 ≤ (Real.sqrt (R ^ 2 - (w.2.2 - h) ^ 2)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (R ^ 2 - (w.2.2 - h) ^ 2), hy.1, hy.2]
    rw [Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [hz.1, hz.2]))] at h1; exact ⟨hx, by linarith⟩
/-- The cylindrical corridor `C(L, R, h)` is closed in `ℝ³`. -/
theorem isClosed_corridorSet (L R h : ℝ) : IsClosed (corridorSet L R h) := by
  rw [corridorSet_def]; exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le
    (by fun_prop : Continuous fun w : Vec3 ↦ w.2.1 ^ 2 + (w.2.2 - h) ^ 2) continuous_const)
/-- The cylindrical corridor `C(L, R, h)` is Borel measurable in `ℝ³`. -/
theorem measurableSet_corridorSet (L R h : ℝ) : MeasurableSet (corridorSet L R h) :=
  (isClosed_corridorSet L R h).measurableSet
private def corridorDisk (R h : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - h) ^ 2 ≤ R ^ 2}
private lemma volume_corridorDisk {R h : ℝ} (hR : 0 ≤ R) :
    volume (corridorDisk R h) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' corridorDisk R h =
      Metric.closedBall ({ re := 0, im := h } : ℂ) R := by
    ext z; simp only [Set.mem_preimage, corridorDisk, Set.mem_ofPred_eq,
      Complex.measurableEquivRealProd_apply, Metric.mem_closedBall, dist_eq_norm, Complex.norm_def,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sub_zero, Real.sqrt_le_iff, hR,
      true_and]; constructor <;> intro h1 <;> nlinarith
  have hm : MeasurableSet (corridorDisk R h) := (isClosed_le (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + (p.2 - h) ^ 2) continuous_const).measurableSet
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet, hpre,
    Complex.volume_closedBall, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR,
    mul_comm, ENNReal.coe_nnreal_eq]; rfl
/-- Lebesgue volume of the cylindrical corridor `|C(L, R)| = π R² L` (Lemma 1). -/
theorem volume_corridorSet {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (h : ℝ) :
    volume (corridorSet L R h) = ENNReal.ofReal (corridorVolume L R) := by
  rw [show corridorSet L R h = Set.Icc (-L / 2) (L / 2) ×ˢ corridorDisk R h by
      ext w; simp [corridorSet_def, corridorDisk],
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, volume_corridorDisk hR,
    corridorVolume_def, show L / 2 - -L / 2 = L by ring, ← ENNReal.ofReal_mul hL, mul_comm]
/-- Real Lebesgue volume of the cylindrical corridor `|C(L, R)| = π R² L` (Lemma 1). -/
theorem volume_real_corridorSet {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (h : ℝ) :
    (volume : Measure Vec3).real (corridorSet L R h) = corridorVolume L R := by
  rw [Measure.real, volume_corridorSet hL hR h,
    ENNReal.toReal_ofReal (by rw [corridorVolume_def]; positivity)]
/-- Positivity of the cylindrical corridor volume `|C(L, R)| > 0` for `L, R > 0`. -/
theorem corridorVolume_pos {L R : ℝ} (hL : 0 < L) (hR : 0 < R) : 0 < corridorVolume L R := by
  rw [corridorVolume_def]; positivity
/-- The uniform corridor measure is a probability measure for `L, R > 0` (Lemma 1). -/
theorem isProbabilityMeasure_corridorMeasure {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (h : ℝ) :
    IsProbabilityMeasure (corridorMeasure L R h) where
  measure_univ := by
    rw [corridorMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      volume_corridorSet hL.le hR.le h, ← ENNReal.ofReal_mul (inv_nonneg.mpr
        (corridorVolume_pos hL hR).le), inv_mul_cancel₀ (corridorVolume_pos hL hR).ne',
      ENNReal.ofReal_one]
/-- The uniform corridor measure equals Lebesgue measure with density `corridorPDF` (Lemma 1). -/
theorem corridorMeasure_eq_withDensity (L R h : ℝ) :
    corridorMeasure L R h = volume.withDensity fun w ↦ ENNReal.ofReal (corridorPDF L R h w) := by
  rw [corridorMeasure_def, ← withDensity_indicator_one (measurableSet_corridorSet L R h),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext w; rw [corridorPDF_def, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w ∈ corridorSet L R h <;> simp [hw]
/-- Nonnegativity of the corridor spatial density `f_w(w) ≥ 0`. -/
theorem corridorPDF_nonneg {L : ℝ} (hL : 0 ≤ L) (R h : ℝ) (w : Vec3) : 0 ≤ corridorPDF L R h w := by
  rw [corridorPDF_def]
  exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (by rw [corridorVolume_def]; positivity)) w
/-- Measurability of the corridor spatial density `f_w`. -/
theorem measurable_corridorPDF (L R h : ℝ) : Measurable (corridorPDF L R h) :=
  measurable_const.indicator (measurableSet_corridorSet L R h)
private lemma lintegral_corridorPDF_eq_one {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (h : ℝ) :
    (∫⁻ w : Vec3, ENNReal.ofReal (corridorPDF L R h w)) = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← corridorMeasure_eq_withDensity L R h,
    (isProbabilityMeasure_corridorMeasure hL hR h).measure_univ]
/-- Normalization of the joint spatial PDF `∫ f_w(x, y, z) d(x, y, z) = 1` (Lemma 1). -/
theorem integral_corridorPDF_eq_one {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (h : ℝ) :
    ∫ w : Vec3, corridorPDF L R h w = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (corridorPDF_nonneg hL.le R h))
    (measurable_corridorPDF L R h).aestronglyMeasurable, lintegral_corridorPDF_eq_one hL hR h,
    ENNReal.toReal_one]
/-- Integrability of the corridor spatial density `f_w` on `ℝ³`. -/
theorem integrable_corridorPDF {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (h : ℝ) :
    Integrable (corridorPDF L R h) :=
  ⟨(measurable_corridorPDF L R h).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (corridorPDF_nonneg hL.le R h))).mpr
      (by rw [lintegral_corridorPDF_eq_one hL hR h]; exact ENNReal.one_lt_top)⟩
/-- Almost every point under `corridorMeasure L R h` lies in `corridorSet L R h`. -/
theorem ae_mem_corridorSet (L R h : ℝ) : ∀ᵐ w ∂corridorMeasure L R h, w ∈ corridorSet L R h := by
  rw [ae_iff, corridorMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply'
    (measurableSet_corridorSet L R h), show {a | a ∉ corridorSet L R h} ∩ corridorSet L R h = ∅
    by ext x; simp, measure_empty, mul_zero]
/-- Expectation under `corridorMeasure` expressed as an integral weighted by `corridorPDF`. -/
theorem integral_corridorMeasure_eq_integral_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ} (hL : 0 ≤ L) (R h : ℝ) (f : Vec3 → E) :
    ∫ w, f w ∂corridorMeasure L R h = ∫ w, corridorPDF L R h w • f w := by
  rw [corridorMeasure_eq_withDensity L R h, integral_withDensity_eq_integral_toReal_smul
    (measurable_corridorPDF L R h).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (corridorPDF_nonneg hL R h w)])
/-- Expectation under `corridorMeasure` as a normalized set integral over `corridorSet`. -/
theorem integral_corridorMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (h : ℝ) (f : Vec3 → E) :
    ∫ w, f w ∂corridorMeasure L R h = (corridorVolume L R)⁻¹ • ∫ w in corridorSet L R h, f w := by
  rw [corridorMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (corridorVolume_pos hL hR).le)]

/-! ### Section 2: Geometric, Antenna, Blockage, and Path-Loss Bounds -/

/-- Lower bound `h - R ≤ z` on altitude inside `corridorSet L R h`. -/
theorem height_sub_radius_le_z_of_mem_corridorSet {L R h : ℝ} (hR : 0 ≤ R) {w : Vec3}
    (hw : w ∈ corridorSet L R h) : h - R ≤ w.2.2 := ((mem_corridorSet_cartesian_iff hR).mp hw).2.1.1
/-- Upper bound `z ≤ h + R` on altitude inside `corridorSet L R h`. -/
theorem z_le_height_add_radius_of_mem_corridorSet {L R h : ℝ} (hR : 0 ≤ R) {w : Vec3}
    (hw : w ∈ corridorSet L R h) : w.2.2 ≤ h + R := ((mem_corridorSet_cartesian_iff hR).mp hw).2.1.2
/-- Strict positivity of altitude `z > 0` inside `corridorSet L R h` when `0 ≤ R < h`. -/
theorem z_pos_of_mem_corridorSet {L R h : ℝ} (hR : 0 ≤ R) (hh : R < h) {w : Vec3}
    (hw : w ∈ corridorSet L R h) : 0 < w.2.2 := by
  linarith [height_sub_radius_le_z_of_mem_corridorSet hR hw]
/-- Nonnegativity of horizontal radial distance `√(x² + y²) ≥ 0`. -/
theorem radialDistXY_nonneg (w : Vec3) : 0 ≤ radialDistXY w := Real.sqrt_nonneg _
/-- Nonnegativity of 3D Euclidean distance `‖w‖ ≥ 0`. -/
theorem euclidDist3D_nonneg (w : Vec3) : 0 ≤ euclidDist3D w := Real.sqrt_nonneg _
/-- Altitude bound `|z| ≤ ‖w‖`. -/
theorem abs_z_le_euclidDist3D (w : Vec3) : |w.2.2| ≤ euclidDist3D w := by
  rw [euclidDist3D_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1, sq_nonneg w.2.1])
/-- Altitude bound `z ≤ ‖w‖`. -/
theorem z_le_euclidDist3D (w : Vec3) : w.2.2 ≤ euclidDist3D w :=
  le_trans (le_abs_self _) (abs_z_le_euclidDist3D w)
/-- Lower bound `h - R ≤ ‖w‖` on 3D Euclidean distance inside `corridorSet L R h`. -/
theorem height_sub_radius_le_euclidDist3D_of_mem_corridorSet {L R h : ℝ} (hR : 0 ≤ R) {w : Vec3}
    (hw : w ∈ corridorSet L R h) : h - R ≤ euclidDist3D w :=
  le_trans (height_sub_radius_le_z_of_mem_corridorSet hR hw) (z_le_euclidDist3D w)
/-- Strict positivity `‖w‖ > 0` inside `corridorSet L R h` for `0 ≤ R < h`. -/
theorem euclidDist3D_pos_of_mem_corridorSet {L R h : ℝ} (hR : 0 ≤ R) (hh : R < h) {w : Vec3}
    (hw : w ∈ corridorSet L R h) : 0 < euclidDist3D w := by
  linarith [height_sub_radius_le_euclidDist3D_of_mem_corridorSet hR hw]
/-- Upper bound `‖w‖ ≤ √((L / 2)² + R² + (h + R)²)` inside `corridorSet L R h`. -/
theorem euclidDist3D_le_of_mem_corridorSet {L R h : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hh : 0 ≤ h)
    {w : Vec3} (hw : w ∈ corridorSet L R h) :
    euclidDist3D w ≤ Real.sqrt ((L / 2) ^ 2 + R ^ 2 + (h + R) ^ 2) := by
  rw [euclidDist3D_def]; apply Real.sqrt_le_sqrt; have hmem := (mem_corridorSet_iff).mp hw
  have hx_sq : w.1 ^ 2 ≤ (L / 2) ^ 2 := by
    rw [← sq_abs w.1]; nlinarith [abs_nonneg w.1, abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩]
  have hy_sq : w.2.1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (w.2.2 - h)]
  have hz_lo : 0 ≤ w.2.2 + (h + R) := by linarith [height_sub_radius_le_z_of_mem_corridorSet hR hw]
  nlinarith [z_le_height_add_radius_of_mem_corridorSet hR hw]
/-- Nonpositivity of vertical 3GPP radiation gain `G_{3gpp}^V ≤ 0` when `0 ≤ SLA`. -/
theorem antennaGainV_nonpos {SLA : ℝ} (hSLA : 0 ≤ SLA) (θ_3dB θ θ₀ : ℝ) :
    antennaGainV θ_3dB SLA θ θ₀ ≤ 0 := by
  rw [antennaGainV_def]; linarith [le_min (by positivity : 0 ≤ 12 * ((θ - θ₀) / θ_3dB) ^ 2) hSLA]
/-- Lower bound `-SLA ≤ G_{3gpp}^V` on vertical 3GPP radiation gain. -/
theorem antennaGainV_ge_neg_SLA (θ_3dB SLA θ θ₀ : ℝ) : -SLA ≤ antennaGainV θ_3dB SLA θ θ₀ := by
  rw [antennaGainV_def]; linarith [min_le_right (12 * ((θ - θ₀) / θ_3dB) ^ 2) SLA]
/-- Nonpositivity of horizontal 3GPP radiation gain `G_{3gpp}^H ≤ 0` when `0 ≤ SLA`. -/
theorem antennaGainH_nonpos {SLA : ℝ} (hSLA : 0 ≤ SLA) (φ_3dB φ φ₀ : ℝ) :
    antennaGainH φ_3dB SLA φ φ₀ ≤ 0 := by
  rw [antennaGainH_def]; linarith [le_min (by positivity : 0 ≤ 12 * ((φ - φ₀) / φ_3dB) ^ 2) hSLA]
/-- Lower bound `-SLA ≤ G_{3gpp}^H` on horizontal 3GPP radiation gain. -/
theorem antennaGainH_ge_neg_SLA (φ_3dB SLA φ φ₀ : ℝ) : -SLA ≤ antennaGainH φ_3dB SLA φ φ₀ := by
  rw [antennaGainH_def]; linarith [min_le_right (12 * ((φ - φ₀) / φ_3dB) ^ 2) SLA]
/-- Upper bound `G_{3gpp}^{3D} ≤ G_max` on 3D 3GPP radiation gain when `0 ≤ SLA`. -/
theorem antennaGain3D_le_Gmax {SLA : ℝ} (hSLA : 0 ≤ SLA) (θ_3dB φ_3dB G_max θ θ₀ φ φ₀ : ℝ) :
    antennaGain3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ ≤ G_max := by
  rw [antennaGain3D_def]
  have hv := antennaGainV_nonpos hSLA θ_3dB θ θ₀; have hh := antennaGainH_nonpos hSLA φ_3dB φ φ₀
  linarith [le_min (by linarith : 0 ≤ -antennaGainV θ_3dB SLA θ θ₀ - antennaGainH φ_3dB SLA φ φ₀)
    hSLA]
/-- Lower bound `G_max - SLA ≤ G_{3gpp}^{3D}` on 3D 3GPP radiation gain. -/
theorem antennaGain3D_ge_Gmax_sub_SLA (θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ : ℝ) :
    G_max - SLA ≤ antennaGain3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ := by
  rw [antennaGain3D_def]
  linarith [min_le_right (-antennaGainV θ_3dB SLA θ θ₀ - antennaGainH φ_3dB SLA φ φ₀) SLA]
/-- Strict positivity of the linear 3D 3GPP antenna gain factor `g_{3gpp}^{3D} > 0`. -/
theorem antennaFactor3D_pos (θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ : ℝ) :
    0 < antennaFactor3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ := by
  rw [antennaFactor3D_def]; exact Real.rpow_pos_of_pos (by norm_num) _
/-- Upper bound `g_{3gpp}^{3D} ≤ 10^{G_max / 10}` on the linear 3D 3GPP gain factor. -/
theorem antennaFactor3D_le {SLA : ℝ} (hSLA : 0 ≤ SLA) (θ_3dB φ_3dB G_max θ θ₀ φ φ₀ : ℝ) :
    antennaFactor3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ ≤ (10 : ℝ) ^ (G_max / 10) := by
  rw [antennaFactor3D_def]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (antennaGain3D_le_Gmax hSLA θ_3dB φ_3dB G_max θ θ₀ φ φ₀)
      (by norm_num))
/-- Lower bound `10^{(G_max - SLA) / 10} ≤ g_{3gpp}^{3D}` on the linear 3D 3GPP gain factor. -/
theorem antennaFactor3D_ge (θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ : ℝ) :
    (10 : ℝ) ^ ((G_max - SLA) / 10) ≤ antennaFactor3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ := by
  rw [antennaFactor3D_def]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (antennaGain3D_ge_Gmax_sub_SLA θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀)
      (by norm_num))
/-- Strict positivity `g_{mis}^ε(w | w_0) > 0` everywhere. -/
theorem misalignedGainAt_pos (p : JCASParams) (ε : ℝ × ℝ) (w w₀ : Vec3) :
    0 < misalignedGainAt p ε w w₀ := by
  rw [misalignedGainAt_def, misalignedAntennaFactor_def]; exact antennaFactor3D_pos _ _ _ _ _ _ _ _
/-- Upper bound `g_{mis}^ε(w | w_0) ≤ 10^{G_max / 10}` everywhere. -/
theorem misalignedGainAt_le (p : JCASParams) (ε : ℝ × ℝ) (w w₀ : Vec3) :
    misalignedGainAt p ε w w₀ ≤ (10 : ℝ) ^ (p.G_max / 10) := by
  rw [misalignedGainAt_def, misalignedAntennaFactor_def]
  exact antennaFactor3D_le p.hSLA _ _ _ _ _ _ _
/-- Lower bound `10^{(G_max - SLA) / 10} ≤ g_{mis}^ε(w | w_0)` everywhere. -/
theorem misalignedGainAt_ge (p : JCASParams) (ε : ℝ × ℝ) (w w₀ : Vec3) :
    (10 : ℝ) ^ ((p.G_max - p.SLA) / 10) ≤ misalignedGainAt p ε w w₀ := by
  rw [misalignedGainAt_def, misalignedAntennaFactor_def]; exact antennaFactor3D_ge _ _ _ _ _ _ _ _
/-- Strict positivity of LoS probability `0 < P_L(w)` for `0 < α`. -/
theorem losProb_pos {α : ℝ} (hα : 0 < α) (b : ℝ) (w : Vec3) : 0 < losProb α b w := by
  rw [losProb_def]; have := mul_pos hα (Real.exp_pos (-b * (elevAngleDeg w - α))); positivity
/-- Strict upper bound `P_L(w) < 1` for `0 < α`. -/
theorem losProb_lt_one {α : ℝ} (hα : 0 < α) (b : ℝ) (w : Vec3) : losProb α b w < 1 := by
  have h := mul_pos hα (Real.exp_pos (-b * (elevAngleDeg w - α)))
  rw [losProb_def, div_lt_one (by linarith)]; linarith
/-- Partition of unity `P_L(w) + P_N(w) = 1`. -/
theorem losProb_add_nlosProb (α b : ℝ) (w : Vec3) : losProb α b w + nlosProb α b w = 1 := by
  rw [nlosProb_def]; ring
/-- Strict positivity of NLoS probability `0 < P_N(w)` for `0 < α`. -/
theorem nlosProb_pos {α : ℝ} (hα : 0 < α) (b : ℝ) (w : Vec3) : 0 < nlosProb α b w := by
  rw [nlosProb_def]; linarith [losProb_lt_one hα b w]
/-- Strict upper bound `P_N(w) < 1` for `0 < α`. -/
theorem nlosProb_lt_one {α : ℝ} (hα : 0 < α) (b : ℝ) (w : Vec3) : nlosProb α b w < 1 := by
  rw [nlosProb_def]; linarith [losProb_pos hα b w]
/-- Strict positivity of link state probability `0 < P_t(w)` for `0 < α`. -/
theorem linkProb_pos {α : ℝ} (hα : 0 < α) (b : ℝ) (t : LinkState) (w : Vec3) :
    0 < linkProb α b t w := by cases t <;> [exact losProb_pos hα b w; exact nlosProb_pos hα b w]
/-- Strict upper bound `P_t(w) < 1` for `0 < α`. -/
theorem linkProb_lt_one {α : ℝ} (hα : 0 < α) (b : ℝ) (t : LinkState) (w : Vec3) :
    linkProb α b t w < 1 := by
  cases t <;> [exact losProb_lt_one hα b w; exact nlosProb_lt_one hα b w]
/-- Partition of unity `P_{LoS}(w) + P_{NLoS}(w) = 1`. -/
theorem linkProb_LoS_add_NLoS (α b : ℝ) (w : Vec3) :
    linkProb α b .LoS w + linkProb α b .NLoS w = 1 := losProb_add_nlosProb α b w
/-- Strict positivity of path loss `l_t(w) > 0` whenever `‖w‖ > 0`. -/
theorem pathLoss_pos_of_dist_pos (p : JCASParams) (t : LinkState) {w : Vec3}
    (hw : 0 < euclidDist3D w) : 0 < pathLoss p t w := by
  cases t <;> simp only [pathLoss_LoS, pathLoss_NLoS] <;> exact Real.rpow_pos_of_pos hw _
/-- Strict positivity of path loss `l_t(w) > 0` for any point `w ∈ corridorSet p.L p.R p.h`. -/
theorem pathLoss_pos (p : JCASParams) (t : LinkState) {w : Vec3}
    (hw : w ∈ corridorSet p.L p.R p.h) : 0 < pathLoss p t w :=
  pathLoss_pos_of_dist_pos p t (euclidDist3D_pos_of_mem_corridorSet p.hR.le p.hh hw)
/-- Upper bound `l_t(w) ≤ (h - R)^{-α_t}` on state-conditioned path loss inside the corridor. -/
theorem pathLoss_le_of_mem_corridorSet (p : JCASParams) (t : LinkState) {w : Vec3}
    (hw : w ∈ corridorSet p.L p.R p.h) :
    pathLoss p t w ≤ (p.h - p.R) ^ (-(if t = .LoS then p.α_L else p.α_N)) := by
  have hd := height_sub_radius_le_euclidDist3D_of_mem_corridorSet p.hR.le hw
  cases t <;> simp only [pathLoss_LoS, pathLoss_NLoS, ↓reduceIte, reduceCtorEq]
  · exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr p.hh) hd (neg_nonpos.mpr p.hαL.le)
  · exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr p.hh) hd (neg_nonpos.mpr p.hαN.le)

/-! ### Section 3: Measurability of System-Model Functions -/

/-- Measurability of `radialDistXY`. -/
theorem measurable_radialDistXY : Measurable radialDistXY := by
  rw [funext radialDistXY_def]; fun_prop
/-- Measurability of `euclidDist3D`. -/
theorem measurable_euclidDist3D : Measurable euclidDist3D := by
  rw [funext euclidDist3D_def]; fun_prop
/-- Measurability of `azimuthAngle` via `Complex.measurable_arg`. -/
theorem measurable_azimuthAngle : Measurable azimuthAngle := by
  rw [show azimuthAngle = fun w : Vec3 ↦ Complex.arg ((w.1 : ℂ) + (w.2.1 : ℂ) * Complex.I) from
    funext fun w ↦ (azimuthAngle_def w).trans (Real.arctan2_def _ _)]
  exact Complex.measurable_arg.comp ((Complex.measurable_ofReal.comp measurable_fst).add
    ((Complex.measurable_ofReal.comp measurable_snd.fst).mul_const Complex.I))
/-- Measurability of `zenithAngle`. -/
theorem measurable_zenithAngle : Measurable zenithAngle := by
  rw [funext zenithAngle_def]
  exact Real.continuous_arctan.measurable.comp (measurable_radialDistXY.div measurable_snd.snd)
/-- Measurability of `elevAngleDeg`. -/
theorem measurable_elevAngleDeg : Measurable elevAngleDeg := by
  rw [funext elevAngleDeg_def]
  exact (Real.continuous_arctan.measurable.comp
    (measurable_snd.snd.div measurable_radialDistXY)).mul_const _
/-- Measurability of `antennaFactor3D`. -/
theorem measurable_antennaFactor3D (θ_3dB φ_3dB SLA G_max : ℝ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      antennaFactor3D θ_3dB φ_3dB SLA G_max q.1.1 q.1.2 q.2.1 q.2.2 := by
  simp only [antennaFactor3D_def, antennaGain3D_def, antennaGainV_def, antennaGainH_def,
    neg_neg, sub_neg_eq_add]; fun_prop
/-- Measurability of `misalignedGainAt`. -/
theorem measurable_misalignedGainAt (p : JCASParams) :
    Measurable fun q : (ℝ × ℝ) × Vec3 × Vec3 ↦ misalignedGainAt p q.1 q.2.1 q.2.2 := by
  rw [show (fun q : (ℝ × ℝ) × Vec3 × Vec3 ↦ misalignedGainAt p q.1 q.2.1 q.2.2) =
      (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦
        antennaFactor3D p.θ_3dB p.φ_3dB p.SLA p.G_max r.1.1 r.1.2 r.2.1 r.2.2) ∘
      fun q ↦ ((zenithAngle q.2.1, zenithAngle q.2.2 + q.1.1),
        (azimuthAngle q.2.1, azimuthAngle q.2.2 + q.1.2))
    from funext fun q ↦ (misalignedGainAt_def _ _ _ _).trans
      (misalignedAntennaFactor_def _ _ _ _ _ _)]
  exact (measurable_antennaFactor3D _ _ _ _).comp
    (((measurable_zenithAngle.comp measurable_snd.fst).prodMk
      ((measurable_zenithAngle.comp measurable_snd.snd).add measurable_fst.fst)).prodMk
    ((measurable_azimuthAngle.comp measurable_snd.fst).prodMk
      ((measurable_azimuthAngle.comp measurable_snd.snd).add measurable_fst.snd)))
/-- Measurability of `losProb`. -/
theorem measurable_losProb (α b : ℝ) : Measurable (losProb α b) := by
  rw [funext (losProb_def α b)]; exact measurable_const.div (measurable_const.add
    (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_elevAngleDeg.sub measurable_const)))))
/-- Measurability of `nlosProb`. -/
theorem measurable_nlosProb (α b : ℝ) : Measurable (nlosProb α b) := by
  rw [funext (nlosProb_def α b)]; exact measurable_const.sub (measurable_losProb α b)
/-- Measurability of `linkProb`. -/
theorem measurable_linkProb (α b : ℝ) (t : LinkState) : Measurable (linkProb α b t) := by
  cases t <;> [exact measurable_losProb α b; exact measurable_nlosProb α b]
/-- Measurability of `pathLoss`. -/
theorem measurable_pathLoss (p : JCASParams) (t : LinkState) : Measurable (pathLoss p t) := by
  cases t
  · rw [funext (pathLoss_LoS p)]; exact measurable_euclidDist3D.pow_const _
  · rw [funext (pathLoss_NLoS p)]; exact measurable_euclidDist3D.pow_const _
/-- Measurability of `stateOfMark`. -/
theorem measurable_stateOfMark (α b : ℝ) : Measurable fun q : Vec3 × ℝ ↦ stateOfMark α b q.1 q.2 :=
  Measurable.ite (measurableSet_le measurable_snd ((measurable_losProb α b).comp measurable_fst))
    measurable_const measurable_const
/-- Measurability of `selectFading`. -/
theorem measurable_selectFading :
    Measurable fun q : LinkState × (ℝ × ℝ) ↦ selectFading q.1 q.2 := by
  rw [show (fun q : LinkState × (ℝ × ℝ) ↦ selectFading q.1 q.2) =
      fun q ↦ if q.1 = .LoS then q.2.1 else q.2.2 by ext ⟨t, _⟩; cases t <;> simp]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_snd.fst measurable_snd.snd
private lemma measurable_pathLoss_pair (p : JCASParams) :
    Measurable fun q : LinkState × Vec3 ↦ pathLoss p q.1 q.2 := by
  rw [show (fun q : LinkState × Vec3 ↦ pathLoss p q.1 q.2) =
      fun q ↦ if q.1 = .LoS then pathLoss p .LoS q.2 else pathLoss p .NLoS q.2 by
      ext ⟨t, _⟩; cases t <;> simp]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((measurable_pathLoss p .LoS).comp measurable_snd)
    ((measurable_pathLoss p .NLoS).comp measurable_snd)
private lemma measurable_term_core {X : Type*} [MeasurableSpace X] (p : JCASParams)
    {w₀ w : X → Vec3} {ε hP : X → ℝ × ℝ} {u : X → ℝ} (hw₀ : Measurable w₀) (hε : Measurable ε)
    (hw : Measurable w) (hu : Measurable u) (hh : Measurable hP) :
    Measurable fun x ↦ misalignedGainAt p (ε x) (w x) (w₀ x) *
      selectFading (stateOfMark p.α p.b (w x) (u x)) (hP x) *
      pathLoss p (stateOfMark p.α p.b (w x) (u x)) (w x) := by
  have ht := (measurable_stateOfMark p.α p.b).comp (hw.prodMk hu)
  exact (((measurable_misalignedGainAt p).comp (hε.prodMk (hw.prodMk hw₀))).mul
    (measurable_selectFading.comp (ht.prodMk hh))).mul
      ((measurable_pathLoss_pair p).comp (ht.prodMk hw))
private lemma measurable_sensingTerm_core {X : Type*} [MeasurableSpace X] (p : JCASParams)
    {w₀ w : X → Vec3} {ε hP : X → ℝ × ℝ} {u σ : X → ℝ} (hw₀ : Measurable w₀) (hε : Measurable ε)
    (hw : Measurable w) (hu : Measurable u) (hh : Measurable hP) (hσ : Measurable σ) :
    Measurable fun x ↦ misalignedGainAt p (ε x) (w x) (w₀ x) ^ 2 *
      selectFading (stateOfMark p.α p.b (w x) (u x)) (hP x) * σ x *
      pathLoss p (stateOfMark p.α p.b (w x) (u x)) (w x) ^ 2 := by
  have ht := (measurable_stateOfMark p.α p.b).comp (hw.prodMk hu)
  exact ((((((measurable_misalignedGainAt p).comp (hε.prodMk (hw.prodMk hw₀))).pow_const 2).mul
    (measurable_selectFading.comp (ht.prodMk hh))).mul hσ).mul
    (((measurable_pathLoss_pair p).comp (ht.prodMk hw)).pow_const 2))
/-- Measurability of `sensingClutterTerm`. -/
theorem measurable_sensingClutterTerm (p : JCASParams) :
    Measurable fun q : Vec3 × (ℝ × ℝ) × SensingInterferer ↦
      sensingClutterTerm p q.1 q.2.1 q.2.2 := by
  rw [show (fun q : Vec3 × (ℝ × ℝ) × SensingInterferer ↦ sensingClutterTerm p q.1 q.2.1 q.2.2) =
      fun q ↦ misalignedGainAt p q.2.1 q.2.2.1 q.1 ^ 2 *
        selectFading (stateOfMark p.α p.b q.2.2.1 q.2.2.2.1) q.2.2.2.2.1 * q.2.2.2.2.2 *
        pathLoss p (stateOfMark p.α p.b q.2.2.1 q.2.2.2.1) q.2.2.1 ^ 2 from
      funext fun q ↦ sensingClutterTerm_def p q.1 q.2.1 q.2.2]
  have hξ : Measurable fun q : Vec3 × (ℝ × ℝ) × SensingInterferer ↦ q.2.2 := measurable_snd.snd
  exact measurable_sensingTerm_core p measurable_fst measurable_snd.fst hξ.fst hξ.snd.fst
    hξ.snd.snd.fst hξ.snd.snd.snd
/-- Measurability of `sensingInterference`. -/
theorem measurable_sensingInterference (p : JCASParams) : Measurable (sensingInterference p) := by
  rw [funext (sensingInterference_def p)]
  have htail : Measurable fun ω : JCASOutcome p.N ↦ ω.2.2.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  change Measurable fun ω : JCASOutcome p.N ↦
    misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1 ^ 2 *
      selectFading (stateOfMark p.α p.b (ω.2.2.2.2.2.2.1 i).1 (ω.2.2.2.2.2.2.1 i).2.1)
        (ω.2.2.2.2.2.2.1 i).2.2.1 * (ω.2.2.2.2.2.2.1 i).2.2.2 *
      pathLoss p (stateOfMark p.α p.b (ω.2.2.2.2.2.2.1 i).1 (ω.2.2.2.2.2.2.1 i).2.1)
        (ω.2.2.2.2.2.2.1 i).1 ^ 2
  have hi := (measurable_pi_apply i).comp htail
  exact measurable_sensingTerm_core p measurable_fst measurable_snd.fst hi.fst hi.snd.fst
    hi.snd.snd.fst hi.snd.snd.snd
/-- Measurability of `sensingEchoPower`. -/
theorem measurable_sensingEchoPower (p : JCASParams) : Measurable (sensingEchoPower p) := by
  rw [funext (sensingEchoPower_def p)]
  exact measurable_sensingTerm_core p measurable_fst measurable_snd.fst measurable_fst
    measurable_snd.snd.fst measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd.snd.fst
/-- Measurability of `sensingSIR`. -/
theorem measurable_sensingSIR (p : JCASParams) : Measurable (sensingSIR p) := by
  rw [funext (sensingSIR_def p)]
  exact (measurable_sensingEchoPower p).div (measurable_sensingInterference p)
/-- Measurability of `commInterfTerm`. -/
theorem measurable_commInterfTerm (p : JCASParams) :
    Measurable fun q : Vec3 × (ℝ × ℝ) × CommInterferer ↦ commInterfTerm p q.1 q.2.1 q.2.2 := by
  rw [show (fun q : Vec3 × (ℝ × ℝ) × CommInterferer ↦ commInterfTerm p q.1 q.2.1 q.2.2) =
      fun q ↦ misalignedGainAt p q.2.1 q.2.2.1 q.1 *
        selectFading (stateOfMark p.α p.b q.2.2.1 q.2.2.2.1) q.2.2.2.2 *
        pathLoss p (stateOfMark p.α p.b q.2.2.1 q.2.2.2.1) q.2.2.1 from
      funext fun q ↦ commInterfTerm_def p q.1 q.2.1 q.2.2]
  have hξ : Measurable fun q : Vec3 × (ℝ × ℝ) × CommInterferer ↦ q.2.2 := measurable_snd.snd
  exact measurable_term_core p measurable_fst measurable_snd.fst hξ.fst hξ.snd.fst hξ.snd.snd
/-- Measurability of `commInterference`. -/
theorem measurable_commInterference (p : JCASParams) : Measurable (commInterference p) := by
  rw [funext (commInterference_def p)]
  have htail : Measurable fun ω : JCASOutcome p.N ↦ ω.2.2.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  change Measurable fun ω : JCASOutcome p.N ↦
    misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1 *
      selectFading (stateOfMark p.α p.b (ω.2.2.2.2.2.2.2 i).1 (ω.2.2.2.2.2.2.2 i).2.1)
        (ω.2.2.2.2.2.2.2 i).2.2 *
      pathLoss p (stateOfMark p.α p.b (ω.2.2.2.2.2.2.2 i).1 (ω.2.2.2.2.2.2.2 i).2.1)
        (ω.2.2.2.2.2.2.2 i).1
  have hi := (measurable_pi_apply i).comp htail
  exact measurable_term_core p measurable_fst measurable_snd.fst hi.fst hi.snd.fst hi.snd.snd
/-- Measurability of `commSignalPower`. -/
theorem measurable_commSignalPower (p : JCASParams) : Measurable (commSignalPower p) := by
  rw [funext (commSignalPower_def p)]
  exact measurable_term_core p measurable_fst measurable_snd.fst measurable_fst
    measurable_snd.snd.fst measurable_snd.snd.snd.snd.fst
/-- Measurability of `commSIR`. -/
theorem measurable_commSIR (p : JCASParams) : Measurable (commSIR p) := by
  rw [funext (commSIR_def p)]
  exact (measurable_commSignalPower p).div (measurable_commInterference p)

/-! ### Section 4: Joint Probability Space, Misalignment Density, Support, and MGF -/

/-- Strict positivity of elevation misalignment standard deviation `σ_θ > 0`. -/
theorem misalignmentSigmaθ_pos (p : JCASParams) : 0 < misalignmentSigmaθ p := by
  rw [misalignmentSigmaθ_def]; exact mul_pos p.hc p.hθ3
/-- Strict positivity of azimuth misalignment standard deviation `σ_φ > 0`. -/
theorem misalignmentSigmaφ_pos (p : JCASParams) : 0 < misalignmentSigmaφ p := by
  rw [misalignmentSigmaφ_def]; exact mul_pos p.hc p.hφ3
/-- Positivity `1 ≤ m_t` of the Nakagami shape parameter `m_t`. -/
theorem one_le_nakagamiShape (p : JCASParams) (t : LinkState) : 1 ≤ nakagamiShape p t := by
  cases t <;> [exact p.hmL; exact p.hmN]
/-- Strict positivity `0 < (m_t : ℝ)` of the real-cast Nakagami shape parameter. -/
theorem nakagamiShape_pos (p : JCASParams) (t : LinkState) : 0 < (nakagamiShape p t : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_nakagamiShape p t))
/-- `misalignmentMeasure p` is a probability measure. -/
instance isProbabilityMeasure_misalignmentMeasure (p : JCASParams) :
    IsProbabilityMeasure (misalignmentMeasure p) := by
  rw [misalignmentMeasure_def, Measure.isProbabilityMeasure_map_iff (by fun_prop)]; infer_instance
/-- `unitIntervalMeasure` is a probability measure. -/
instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
/-- `rcsMeasure p` is a probability measure. -/
instance isProbabilityMeasure_rcsMeasure (p : JCASParams) :
    IsProbabilityMeasure (rcsMeasure p) := by
  rw [rcsMeasure_def]; exact isProbabilityMeasure_expMeasure (inv_pos.mpr p.hσ)
/-- `fadingMeasure p t` is a probability measure. -/
instance isProbabilityMeasure_fadingMeasure (p : JCASParams) (t : LinkState) :
    IsProbabilityMeasure (fadingMeasure p t) := by
  rw [fadingMeasure_def]
  exact isProbabilityMeasure_gammaMeasure (nakagamiShape_pos p t) (nakagamiShape_pos p t)
/-- `fadingPairMeasure p` is a probability measure. -/
instance isProbabilityMeasure_fadingPairMeasure (p : JCASParams) :
    IsProbabilityMeasure (fadingPairMeasure p) := by rw [fadingPairMeasure_def]; infer_instance
/-- `sensingInterfererMeasure p` is a probability measure. -/
instance isProbabilityMeasure_sensingInterfererMeasure (p : JCASParams) :
    IsProbabilityMeasure (sensingInterfererMeasure p) := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  rw [sensingInterfererMeasure_def]; infer_instance
/-- `commInterfererMeasure p` is a probability measure. -/
instance isProbabilityMeasure_commInterfererMeasure (p : JCASParams) :
    IsProbabilityMeasure (commInterfererMeasure p) := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  rw [commInterfererMeasure_def]; infer_instance
/-- The joint JCAS measure `jcasMeasure p` is a probability measure. -/
instance isProbabilityMeasure_jcasMeasure (p : JCASParams) :
    IsProbabilityMeasure (jcasMeasure p) := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h; rw [jcasMeasure_def]; infer_instance
/-- `misalignmentMeasure p` has Lebesgue density `misalignmentPDF p`. -/
theorem misalignmentMeasure_eq_withDensity (p : JCASParams) :
    misalignmentMeasure p = volume.withDensity fun ε ↦ ENNReal.ofReal (misalignmentPDF p ε) := by
  have hσθ := misalignmentSigmaθ_pos p; have hσφ := misalignmentSigmaφ_pos p
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun z ↦ (misalignmentSigmaθ p * z.1, misalignmentSigmaφ p * z.2)
      invFun := fun ε ↦ (ε.1 / misalignmentSigmaθ p, ε.2 / misalignmentSigmaφ p)
      left_inv := fun z ↦ by
        ext <;> simp [mul_div_cancel_left₀ _ hσθ.ne', mul_div_cancel_left₀ _ hσφ.ne']
      right_inv := fun ε ↦ by
        ext <;> simp [mul_div_cancel₀ _ hσθ.ne', mul_div_cancel₀ _ hσφ.ne']
      measurable_toFun := (measurable_fst.const_mul _).prodMk (measurable_snd.const_mul _)
      measurable_invFun := (measurable_fst.div_const _).prodMk (measurable_snd.div_const _) }
  have hvol : (volume : Measure (ℝ × ℝ)).map e =
      ENNReal.ofReal (misalignmentSigmaθ p * misalignmentSigmaφ p)⁻¹ •
        (volume : Measure (ℝ × ℝ)) := by
    rw [show (e : ℝ × ℝ → ℝ × ℝ) = Prod.map (misalignmentSigmaθ p * ·) (misalignmentSigmaφ p * ·)
        from rfl, Measure.volume_eq_prod, ← Measure.map_prod_map (volume : Measure ℝ)
        (volume : Measure ℝ) (measurable_const_mul _) (measurable_const_mul _),
      Real.map_volume_mul_left hσθ.ne', Real.map_volume_mul_left hσφ.ne',
      abs_of_pos (inv_pos.mpr hσθ), abs_of_pos (inv_pos.mpr hσφ), Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσθ.le), mul_inv]
  rw [misalignmentMeasure_def, bivariateStdGaussian_eq_withDensity p.hρ]
  change ((volume : Measure (ℝ × ℝ)).withDensity
    (fun z ↦ ENNReal.ofReal (bivariateStdGaussianPDF z.1 z.2 p.ρ))).map e = _
  rw [e.map_withDensity, hvol, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext ε; rw [misalignmentPDF_def, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hσθ hσφ).le)]; rfl
/-- Almost every fading gain under `fadingMeasure p t` is strictly positive. -/
theorem ae_pos_fadingMeasure (p : JCASParams) (t : LinkState) : ∀ᵐ x ∂fadingMeasure p t, 0 < x := by
  rw [fadingMeasure_def]; exact TauCeti.Probability.ae_pos_gammaMeasure _ _
/-- Almost every RCS sample under `rcsMeasure p` is strictly positive. -/
theorem ae_pos_rcsMeasure (p : JCASParams) : ∀ᵐ σ ∂rcsMeasure p, 0 < σ := by
  rw [rcsMeasure_def]; exact TauCeti.Probability.ae_pos_expMeasure _
/-- Almost every link mark under `unitIntervalMeasure` lies in `[0, 1]`. -/
theorem ae_mem_unitIntervalMeasure : ∀ᵐ u ∂unitIntervalMeasure, u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
private lemma ae_pos_fadingPairMeasure (p : JCASParams) :
    ∀ᵐ hP ∂fadingPairMeasure p, 0 < hP.1 ∧ 0 < hP.2 := by
  rw [fadingPairMeasure_def]; exact (Measure.quasiMeasurePreserving_fst.ae
    (ae_pos_fadingMeasure p .LoS)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_fadingMeasure p .NLoS))
private lemma ae_pos_sensingClutterTerm (p : JCASParams) :
    ∀ᵐ ξ ∂sensingInterfererMeasure p, ∀ (w₀ : Vec3) (ε : ℝ × ℝ),
      0 < sensingClutterTerm p w₀ ε ξ := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h; rw [sensingInterfererMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_corridorSet p.L p.R p.h),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_pos_fadingPairMeasure p))),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_rcsMeasure p)))] with
    ξ hξw ⟨hξL, hξN⟩ hξσ w₀ ε
  rw [sensingClutterTerm_def]; dsimp only
  have hf : 0 < selectFading (stateOfMark p.α p.b ξ.1 ξ.2.1) ξ.2.2.1 := by
    cases stateOfMark p.α p.b ξ.1 ξ.2.1 <;> simp [hξL, hξN]
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos (misalignedGainAt_pos p ε ξ.1 w₀)) hf) hξσ)
    (sq_pos_of_pos (pathLoss_pos p (stateOfMark p.α p.b ξ.1 ξ.2.1) hξw))
private lemma ae_pos_commInterfTerm (p : JCASParams) :
    ∀ᵐ ξ ∂commInterfererMeasure p, ∀ (w₀ : Vec3) (ε : ℝ × ℝ), 0 < commInterfTerm p w₀ ε ξ := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h; rw [commInterfererMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_corridorSet p.L p.R p.h),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (ae_pos_fadingPairMeasure p))] with ξ hξw ⟨hξL, hξN⟩ w₀ ε
  rw [commInterfTerm_def]; dsimp only
  have hf : 0 < selectFading (stateOfMark p.α p.b ξ.1 ξ.2.1) ξ.2.2 := by
    cases stateOfMark p.α p.b ξ.1 ξ.2.1 <;> simp [hξL, hξN]
  exact mul_pos (mul_pos (misalignedGainAt_pos p ε ξ.1 w₀) hf)
    (pathLoss_pos p (stateOfMark p.α p.b ξ.1 ξ.2.1) hξw)
private lemma ae_jcas_tail {p : JCASParams}
    {P : (Fin (p.N - 1) → SensingInterferer) × (Fin (p.N - 1) → CommInterferer) → Prop}
    (h : ∀ᵐ t ∂(Measure.pi fun _ : Fin (p.N - 1) ↦ sensingInterfererMeasure p).prod
      (Measure.pi fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p), P t) :
    ∀ᵐ ω ∂jcasMeasure p, P ω.2.2.2.2.2.2 := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h; rw [jcasMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h)))))
/-- Almost every JCAS outcome has strictly positive sensing clutter interference `I_s > 0`. -/
theorem ae_pos_sensingInterference (p : JCASParams) :
    ∀ᵐ ω ∂jcasMeasure p, 0 < sensingInterference p ω := by
  have hπ : ∀ᵐ Φ ∂Measure.pi fun _ : Fin (p.N - 1) ↦ sensingInterfererMeasure p,
      ∀ i w₀ ε, 0 < sensingClutterTerm p w₀ ε (Φ i) := ae_all_iff.mpr fun i ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (p.N - 1) ↦ sensingInterfererMeasure p) i).ae
      (ae_pos_sensingClutterTerm p)
  filter_upwards [ae_jcas_tail (Measure.quasiMeasurePreserving_fst.ae hπ)] with ω hωi
  rw [sensingInterference_def]
  exact Finset.sum_pos (fun i _ ↦ hωi i ω.1 ω.2.1) ⟨⟨0, by have := p.hN; omega⟩, Finset.mem_univ _⟩
/-- Almost every JCAS outcome has strictly positive communication interference `I_c > 0`. -/
theorem ae_pos_commInterference (p : JCASParams) :
    ∀ᵐ ω ∂jcasMeasure p, 0 < commInterference p ω := by
  have hπ : ∀ᵐ Φ ∂Measure.pi fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p,
      ∀ i w₀ ε, 0 < commInterfTerm p w₀ ε (Φ i) := ae_all_iff.mpr fun i ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p) i).ae
      (ae_pos_commInterfTerm p)
  filter_upwards [ae_jcas_tail (Measure.quasiMeasurePreserving_snd.ae hπ)] with ω hωi
  rw [commInterference_def]
  exact Finset.sum_pos (fun i _ ↦ hωi i ω.1 ω.2.1) ⟨⟨0, by have := p.hN; omega⟩, Finset.mem_univ _⟩
/-- Moment generating function identity for `fadingMeasure p t = Gamma(m_t, m_t)` for `s < m_t`. -/
theorem mgf_fadingMeasure (p : JCASParams) (t : LinkState) {s : ℝ}
    (hs : s < (nakagamiShape p t : ℝ)) : mgf id (fadingMeasure p t) s =
      (1 - s / (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) := by
  rw [fadingMeasure_def]
  exact TauCeti.Probability.mgf_id_gammaMeasure (nakagamiShape_pos p t) (nakagamiShape_pos p t) hs
/-- Laplace transform / MGF identity for `fadingMeasure p t` at nonpositive `s ≤ 0`. -/
theorem mgf_fadingMeasure_nonpos (p : JCASParams) (t : LinkState) {s : ℝ} (hs : s ≤ 0) :
    mgf id (fadingMeasure p t) s =
      (1 + (-s) / (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) := by
  rw [mgf_fadingMeasure p t (lt_of_le_of_lt hs (nakagamiShape_pos p t))]; ring_nf
/-- Expectation identity for `fadingMeasure p t` via `gammaPDFReal`. -/
theorem integral_fadingMeasure (p : JCASParams) (t : LinkState) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) : ∫ x, g x ∂fadingMeasure p t =
      ∫ x, gammaPDFReal (nakagamiShape p t : ℝ) (nakagamiShape p t : ℝ) x • g x := by
  rw [fadingMeasure_def]
  exact TauCeti.Probability.integral_gammaMeasure_eq (nakagamiShape_pos p t)
    (nakagamiShape_pos p t) g

end
end
end Papers.arxiv_2610_01368
