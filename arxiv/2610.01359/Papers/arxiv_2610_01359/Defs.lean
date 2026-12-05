module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Athanasios G. Kanatas, Harpreet S. Dhillon, "Joint Communication and Sensing in Aerial
   Corridors: A Novel Stochastic Geometry Framework", arXiv:2610.01359 (v1),
   https://arxiv.org/abs/2610.01359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Definitions and Basic API for JCAS in 3D Aerial Corridors

Foundational definitions and API lemmas for Armeniakos, Bithas, Kanatas, and Dhillon
(arXiv:2610.01359v1), verified under standard Lean axioms.

## Source correspondence

* Sec. II.A (`main_v2.tex:163`, `fig:Fig2`): `corridorCylinder`, `corridorVolume`,
  `corridorUniformMeasure`.
* Sec. II.B (`main_v2.tex:180-187`, `eq6`): `antennaGainVertDB`, `antennaGainHorizDB`,
  `antennaGain3dDB`, `antennaGain3GPP`, `gMaxLinear`.
* Sec. II.C–D (`main_v2.tex:191-210`): `pathLoss`, `radarScale`, `rcsPDF`, `sensingEchoPower*`,
  `sensingClutterNorm*`, `sensingClutterPower*`, `sensingSIR*`, `commDesiredPower*`,
  `commInterference*`, `commSIR*`, `JCASChannel`, `jcasChannelType`, `jcasChannelFamily`.
* Sec. III Def. 1, Lemma 1 & App. A (`main_v2.tex:215, 221-225, 347-356`): `jcasCoverageProb`,
  `sphToCart`, `sphRadius`, `sphPolar`, `sphAzimuth`, `cylinderMaxRadiusRaw`, `cylinderMaxRadius`,
  `corridorSphericalPDF`.

## Formalization Notes

* `eq6` (`main_v2.tex:184`) omits `, SLA` inside `\min\{...\}`; the 3GPP TR 38.900 formula
  `gMaxDB - min (-(G_V + G_H)) sla` is formalized in `antennaGain3dDB`.
* Sec. II.D.2 (`main_v2.tex:203`) includes `radarScale` in `P_echo` and `I_s`, whereas later
  sections use `sensingClutterNorm`; `sensingSIR_eq_div_norm` proves their equivalence.
* `r_max(θ, φ)` (`main_v2.tex:225`) has zero denominators on a null set of angles;
  `cylinderMaxRadius` guards those angles while matching `cylinderMaxRadiusRaw` elsewhere.
-/

public section

namespace Papers.arxiv_2610_01359

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. 3D Corridor Cylinder & Uniform Measure -/

/-- Finite 3D aerial corridor cylinder `C(L, R)` centered at the origin with axial extent
`[-L / 2, L / 2]` along coordinate `0` and cross-sectional disk of radius `R` in `(1, 2)`. -/
def corridorCylinder (L R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w 0 ∈ Set.Icc (-L / 2) (L / 2) ∧ w 1 ^ 2 + w 2 ^ 2 ≤ R ^ 2}

theorem corridorCylinder_def (L R : ℝ) : corridorCylinder L R =
    {w | w 0 ∈ Set.Icc (-L / 2) (L / 2) ∧ w 1 ^ 2 + w 2 ^ 2 ≤ R ^ 2} := by
  simp only [corridorCylinder]

@[simp]
theorem mem_corridorCylinder_iff (L R : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ corridorCylinder L R ↔ w 0 ∈ Set.Icc (-L / 2) (L / 2) ∧ w 1 ^ 2 + w 2 ^ 2 ≤ R ^ 2 := by
  simp only [corridorCylinder, Set.mem_ofPred_eq]

theorem isClosed_corridorCylinder (L R : ℝ) : IsClosed (corridorCylinder L R) := by
  have hc : ∀ j : Fin 3, Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ w j :=
    fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j
  have heq : corridorCylinder L R =
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) ⁻¹' Set.Icc (-L / 2) (L / 2) ∩
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1 ^ 2 + w 2 ^ 2) ⁻¹' Set.Iic (R ^ 2) := by
    ext w; simp [corridorCylinder]
  rw [heq]
  exact (isClosed_Icc.preimage (hc 0)).inter
    (isClosed_Iic.preimage (((hc 1).pow 2).add ((hc 2).pow 2)))

theorem isCompact_corridorCylinder (L R : ℝ) : IsCompact (corridorCylinder L R) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt ((L / 2) ^ 2 + R ^ 2)))
    (isClosed_corridorCylinder L R) fun w hw ↦ ?_
  rw [mem_corridorCylinder_iff] at hw
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [hw.1.1, hw.1.2, hw.2])

theorem measurableSet_corridorCylinder (L R : ℝ) : MeasurableSet (corridorCylinder L R) :=
  (isClosed_corridorCylinder L R).measurableSet

/-- Volume `V = π R² L` of a 3D cylinder of length `L` and radius `R`. -/
def corridorVolume (L R : ℝ) : ℝ := Real.pi * R ^ 2 * L

theorem corridorVolume_def (L R : ℝ) : corridorVolume L R = Real.pi * R ^ 2 * L := by
  simp only [corridorVolume]

theorem corridorVolume_pos {L R : ℝ} (hL : 0 < L) (hR : 0 < R) : 0 < corridorVolume L R := by
  rw [corridorVolume_def]; exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hR)) hL

/-- Uniform spatial distribution on `corridorCylinder L R`. -/
def corridorUniformMeasure (L R : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ProbabilityTheory.cond volume (corridorCylinder L R)

theorem corridorUniformMeasure_def (L R : ℝ) :
    corridorUniformMeasure L R = ProbabilityTheory.cond volume (corridorCylinder L R) := by
  simp only [corridorUniformMeasure]

instance instIsZeroOrProbabilityMeasureCorridorUniformMeasure (L R : ℝ) :
    IsZeroOrProbabilityMeasure (corridorUniformMeasure L R) := by
  rw [corridorUniformMeasure_def]; infer_instance

/-! ### 2. Spherical Coordinates & Cylindrical Radial Bound -/

/-- Spherical-to-Cartesian map `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphToCart (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

theorem sphToCart_def (r θ φ : ℝ) : sphToCart r θ φ =
    WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] := by
  simp only [sphToCart]

@[simp] theorem sphToCart_zero (r θ φ : ℝ) :
    sphToCart r θ φ 0 = r * Real.sin θ * Real.cos φ := by simp [sphToCart]

@[simp] theorem sphToCart_one (r θ φ : ℝ) :
    sphToCart r θ φ 1 = r * Real.sin θ * Real.sin φ := by simp [sphToCart]

@[simp] theorem sphToCart_two (r θ φ : ℝ) :
    sphToCart r θ φ 2 = r * Real.cos θ := by simp [sphToCart]

theorem norm_sphToCart_abs (r θ φ : ℝ) : ‖sphToCart r θ φ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [sphToCart_zero, sphToCart_one, sphToCart_two, Real.norm_eq_abs, sq_abs]
  have hid : (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
      (r * Real.cos θ) ^ 2 = r ^ 2 := by
    calc (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
          (r * Real.cos θ) ^ 2
        = r ^ 2 * (Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2) := by
          ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]
  rw [hid, Real.sqrt_sq_eq_abs]

theorem norm_sphToCart {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) : ‖sphToCart r θ φ‖ = r :=
  (norm_sphToCart_abs r θ φ).trans (abs_of_nonneg hr)

theorem continuous_sphToCart : Continuous (fun p : ℝ × ℝ × ℝ ↦ sphToCart p.1 p.2.1 p.2.2) := by
  have hvec : Continuous (fun p : ℝ × ℝ × ℝ ↦ ![p.1 * Real.sin p.2.1 * Real.cos p.2.2,
      p.1 * Real.sin p.2.1 * Real.sin p.2.2, p.1 * Real.cos p.2.1]) := by
    refine continuous_pi fun j ↦ ?_; fin_cases j <;> dsimp <;> fun_prop
  have hcomp : (fun p : ℝ × ℝ × ℝ ↦ sphToCart p.1 p.2.1 p.2.2) =
      WithLp.toLp 2 ∘ (fun p : ℝ × ℝ × ℝ ↦ ![p.1 * Real.sin p.2.1 * Real.cos p.2.2,
        p.1 * Real.sin p.2.1 * Real.sin p.2.2, p.1 * Real.cos p.2.1]) := by
    ext p j; fin_cases j <;> simp
  rw [hcomp]; exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hvec

theorem measurable_sphToCart : Measurable (fun p : ℝ × ℝ × ℝ ↦ sphToCart p.1 p.2.1 p.2.2) :=
  continuous_sphToCart.measurable

/-- Radial spherical coordinate `r = ‖w‖`. -/
def sphRadius (w : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖w‖

theorem sphRadius_def (w : EuclideanSpace ℝ (Fin 3)) : sphRadius w = ‖w‖ := by
  simp only [sphRadius]

theorem measurable_sphRadius : Measurable sphRadius :=
  (continuous_norm : Continuous (norm : EuclideanSpace ℝ (Fin 3) → ℝ)).measurable

/-- Polar spherical coordinate `θ = arccos (w 2 / ‖w‖)`. -/
def sphPolar (w : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.arccos (w 2 / ‖w‖)

theorem sphPolar_def (w : EuclideanSpace ℝ (Fin 3)) : sphPolar w = Real.arccos (w 2 / ‖w‖) := by
  simp only [sphPolar]

theorem measurable_sphPolar : Measurable sphPolar :=
  Real.measurable_arccos.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable.div
    (continuous_norm : Continuous (norm : EuclideanSpace ℝ (Fin 3) → ℝ)).measurable)

theorem sphPolar_mem_Icc (w : EuclideanSpace ℝ (Fin 3)) : sphPolar w ∈ Set.Icc 0 Real.pi := by
  rw [sphPolar_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Azimuthal spherical coordinate `φ = arg (w 0 + w 1 * I)`. -/
def sphAzimuth (w : EuclideanSpace ℝ (Fin 3)) : ℝ := Complex.arg ⟨w 0, w 1⟩

theorem sphAzimuth_def (w : EuclideanSpace ℝ (Fin 3)) : sphAzimuth w = Complex.arg ⟨w 0, w 1⟩ := by
  simp only [sphAzimuth]

theorem measurable_sphAzimuth : Measurable sphAzimuth := by
  have hc : ∀ j : Fin 3, Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w j) :=
    fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j
  have hcm : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ (⟨w 0, w 1⟩ : ℂ)) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ (⟨w 0, w 1⟩ : ℂ)) =
        fun w ↦ (w 0 : ℂ) + (w 1 : ℂ) * Complex.I := by
      funext w; exact Complex.ext (by simp) (by simp)
    rw [heq]
    exact (Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)
  exact Complex.measurable_arg.comp hcm.measurable

theorem sphAzimuth_mem_Ioc (w : EuclideanSpace ℝ (Fin 3)) :
    sphAzimuth w ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [sphAzimuth_def]; exact Complex.arg_mem_Ioc _

theorem sphRadius_sphToCart {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) : sphRadius (sphToCart r θ φ) = r := by
  rw [sphRadius_def, norm_sphToCart hr]

theorem sphPolar_sphToCart {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    sphPolar (sphToCart r θ φ) = θ := by
  rw [sphPolar_def, sphToCart_two, norm_sphToCart hr.le, mul_div_cancel_left₀ _ hr.ne',
    Real.arccos_cos hθ.1 hθ.2]

theorem sphAzimuth_sphToCart {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) : sphAzimuth (sphToCart r θ φ) = φ := by
  have hpos : 0 < r * Real.sin θ := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hz : (⟨sphToCart r θ φ 0, sphToCart r θ φ 1⟩ : ℂ) =
      ((r * Real.sin θ : ℝ) : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) := by
    apply Complex.ext <;> simp only [sphToCart_zero, sphToCart_one, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
      add_zero, mul_one, zero_add, mul_assoc]
  rw [sphAzimuth_def, hz]; exact Complex.arg_mul_cos_add_sin_mul_I hpos hφ

/-- Left-inverse identity for spherical coordinates on `EuclideanSpace ℝ (Fin 3)`. -/
theorem sphToCart_inverse (w : EuclideanSpace ℝ (Fin 3)) :
    sphToCart (sphRadius w) (sphPolar w) (sphAzimuth w) = w := by
  by_cases hw : w = 0
  · subst hw; ext j; fin_cases j <;> simp [sphRadius_def]
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnorm_sq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hw2_le : |w 2| ≤ ‖w‖ := by
    rw [← abs_of_nonneg hnorm_pos.le, ← sq_le_sq]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hdiv_abs : |w 2 / ‖w‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm_pos]; exact (div_le_one hnorm_pos).mpr hw2_le
  let z : ℂ := ⟨w 0, w 1⟩
  have hsin_nn : 0 ≤ ‖w‖ * Real.sin (sphPolar w) := by
    rw [sphPolar_def, Real.sin_arccos]; exact mul_nonneg hnorm_pos.le (Real.sqrt_nonneg _)
  have hsin_sq : (‖w‖ * Real.sin (sphPolar w)) ^ 2 = ‖z‖ ^ 2 := by
    rw [sphPolar_def, Real.sin_arccos, mul_pow, Real.sq_sqrt (by
      rw [sub_nonneg, ← sq_abs]; nlinarith [abs_nonneg (w 2 / ‖w‖), hdiv_abs])]
    have hz_norm_sq : ‖z‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    have hn0 : ‖w‖ ≠ 0 := hnorm_pos.ne'
    calc ‖w‖ ^ 2 * (1 - (w 2 / ‖w‖) ^ 2) = ‖w‖ ^ 2 - w 2 ^ 2 := by field_simp
      _ = ‖z‖ ^ 2 := by linarith
  have hsin_polar : ‖w‖ * Real.sin (sphPolar w) = ‖z‖ :=
    (sq_eq_sq₀ hsin_nn (norm_nonneg z)).mp hsin_sq
  ext j; fin_cases j
  · change sphToCart (sphRadius w) (sphPolar w) (sphAzimuth w) 0 = w 0
    simp only [sphToCart_zero, sphRadius_def, sphAzimuth_def]
    rw [hsin_polar]; exact Complex.norm_mul_cos_arg z
  · change sphToCart (sphRadius w) (sphPolar w) (sphAzimuth w) 1 = w 1
    simp only [sphToCart_one, sphRadius_def, sphAzimuth_def]
    rw [hsin_polar]; exact Complex.norm_mul_sin_arg z
  · change sphToCart (sphRadius w) (sphPolar w) (sphAzimuth w) 2 = w 2
    simp only [sphToCart_two, sphRadius_def, sphPolar_def]
    rw [Real.cos_arccos (abs_le.mp hdiv_abs).1 (abs_le.mp hdiv_abs).2,
      mul_div_cancel₀ _ hnorm_pos.ne']

theorem sphPolar_mem_Ioo {w : EuclideanSpace ℝ (Fin 3)} (h : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    sphPolar w ∈ Set.Ioo 0 Real.pi := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw ↦ by
    rcases h with h0 | h0 <;> simp [hw] at h0
  have hnorm_sq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hxy_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    rcases h with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hw2_lt : |w 2| < ‖w‖ := by rw [← abs_of_nonneg hnorm_pos.le, ← sq_lt_sq]; linarith
  rw [sphPolar_def]
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hnorm_pos).mpr (lt_of_le_of_lt (le_abs_self _) hw2_lt)),
    Real.arccos_lt_pi.mpr ((lt_div_iff₀ hnorm_pos).mpr (by linarith [(abs_lt.mp hw2_lt).1]))⟩

theorem sphAzimuth_mem_Ioo {w : EuclideanSpace ℝ (Fin 3)} (h : w 1 ≠ 0 ∨ 0 < w 0) :
    sphAzimuth w ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [sphAzimuth_def]
  refine ⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr ?_⟩
  rcases h with h1 | h0
  · exact Or.inr h1
  · exact Or.inl h0.le

/-- Raw radial boundary formula `min ((L / 2) / |sin θ cos φ|) (R / √(1 - sin² θ cos² φ))`. -/
def cylinderMaxRadiusRaw (L R θ φ : ℝ) : ℝ :=
  min ((L / 2) / |Real.sin θ * Real.cos φ|) (R / Real.sqrt (1 - (Real.sin θ * Real.cos φ) ^ 2))

theorem cylinderMaxRadiusRaw_def (L R θ φ : ℝ) : cylinderMaxRadiusRaw L R θ φ =
    min ((L / 2) / |Real.sin θ * Real.cos φ|) (R / Real.sqrt (1 - (Real.sin θ * Real.cos φ) ^ 2)) :=
  by simp only [cylinderMaxRadiusRaw]

theorem cylinderMaxRadiusRaw_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (θ φ : ℝ) :
    0 ≤ cylinderMaxRadiusRaw L R θ φ := by
  rw [cylinderMaxRadiusRaw_def]
  exact le_min (div_nonneg (by linarith) (abs_nonneg _)) (div_nonneg hR (Real.sqrt_nonneg _))

theorem measurable_cylinderMaxRadiusRaw (L R : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ cylinderMaxRadiusRaw L R p.1 p.2) := by
  have hsc : Measurable (fun p : ℝ × ℝ ↦ Real.sin p.1 * Real.cos p.2) :=
    (Real.continuous_sin.comp continuous_fst).measurable.mul
      (Real.continuous_cos.comp continuous_snd).measurable
  exact (measurable_const.div (continuous_abs.measurable.comp hsc)).min
    (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (hsc.pow_const 2))))

/-- Guarded cylindrical radial upper bound `r_max(θ, φ)` returning `R` when `sin θ cos φ = 0`
and `L / 2` when `(sin θ cos φ)² ≥ 1`, agreeing with `cylinderMaxRadiusRaw` elsewhere. -/
def cylinderMaxRadius (L R θ φ : ℝ) : ℝ :=
  if Real.sin θ * Real.cos φ = 0 then R
  else if 1 ≤ (Real.sin θ * Real.cos φ) ^ 2 then L / 2
  else cylinderMaxRadiusRaw L R θ φ

theorem cylinderMaxRadius_def (L R θ φ : ℝ) : cylinderMaxRadius L R θ φ =
    if Real.sin θ * Real.cos φ = 0 then R
    else if 1 ≤ (Real.sin θ * Real.cos φ) ^ 2 then L / 2
    else cylinderMaxRadiusRaw L R θ φ := by
  simp only [cylinderMaxRadius]

theorem cylinderMaxRadius_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (θ φ : ℝ) :
    0 ≤ cylinderMaxRadius L R θ φ := by
  rw [cylinderMaxRadius_def]; split_ifs
  · exact hR
  · linarith
  · exact cylinderMaxRadiusRaw_nonneg hL hR θ φ

theorem cylinderMaxRadius_pos {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (θ φ : ℝ) :
    0 < cylinderMaxRadius L R θ φ := by
  rw [cylinderMaxRadius_def]; split_ifs with h0 h1
  · exact hR
  · linarith
  · rw [cylinderMaxRadiusRaw_def]
    exact lt_min (div_pos (by linarith) (abs_pos.mpr h0))
      (div_pos hR (Real.sqrt_pos.mpr (by linarith [not_le.mp h1])))

theorem measurable_cylinderMaxRadius (L R : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ cylinderMaxRadius L R p.1 p.2) := by
  classical
  have hsc : Measurable (fun p : ℝ × ℝ ↦ Real.sin p.1 * Real.cos p.2) :=
    (Real.continuous_sin.comp continuous_fst).measurable.mul
      (Real.continuous_cos.comp continuous_snd).measurable
  change Measurable (fun p : ℝ × ℝ ↦
    if Real.sin p.1 * Real.cos p.2 = 0 then R
    else if 1 ≤ (Real.sin p.1 * Real.cos p.2) ^ 2 then L / 2
    else cylinderMaxRadiusRaw L R p.1 p.2)
  exact Measurable.ite (measurableSet_eq_fun hsc measurable_zero) measurable_const
    (Measurable.ite (measurableSet_le measurable_const (hsc.pow_const 2)) measurable_const
      (measurable_cylinderMaxRadiusRaw L R))

theorem cylinderMaxRadius_eq_raw {L R θ φ : ℝ}
    (h0 : Real.sin θ * Real.cos φ ≠ 0) (h1 : (Real.sin θ * Real.cos φ) ^ 2 < 1) :
    cylinderMaxRadius L R θ φ = cylinderMaxRadiusRaw L R θ φ := by
  rw [cylinderMaxRadius_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1)]

theorem sphToCart_mem_corridorCylinder_iff {L R r : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (θ φ : ℝ) : sphToCart r θ φ ∈ corridorCylinder L R ↔ r ≤ cylinderMaxRadius L R θ φ := by
  rw [mem_corridorCylinder_iff, sphToCart_zero, sphToCart_one, sphToCart_two]
  let u := Real.sin θ * Real.cos φ
  have hu_abs : |u| ≤ 1 := by
    change |Real.sin θ * Real.cos φ| ≤ 1; rw [abs_mul]
    nlinarith [abs_sin_le_one θ, abs_cos_le_one φ,
      abs_nonneg (Real.sin θ), abs_nonneg (Real.cos φ)]
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u, hu_abs]
  have h1u : 0 ≤ 1 - u ^ 2 := by linarith
  have hradial : (r * Real.sin θ * Real.sin φ) ^ 2 + (r * Real.cos θ) ^ 2 =
      r ^ 2 * (1 - u ^ 2) := by
    have h1 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    have h2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    calc (r * Real.sin θ * Real.sin φ) ^ 2 + (r * Real.cos θ) ^ 2
        = r ^ 2 * (Real.sin θ ^ 2 * (1 - Real.cos φ ^ 2) + (1 - Real.sin θ ^ 2)) := by
          rw [← h1, ← h2]; ring
      _ = r ^ 2 * (1 - u ^ 2) := by simp only [u]; ring
  have hcond1 : r * Real.sin θ * Real.cos φ ∈ Set.Icc (-L / 2) (L / 2) ↔ r * |u| ≤ L / 2 := by
    rw [show r * Real.sin θ * Real.cos φ = r * u by ring, Set.mem_Icc,
      show (-L / 2 : ℝ) = -(L / 2) by ring, ← abs_le, abs_mul, abs_of_nonneg hr]
  have hcond2 : r ^ 2 * (1 - u ^ 2) ≤ R ^ 2 ↔ r * Real.sqrt (1 - u ^ 2) ≤ R := by
    have hsq : r ^ 2 * (1 - u ^ 2) = (r * Real.sqrt (1 - u ^ 2)) ^ 2 := by
      rw [mul_pow r (Real.sqrt (1 - u ^ 2)) 2, Real.sq_sqrt h1u]
    rw [hsq, sq_le_sq₀ (mul_nonneg hr (Real.sqrt_nonneg _)) hR]
  rw [hradial, hcond1, hcond2, cylinderMaxRadius_def]
  change (r * |u| ≤ L / 2 ∧ r * Real.sqrt (1 - u ^ 2) ≤ R) ↔
    r ≤ if u = 0 then R else if 1 ≤ u ^ 2 then L / 2 else cylinderMaxRadiusRaw L R θ φ
  by_cases hu0 : u = 0
  · simp [hu0, show (0 : ℝ) ≤ L / 2 by linarith]
  · by_cases hu1 : 1 ≤ u ^ 2
    · have hu_sq_eq : u ^ 2 = 1 := le_antisymm hu_sq hu1
      have hu_abs_eq : |u| = 1 := by rw [← sq_abs u] at hu_sq_eq; nlinarith [abs_nonneg u]
      simp [hu0, hu_sq_eq, hu_abs_eq, hR]
    · have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith [not_le.mp hu1])
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu1), cylinderMaxRadiusRaw_def]
      change (r * |u| ≤ L / 2 ∧ r * Real.sqrt (1 - u ^ 2) ≤ R) ↔
        r ≤ min ((L / 2) / |u|) (R / Real.sqrt (1 - u ^ 2))
      rw [le_min_iff, le_div_iff₀ (abs_pos.mpr hu0), le_div_iff₀ hsqrt_pos]

theorem cylinderMaxRadius_le {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (θ φ : ℝ) :
    cylinderMaxRadius L R θ φ ≤ Real.sqrt ((L / 2) ^ 2 + R ^ 2) := by
  have hr : 0 ≤ cylinderMaxRadius L R θ φ := cylinderMaxRadius_nonneg hL hR θ φ
  have hmem := (sphToCart_mem_corridorCylinder_iff hL hR hr θ φ).mpr le_rfl
  rw [← norm_sphToCart hr θ φ, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [mem_corridorCylinder_iff] at hmem
  exact Real.sqrt_le_sqrt (by nlinarith [hmem.1.1, hmem.1.2, hmem.2])

/-- Joint spherical PDF `f_{p_i}(r, θ, φ) = r² sin θ / V` inside the corridor cylinder. -/
def corridorSphericalPDF (L R r θ _φ : ℝ) : ℝ := r ^ 2 * Real.sin θ / corridorVolume L R

theorem corridorSphericalPDF_def (L R r θ φ : ℝ) :
    corridorSphericalPDF L R r θ φ = r ^ 2 * Real.sin θ / corridorVolume L R := by
  simp only [corridorSphericalPDF]

theorem corridorSphericalPDF_nonneg {L : ℝ} (hL : 0 ≤ L) (R r : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) : 0 ≤ corridorSphericalPDF L R r θ φ := by
  rw [corridorSphericalPDF_def, corridorVolume_def]
  exact div_nonneg (mul_nonneg (sq_nonneg r) (Real.sin_nonneg_of_mem_Icc hθ))
    (mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg R)) hL)

theorem measurable_corridorSphericalPDF (L R : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ corridorSphericalPDF L R p.1 p.2.1 p.2.2) :=
  ((measurable_fst.pow_const 2).mul
    (Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_snd))).div_const _

/-! ### 3. 3GPP 3D Antenna Pattern -/

/-- Vertical 3GPP antenna attenuation (dB): `-min (12 * ((θ - θ₀) / θ3dB) ^ 2) sla`. -/
def antennaGainVertDB (θ θ₀ θ3dB sla : ℝ) : ℝ := -min (12 * ((θ - θ₀) / θ3dB) ^ 2) sla

theorem antennaGainVertDB_def (θ θ₀ θ3dB sla : ℝ) :
    antennaGainVertDB θ θ₀ θ3dB sla = -min (12 * ((θ - θ₀) / θ3dB) ^ 2) sla := by
  simp only [antennaGainVertDB]

/-- Horizontal 3GPP antenna attenuation (dB): `-min (12 * ((φ - φ₀) / φ3dB) ^ 2) sla`. -/
def antennaGainHorizDB (φ φ₀ φ3dB sla : ℝ) : ℝ := -min (12 * ((φ - φ₀) / φ3dB) ^ 2) sla

theorem antennaGainHorizDB_def (φ φ₀ φ3dB sla : ℝ) :
    antennaGainHorizDB φ φ₀ φ3dB sla = -min (12 * ((φ - φ₀) / φ3dB) ^ 2) sla := by
  simp only [antennaGainHorizDB]

/-- Combined 3D 3GPP TR 38.900 antenna gain (dB):
`gMaxDB - min (-(antennaGainVertDB + antennaGainHorizDB)) sla`.
Note: `main_v2.tex:184` omits the `, SLA` cap inside `\min\{...\}`. -/
def antennaGain3dDB (θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla : ℝ) : ℝ :=
  gMaxDB - min (-(antennaGainVertDB θ θ₀ θ3dB sla + antennaGainHorizDB φ φ₀ φ3dB sla)) sla

theorem antennaGain3dDB_def (θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla : ℝ) :
    antennaGain3dDB θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla =
      gMaxDB - min (-(antennaGainVertDB θ θ₀ θ3dB sla + antennaGainHorizDB φ φ₀ φ3dB sla)) sla :=
  by simp only [antennaGain3dDB]

/-- Multiplicative 3GPP 3D antenna gain factor `10 ^ (G_{3gpp}^{3D} / 10)`. -/
def antennaGain3GPP (θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla : ℝ) : ℝ :=
  (10 : ℝ) ^ (antennaGain3dDB θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla / 10)

theorem antennaGain3GPP_def (θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla : ℝ) :
    antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla =
      (10 : ℝ) ^ (antennaGain3dDB θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla / 10) := by
  simp only [antennaGain3GPP]

/-- Multiplicative maximum antenna gain factor `g_max = 10 ^ (G_max / 10)`. -/
def gMaxLinear (gMaxDB : ℝ) : ℝ := (10 : ℝ) ^ (gMaxDB / 10)

theorem gMaxLinear_def (gMaxDB : ℝ) : gMaxLinear gMaxDB = (10 : ℝ) ^ (gMaxDB / 10) := by
  simp only [gMaxLinear]

theorem gMaxLinear_pos (gMaxDB : ℝ) : 0 < gMaxLinear gMaxDB := by
  rw [gMaxLinear_def]; exact Real.rpow_pos_of_pos (by norm_num) _

theorem antennaGain3GPP_pos (θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla : ℝ) :
    0 < antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla := by
  rw [antennaGain3GPP_def]; exact Real.rpow_pos_of_pos (by norm_num) _

theorem antennaGain3GPP_le_gMaxLinear (θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB : ℝ)
    {sla : ℝ} (hsla : 0 ≤ sla) :
    antennaGain3GPP θ θ₀ φ φ₀ θ3dB φ3dB gMaxDB sla ≤ gMaxLinear gMaxDB := by
  rw [antennaGain3GPP_def, gMaxLinear_def]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [antennaGain3dDB_def, antennaGainVertDB_def, antennaGainHorizDB_def]
  have hv : 0 ≤ min (12 * ((θ - θ₀) / θ3dB) ^ 2) sla := le_min (by positivity) hsla
  have hh : 0 ≤ min (12 * ((φ - φ₀) / φ3dB) ^ 2) sla := le_min (by positivity) hsla
  have hmin : 0 ≤ min (-(-min (12 * ((θ - θ₀) / θ3dB) ^ 2) sla +
      -min (12 * ((φ - φ₀) / φ3dB) ^ 2) sla)) sla := le_min (by linarith) hsla
  linarith

theorem antennaGain3GPP_self (θ₀ φ₀ θ3dB φ3dB gMaxDB : ℝ) {sla : ℝ} (hsla : 0 ≤ sla) :
    antennaGain3GPP θ₀ θ₀ φ₀ φ₀ θ3dB φ3dB gMaxDB sla = gMaxLinear gMaxDB := by
  rw [antennaGain3GPP_def, gMaxLinear_def, antennaGain3dDB_def, antennaGainVertDB_def,
    antennaGainHorizDB_def]
  simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, min_eq_left hsla, neg_zero, add_zero, sub_zero]

theorem continuous_antennaGain3GPP (θ3dB φ3dB gMaxDB sla : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      antennaGain3GPP p.1 p.2.1 p.2.2.1 p.2.2.2 θ3dB φ3dB gMaxDB sla) := by
  have hv : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ antennaGainVertDB p.1 p.2.1 θ3dB sla) := by
    change Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ -min (12 * ((p.1 - p.2.1) / θ3dB) ^ 2) sla
    fun_prop
  have hh : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      antennaGainHorizDB p.2.2.1 p.2.2.2 φ3dB sla) := by
    change Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ -min (12 * ((p.2.2.1 - p.2.2.2) / φ3dB) ^ 2) sla
    fun_prop
  have h3d : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      antennaGain3dDB p.1 p.2.1 p.2.2.1 p.2.2.2 θ3dB φ3dB gMaxDB sla) :=
    continuous_const.sub ((hv.add hh).neg.min continuous_const)
  exact continuous_const.rpow (h3d.div_const 10) (fun _ ↦ Or.inl (by norm_num))

theorem measurable_antennaGain3GPP (θ3dB φ3dB gMaxDB sla : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦
      antennaGain3GPP p.1 p.2.1 p.2.2.1 p.2.2.2 θ3dB φ3dB gMaxDB sla) :=
  (continuous_antennaGain3GPP θ3dB φ3dB gMaxDB sla).measurable

private lemma measurable_antennaGain3GPP_comp {Ω : Type*} [MeasurableSpace Ω]
    {θ θ₀ φ φ₀ : Ω → ℝ} (hθ : Measurable θ) (hθ₀ : Measurable θ₀)
    (hφ : Measurable φ) (hφ₀ : Measurable φ₀) (θ3dB φ3dB gMaxDB sla : ℝ) :
    Measurable (fun ω ↦ antennaGain3GPP (θ ω) (θ₀ ω) (φ ω) (φ₀ ω) θ3dB φ3dB gMaxDB sla) := by
  have hv : Measurable (fun ω ↦ antennaGainVertDB (θ ω) (θ₀ ω) θ3dB sla) := by
    change Measurable fun ω ↦ -min (12 * ((θ ω - θ₀ ω) / θ3dB) ^ 2) sla
    exact ((measurable_const.mul (((hθ.sub hθ₀).div_const _).pow_const 2)).min
      measurable_const).neg
  have hh : Measurable (fun ω ↦ antennaGainHorizDB (φ ω) (φ₀ ω) φ3dB sla) := by
    change Measurable fun ω ↦ -min (12 * ((φ ω - φ₀ ω) / φ3dB) ^ 2) sla
    exact ((measurable_const.mul (((hφ.sub hφ₀).div_const _).pow_const 2)).min
      measurable_const).neg
  have h3d : Measurable (fun ω ↦
      antennaGain3dDB (θ ω) (θ₀ ω) (φ ω) (φ₀ ω) θ3dB φ3dB gMaxDB sla) := by
    change Measurable fun ω ↦ gMaxDB - min (-(antennaGainVertDB (θ ω) (θ₀ ω) θ3dB sla +
      antennaGainHorizDB (φ ω) (φ₀ ω) φ3dB sla)) sla
    exact measurable_const.sub (((hv.add hh).neg).min measurable_const)
  change Measurable fun ω ↦
    (10 : ℝ) ^ (antennaGain3dDB (θ ω) (θ₀ ω) (φ ω) (φ₀ ω) θ3dB φ3dB gMaxDB sla / 10)
  exact (continuous_const.rpow (continuous_id.div_const 10)
    (fun _ ↦ Or.inl (by norm_num))).measurable.comp h3d

/-! ### 4. Path Loss, RCS PDF, Radar Scale, SIRs, and Definition 1 -/

/-- Power-law LoS path-loss function `l(r) = r ^ (-α)`. -/
def pathLoss (α r : ℝ) : ℝ := r ^ (-α)

theorem pathLoss_def (α r : ℝ) : pathLoss α r = r ^ (-α) := by simp only [pathLoss]
theorem pathLoss_nonneg (α : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ pathLoss α r := by
  rw [pathLoss_def]; exact Real.rpow_nonneg hr (-α)
theorem pathLoss_pos (α : ℝ) {r : ℝ} (hr : 0 < r) : 0 < pathLoss α r := by
  rw [pathLoss_def]; exact Real.rpow_pos_of_pos hr (-α)
theorem measurable_pathLoss (α : ℝ) : Measurable (pathLoss α) := measurable_id.pow_const (-α)

/-- Swerling I exponential RCS PDF with mean `σBar`. -/
def rcsPDF (σBar σ : ℝ) : ℝ := ProbabilityTheory.exponentialPDFReal σBar⁻¹ σ

theorem rcsPDF_def (σBar σ : ℝ) : rcsPDF σBar σ = ProbabilityTheory.exponentialPDFReal σBar⁻¹ σ :=
  by simp only [rcsPDF]
theorem rcsPDF_of_nonneg (σBar : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    rcsPDF σBar σ = σBar⁻¹ * Real.exp (-σ / σBar) := by
  rw [rcsPDF_def, exponentialPDFReal, gammaPDFReal, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  congr 2; ring
theorem rcsPDF_nonneg {σBar : ℝ} (hσBar : 0 < σBar) (σ : ℝ) : 0 ≤ rcsPDF σBar σ := by
  rw [rcsPDF_def]; exact exponentialPDFReal_nonneg (inv_pos.mpr hσBar) σ
theorem measurable_rcsPDF (σBar : ℝ) : Measurable (rcsPDF σBar) :=
  measurable_exponentialPDFReal σBar⁻¹

/-- Radar link scaling factor `p_t * λ² / (4 π)³`. -/
def radarScale (pₜ wl : ℝ) : ℝ := pₜ * wl ^ 2 / (4 * Real.pi) ^ 3

theorem radarScale_def (pₜ wl : ℝ) : radarScale pₜ wl = pₜ * wl ^ 2 / (4 * Real.pi) ^ 3 := by
  simp only [radarScale]
theorem radarScale_pos {pₜ wl : ℝ} (hp : 0 < pₜ) (hwl : 0 < wl) : 0 < radarScale pₜ wl := by
  rw [radarScale_def]
  exact div_pos (mul_pos hp (sq_pos_of_pos hwl)) (pow_pos (mul_pos (by norm_num) Real.pi_pos) 3)
theorem radarScale_nonneg {pₜ : ℝ} (hp : 0 ≤ pₜ) (wl : ℝ) : 0 ≤ radarScale pₜ wl := by
  rw [radarScale_def]
  exact div_nonneg (mul_nonneg hp (sq_nonneg wl))
    (pow_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) 3)

section Powers

variable {Ω : Type*} {N : ℕ}

/-- Sensing echo power `P_echo` conditioned on deterministic tracked location `w₀`. -/
def sensingEchoPowerGiven (pₜ wl α gMaxDB : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (ω : Ω) : ℝ :=
  radarScale pₜ wl * gMaxLinear gMaxDB ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀‖ ^ 2

theorem sensingEchoPowerGiven_def (pₜ wl α gMaxDB : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (ω : Ω) : sensingEchoPowerGiven pₜ wl α gMaxDB w₀ hS₀ σ₀ ω =
      radarScale pₜ wl * gMaxLinear gMaxDB ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀‖ ^ 2 := by
  simp only [sensingEchoPowerGiven]

/-- Sensing echo power `P_echo` with random tracked location `w₀`. -/
def sensingEchoPower (pₜ wl α gMaxDB : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (ω : Ω) : ℝ :=
  sensingEchoPowerGiven pₜ wl α gMaxDB (w₀ ω) hS₀ σ₀ ω

theorem sensingEchoPower_def (pₜ wl α gMaxDB : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (ω : Ω) : sensingEchoPower pₜ wl α gMaxDB w₀ hS₀ σ₀ ω =
      radarScale pₜ wl * gMaxLinear gMaxDB ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀ ω‖ ^ 2 := by
  simp only [sensingEchoPower, sensingEchoPowerGiven]

theorem sensingEchoPower_eq_given (pₜ wl α gMaxDB : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (ω : Ω) : sensingEchoPower pₜ wl α gMaxDB w₀ hS₀ σ₀ ω =
      sensingEchoPowerGiven pₜ wl α gMaxDB (w₀ ω) hS₀ σ₀ ω := by simp only [sensingEchoPower]

theorem sensingEchoPowerGiven_nonneg {pₜ wl α gMaxDB : ℝ} (hp : 0 ≤ pₜ)
    {w₀ : EuclideanSpace ℝ (Fin 3)} {hS₀ σ₀ : Ω → ℝ} {ω : Ω} (hh : 0 ≤ hS₀ ω) (hσ : 0 ≤ σ₀ ω) :
    0 ≤ sensingEchoPowerGiven pₜ wl α gMaxDB w₀ hS₀ σ₀ ω := by
  rw [sensingEchoPowerGiven_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (radarScale_nonneg hp wl)
    (sq_nonneg _)) hh) hσ) (sq_nonneg _)

theorem sensingEchoPower_nonneg {pₜ wl α gMaxDB : ℝ} (hp : 0 ≤ pₜ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {hS₀ σ₀ : Ω → ℝ} {ω : Ω} (hh : 0 ≤ hS₀ ω) (hσ : 0 ≤ σ₀ ω) :
    0 ≤ sensingEchoPower pₜ wl α gMaxDB w₀ hS₀ σ₀ ω := sensingEchoPowerGiven_nonneg hp hh hσ

theorem measurable_sensingEchoPowerGiven [MeasurableSpace Ω] (pₜ wl α gMaxDB : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {hS₀ σ₀ : Ω → ℝ} (hh : Measurable hS₀) (hσ : Measurable σ₀) :
    Measurable (sensingEchoPowerGiven pₜ wl α gMaxDB w₀ hS₀ σ₀) :=
  ((measurable_const.mul hh).mul hσ).mul measurable_const

theorem measurable_sensingEchoPower [MeasurableSpace Ω] (pₜ wl α gMaxDB : ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {hS₀ σ₀ : Ω → ℝ}
    (hw₀ : Measurable w₀) (hh : Measurable hS₀) (hσ : Measurable σ₀) :
    Measurable (sensingEchoPower pₜ wl α gMaxDB w₀ hS₀ σ₀) :=
  ((measurable_const.mul hh).mul hσ).mul
    (((measurable_pathLoss α).comp (measurable_sphRadius.comp hw₀)).pow_const 2)

/-- Normalized clutter interference `I_s^norm` conditioned on deterministic `w₀`. -/
def sensingClutterNormGiven (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (wS i ω)) (sphPolar w₀)
    (sphAzimuth (wS i ω)) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla ^ 2 *
    hS i ω * σ i ω * pathLoss α ‖wS i ω‖ ^ 2

theorem sensingClutterNormGiven_def (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω =
      ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (wS i ω)) (sphPolar w₀)
        (sphAzimuth (wS i ω)) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla ^ 2 *
        hS i ω * σ i ω * pathLoss α ‖wS i ω‖ ^ 2 := by simp only [sensingClutterNormGiven]

/-- Normalized clutter interference `I_s^norm` with random tracked location `w₀`. -/
def sensingClutterNorm (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) wS hS σ ω

theorem sensingClutterNorm_def (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω =
      ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (wS i ω)) (sphPolar (w₀ ω))
        (sphAzimuth (wS i ω)) (sphAzimuth (w₀ ω)) θ3dB φ3dB gMaxDB sla ^ 2 *
        hS i ω * σ i ω * pathLoss α ‖wS i ω‖ ^ 2 := by
  simp only [sensingClutterNorm, sensingClutterNormGiven]

theorem sensingClutterNorm_eq_given (α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω =
      sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) wS hS σ ω := by
  simp only [sensingClutterNorm]

theorem sensingClutterNormGiven_nonneg {α θ3dB φ3dB gMaxDB sla : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin 3)} {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} {ω : Ω} (hh : ∀ i, 0 ≤ hS i ω) (hσ : ∀ i, 0 ≤ σ i ω) :
    0 ≤ sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  rw [sensingClutterNormGiven_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hh i)) (hσ i)) (sq_nonneg _)

theorem sensingClutterNorm_nonneg {α θ3dB φ3dB gMaxDB sla : ℝ}
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} {ω : Ω} (hh : ∀ i, 0 ≤ hS i ω) (hσ : ∀ i, 0 ≤ σ i ω) :
    0 ≤ sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω :=
  sensingClutterNormGiven_nonneg hh hσ

theorem measurable_sensingClutterNormGiven [MeasurableSpace Ω] (α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} (hwS : ∀ i, Measurable (wS i))
    (hh : ∀ i, Measurable (hS i)) (hσ : ∀ i, Measurable (σ i)) :
    Measurable (sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hg := (measurable_antennaGain3GPP_comp (measurable_sphPolar.comp (hwS i))
    (measurable_const : Measurable fun _ : Ω ↦ sphPolar w₀) (measurable_sphAzimuth.comp (hwS i))
    (measurable_const : Measurable fun _ : Ω ↦ sphAzimuth w₀) θ3dB φ3dB gMaxDB sla).pow_const 2
  exact ((hg.mul (hh i)).mul (hσ i)).mul
    (((measurable_pathLoss α).comp (measurable_sphRadius.comp (hwS i))).pow_const 2)

theorem measurable_sensingClutterNorm [MeasurableSpace Ω] (α θ3dB φ3dB gMaxDB sla : ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} (hw₀ : Measurable w₀) (hwS : ∀ i, Measurable (wS i))
    (hh : ∀ i, Measurable (hS i)) (hσ : ∀ i, Measurable (σ i)) :
    Measurable (sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ) := by
  change Measurable fun ω ↦ ∑ i : Fin (N - 1),
    antennaGain3GPP (sphPolar (wS i ω)) (sphPolar (w₀ ω)) (sphAzimuth (wS i ω))
      (sphAzimuth (w₀ ω)) θ3dB φ3dB gMaxDB sla ^ 2 *
      hS i ω * σ i ω * pathLoss α ‖wS i ω‖ ^ 2
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hg := (measurable_antennaGain3GPP_comp (measurable_sphPolar.comp (hwS i))
    (measurable_sphPolar.comp hw₀) (measurable_sphAzimuth.comp (hwS i))
    (measurable_sphAzimuth.comp hw₀) θ3dB φ3dB gMaxDB sla).pow_const 2
  exact ((hg.mul (hh i)).mul (hσ i)).mul
    (((measurable_pathLoss α).comp (measurable_sphRadius.comp (hwS i))).pow_const 2)

/-- Aggregate clutter interference power `I_s = radarScale pₜ wl * I_s^norm` given `w₀`. -/
def sensingClutterPowerGiven (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  radarScale pₜ wl * sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω

theorem sensingClutterPowerGiven_def (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω =
      radarScale pₜ wl * sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  simp only [sensingClutterPowerGiven]

/-- Aggregate clutter interference power `I_s = radarScale pₜ wl * I_s^norm` with random `w₀`. -/
def sensingClutterPower (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla (w₀ ω) wS hS σ ω

theorem sensingClutterPower_def (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingClutterPower pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω =
      radarScale pₜ wl * sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  simp only [sensingClutterPower, sensingClutterPowerGiven, sensingClutterNorm]

theorem sensingClutterPower_eq_given (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingClutterPower pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω =
      sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla (w₀ ω) wS hS σ ω := by
  simp only [sensingClutterPower]

theorem sensingClutterPowerGiven_nonneg {pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ} (hp : 0 ≤ pₜ)
    {w₀ : EuclideanSpace ℝ (Fin 3)} {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} {ω : Ω} (hh : ∀ i, 0 ≤ hS i ω) (hσ : ∀ i, 0 ≤ σ i ω) :
    0 ≤ sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  rw [sensingClutterPowerGiven_def]
  exact mul_nonneg (radarScale_nonneg hp wl) (sensingClutterNormGiven_nonneg hh hσ)

theorem sensingClutterPower_nonneg {pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ} (hp : 0 ≤ pₜ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} {ω : Ω} (hh : ∀ i, 0 ≤ hS i ω) (hσ : ∀ i, 0 ≤ σ i ω) :
    0 ≤ sensingClutterPower pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω :=
  sensingClutterPowerGiven_nonneg hp hh hσ

theorem measurable_sensingClutterPowerGiven [MeasurableSpace Ω] (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} (hwS : ∀ i, Measurable (wS i))
    (hh : ∀ i, Measurable (hS i)) (hσ : ∀ i, Measurable (σ i)) :
    Measurable (sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ) :=
  measurable_const.mul (measurable_sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ hwS hh hσ)

theorem measurable_sensingClutterPower [MeasurableSpace Ω] (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS σ : Fin (N - 1) → Ω → ℝ} (hw₀ : Measurable w₀) (hwS : ∀ i, Measurable (wS i))
    (hh : ∀ i, Measurable (hS i)) (hσ : ∀ i, Measurable (σ i)) :
    Measurable (sensingClutterPower pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ) :=
  measurable_const.mul (measurable_sensingClutterNorm α θ3dB φ3dB gMaxDB sla hw₀ hwS hh hσ)

/-- Sensing SIR `SIR_s = P_echo / I_s` conditioned on deterministic `w₀`. -/
def sensingSIRGiven (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  sensingEchoPowerGiven pₜ wl α gMaxDB w₀ hS₀ σ₀ ω /
    sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω

theorem sensingSIRGiven_def (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω =
      sensingEchoPowerGiven pₜ wl α gMaxDB w₀ hS₀ σ₀ ω /
        sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  simp only [sensingSIRGiven]

/-- Sensing SIR `SIR_s = P_echo / I_s` with random tracked location `w₀`. -/
def sensingSIR (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla (w₀ ω) hS₀ σ₀ wS hS σ ω

theorem sensingSIR_def (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω =
      sensingEchoPower pₜ wl α gMaxDB w₀ hS₀ σ₀ ω /
        sensingClutterPower pₜ wl α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  simp only [sensingSIR, sensingSIRGiven, sensingEchoPower, sensingClutterPower]

theorem sensingSIR_eq_given (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hS₀ σ₀ : Ω → ℝ) (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω =
      sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla (w₀ ω) hS₀ σ₀ wS hS σ ω := by
  simp only [sensingSIR]

theorem sensingSIRGiven_nonneg {pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ} (hp : 0 ≤ pₜ)
    {w₀ : EuclideanSpace ℝ (Fin 3)} {hS₀ σ₀ : Ω → ℝ}
    {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS σ : Fin (N - 1) → Ω → ℝ} {ω : Ω}
    (hh₀ : 0 ≤ hS₀ ω) (hσ₀ : 0 ≤ σ₀ ω) (hh : ∀ i, 0 ≤ hS i ω) (hσ : ∀ i, 0 ≤ σ i ω) :
    0 ≤ sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω := by
  rw [sensingSIRGiven_def]
  exact div_nonneg (sensingEchoPowerGiven_nonneg hp hh₀ hσ₀)
    (sensingClutterPowerGiven_nonneg hp hh hσ)

theorem sensingSIR_nonneg {pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ} (hp : 0 ≤ pₜ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {hS₀ σ₀ : Ω → ℝ}
    {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS σ : Fin (N - 1) → Ω → ℝ} {ω : Ω}
    (hh₀ : 0 ≤ hS₀ ω) (hσ₀ : 0 ≤ σ₀ ω) (hh : ∀ i, 0 ≤ hS i ω) (hσ : ∀ i, 0 ≤ σ i ω) :
    0 ≤ sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω :=
  sensingSIRGiven_nonneg hp hh₀ hσ₀ hh hσ

theorem sensingSIRGiven_eq_div_norm {pₜ wl : ℝ} (hr : 0 < radarScale pₜ wl)
    (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3)) (hS₀ σ₀ : Ω → ℝ)
    (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω =
      gMaxLinear gMaxDB ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀‖ ^ 2 /
        sensingClutterNormGiven α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω := by
  rw [sensingSIRGiven_def, sensingEchoPowerGiven_def, sensingClutterPowerGiven_def]
  have hmul : radarScale pₜ wl * gMaxLinear gMaxDB ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀‖ ^ 2 =
      radarScale pₜ wl * (gMaxLinear gMaxDB ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀‖ ^ 2) := by ring
  rw [hmul, mul_div_mul_left _ _ hr.ne']

theorem sensingSIR_eq_div_norm {pₜ wl : ℝ} (hr : 0 < radarScale pₜ wl)
    (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (hS₀ σ₀ : Ω → ℝ)
    (wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hS σ : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ ω =
      gMaxLinear gMaxDB ^ 2 * hS₀ ω * σ₀ ω * pathLoss α ‖w₀ ω‖ ^ 2 /
        sensingClutterNorm α θ3dB φ3dB gMaxDB sla w₀ wS hS σ ω :=
  sensingSIRGiven_eq_div_norm hr α θ3dB φ3dB gMaxDB sla (w₀ ω) hS₀ σ₀ wS hS σ ω

theorem measurable_sensingSIRGiven [MeasurableSpace Ω] (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {hS₀ σ₀ : Ω → ℝ}
    {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS σ : Fin (N - 1) → Ω → ℝ}
    (hh₀ : Measurable hS₀) (hσ₀ : Measurable σ₀)
    (hwS : ∀ i, Measurable (wS i)) (hh : ∀ i, Measurable (hS i)) (hσ : ∀ i, Measurable (σ i)) :
    Measurable (sensingSIRGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) :=
  (measurable_sensingEchoPowerGiven pₜ wl α gMaxDB w₀ hh₀ hσ₀).div
    (measurable_sensingClutterPowerGiven pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hwS hh hσ)

theorem measurable_sensingSIR [MeasurableSpace Ω] (pₜ wl α θ3dB φ3dB gMaxDB sla : ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {hS₀ σ₀ : Ω → ℝ}
    {wS : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hS σ : Fin (N - 1) → Ω → ℝ}
    (hw₀ : Measurable w₀) (hh₀ : Measurable hS₀) (hσ₀ : Measurable σ₀)
    (hwS : ∀ i, Measurable (wS i)) (hh : ∀ i, Measurable (hS i)) (hσ : ∀ i, Measurable (σ i)) :
    Measurable (sensingSIR pₜ wl α θ3dB φ3dB gMaxDB sla w₀ hS₀ σ₀ wS hS σ) :=
  (measurable_sensingEchoPower pₜ wl α gMaxDB hw₀ hh₀ hσ₀).div
    (measurable_sensingClutterPower pₜ wl α θ3dB φ3dB gMaxDB sla hw₀ hwS hh hσ)

/-- Desired uplink communication power `S_0 = g_max h_0^c l(‖w₀‖)` given `w₀`. -/
def commDesiredPowerGiven (α gMaxDB : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (ω : Ω) : ℝ := gMaxLinear gMaxDB * hC₀ ω * pathLoss α ‖w₀‖

theorem commDesiredPowerGiven_def (α gMaxDB : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (ω : Ω) :
    commDesiredPowerGiven α gMaxDB w₀ hC₀ ω = gMaxLinear gMaxDB * hC₀ ω * pathLoss α ‖w₀‖ := by
  simp only [commDesiredPowerGiven]

/-- Desired uplink communication power `S_0` with random tracked location `w₀`. -/
def commDesiredPower (α gMaxDB : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (ω : Ω) : ℝ := commDesiredPowerGiven α gMaxDB (w₀ ω) hC₀ ω

theorem commDesiredPower_def (α gMaxDB : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (ω : Ω) :
    commDesiredPower α gMaxDB w₀ hC₀ ω = gMaxLinear gMaxDB * hC₀ ω * pathLoss α ‖w₀ ω‖ := by
  simp only [commDesiredPower, commDesiredPowerGiven]

theorem commDesiredPower_eq_given (α gMaxDB : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (ω : Ω) :
    commDesiredPower α gMaxDB w₀ hC₀ ω = commDesiredPowerGiven α gMaxDB (w₀ ω) hC₀ ω := by
  simp only [commDesiredPower]

theorem commDesiredPowerGiven_nonneg {α gMaxDB : ℝ} {w₀ : EuclideanSpace ℝ (Fin 3)}
    {hC₀ : Ω → ℝ} {ω : Ω} (hh : 0 ≤ hC₀ ω) : 0 ≤ commDesiredPowerGiven α gMaxDB w₀ hC₀ ω := by
  rw [commDesiredPowerGiven_def]
  exact mul_nonneg (mul_nonneg (gMaxLinear_pos gMaxDB).le hh) (pathLoss_nonneg α (norm_nonneg _))

theorem commDesiredPower_nonneg {α gMaxDB : ℝ} {w₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {hC₀ : Ω → ℝ} {ω : Ω} (hh : 0 ≤ hC₀ ω) : 0 ≤ commDesiredPower α gMaxDB w₀ hC₀ ω :=
  commDesiredPowerGiven_nonneg hh

theorem measurable_commDesiredPowerGiven [MeasurableSpace Ω] (α gMaxDB : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {hC₀ : Ω → ℝ} (hh : Measurable hC₀) :
    Measurable (commDesiredPowerGiven α gMaxDB w₀ hC₀) :=
  (measurable_const.mul hh).mul measurable_const

theorem measurable_commDesiredPower [MeasurableSpace Ω] (α gMaxDB : ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {hC₀ : Ω → ℝ} (hw₀ : Measurable w₀) (hh : Measurable hC₀) :
    Measurable (commDesiredPower α gMaxDB w₀ hC₀) :=
  (measurable_const.mul hh).mul ((measurable_pathLoss α).comp (measurable_sphRadius.comp hw₀))

/-- Aggregate uplink communication interference `I_c` conditioned on deterministic `w₀`. -/
def commInterferenceGiven (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (wC i ω)) (sphPolar w₀)
    (sphAzimuth (wC i ω)) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla * hC i ω * pathLoss α ‖wC i ω‖

theorem commInterferenceGiven_def (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC ω =
      ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (wC i ω)) (sphPolar w₀)
        (sphAzimuth (wC i ω)) (sphAzimuth w₀) θ3dB φ3dB gMaxDB sla *
        hC i ω * pathLoss α ‖wC i ω‖ := by simp only [commInterferenceGiven]

/-- Aggregate uplink communication interference `I_c` with random tracked location `w₀`. -/
def commInterference (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  commInterferenceGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) wC hC ω

theorem commInterference_def (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω =
      ∑ i : Fin (N - 1), antennaGain3GPP (sphPolar (wC i ω)) (sphPolar (w₀ ω))
        (sphAzimuth (wC i ω)) (sphAzimuth (w₀ ω)) θ3dB φ3dB gMaxDB sla *
        hC i ω * pathLoss α ‖wC i ω‖ := by
  simp only [commInterference, commInterferenceGiven]

theorem commInterference_eq_given (α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω =
      commInterferenceGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) wC hC ω := by
  simp only [commInterference]

theorem commInterferenceGiven_nonneg {α θ3dB φ3dB gMaxDB sla : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin 3)} {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hC : Fin (N - 1) → Ω → ℝ} {ω : Ω} (hh : ∀ i, 0 ≤ hC i ω) :
    0 ≤ commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC ω := by
  rw [commInterferenceGiven_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (antennaGain3GPP_pos _ _ _ _ _ _ _ _).le (hh i))
    (pathLoss_nonneg α (norm_nonneg _))

theorem commInterference_nonneg {α θ3dB φ3dB gMaxDB sla : ℝ}
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hC : Fin (N - 1) → Ω → ℝ} {ω : Ω} (hh : ∀ i, 0 ≤ hC i ω) :
    0 ≤ commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω := commInterferenceGiven_nonneg hh

theorem measurable_commInterferenceGiven [MeasurableSpace Ω] (α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hC : Fin (N - 1) → Ω → ℝ} (hwC : ∀ i, Measurable (wC i)) (hh : ∀ i, Measurable (hC i)) :
    Measurable (commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hg := measurable_antennaGain3GPP_comp (measurable_sphPolar.comp (hwC i))
    (measurable_const : Measurable fun _ : Ω ↦ sphPolar w₀) (measurable_sphAzimuth.comp (hwC i))
    (measurable_const : Measurable fun _ : Ω ↦ sphAzimuth w₀) θ3dB φ3dB gMaxDB sla
  exact (hg.mul (hh i)).mul ((measurable_pathLoss α).comp (measurable_sphRadius.comp (hwC i)))

theorem measurable_commInterference [MeasurableSpace Ω] (α θ3dB φ3dB gMaxDB sla : ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hC : Fin (N - 1) → Ω → ℝ} (hw₀ : Measurable w₀) (hwC : ∀ i, Measurable (wC i))
    (hh : ∀ i, Measurable (hC i)) :
    Measurable (commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC) := by
  change Measurable fun ω ↦ ∑ i : Fin (N - 1),
    antennaGain3GPP (sphPolar (wC i ω)) (sphPolar (w₀ ω)) (sphAzimuth (wC i ω))
      (sphAzimuth (w₀ ω)) θ3dB φ3dB gMaxDB sla * hC i ω * pathLoss α ‖wC i ω‖
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hg := measurable_antennaGain3GPP_comp (measurable_sphPolar.comp (hwC i))
    (measurable_sphPolar.comp hw₀) (measurable_sphAzimuth.comp (hwC i))
    (measurable_sphAzimuth.comp hw₀) θ3dB φ3dB gMaxDB sla
  exact (hg.mul (hh i)).mul ((measurable_pathLoss α).comp (measurable_sphRadius.comp (hwC i)))

/-- Communication SIR `SIR_c = S_0 / I_c` conditioned on deterministic `w₀`. -/
def commSIRGiven (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3)) (hC₀ : Ω → ℝ)
    (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  commDesiredPowerGiven α gMaxDB w₀ hC₀ ω /
    commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC ω

theorem commSIRGiven_def (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω =
      commDesiredPowerGiven α gMaxDB w₀ hC₀ ω /
        commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ wC hC ω := by simp only [commSIRGiven]

/-- Communication SIR `SIR_c = S_0 / I_c` with random tracked location `w₀`. -/
def commSIR (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (hC₀ : Ω → ℝ)
    (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)) (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  commSIRGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) hC₀ wC hC ω

theorem commSIR_def (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω =
      commDesiredPower α gMaxDB w₀ hC₀ ω /
        commInterference α θ3dB φ3dB gMaxDB sla w₀ wC hC ω := by
  simp only [commSIR, commSIRGiven, commDesiredPower, commInterference]

theorem commSIR_eq_given (α θ3dB φ3dB gMaxDB sla : ℝ) (w₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (hC₀ : Ω → ℝ) (wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hC : Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω =
      commSIRGiven α θ3dB φ3dB gMaxDB sla (w₀ ω) hC₀ wC hC ω := by simp only [commSIR]

theorem commSIRGiven_nonneg {α θ3dB φ3dB gMaxDB sla : ℝ} {w₀ : EuclideanSpace ℝ (Fin 3)}
    {hC₀ : Ω → ℝ} {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hC : Fin (N - 1) → Ω → ℝ}
    {ω : Ω} (hh₀ : 0 ≤ hC₀ ω) (hh : ∀ i, 0 ≤ hC i ω) :
    0 ≤ commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω := by
  rw [commSIRGiven_def]
  exact div_nonneg (commDesiredPowerGiven_nonneg hh₀) (commInterferenceGiven_nonneg hh)

theorem commSIR_nonneg {α θ3dB φ3dB gMaxDB sla : ℝ} {w₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {hC₀ : Ω → ℝ} {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hC : Fin (N - 1) → Ω → ℝ}
    {ω : Ω} (hh₀ : 0 ≤ hC₀ ω) (hh : ∀ i, 0 ≤ hC i ω) :
    0 ≤ commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC ω := commSIRGiven_nonneg hh₀ hh

theorem measurable_commSIRGiven [MeasurableSpace Ω] (α θ3dB φ3dB gMaxDB sla : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {hC₀ : Ω → ℝ}
    {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hC : Fin (N - 1) → Ω → ℝ}
    (hh₀ : Measurable hC₀) (hwC : ∀ i, Measurable (wC i)) (hh : ∀ i, Measurable (hC i)) :
    Measurable (commSIRGiven α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC) :=
  (measurable_commDesiredPowerGiven α gMaxDB w₀ hh₀).div
    (measurable_commInterferenceGiven α θ3dB φ3dB gMaxDB sla w₀ hwC hh)

theorem measurable_commSIR [MeasurableSpace Ω] (α θ3dB φ3dB gMaxDB sla : ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {hC₀ : Ω → ℝ}
    {wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)} {hC : Fin (N - 1) → Ω → ℝ}
    (hw₀ : Measurable w₀) (hh₀ : Measurable hC₀)
    (hwC : ∀ i, Measurable (wC i)) (hh : ∀ i, Measurable (hC i)) :
    Measurable (commSIR α θ3dB φ3dB gMaxDB sla w₀ hC₀ wC hC) :=
  (measurable_commDesiredPower α gMaxDB hw₀ hh₀).div
    (measurable_commInterference α θ3dB φ3dB gMaxDB sla hw₀ hwC hh)

/-- Joint communication and sensing coverage probability `P_cs(θc, θs)`. -/
def jcasCoverageProb [MeasurableSpace Ω] (P : Measure Ω) (sirC sirS : Ω → ℝ) (θc θs : ℝ) : ℝ :=
  P.real {ω | θc < sirC ω ∧ θs < sirS ω}

theorem jcasCoverageProb_def [MeasurableSpace Ω] (P : Measure Ω)
    (sirC sirS : Ω → ℝ) (θc θs : ℝ) :
    jcasCoverageProb P sirC sirS θc θs = P.real {ω | θc < sirC ω ∧ θs < sirS ω} := by
  simp only [jcasCoverageProb]

theorem jcasCoverageProb_nonneg [MeasurableSpace Ω] (P : Measure Ω)
    (sirC sirS : Ω → ℝ) (θc θs : ℝ) : 0 ≤ jcasCoverageProb P sirC sirS θc θs := by
  rw [jcasCoverageProb_def]; exact measureReal_nonneg

theorem jcasCoverageProb_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (sirC sirS : Ω → ℝ) (θc θs : ℝ) : jcasCoverageProb P sirC sirS θc θs ≤ 1 := by
  rw [jcasCoverageProb_def]; exact measureReal_le_one

end Powers

/-! ### 5. Joint Channel Index and Independence Splitting -/

/-- Index type enumerating all independent spatial, fading, and RCS random variables. -/
inductive JCASChannel (N : ℕ) : Type
  | trackedLoc
  | sensingLoc (i : Fin (N - 1))
  | commLoc (i : Fin (N - 1))
  | trackedSensingFading
  | trackedCommFading
  | sensingFading (i : Fin (N - 1))
  | commFading (i : Fin (N - 1))
  | trackedRCS
  | sensingRCS (i : Fin (N - 1))
  deriving DecidableEq

/-- Value type of each channel `c : JCASChannel N`. -/
@[expose, reducible] def jcasChannelType (N : ℕ) : JCASChannel N → Type
  | .trackedLoc => EuclideanSpace ℝ (Fin 3)
  | .sensingLoc _ => EuclideanSpace ℝ (Fin 3)
  | .commLoc _ => EuclideanSpace ℝ (Fin 3)
  | .trackedSensingFading => ℝ
  | .trackedCommFading => ℝ
  | .sensingFading _ => ℝ
  | .commFading _ => ℝ
  | .trackedRCS => ℝ
  | .sensingRCS _ => ℝ

/-- Canonical Borel measurable space structure on `jcasChannelType N c`. -/
@[reducible] instance instMeasurableSpaceJCASChannelType (N : ℕ) (c : JCASChannel N) :
    MeasurableSpace (jcasChannelType N c) :=
  match c with
  | .trackedLoc => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 3)))
  | .sensingLoc _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 3)))
  | .commLoc _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 3)))
  | .trackedSensingFading => inferInstanceAs (MeasurableSpace ℝ)
  | .trackedCommFading => inferInstanceAs (MeasurableSpace ℝ)
  | .sensingFading _ => inferInstanceAs (MeasurableSpace ℝ)
  | .commFading _ => inferInstanceAs (MeasurableSpace ℝ)
  | .trackedRCS => inferInstanceAs (MeasurableSpace ℝ)
  | .sensingRCS _ => inferInstanceAs (MeasurableSpace ℝ)

/-- Dependent family bundling all 9 random-variable groups for `ProbabilityTheory.iIndepFun`. -/
@[expose] def jcasChannelFamily {Ω : Type*} {N : ℕ}
    (w₀ : Ω → EuclideanSpace ℝ (Fin 3)) (wS wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (hS₀ hC₀ : Ω → ℝ) (hS hC : Fin (N - 1) → Ω → ℝ) (σ₀ : Ω → ℝ) (σ : Fin (N - 1) → Ω → ℝ) :
    (c : JCASChannel N) → Ω → jcasChannelType N c
  | .trackedLoc => w₀
  | .sensingLoc i => wS i
  | .commLoc i => wC i
  | .trackedSensingFading => hS₀
  | .trackedCommFading => hC₀
  | .sensingFading i => hS i
  | .commFading i => hC i
  | .trackedRCS => σ₀
  | .sensingRCS i => σ i

theorem aemeasurable_jcasChannelFamily {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wS wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS₀ hC₀ : Ω → ℝ} {hS hC : Fin (N - 1) → Ω → ℝ} {σ₀ : Ω → ℝ} {σ : Fin (N - 1) → Ω → ℝ}
    (hw₀ : AEMeasurable w₀ P) (hwS : ∀ i, AEMeasurable (wS i) P)
    (hwC : ∀ i, AEMeasurable (wC i) P) (hhS₀ : AEMeasurable hS₀ P) (hhC₀ : AEMeasurable hC₀ P)
    (hhS : ∀ i, AEMeasurable (hS i) P) (hhC : ∀ i, AEMeasurable (hC i) P)
    (hσ₀ : AEMeasurable σ₀ P) (hσ : ∀ i, AEMeasurable (σ i) P) :
    ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P
  | .trackedLoc => hw₀ | .sensingLoc i => hwS i | .commLoc i => hwC i
  | .trackedSensingFading => hhS₀ | .trackedCommFading => hhC₀
  | .sensingFading i => hhS i | .commFading i => hhC i
  | .trackedRCS => hσ₀ | .sensingRCS i => hσ i

theorem measurable_jcasChannelFamily {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wS wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
    {hS₀ hC₀ : Ω → ℝ} {hS hC : Fin (N - 1) → Ω → ℝ} {σ₀ : Ω → ℝ} {σ : Fin (N - 1) → Ω → ℝ}
    (hw₀ : Measurable w₀) (hwS : ∀ i, Measurable (wS i)) (hwC : ∀ i, Measurable (wC i))
    (hhS₀ : Measurable hS₀) (hhC₀ : Measurable hC₀)
    (hhS : ∀ i, Measurable (hS i)) (hhC : ∀ i, Measurable (hC i))
    (hσ₀ : Measurable σ₀) (hσ : ∀ i, Measurable (σ i)) :
    ∀ c : JCASChannel N, Measurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c)
  | .trackedLoc => hw₀ | .sensingLoc i => hwS i | .commLoc i => hwC i
  | .trackedSensingFading => hhS₀ | .trackedCommFading => hhC₀
  | .sensingFading i => hhS i | .commFading i => hhC i
  | .trackedRCS => hσ₀ | .sensingRCS i => hσ i

private lemma iIndep_iSup_of_pairwise_disjoint {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m : ι → MeasurableSpace Ω} (hm_le : ∀ i, m i ≤ mΩ)
    (hind : iIndep m P) {S : κ → Set ι} (hdisj : Pairwise (Function.onFun Disjoint S)) :
    iIndep (fun k ↦ ⨆ i ∈ S k, m i) P := by
  classical
  have _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [iIndep_iff]; intro K f hf
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k K hk ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hk]
      have hdisj' : Disjoint (S k) (⋃ j ∈ K, S j) := by
        rw [Set.disjoint_iUnion_right]; intro j
        rw [Set.disjoint_iUnion_right]; intro hj
        exact hdisj (fun hkj ↦ hk (hkj ▸ hj))
      have hf2 : MeasurableSet[⨆ i ∈ ⋃ j ∈ K, S j, m i] (⋂ j ∈ K, f j) := by
        refine MeasurableSet.biInter (Finset.countable_toSet K) fun j hj ↦ ?_
        have hle : (⨆ i ∈ S j, m i) ≤ ⨆ i ∈ ⋃ r ∈ K, S r, m i :=
          iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Set.mem_biUnion hj hi) le_rfl
        exact hle _ (hf j (Finset.mem_insert_of_mem hj))
      have hind2 := indep_iSup_of_disjoint hm_le hind hdisj'
      rw [Indep_iff] at hind2
      rw [hind2 _ _ (hf k (Finset.mem_insert_self k K)) hf2,
        ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma iIndepFun_blocks {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i}
    (hf_meas : ∀ i, Measurable (f i)) (hind : iIndepFun f P)
    {S : κ → Set ι} (hdisj : Pairwise (Function.onFun Disjoint S)) :
    iIndepFun (fun k (ω : Ω) (i : S k) ↦ f i.1 ω) P := by
  have hiSup := iIndep_iSup_of_pairwise_disjoint (fun i ↦ (hf_meas i).comap_le) hind.iIndep hdisj
  rw [iIndepFun_iff_iIndep]; refine iIndep_of_iIndep_of_le hiSup fun k ↦ ?_
  have hpi : (MeasurableSpace.pi : MeasurableSpace (∀ i : S k, β i.1)) =
      ⨆ i : S k, (mβ i.1).comap (fun x ↦ x i) := rfl
  rw [hpi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i ↦ ?_; rw [MeasurableSpace.comap_comp]; exact le_iSup₂_of_le i.1 i.2 le_rfl

private instance instCountableJCASChannel (N : ℕ) : Countable (JCASChannel N) := by
  let enc : JCASChannel N → ℕ ⊕ (Fin 5 × Fin (N - 1))
    | .trackedLoc => Sum.inl 0 | .trackedSensingFading => Sum.inl 1
    | .trackedCommFading => Sum.inl 2 | .trackedRCS => Sum.inl 3
    | .sensingLoc i => Sum.inr (0, i) | .commLoc i => Sum.inr (1, i)
    | .sensingFading i => Sum.inr (2, i) | .commFading i => Sum.inr (3, i)
    | .sensingRCS i => Sum.inr (4, i)
  refine Function.Injective.countable (f := enc) fun a b hab ↦ ?_
  cases a <;> cases b <;> simp_all [enc]

private lemma iIndepFun_blocks_fibers {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i}
    (hf_meas : ∀ i, AEMeasurable (f i) P) (hind : iIndepFun f P) (g : ι → Option κ) :
    iIndepFun (fun k (ω : Ω) (i : {i : ι // g i = some k}) ↦ f i.1 ω) P := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ {i : ι | g i = some k}) := by
    intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro i h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; exact hne (Option.some.inj (h1.symm.trans h2))
  refine (iIndepFun_blocks (fun i ↦ (hf_meas i).measurable_mk)
    (hind.congr fun i ↦ (hf_meas i).ae_eq_mk) hdisj).congr fun k ↦ ?_
  filter_upwards [ae_all_iff.mpr fun i : {i : ι // g i = some k} ↦
    (hf_meas i.1).ae_eq_mk.symm] with ω hω
  ext i; exact hω i

private lemma measurable_fiberApply {N : ℕ} {κ : Type*} (tag : JCASChannel N → Option κ)
    (k : κ) (c : JCASChannel N) (hc : tag c = some k) :
    Measurable (fun g : ∀ j : {c : JCASChannel N // tag c = some k}, jcasChannelType N j.1 ↦
      g ⟨c, hc⟩) :=
  measurable_pi_apply (⟨c, hc⟩ : {c : JCASChannel N // tag c = some k})

private def jcasBlockTag {N : ℕ} : JCASChannel N → Option (Fin 3)
  | .trackedLoc => some 0
  | .trackedCommFading | .commLoc _ | .commFading _ => some 1
  | _ => some 2

private def sensingInterfTag {N : ℕ} : JCASChannel N → Option (Fin (N - 1))
  | .sensingLoc i | .sensingFading i | .sensingRCS i => some i
  | _ => none

private def commInterfTag {N : ℕ} : JCASChannel N → Option (Fin (N - 1))
  | .commLoc i | .commFading i => some i
  | _ => none

private def commBlockProj {N : ℕ}
    (g : ∀ j : {c : JCASChannel N // jcasBlockTag c = some 1}, jcasChannelType N j.1) :
    ℝ × (Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (g ⟨.trackedCommFading, rfl⟩, fun i ↦ (g ⟨.commLoc i, rfl⟩, g ⟨.commFading i, rfl⟩))

private def sensingBlockProj {N : ℕ}
    (g : ∀ j : {c : JCASChannel N // jcasBlockTag c = some 2}, jcasChannelType N j.1) :
    ℝ × ℝ × (Fin (N - 1) → EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :=
  (g ⟨.trackedSensingFading, rfl⟩, g ⟨.trackedRCS, rfl⟩,
    fun i ↦ (g ⟨.sensingLoc i, rfl⟩, g ⟨.sensingFading i, rfl⟩, g ⟨.sensingRCS i, rfl⟩))

private lemma measurable_commBlockProj (N : ℕ) : Measurable (commBlockProj (N := N)) :=
  (measurable_fiberApply jcasBlockTag 1 .trackedCommFading rfl).prodMk
    (Measurable.of_eval fun i ↦ (measurable_fiberApply jcasBlockTag 1 (.commLoc i) rfl).prodMk
      (measurable_fiberApply jcasBlockTag 1 (.commFading i) rfl))

private lemma measurable_sensingBlockProj (N : ℕ) : Measurable (sensingBlockProj (N := N)) :=
  (measurable_fiberApply jcasBlockTag 2 .trackedSensingFading rfl).prodMk
    ((measurable_fiberApply jcasBlockTag 2 .trackedRCS rfl).prodMk (Measurable.of_eval fun i ↦
      (measurable_fiberApply jcasBlockTag 2 (.sensingLoc i) rfl).prodMk
        ((measurable_fiberApply jcasBlockTag 2 (.sensingFading i) rfl).prodMk
          (measurable_fiberApply jcasBlockTag 2 (.sensingRCS i) rfl))))

section ChannelSplitting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
  {w₀ : Ω → EuclideanSpace ℝ (Fin 3)} {wS wC : Fin (N - 1) → Ω → EuclideanSpace ℝ (Fin 3)}
  {hS₀ hC₀ : Ω → ℝ} {hS hC : Fin (N - 1) → Ω → ℝ} {σ₀ : Ω → ℝ} {σ : Fin (N - 1) → Ω → ℝ}

theorem iIndepFun_sensingInterferers
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    iIndepFun (fun (i : Fin (N - 1)) ω ↦ (wS i ω, hS i ω, σ i ω)) P :=
  (iIndepFun_blocks_fibers hm hind (sensingInterfTag (N := N))).comp
    (fun i g ↦ (g ⟨.sensingLoc i, rfl⟩, g ⟨.sensingFading i, rfl⟩, g ⟨.sensingRCS i, rfl⟩))
    fun i ↦ (measurable_fiberApply sensingInterfTag i (.sensingLoc i) rfl).prodMk
      ((measurable_fiberApply sensingInterfTag i (.sensingFading i) rfl).prodMk
        (measurable_fiberApply sensingInterfTag i (.sensingRCS i) rfl))

theorem iIndepFun_commInterferers
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    iIndepFun (fun (i : Fin (N - 1)) ω ↦ (wC i ω, hC i ω)) P :=
  (iIndepFun_blocks_fibers hm hind (commInterfTag (N := N))).comp
    (fun i g ↦ (g ⟨.commLoc i, rfl⟩, g ⟨.commFading i, rfl⟩))
    fun i ↦ (measurable_fiberApply commInterfTag i (.commLoc i) rfl).prodMk
      (measurable_fiberApply commInterfTag i (.commFading i) rfl)

theorem indepFun_sensingLoc_rcs_sensingFading
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) (i : Fin (N - 1)) :
    (fun ω ↦ (wS i ω, σ i ω)) ⟂ᵢ[P] hS i := by
  let tag : JCASChannel N → Option Bool
    | .sensingLoc j => if j = i then some true else none
    | .sensingRCS j => if j = i then some true else none
    | .sensingFading j => if j = i then some false else none
    | _ => none
  exact ((iIndepFun_blocks_fibers hm hind tag).indepFun (show true ≠ false by decide)).comp
    ((measurable_fiberApply tag true (.sensingLoc i) (by simp [tag])).prodMk
      (measurable_fiberApply tag true (.sensingRCS i) (by simp [tag])))
    (measurable_fiberApply tag false (.sensingFading i) (by simp [tag]))

theorem indepFun_sensingLoc_sensingRCS
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) (i : Fin (N - 1)) :
    wS i ⟂ᵢ[P] σ i :=
  hind.indepFun (i := (.sensingLoc i : JCASChannel N)) (j := .sensingRCS i) (by simp)

theorem indepFun_commLoc_commFading
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) (i : Fin (N - 1)) :
    wC i ⟂ᵢ[P] hC i :=
  hind.indepFun (i := (.commLoc i : JCASChannel N)) (j := .commFading i) (by simp)

theorem indepFun_trackedSensingFading_trackedRCS
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) : hS₀ ⟂ᵢ[P] σ₀ :=
  hind.indepFun (i := (.trackedSensingFading : JCASChannel N)) (j := .trackedRCS) (by simp)

theorem indepFun_trackedSensing_sensingInterferers
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    (fun ω ↦ (hS₀ ω, σ₀ ω)) ⟂ᵢ[P] (fun ω (i : Fin (N - 1)) ↦ (wS i ω, hS i ω, σ i ω)) := by
  let tag : JCASChannel N → Option Bool
    | .trackedSensingFading | .trackedRCS => some true
    | .sensingLoc _ | .sensingFading _ | .sensingRCS _ => some false
    | _ => none
  exact ((iIndepFun_blocks_fibers hm hind tag).indepFun (show true ≠ false by decide)).comp
    ((measurable_fiberApply tag true .trackedSensingFading rfl).prodMk
      (measurable_fiberApply tag true .trackedRCS rfl))
    (Measurable.of_eval fun i ↦
      (measurable_fiberApply tag false (.sensingLoc i) rfl).prodMk
        ((measurable_fiberApply tag false (.sensingFading i) rfl).prodMk
          (measurable_fiberApply tag false (.sensingRCS i) rfl)))

theorem indepFun_trackedComm_commInterferers
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    hC₀ ⟂ᵢ[P] (fun ω (i : Fin (N - 1)) ↦ (wC i ω, hC i ω)) := by
  let tag : JCASChannel N → Option Bool
    | .trackedCommFading => some true | .commLoc _ | .commFading _ => some false | _ => none
  exact ((iIndepFun_blocks_fibers hm hind tag).indepFun (show true ≠ false by decide)).comp
    (measurable_fiberApply tag true .trackedCommFading rfl)
    (Measurable.of_eval fun i ↦ (measurable_fiberApply tag false (.commLoc i) rfl).prodMk
      (measurable_fiberApply tag false (.commFading i) rfl))

theorem indepFun_trackedLoc_comm_sensing
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    w₀ ⟂ᵢ[P] (fun ω ↦
      ((hC₀ ω, fun i ↦ (wC i ω, hC i ω)),
       (hS₀ ω, σ₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω)))) := by
  have hb := iIndepFun_blocks_fibers hm hind (jcasBlockTag (N := N))
  have hbm : ∀ k : Fin 3, AEMeasurable
      (fun ω (j : {c : JCASChannel N // jcasBlockTag c = some k}) ↦
        jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ j.1 ω) P :=
    fun k ↦ AEMeasurable.of_eval fun j ↦ hm j.1
  exact (hb.indepFun_prodMk₀ hbm 1 2 0 (by decide) (by decide)).symm.comp
    (measurable_fiberApply jcasBlockTag 0 .trackedLoc rfl)
    (((measurable_commBlockProj N).comp measurable_fst).prodMk
      ((measurable_sensingBlockProj N).comp measurable_snd))

theorem indepFun_comm_sensing
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    (fun ω ↦ (hC₀ ω, fun i ↦ (wC i ω, hC i ω))) ⟂ᵢ[P]
      (fun ω ↦ (hS₀ ω, σ₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω))) :=
  ((iIndepFun_blocks_fibers hm hind (jcasBlockTag (N := N))).indepFun
    (show (1 : Fin 3) ≠ 2 by decide)).comp
    (measurable_commBlockProj N) (measurable_sensingBlockProj N)

theorem map_jcasBlocks_eq_prod
    (hm : ∀ c : JCASChannel N, AEMeasurable (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ c) P)
    (hind : iIndepFun (jcasChannelFamily w₀ wS wC hS₀ hC₀ hS hC σ₀ σ) P) :
    P.map (fun ω ↦ (w₀ ω, (hC₀ ω, fun i ↦ (wC i ω, hC i ω)),
        (hS₀ ω, σ₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω)))) =
      (P.map w₀).prod
        ((P.map (fun ω ↦ (hC₀ ω, fun i ↦ (wC i ω, hC i ω)))).prod
         (P.map (fun ω ↦ (hS₀ ω, σ₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω))))) := by
  have _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hw₀ : AEMeasurable w₀ P := hm .trackedLoc
  have hcomm : AEMeasurable (fun ω ↦ (hC₀ ω, fun i ↦ (wC i ω, hC i ω))) P :=
    (hm .trackedCommFading).prodMk (AEMeasurable.of_eval fun i ↦
      (hm (.commLoc i)).prodMk (hm (.commFading i)))
  have hsens : AEMeasurable (fun ω ↦ (hS₀ ω, σ₀ ω, fun i ↦ (wS i ω, hS i ω, σ i ω))) P :=
    (hm .trackedSensingFading).prodMk ((hm .trackedRCS).prodMk (AEMeasurable.of_eval fun i ↦
      (hm (.sensingLoc i)).prodMk ((hm (.sensingFading i)).prodMk (hm (.sensingRCS i)))))
  rw [(indepFun_trackedLoc_comm_sensing hm hind).map_prod_eq_prod_map_map hw₀
    (hcomm.prodMk hsens), (indepFun_comm_sensing hm hind).map_prod_eq_prod_map_map hcomm hsens]

end ChannelSplitting

end

end Papers.arxiv_2610_01359

end
