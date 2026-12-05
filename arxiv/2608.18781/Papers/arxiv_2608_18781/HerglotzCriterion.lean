module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, "Characterizations of
   extremal hyperbolic rates via Herglotz measures and Koenigs linearization", arXiv:2608.18781,
   https://arxiv.org/abs/2608.18781. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WolffDenjoy.HerglotzRate
public import TauCeti.Analysis.Complex.Herglotz

import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import PaperLib.Analysis.Complex.WolffDenjoy.ConformalChart
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Multiplier Inversion and the Disk Herglotz Criterion

Formalization of Sections 3.1 and 3.2 of Rahim Kargar, *Characterizations of Extremal Hyperbolic
Rates
via Herglotz Measures and Koenigs Linearization* (`arXiv:2608.18781`), proved under standard Lean
axioms.

## Main declarations

- `cayleyDiskToUhp`, `cayleyUhpToDisk`, `cayleyRealToCircle`, `cayleyCircleToReal`: the Cayley
  transform `φ(z) = i (1 + z) / (1 - z)` and its boundary restriction between `ℝ` and
  `Circle \ {1}`, with the Nevanlinna–Herglotz kernel identity and uniform `O(1)` log comparison.
- `multiplier_inversion`, `isHyperbolicDiskMap_conj_rotation`,
  `hasExtremalHyperbolicRate_conj_rotation`: multiplier inversion at the Denjoy–Wolff point and
  rotation conjugation invariance.
- `HasDiskHerglotzRep`, `existsUnique_hasDiskHerglotzRep`, `herglotz_criterion`,
  `herglotz_criterion_of_rep`, `herglotz_criterion_of_rep_integrableOn`: canonical disk Herglotz
  representation and logarithmic-integrability characterization of extremal hyperbolic rate.
- `exists_isHyperbolicDiskMap_of_herglotzData`: converse realization producing a hyperbolic disk
  self-map from prescribed multiplier `α ∈ (0, 1)`, shift `b ∈ ℝ`, and finite boundary measure
  `σ` with `σ {1} = 0`.
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2608_18781

/-! ### Section 1: Standard Cayley Transform and Boundary Kernel Identities -/

section CayleyTransform

private lemma continuous_circle_coe : Continuous fun ζ : Circle ↦ (ζ : ℂ) :=
  continuous_subtype_val

private lemma ne_one_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ≠ 1 := by
  rintro rfl; rw [mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl 1 hz

private lemma continuous_herglotzKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous fun ζ : Circle ↦ ((ζ : ℂ) + z) / ((ζ : ℂ) - z) := by
  refine (continuous_circle_coe.add continuous_const).div
    (continuous_circle_coe.sub continuous_const) fun ζ hζ ↦ ?_
  have hnorm := congrArg norm (sub_eq_zero.mp hζ)
  rw [Circle.norm_coe] at hnorm
  exact (mem_ball_zero_iff.mp hz).ne' hnorm

private lemma measurable_log_inv_norm_sub (τ : ℂ) :
    Measurable fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖) :=
  Real.measurable_log.comp
    (measurable_const.div (continuous_circle_coe.sub continuous_const).norm.measurable)

/-- Standard Cayley transform `φ(z) = i (1 + z) / (1 - z)` from the open unit disk onto the open
upper half-plane. -/
noncomputable def cayleyDiskToUhp (z : ℂ) : ℂ :=
  Complex.I * (1 + z) / (1 - z)

/-- Defining formula for `cayleyDiskToUhp`. -/
theorem cayleyDiskToUhp_def (z : ℂ) :
    cayleyDiskToUhp z = Complex.I * (1 + z) / (1 - z) := by
  rw [cayleyDiskToUhp]

/-- Inverse Cayley transform `φ⁻¹(w) = (w - i) / (w + i)` from the open upper half-plane onto the
open unit disk. -/
noncomputable def cayleyUhpToDisk (w : ℂ) : ℂ :=
  (w - Complex.I) / (w + Complex.I)

/-- Defining formula for `cayleyUhpToDisk`. -/
theorem cayleyUhpToDisk_def (w : ℂ) :
    cayleyUhpToDisk w = (w - Complex.I) / (w + Complex.I) := by
  rw [cayleyUhpToDisk]

/-- Imaginary part identity `Im (i (1 + z) / (1 - z)) = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2`. -/
theorem cayleyDiskToUhp_im (z : ℂ) :
    (cayleyDiskToUhp z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rw [cayleyDiskToUhp_def, Complex.div_im, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.normSq_apply]
  ring

/-- `cayleyDiskToUhp` maps the open unit disk into the open upper half-plane. -/
theorem cayleyDiskToUhp_mapsTo : MapsTo cayleyDiskToUhp (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im} := by
  exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo

/-- `cayleyUhpToDisk` maps the open upper half-plane into the open unit disk. -/
theorem cayleyUhpToDisk_mapsTo : MapsTo cayleyUhpToDisk {w : ℂ | 0 < w.im} (ball (0 : ℂ) 1) := by
  exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo

private lemma cayleyUhpToDisk_cayleyDiskToUhp_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    cayleyUhpToDisk (cayleyDiskToUhp z) = z := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hden : Complex.I * (1 + z) / (1 - z) + Complex.I ≠ 0 := by
    rw [show Complex.I * (1 + z) / (1 - z) + Complex.I = 2 * Complex.I / (1 - z) by
      field_simp [h1]; ring]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h1
  rw [cayleyUhpToDisk_def, cayleyDiskToUhp_def]; field_simp [h1, hden]; ring

/-- Inverse identity `cayleyUhpToDisk (cayleyDiskToUhp z) = z` on the open unit disk. -/
theorem cayleyUhpToDisk_cayleyDiskToUhp {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cayleyUhpToDisk (cayleyDiskToUhp z) = z :=
  cayleyUhpToDisk_cayleyDiskToUhp_of_ne_one (ne_one_of_mem_ball hz)

/-- Inverse identity `cayleyDiskToUhp (cayleyUhpToDisk w) = w` on the open upper half-plane. -/
theorem cayleyDiskToUhp_cayleyUhpToDisk {w : ℂ} (hw : 0 < w.im) :
    cayleyDiskToUhp (cayleyUhpToDisk w) = w := by
  exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg hw.le)

/-- `cayleyDiskToUhp` is a bijection from the open unit disk onto the open upper half-plane. -/
theorem cayleyDiskToUhp_bijOn : BijOn cayleyDiskToUhp (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im} := by
  exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball

/-- `cayleyUhpToDisk` is a bijection from the open upper half-plane onto the open unit disk. -/
theorem cayleyUhpToDisk_bijOn : BijOn cayleyUhpToDisk {w : ℂ | 0 < w.im} (ball (0 : ℂ) 1) := by
  exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet

/-- `cayleyDiskToUhp` is holomorphic on the open unit disk. -/
theorem cayleyDiskToUhp_differentiableOn : DifferentiableOn ℂ cayleyDiskToUhp (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
    (ne_one_of_mem_ball hz)).differentiableAt.differentiableWithinAt

/-- `cayleyUhpToDisk` is holomorphic on the open upper half-plane. -/
theorem cayleyUhpToDisk_differentiableOn :
    DifferentiableOn ℂ cayleyUhpToDisk {w : ℂ | 0 < w.im} := by
  exact TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦
    show 0 ≤ _ from hw.le

/-- Boundary Cayley map sending `t ∈ ℝ` to `(t - i) / (t + i) ∈ Circle`. -/
noncomputable def cayleyRealToCircle (t : ℝ) : Circle :=
  TauCeti.boundaryCayley t

/-- Complex coercion formula for `cayleyRealToCircle`. -/
@[simp]
theorem cayleyRealToCircle_coe (t : ℝ) :
    (cayleyRealToCircle t : ℂ) = ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) := by
  exact TauCeti.coe_boundaryCayley t

/-- `cayleyRealToCircle` never attains `1 : Circle`. -/
theorem cayleyRealToCircle_ne_one (t : ℝ) : cayleyRealToCircle t ≠ 1 := by
  exact TauCeti.boundaryCayley_ne_one t

/-- `cayleyRealToCircle` is continuous on `ℝ`. -/
theorem cayleyRealToCircle_continuous : Continuous cayleyRealToCircle := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun t : ℝ ↦ (cayleyRealToCircle t : ℂ)
  rw [show (fun t : ℝ ↦ (cayleyRealToCircle t : ℂ)) =
      fun t : ℝ ↦ ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) from
    funext cayleyRealToCircle_coe]
  exact (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const) fun t ↦
      TauCeti.add_I_ne_zero_of_im_nonneg (by simp)

/-- `cayleyRealToCircle` is Borel measurable on `ℝ`. -/
theorem cayleyRealToCircle_measurable : Measurable cayleyRealToCircle :=
  cayleyRealToCircle_continuous.measurable

/-- Inverse boundary Cayley map sending `ζ ∈ Circle \ {1}` to `Re (i (1 + ζ) / (1 - ζ)) ∈ ℝ`. -/
noncomputable def cayleyCircleToReal (ζ : Circle) : ℝ :=
  (cayleyDiskToUhp (ζ : ℂ)).re

/-- Defining formula for `cayleyCircleToReal`. -/
theorem cayleyCircleToReal_def (ζ : Circle) :
    cayleyCircleToReal ζ = (cayleyDiskToUhp (ζ : ℂ)).re := by
  rw [cayleyCircleToReal]

/-- `cayleyCircleToReal` is Borel measurable on `Circle`. -/
theorem cayleyCircleToReal_measurable : Measurable cayleyCircleToReal := by
  have hm : Measurable fun ζ : Circle ↦ (ζ : ℂ) := continuous_circle_coe.measurable
  have hfun : cayleyCircleToReal =
      fun ζ : Circle ↦ (Complex.I * (1 + (ζ : ℂ)) / (1 - (ζ : ℂ))).re := by
    funext ζ; rw [cayleyCircleToReal_def, cayleyDiskToUhp_def]
  rw [hfun]
  exact Complex.continuous_re.measurable.comp
    ((measurable_const.mul (measurable_const.add hm)).div (measurable_const.sub hm))

/-- `cayleyDiskToUhp (ζ : ℂ)` is real and equals `cayleyCircleToReal ζ` on `Circle`. -/
theorem coe_cayleyCircleToReal (ζ : Circle) :
    (cayleyCircleToReal ζ : ℂ) = cayleyDiskToUhp (ζ : ℂ) := by
  apply Complex.ext
  · simp [cayleyCircleToReal_def]
  · simp [cayleyDiskToUhp_im, Circle.norm_coe]

/-- Left-inverse identity `cayleyCircleToReal (cayleyRealToCircle t) = t` on `ℝ`. -/
@[simp]
theorem cayleyCircleToReal_cayleyRealToCircle (t : ℝ) :
    cayleyCircleToReal (cayleyRealToCircle t) = t := by
  have hEq : cayleyDiskToUhp (cayleyRealToCircle t : ℂ) = (t : ℂ) := by
    rw [cayleyDiskToUhp_def, cayleyRealToCircle_coe]
    exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))
  simpa [cayleyCircleToReal_def] using congrArg Complex.re hEq

/-- Right-inverse identity `cayleyRealToCircle (cayleyCircleToReal ζ) = ζ` on `Circle \ {1}`. -/
theorem cayleyRealToCircle_cayleyCircleToReal {ζ : Circle} (hζ : ζ ≠ 1) :
    cayleyRealToCircle (cayleyCircleToReal ζ) = ζ := by
  apply Circle.ext
  rw [cayleyRealToCircle_coe, coe_cayleyCircleToReal, ← cayleyUhpToDisk_def]
  exact cayleyUhpToDisk_cayleyDiskToUhp_of_ne_one fun h ↦ hζ (Circle.ext h)

/-- Exact Nevanlinna–Herglotz kernel identity under the Cayley transform: for `z ∈ ball 0 1` and
`t ∈ ℝ`, `nevanlinnaKernel (cayleyDiskToUhp z) t = i * (ζ + z) / (ζ - z)` with
`ζ = cayleyRealToCircle t`. -/
theorem nevanlinnaKernel_cayleyDiskToUhp {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (t : ℝ) :
    TauCeti.nevanlinnaKernel (cayleyDiskToUhp z) t =
      Complex.I * (((cayleyRealToCircle t : ℂ) + z) / ((cayleyRealToCircle t : ℂ) - z)) := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (ne_one_of_mem_ball hz).symm
  have htI : (t : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
  have hζz : ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) - z ≠ 0 := by
    rw [← cayleyRealToCircle_coe]
    refine sub_ne_zero.mpr fun h ↦ ?_
    have hnorm := congrArg norm h; rw [Circle.norm_coe] at hnorm
    exact (mem_ball_zero_iff.mp hz).ne' hnorm
  have htw : (t : ℂ) - Complex.I * (1 + z) / (1 - z) ≠ 0 := by
    rw [← cayleyDiskToUhp_def]
    intro h; have him := congrArg Complex.im h
    have hw : 0 < (cayleyDiskToUhp z).im := cayleyDiskToUhp_mapsTo hz
    simp at him; linarith
  rw [TauCeti.nevanlinnaKernel_def, cayleyDiskToUhp_def, cayleyRealToCircle_coe]
  field_simp [hz1, htI, hζz, htw]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Dual Nevanlinna–Herglotz kernel identity for `w` in the open upper half-plane and
`ζ ∈ Circle \ {1}`. -/
theorem nevanlinnaKernel_cayleyCircleToReal {w : ℂ} (hw : 0 < w.im) {ζ : Circle} (hζ : ζ ≠ 1) :
    TauCeti.nevanlinnaKernel w (cayleyCircleToReal ζ) =
      Complex.I * (((ζ : ℂ) + cayleyUhpToDisk w) / ((ζ : ℂ) - cayleyUhpToDisk w)) := by
  have h := nevanlinnaKernel_cayleyDiskToUhp (cayleyUhpToDisk_mapsTo hw) (cayleyCircleToReal ζ)
  rwa [cayleyDiskToUhp_cayleyUhpToDisk hw, cayleyRealToCircle_cayleyCircleToReal hζ] at h

/-- Chordal distance formula `‖cayleyRealToCircle t - 1‖ = 2 / √(1 + t ^ 2)`. -/
theorem norm_cayleyRealToCircle_sub_one (t : ℝ) :
    ‖(cayleyRealToCircle t : ℂ) - 1‖ = 2 / √(1 + t ^ 2) := by
  have htI : (t : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
  have hsub : (cayleyRealToCircle t : ℂ) - 1 = (-2 * Complex.I) / ((t : ℂ) + Complex.I) := by
    rw [cayleyRealToCircle_coe]; field_simp [htI]; ring
  have hden : ‖(t : ℂ) + Complex.I‖ = √(1 + t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
    ring_nf
  rw [hsub, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, hden]

/-- Uniform `O(1)` logarithmic comparison between `log (1 + |t|)` and
`log (1 / ‖cayleyRealToCircle t - 1‖)` on all of `ℝ`. -/
theorem abs_log_one_add_abs_sub_log_inv_norm_le (t : ℝ) :
    |Real.log (1 + |t|) - Real.log (1 / ‖(cayleyRealToCircle t : ℂ) - 1‖)| ≤ Real.log 4 := by
  have hsqrt_pos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ha_pos : 0 < 1 + |t| := by positivity
  rw [norm_cayleyRealToCircle_sub_one, one_div_div]
  have hupper : √(1 + t ^ 2) / 2 ≤ 1 + |t| := by
    have hsq : √(1 + t ^ 2) ≤ 1 + |t| := (sq_le_sq₀ hsqrt_pos.le ha_pos.le).mp <| by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_abs t, abs_nonneg t]
    linarith
  have hlower : (1 + |t|) / 4 ≤ √(1 + t ^ 2) / 2 := by
    have h1 : 1 + |t| ≤ 2 * √(1 + t ^ 2) := (sq_le_sq₀ ha_pos.le (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
    linarith
  have hge : 0 ≤ Real.log (1 + |t|) - Real.log (√(1 + t ^ 2) / 2) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) hupper)
  have hle : Real.log (1 + |t|) - Real.log (√(1 + t ^ 2) / 2) ≤ Real.log 4 := by
    have hlog := Real.log_le_log (by positivity) hlower
    rw [Real.log_div ha_pos.ne' (by norm_num)] at hlog; linarith
  rwa [abs_of_nonneg hge]

/-- Equivalence of logarithmic integrability on `ℝ` against a finite Borel measure before and
after pulling back the chordal singularity `1 / ‖ζ - 1‖` via `cayleyRealToCircle`. -/
theorem integrable_log_one_add_abs_iff_cayley (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ ↔
      Integrable (fun t : ℝ ↦ Real.log (1 / ‖(cayleyRealToCircle t : ℂ) - 1‖)) μ := by
  let d : ℝ → ℝ := fun t ↦
    Real.log (1 + |t|) - Real.log (1 / ‖(cayleyRealToCircle t : ℂ) - 1‖)
  have hnorm_ne : ∀ t : ℝ, ‖(cayleyRealToCircle t : ℂ) - 1‖ ≠ 0 := fun t ↦
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ cayleyRealToCircle_ne_one t (Circle.ext h))
  have hcont1 : Continuous fun t : ℝ ↦ Real.log (1 + |t|) :=
    (continuous_const.add continuous_abs).log fun t ↦ (by positivity : 0 < 1 + |t|).ne'
  have hcont2 : Continuous fun t : ℝ ↦ Real.log (1 / ‖(cayleyRealToCircle t : ℂ) - 1‖) :=
    (continuous_const.div
      ((continuous_circle_coe.comp cayleyRealToCircle_continuous).sub continuous_const).norm
      hnorm_ne).log fun t ↦ div_ne_zero one_ne_zero (hnorm_ne t)
  have hd_int : Integrable d μ :=
    Integrable.of_bound (hcont1.sub hcont2).aestronglyMeasurable (Real.log 4)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact abs_log_one_add_abs_sub_log_inv_norm_le t)
  exact ⟨fun h ↦ (h.sub hd_int).congr (Eventually.of_forall fun t ↦ by
      simp only [Pi.sub_apply, d]; ring),
    fun h ↦ (h.add hd_int).congr (Eventually.of_forall fun t ↦ by
      simp only [Pi.add_apply, d]; ring)⟩

end CayleyTransform

/-! ### Section 2: Multiplier Inversion and Rotation Conjugation -/

section MultiplierInversion

private lemma hasAngularDerivAt_one_iff_tendsto_cayley_slope {g : ℂ → ℂ} {α : ℝ}
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hα : α ≠ 0) :
    Complex.HasAngularDerivAt g 1 1 (α : ℂ) ↔
      ∀ c > 0, Tendsto (fun w ↦ (cayleyDiskToUhp ∘ g ∘ cayleyUhpToDisk) w / w)
        (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
  let f : ℂ → ℂ := cayleyDiskToUhp ∘ g ∘ cayleyUhpToDisk
  have hrat : ∀ w : ℂ, 0 < w.im →
      (1 - g (cayleyUhpToDisk w)) / (1 - cayleyUhpToDisk w) =
        (w + Complex.I) / (f w + Complex.I) := fun w hw ↦ by
    have hwI : w + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw.le
    have hfwI : f w + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg
      (cayleyDiskToUhp_mapsTo (hmaps (cayleyUhpToDisk_mapsTo hw))).le
    have h1z : 1 - cayleyUhpToDisk w = 2 * Complex.I / (w + Complex.I) := by
      rw [cayleyUhpToDisk_def]; field_simp [hwI]; ring
    have h1gz : 1 - g (cayleyUhpToDisk w) = 2 * Complex.I / (f w + Complex.I) := by
      rw [← cayleyUhpToDisk_cayleyDiskToUhp (hmaps (cayleyUhpToDisk_mapsTo hw))]
      change 1 - cayleyUhpToDisk (f w) = _
      rw [cayleyUhpToDisk_def]; field_simp [hfwI]; ring
    rw [h1gz, h1z]; field_simp [hwI, hfwI, Complex.I_ne_zero]
  simp only [Complex.hasAngularDerivAt_iff, norm_one, true_and]
  rw [Complex.hasNontangentialLimit_iff_tendsto_uhpSector norm_one]
  refine forall₂_congr fun c _ ↦ ?_
  have hinv_w : Tendsto (fun w : ℂ ↦ Complex.I / w)
      (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Complex.I)).mul
      (tendsto_inv₀_cobounded.mono_left (inf_le_left (b := 𝓟 (Complex.uhpSector c))))
  have hev_sec : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c), w ∈ Complex.uhpSector c :=
    Filter.mem_inf_of_right (mem_principal_self _)
  rw [tendsto_congr' (by
    filter_upwards [hev_sec] with w hw
    simpa only [one_mul, cayleyUhpToDisk_def] using hrat w (Complex.mem_uhpSector_iff.mp hw).1)]
  constructor
  · intro hlim
    have hinv : Tendsto (fun w : ℂ ↦ (f w + Complex.I) / (w + Complex.I))
        (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
      simpa only [inv_div, Complex.ofReal_inv] using hlim.inv₀ (Complex.ofReal_ne_zero.mpr hα)
    have hprod := (hinv.mul ((tendsto_const_nhds (x := (1 : ℂ))).add hinv_w)).sub hinv_w
    rw [add_zero, mul_one, sub_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_sec] with w hw
    have hw_im : 0 < w.im := (Complex.mem_uhpSector_iff.mp hw).1
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
    have hwI : w + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw_im.le
    field_simp [hw_ne, hwI]; ring
  · intro hslope
    have hquot := (hslope.add hinv_w).div ((tendsto_const_nhds (x := (1 : ℂ))).add hinv_w) (by simp)
    rw [add_zero, add_zero, div_one] at hquot
    have hstep : Tendsto (fun w : ℂ ↦ (f w + Complex.I) / (w + Complex.I))
        (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
      refine hquot.congr' ?_
      filter_upwards [hev_sec] with w hw
      have hw_im : 0 < w.im := (Complex.mem_uhpSector_iff.mp hw).1
      have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
      have hwI : w + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw_im.le
      simp only [Pi.div_apply, f]
      field_simp [hw_ne, hwI]
    simpa only [inv_div, Complex.ofReal_inv, inv_inv] using
      hstep.inv₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hα))

/-- **Multiplier inversion under the Cayley transform**: conjugating a hyperbolic disk self-map
`g` with Denjoy–Wolff point `1` and angular multiplier `α ∈ (0, 1)` by `cayleyDiskToUhp` yields
a holomorphic self-map `f` of the open upper half-plane whose Denjoy–Wolff point is `∞` and whose
non-tangential boundary slope at `∞` is `α⁻¹ > 1`. -/
theorem multiplier_inversion {g : ℂ → ℂ} {α : ℝ} (hg : Complex.IsHyperbolicDiskMap g 1 α) :
    let f : ℂ → ℂ := cayleyDiskToUhp ∘ g ∘ cayleyUhpToDisk
    DifferentiableOn ℂ f {w : ℂ | 0 < w.im} ∧
      MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} ∧
      (∀ w : ℂ, 0 < w.im → Tendsto (fun n ↦ f^[n] w) atTop (cobounded ℂ)) ∧
      1 < α⁻¹ ∧
      ∀ c > 0, Tendsto (fun w ↦ f w / w)
        (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
  intro f
  have hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} :=
    cayleyDiskToUhp_mapsTo.comp (hg.mapsTo.comp cayleyUhpToDisk_mapsTo)
  have hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} :=
    cayleyDiskToUhp_differentiableOn.comp
      (hg.differentiableOn.comp cayleyUhpToDisk_differentiableOn cayleyUhpToDisk_mapsTo)
      (hg.mapsTo.comp cayleyUhpToDisk_mapsTo)
  have hiter : ∀ (n : ℕ) {w : ℂ}, 0 < w.im →
      f^[n] w = cayleyDiskToUhp (g^[n] (cayleyUhpToDisk w)) := by
    intro n; induction n with
    | zero => intro w hw; exact (cayleyDiskToUhp_cayleyUhpToDisk hw).symm
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hw]
      simp only [f, Function.comp_apply,
        cayleyUhpToDisk_cayleyDiskToUhp (hg.mapsTo.iterate n (cayleyUhpToDisk_mapsTo hw))]
  have hf_dw : ∀ w : ℂ, 0 < w.im → Tendsto (fun n ↦ f^[n] w) atTop (cobounded ℂ) := fun w hw ↦ by
    have hz₀ := cayleyUhpToDisk_mapsTo hw
    have hgn : Tendsto (fun n ↦ g^[n] (cayleyUhpToDisk w)) atTop (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hg.tendsto_iterate hz₀,
        Eventually.of_forall fun n ↦ ne_one_of_mem_ball (hg.mapsTo.iterate n hz₀)⟩
    exact (TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.comp hgn).congr fun n ↦
      (hiter n hw).symm
  exact ⟨hf_diff, hf_maps, hf_dw, one_lt_inv_iff₀.mpr ⟨hg.alpha_pos, hg.alpha_lt_one⟩,
    (hasAngularDerivAt_one_iff_tendsto_cayley_slope hg.mapsTo hg.alpha_pos.ne').mp
      hg.hasAngularDerivAt⟩

/-- Conjugating a holomorphic disk self-map by the rotation `z ↦ conj τ * z` transfers a
hyperbolic Denjoy–Wolff point `τ ∈ sphere 0 1` to `1` while preserving the angular multiplier. -/
theorem isHyperbolicDiskMap_conj_rotation {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hτ : τ ∈ sphere (0 : ℂ) 1) :
    Complex.IsHyperbolicDiskMap (fun z ↦ starRingEnd ℂ τ * g (τ * z)) 1 α ↔
      Complex.IsHyperbolicDiskMap g τ α := by
  have hτn : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hτ_ne : τ ≠ 0 := fun h ↦ by simp [h] at hτn
  have hmul_conj : starRingEnd ℂ τ * τ = 1 := by rw [Complex.conj_mul', hτn]; norm_num
  have hconj_mul : τ * starRingEnd ℂ τ = 1 := by rw [mul_comm, hmul_conj]
  have hrot_maps : MapsTo (fun z : ℂ ↦ τ * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hτn, one_mul]; exact mem_ball_zero_iff.mp hz
  have hrotInv_maps :
      MapsTo (fun z : ℂ ↦ starRingEnd ℂ τ * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτn, one_mul]
    exact mem_ball_zero_iff.mp hz
  let gtilde : ℂ → ℂ := fun z ↦ starRingEnd ℂ τ * g (τ * z)
  have hdiff_iff :
      DifferentiableOn ℂ gtilde (ball (0 : ℂ) 1) ↔ DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ⟨fun h ↦ ((h.comp ((differentiableOn_const _).mul differentiableOn_id)
        hrotInv_maps).const_mul τ).congr fun z _ ↦ by
        simp only [gtilde, Function.comp_apply, Pi.mul_apply, id_eq]
        rw [← mul_assoc, hconj_mul, one_mul, ← mul_assoc, hconj_mul, one_mul],
      fun h ↦ (h.comp ((differentiableOn_const _).mul differentiableOn_id) hrot_maps).const_mul _⟩
  have hmaps_iff :
      MapsTo gtilde (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ↔
        MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    ⟨fun h z hz ↦ by
        have h2 := hrot_maps (h (hrotInv_maps hz))
        dsimp only [gtilde] at h2
        rwa [← mul_assoc, hconj_mul, one_mul, ← mul_assoc, hconj_mul, one_mul] at h2,
      fun h z hz ↦ hrotInv_maps (h (hrot_maps hz))⟩
  have hang_iff :
      Complex.HasAngularDerivAt gtilde 1 1 (α : ℂ) ↔
        Complex.HasAngularDerivAt g τ τ (α : ℂ) := by
    simp only [Complex.hasAngularDerivAt_iff, norm_one, hτn, true_and]
    rw [Complex.hasNontangentialLimit_iff_tendsto_uhpSector norm_one,
      Complex.hasNontangentialLimit_iff_tendsto_uhpSector hτn]
    refine forall₂_congr fun c _ ↦ tendsto_congr fun w ↦ ?_
    dsimp only [gtilde]
    have hnum : (1 : ℂ) - starRingEnd ℂ τ * g (τ * (1 * ((w - Complex.I) / (w + Complex.I)))) =
        starRingEnd ℂ τ * (τ - g (τ * ((w - Complex.I) / (w + Complex.I)))) := by
      rw [one_mul, mul_sub, hmul_conj]
    have hden : (1 : ℂ) - 1 * ((w - Complex.I) / (w + Complex.I)) =
        starRingEnd ℂ τ * (τ - τ * ((w - Complex.I) / (w + Complex.I))) := by
      rw [one_mul, mul_sub, hmul_conj, ← mul_assoc, hmul_conj, one_mul]
    rw [hnum, hden, mul_div_mul_left _ _ (by simp [hτ_ne])]
  exact ⟨fun h ↦ (Complex.isHyperbolicDiskMap_iff_hasAngularDerivAt
      (hdiff_iff.mp h.differentiableOn) (hmaps_iff.mp h.mapsTo)).mpr
      ⟨hang_iff.mp h.hasAngularDerivAt, h.alpha_lt_one⟩,
    fun h ↦ (Complex.isHyperbolicDiskMap_iff_hasAngularDerivAt
      (hdiff_iff.mpr h.differentiableOn) (hmaps_iff.mpr h.mapsTo)).mpr
      ⟨hang_iff.mpr h.hasAngularDerivAt, h.alpha_lt_one⟩⟩

/-- Rotation conjugation on the unit disk preserves `Complex.HasExtremalHyperbolicRate`. -/
theorem hasExtremalHyperbolicRate_conj_rotation {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hτ : τ ∈ sphere (0 : ℂ) 1) (hg : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    Complex.HasExtremalHyperbolicRate (fun z ↦ starRingEnd ℂ τ * g (τ * z)) α ↔
      Complex.HasExtremalHyperbolicRate g α := by
  have hτn : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hmul_conj : starRingEnd ℂ τ * τ = 1 := by rw [Complex.conj_mul', hτn]; norm_num
  have hconj_mul : τ * starRingEnd ℂ τ = 1 := by rw [mul_comm, hmul_conj]
  let e : ℂ → ℂ := fun z ↦ starRingEnd ℂ τ * z
  have he_bij : BijOn e (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    ⟨fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz ⊢; simpa [e, norm_mul, Complex.norm_conj, hτn] using hz,
      fun _ _ _ _ h ↦ by
        have h1 := congrArg (τ * ·) h; dsimp only [e] at h1
        rwa [← mul_assoc, ← mul_assoc, hconj_mul, one_mul, one_mul] at h1,
      fun w hw ↦ ⟨τ * w, by rw [mem_ball_zero_iff] at hw ⊢; simpa [norm_mul, hτn] using hw,
        by dsimp only [e]; rw [← mul_assoc, hmul_conj, one_mul]⟩⟩
  rw [Complex.hasExtremalHyperbolicRate_iff, Complex.hasExtremalHyperbolicRate_iff]
  exact (Complex.hasExtremalHyperbolicRateOn_iff_of_biholomorph
    Complex.isHyperbolicDomain_ball_zero_one Complex.isHyperbolicDomain_ball_zero_one
    ((differentiableOn_const _).mul differentiableOn_id) he_bij hg fun z _ ↦ by
      simp only [Pi.mul_apply, id_eq]; rw [← mul_assoc, hconj_mul, one_mul]).symm

end MultiplierInversion

/-! ### Section 3: The Disk Herglotz Criterion -/

section HerglotzCriterion

/-- Canonical disk Herglotz representation for a hyperbolic holomorphic self-map `g` with
Denjoy–Wolff point `τ ∈ ∂𝔻`, angular multiplier `α`, real shift `b`, and finite Borel measure
`σ` on `Circle` charging no mass to `{τ}`. -/
def HasDiskHerglotzRep (g : ℂ → ℂ) (τ : ℂ) (α : ℝ) (b : ℝ) (σ : Measure Circle) : Prop :=
  IsFiniteMeasure σ ∧
  (∀ hτ : τ ∈ sphere (0 : ℂ) 1, σ {⟨τ, hτ⟩} = 0) ∧
  ∀ z ∈ ball (0 : ℂ) 1,
    (1 + starRingEnd ℂ τ * g z) / (1 - starRingEnd ℂ τ * g z) =
      (α⁻¹ : ℂ) * ((1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z)) +
        Complex.I * (b : ℂ) + σ.herglotzTransform z

/-- Defining formula for `HasDiskHerglotzRep`. -/
theorem hasDiskHerglotzRep_def (g : ℂ → ℂ) (τ : ℂ) (α b : ℝ) (σ : Measure Circle) :
    HasDiskHerglotzRep g τ α b σ ↔
      IsFiniteMeasure σ ∧
      (∀ hτ : τ ∈ sphere (0 : ℂ) 1, σ {⟨τ, hτ⟩} = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (1 + starRingEnd ℂ τ * g z) / (1 - starRingEnd ℂ τ * g z) =
          (α⁻¹ : ℂ) * ((1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z)) +
            Complex.I * (b : ℂ) + σ.herglotzTransform z :=
  Iff.rfl

/-- Characterization of `HasDiskHerglotzRep`. -/
@[simp, grind =]
theorem hasDiskHerglotzRep_iff {g : ℂ → ℂ} {τ : ℂ} {α b : ℝ} {σ : Measure Circle} :
    HasDiskHerglotzRep g τ α b σ ↔
      IsFiniteMeasure σ ∧
      (∀ hτ : τ ∈ sphere (0 : ℂ) 1, σ {⟨τ, hτ⟩} = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (1 + starRingEnd ℂ τ * g z) / (1 - starRingEnd ℂ τ * g z) =
          (α⁻¹ : ℂ) * ((1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z)) +
            Complex.I * (b : ℂ) + σ.herglotzTransform z :=
  Iff.rfl

private lemma restrict_compl_singleton_eq {σ : Measure Circle} {τ₀ : Circle}
    (hτ₀ : σ {τ₀} = 0) :
    σ.restrict ({τ₀} : Set Circle)ᶜ = σ :=
  Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using hτ₀)

/-- When `σ {τ₀} = 0`, the Herglotz transform of `σ` equals the integral over `Circle \ {τ₀}`. -/
theorem herglotzTransform_eq_setIntegral_compl_singleton {σ : Measure Circle} {τ₀ : Circle}
    (hτ₀ : σ {τ₀} = 0) (z : ℂ) :
    σ.herglotzTransform z =
      ∫ ζ in ({τ₀} : Set Circle)ᶜ, ((ζ : ℂ) + z) / ((ζ : ℂ) - z) ∂σ := by
  rw [σ.herglotzTransform_def, restrict_compl_singleton_eq hτ₀]

/-- When `σ {τ₀} = 0`, integrability over `Circle \ {τ₀}` agrees with integrability over
`Circle`. -/
theorem integrableOn_compl_singleton_iff {E : Type*} [NormedAddCommGroup E] {σ : Measure Circle}
    {τ₀ : Circle} (hτ₀ : σ {τ₀} = 0) {F : Circle → E} :
    IntegrableOn F ({τ₀} : Set Circle)ᶜ σ ↔ Integrable F σ := by
  rw [IntegrableOn, restrict_compl_singleton_eq hτ₀]

private lemma eq_of_hasDiskHerglotzRep {g : ℂ → ℂ} {τ : ℂ} {α b₁ b₂ : ℝ}
    {σ₁ σ₂ : Measure Circle} (h₁ : HasDiskHerglotzRep g τ α b₁ σ₁)
    (h₂ : HasDiskHerglotzRep g τ α b₂ σ₂) :
    b₁ = b₂ ∧ σ₁ = σ₂ := by
  have _ : IsFiniteMeasure σ₁ := h₁.1
  have _ : IsFiniteMeasure σ₂ := h₂.1
  obtain ⟨hb0, hσ⟩ := Measure.eq_zero_and_eq_of_herglotzTransform_eq (μ := σ₁) (ν := σ₂)
    (β := b₂ - b₁) fun z hz ↦ by
      have heq := (h₁.2.2 z hz).symm.trans (h₂.2.2 z hz)
      push_cast; linear_combination heq
  exact ⟨by linarith, hσ⟩

private lemma herglotz_criterion_one {g : ℂ → ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g 1 α) :
    ∃ b : ℝ, ∃ σ : Measure Circle,
      HasDiskHerglotzRep g 1 α b σ ∧
      (Complex.HasExtremalHyperbolicRate g α ↔
        Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - 1‖)) σ) := by
  obtain ⟨hf_diff, hf_maps, _, hlam, hslope⟩ := multiplier_inversion hg
  obtain ⟨a, μ, hμ, hf_rep⟩ :=
    Complex.uhp_exists_nevanlinna_of_tendsto_slope hf_diff hf_maps hslope
  have _ : IsFiniteMeasure μ := hμ
  let σ : Measure Circle := μ.map cayleyRealToCircle
  have hσ_fin : IsFiniteMeasure σ := Measure.isFiniteMeasure_map μ cayleyRealToCircle
  have hσ1 : σ {1} = 0 := by
    rw [Measure.map_apply cayleyRealToCircle_measurable (measurableSet_singleton 1),
      show cayleyRealToCircle ⁻¹' ({1} : Set Circle) = ∅ by
        ext t; simp [cayleyRealToCircle_ne_one t],
      measure_empty]
  have hrep : HasDiskHerglotzRep g 1 α (-a) σ := by
    refine ⟨hσ_fin, fun h1 ↦ by rwa [show (⟨(1 : ℂ), h1⟩ : Circle) = 1 from Circle.ext rfl],
      fun z hz ↦ ?_⟩
    have hfw := hf_rep (cayleyDiskToUhp z) (cayleyDiskToUhp_mapsTo hz)
    simp only [Function.comp_apply, cayleyUhpToDisk_cayleyDiskToUhp hz] at hfw
    have hint_eq : ∫ t : ℝ, TauCeti.nevanlinnaKernel (cayleyDiskToUhp z) t ∂μ =
        Complex.I * σ.herglotzTransform z := by
      calc ∫ t : ℝ, TauCeti.nevanlinnaKernel (cayleyDiskToUhp z) t ∂μ
          = ∫ t : ℝ, Complex.I * (((cayleyRealToCircle t : ℂ) + z) /
              ((cayleyRealToCircle t : ℂ) - z)) ∂μ :=
            integral_congr_ae (Eventually.of_forall fun t ↦ nevanlinnaKernel_cayleyDiskToUhp hz t)
        _ = Complex.I * ∫ t : ℝ, ((cayleyRealToCircle t : ℂ) + z) /
              ((cayleyRealToCircle t : ℂ) - z) ∂μ := integral_const_mul _ _
        _ = Complex.I * σ.herglotzTransform z := by
            rw [σ.herglotzTransform_def, integral_map cayleyRealToCircle_measurable.aemeasurable
              (continuous_herglotzKernel hz).aestronglyMeasurable]
    rw [hint_eq, cayleyDiskToUhp_def, cayleyDiskToUhp_def, Complex.ofReal_inv] at hfw
    have h1 : (-Complex.I) * (Complex.I * (1 + g z) / (1 - g z)) = (1 + g z) / (1 - g z) := by
      rw [← mul_div_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have h2 : (-Complex.I) * ((α : ℂ)⁻¹ * (Complex.I * (1 + z) / (1 - z))) =
        (α : ℂ)⁻¹ * ((1 + z) / (1 - z)) := by
      rw [mul_left_comm (-Complex.I), ← mul_div_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I,
        neg_neg, one_mul]
    have h3 : (-Complex.I) * (Complex.I * σ.herglotzTransform z) = σ.herglotzTransform z := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have hmul := congrArg ((-Complex.I) * ·) hfw
    rw [mul_add (-Complex.I), mul_add (-Complex.I), h1, h2, h3] at hmul
    simp only [map_one, one_mul, Complex.ofReal_neg] at hmul ⊢
    linear_combination hmul
  have hext : Complex.HasExtremalHyperbolicRate g α ↔
      Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - 1‖)) σ := by
    have h1 : Complex.HasExtremalHyperbolicRate g α ↔
        Complex.HasExtremalHyperbolicRateOn {w : ℂ | 0 < w.im}
          (cayleyDiskToUhp ∘ g ∘ cayleyUhpToDisk) α := by
      rw [Complex.hasExtremalHyperbolicRate_iff]
      exact Complex.hasExtremalHyperbolicRateOn_iff_of_biholomorph
        Complex.isHyperbolicDomain_ball_zero_one Complex.isHyperbolicDomain_upperHalfPlane
        cayleyDiskToUhp_differentiableOn cayleyDiskToUhp_bijOn hg.mapsTo fun z hz ↦ by
          simp only [Function.comp_apply, cayleyUhpToDisk_cayleyDiskToUhp hz]
    have h2 : Complex.HasExtremalHyperbolicRateOn {w : ℂ | 0 < w.im}
        (cayleyDiskToUhp ∘ g ∘ cayleyUhpToDisk) α ↔
        Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ := by
      simpa only [inv_inv] using Complex.uhp_hasExtremalHyperbolicRateOn_iff_integrable_log
        hf_diff hf_maps hlam hslope hf_rep
    have h4 : Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - 1‖)) σ ↔
        Integrable (fun t : ℝ ↦ Real.log (1 / ‖(cayleyRealToCircle t : ℂ) - 1‖)) μ :=
      integrable_map_measure (measurable_log_inv_norm_sub 1).aestronglyMeasurable
        cayleyRealToCircle_measurable.aemeasurable
    exact h1.trans (h2.trans ((integrable_log_one_add_abs_iff_cayley μ).trans h4.symm))
  exact ⟨-a, σ, hrep, hext⟩

/-- **Disk Herglotz criterion**: every hyperbolic holomorphic self-map `g` of the open unit disk
with Denjoy–Wolff point `τ ∈ ∂𝔻` and angular multiplier `α ∈ (0, 1)` admits a disk Herglotz
representation `(b, σ)` with `σ` finite and `σ {τ} = 0`, and `g` has an extremal hyperbolic rate
if and only if `ζ ↦ log (1 / ‖ζ - τ‖)` is `σ`-integrable. -/
theorem herglotz_criterion {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α) :
    ∃ b : ℝ, ∃ σ : Measure Circle,
      HasDiskHerglotzRep g τ α b σ ∧
      (Complex.HasExtremalHyperbolicRate g α ↔
        Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖)) σ) := by
  have hτ : τ ∈ sphere (0 : ℂ) 1 := hg.mem_sphere
  have hτn : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hτ_ne : τ ≠ 0 := fun h ↦ by simp [h] at hτn
  have hconj_mul : τ * starRingEnd ℂ τ = 1 := by rw [mul_comm, Complex.conj_mul', hτn]; norm_num
  let τ₀ : Circle := ⟨τ, hτ⟩
  obtain ⟨b, σtilde, hrep_tilde, hext_tilde⟩ :=
    herglotz_criterion_one ((isHyperbolicDiskMap_conj_rotation hτ).mpr hg)
  have _ : IsFiniteMeasure σtilde := hrep_tilde.1
  let rot : Circle → Circle := fun ξ ↦ τ₀ * ξ
  have hrot_cont : Continuous rot := continuous_const.mul continuous_id
  let σ : Measure Circle := σtilde.map rot
  have hσ_null : ∀ hτ' : τ ∈ sphere (0 : ℂ) 1, σ {⟨τ, hτ'⟩} = 0 := fun hτ' ↦ by
    rw [show (⟨τ, hτ'⟩ : Circle) = τ₀ from Circle.ext rfl,
      Measure.map_apply hrot_cont.measurable (measurableSet_singleton τ₀),
      show rot ⁻¹' ({τ₀} : Set Circle) = {1} by ext ξ; simp [rot]]
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hσ1 := hrep_tilde.2.1 h1
    rwa [show (⟨(1 : ℂ), h1⟩ : Circle) = 1 from Circle.ext rfl] at hσ1
  have hrep : HasDiskHerglotzRep g τ α b σ := by
    refine ⟨Measure.isFiniteMeasure_map σtilde rot, hσ_null, fun z hz ↦ ?_⟩
    have hu : starRingEnd ℂ τ * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτn, one_mul]
      exact mem_ball_zero_iff.mp hz
    have htilde_u := hrep_tilde.2.2 (starRingEnd ℂ τ * z) hu
    simp only [map_one, one_mul] at htilde_u
    rw [← mul_assoc, hconj_mul, one_mul] at htilde_u
    have hherg : σ.herglotzTransform z = σtilde.herglotzTransform (starRingEnd ℂ τ * z) := by
      rw [σ.herglotzTransform_def, σtilde.herglotzTransform_def,
        integral_map hrot_cont.measurable.aemeasurable
          (continuous_herglotzKernel hz).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ξ : Circle ↦ ?_)
      change (τ * (ξ : ℂ) + z) / (τ * (ξ : ℂ) - z) =
        ((ξ : ℂ) + starRingEnd ℂ τ * z) / ((ξ : ℂ) - starRingEnd ℂ τ * z)
      have hnum : τ * (ξ : ℂ) + z = τ * ((ξ : ℂ) + starRingEnd ℂ τ * z) := by
        rw [mul_add, ← mul_assoc, hconj_mul, one_mul]
      have hden : τ * (ξ : ℂ) - z = τ * ((ξ : ℂ) - starRingEnd ℂ τ * z) := by
        rw [mul_sub, ← mul_assoc, hconj_mul, one_mul]
      rw [hnum, hden, mul_div_mul_left _ _ hτ_ne]
    rwa [hherg]
  have hext : Complex.HasExtremalHyperbolicRate g α ↔
      Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖)) σ := by
    have h2 : Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖)) σ ↔
        Integrable (fun ξ : Circle ↦ Real.log (1 / ‖((rot ξ : Circle) : ℂ) - τ‖)) σtilde :=
      integrable_map_measure (measurable_log_inv_norm_sub τ).aestronglyMeasurable
        hrot_cont.measurable.aemeasurable
    have h3 : (fun ξ : Circle ↦ Real.log (1 / ‖((rot ξ : Circle) : ℂ) - τ‖)) =
        fun ξ : Circle ↦ Real.log (1 / ‖(ξ : ℂ) - 1‖) := by
      funext ξ
      have hcoe : ((rot ξ : Circle) : ℂ) - τ = τ * ((ξ : ℂ) - 1) := by
        change τ * (ξ : ℂ) - τ = τ * ((ξ : ℂ) - 1); ring
      rw [hcoe, norm_mul, hτn, one_mul]
    rw [h3] at h2
    exact (hasExtremalHyperbolicRate_conj_rotation hτ hg.mapsTo).symm.trans
      (hext_tilde.trans h2.symm)
  exact ⟨b, σ, hrep, hext⟩

/-- Existence and uniqueness of the canonical disk Herglotz representation `(b, σ)` for any
hyperbolic holomorphic self-map of the open unit disk. -/
theorem existsUnique_hasDiskHerglotzRep {g : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α) :
    ∃! p : ℝ × Measure Circle, HasDiskHerglotzRep g τ α p.1 p.2 := by
  obtain ⟨b, σ, hrep, _⟩ := herglotz_criterion hg
  refine ⟨⟨b, σ⟩, hrep, ?_⟩
  rintro ⟨b', σ'⟩ hrep'
  obtain ⟨hb, hσ⟩ := eq_of_hasDiskHerglotzRep hrep' hrep
  exact Prod.ext hb hσ

/-- Disk Herglotz criterion stated for any pair `(b, σ)` satisfying `HasDiskHerglotzRep`. -/
theorem herglotz_criterion_of_rep {g : ℂ → ℂ} {τ : ℂ} {α b : ℝ} {σ : Measure Circle}
    (hg : Complex.IsHyperbolicDiskMap g τ α) (hrep : HasDiskHerglotzRep g τ α b σ) :
    Complex.HasExtremalHyperbolicRate g α ↔
      Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖)) σ := by
  obtain ⟨_, σ₀, hrep₀, hext₀⟩ := herglotz_criterion hg
  obtain ⟨_, hσ⟩ := eq_of_hasDiskHerglotzRep hrep hrep₀
  rwa [hσ]

/-- Set-integral form of the disk Herglotz criterion over `Circle \ {τ}`. -/
theorem herglotz_criterion_of_rep_integrableOn {g : ℂ → ℂ} {τ : ℂ} {α b : ℝ} {σ : Measure Circle}
    (hg : Complex.IsHyperbolicDiskMap g τ α) (hrep : HasDiskHerglotzRep g τ α b σ) :
    Complex.HasExtremalHyperbolicRate g α ↔
      IntegrableOn (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖))
        ({⟨τ, hg.mem_sphere⟩} : Set Circle)ᶜ σ := by
  rw [integrableOn_compl_singleton_iff (hrep.2.1 hg.mem_sphere)]
  exact herglotz_criterion_of_rep hg hrep

end HerglotzCriterion

/-! ### Section 4: Converse Realization from Herglotz Data -/

section ConverseRealization

private lemma norm_nevanlinnaKernel_div_le {c : ℝ} {w : ℂ} (hw : w ∈ Complex.uhpSector c)
    (t : ℝ) :
    ‖TauCeti.nevanlinnaKernel w t / w‖ ≤
      w.im⁻¹ ^ 2 + min (|t| / w.im) (2 * √(1 + c ^ 2)) := by
  have hw_im : 0 < w.im := (Complex.mem_uhpSector_iff.mp hw).1
  have hw_re : |w.re| < c * w.im := (Complex.mem_uhpSector_iff.mp hw).2
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hw_ge : w.im ≤ ‖w‖ := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
  have hw_le : ‖w‖ ≤ √(1 + c ^ 2) * w.im :=
    (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp <| by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
      have hre2 : w.re ^ 2 ≤ (c * w.im) ^ 2 := by
        rw [← sq_abs w.re]
        exact (sq_le_sq₀ (abs_nonneg _) (by linarith [abs_nonneg w.re])).mpr hw_re.le
      nlinarith
  have htw_im : w.im ≤ ‖(t : ℂ) - w‖ := by
    simpa [abs_of_pos hw_im] using Complex.abs_im_le_norm ((t : ℂ) - w)
  have hnum : ‖(1 : ℂ) + (t : ℂ) * w‖ ≤ 1 + |t| * ‖w‖ :=
    (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
  rw [TauCeti.nevanlinnaKernel_def, div_div, norm_div, norm_mul]
  have hsqrt1 : 1 ≤ √(1 + c ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg c])
  have h1 : 1 / (‖(t : ℂ) - w‖ * ‖w‖) ≤ w.im⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div, one_div_le_one_div
      (mul_pos (lt_of_lt_of_le hw_im htw_im) (lt_of_lt_of_le hw_im hw_ge))
      (sq_pos_of_pos hw_im), sq]
    exact mul_le_mul htw_im hw_ge hw_im.le (norm_nonneg _)
  have hsplit : ‖(1 : ℂ) + (t : ℂ) * w‖ / (‖(t : ℂ) - w‖ * ‖w‖) ≤
      w.im⁻¹ ^ 2 + |t| * ‖w‖ / (‖(t : ℂ) - w‖ * ‖w‖) :=
    (div_le_div_of_nonneg_right hnum (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (by rw [add_div]; exact add_le_add h1 le_rfl)
  refine hsplit.trans (add_le_add le_rfl ?_)
  rw [mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw_ne)]
  rcases le_or_gt |t| (2 * ‖w‖) with ht | ht
  · rw [min_eq_left (by rw [div_le_iff₀ hw_im]; linarith)]
    exact div_le_div_of_nonneg_left (abs_nonneg t) hw_im htw_im
  · have htw_t : |t| / 2 ≤ ‖(t : ℂ) - w‖ := by
      have h1' := norm_sub_norm_le (t : ℂ) w
      rw [Complex.norm_real, Real.norm_eq_abs] at h1'; linarith
    refine le_trans (b := 2) (by
      rw [div_le_iff₀ (lt_of_lt_of_le (by linarith [hw_im, hw_ge]) htw_t)]; linarith)
      (le_min (by rw [le_div_iff₀ hw_im]; linarith) (by linarith))

private lemma tendsto_integral_nevanlinnaKernel_div_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : ℝ) :
    Tendsto (fun w : ℂ ↦ (∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ) / w)
      (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 0) := by
  let B : ℝ → ℝ → ℝ := fun y t ↦ y⁻¹ ^ 2 + min (|t| / y) (2 * √(1 + c ^ 2))
  have hB_cont : ∀ y : ℝ, Continuous (B y) := fun y ↦
    continuous_const.add (((continuous_abs : Continuous fun t : ℝ ↦ |t|).div_const y).min
      continuous_const)
  have hB_lim : Tendsto (fun y : ℝ ↦ ∫ t : ℝ, B y t ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (F := B) (f := fun _ : ℝ ↦ (0 : ℝ)) (bound := fun _ : ℝ ↦ 1 + 2 * √(1 + c ^ 2))
      (l := atTop) (μ := μ)
      (Eventually.of_forall fun y ↦ (hB_cont y).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
        refine Eventually.of_forall fun t ↦ ?_
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
        rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
          (le_min (div_nonneg (abs_nonneg t) hy_pos.le) (by positivity)))]
        have hinv : y⁻¹ ^ 2 ≤ 1 := by
          have := inv_le_one_of_one_le₀ hy; nlinarith [inv_nonneg.mpr hy_pos.le]
        exact add_le_add hinv (min_le_right _ _))
      (integrable_const _)
      (Eventually.of_forall fun t ↦ by
        have h1 : Tendsto (fun y : ℝ ↦ y⁻¹ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ ↦ y⁻¹) atTop (𝓝 0)).pow 2
        have h3 : Tendsto (fun y : ℝ ↦ min (|t| / y) (2 * √(1 + c ^ 2))) atTop (𝓝 0) := by
          have hdiv := (tendsto_const_nhds (x := |t|)).div_atTop
            (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
          simpa [min_eq_left (show (0 : ℝ) ≤ 2 * √(1 + c ^ 2) by positivity)] using
            hdiv.min (tendsto_const_nhds (x := 2 * √(1 + c ^ 2)))
        simpa [B] using h1.add h3)
  refine squeeze_zero_norm' ?_ (hB_lim.comp (Complex.tendsto_im_atTop_of_cobounded_uhpSector c))
  filter_upwards [Filter.mem_inf_of_right (mem_principal_self (Complex.uhpSector c))] with w hw
  have hw_im : 0 < w.im := (Complex.mem_uhpSector_iff.mp hw).1
  have hint_B : Integrable (B w.im) μ :=
    Integrable.of_bound (hB_cont w.im).aestronglyMeasurable (w.im⁻¹ ^ 2 + 2 * √(1 + c ^ 2))
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
          (le_min (div_nonneg (abs_nonneg t) hw_im.le) (by positivity)))]
        exact add_le_add le_rfl (min_le_right _ _))
  calc ‖(∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ) / w‖
      = ‖∫ t : ℝ, TauCeti.nevanlinnaKernel w t / w ∂μ‖ := by rw [integral_div]
    _ ≤ ∫ t : ℝ, ‖TauCeti.nevanlinnaKernel w t / w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, B w.im t ∂μ :=
        integral_mono ((TauCeti.integrable_nevanlinnaKernel hw_im μ).div_const w).norm
          hint_B (norm_nevanlinnaKernel_div_le hw)

/-- **Converse realization from Herglotz data**: given `α ∈ (0, 1)`, `b ∈ ℝ`, and a finite Borel
measure `σ` on `Circle` with `σ {1} = 0`, there exists a genuine hyperbolic holomorphic self-map
`g` of the open unit disk with Denjoy–Wolff point `1`, angular multiplier `α`, and disk Herglotz
representation `(b, σ)`. -/
theorem exists_isHyperbolicDiskMap_of_herglotzData {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (b : ℝ) (σ : Measure Circle) [IsFiniteMeasure σ] (hσ1 : σ {1} = 0) :
    ∃ g : ℂ → ℂ, Complex.IsHyperbolicDiskMap g 1 α ∧ HasDiskHerglotzRep g 1 α b σ := by
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  let p : ℂ → ℂ := fun z ↦
    (α⁻¹ : ℂ) * ((1 + z) / (1 - z)) + Complex.I * (b : ℂ) + σ.herglotzTransform z
  let g : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + 1)
  have hp_re_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (p z).re := fun z hz ↦ by
    have h1 : 0 < ((1 + z) / (1 - z)).re := by
      have him : 0 < (cayleyDiskToUhp z).im := cayleyDiskToUhp_mapsTo hz
      rwa [cayleyDiskToUhp_def, mul_div_assoc, Complex.I_mul_im] at him
    have h2 : 0 ≤ (σ.herglotzTransform z).re := σ.re_herglotzTransform_nonneg hz
    have h3 : (p z).re = α⁻¹ * ((1 + z) / (1 - z)).re + (σ.herglotzTransform z).re := by
      dsimp only [p]
      rw [← Complex.ofReal_inv]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_self, sub_zero, add_zero]
    rw [h3]; nlinarith [inv_pos.mpr hα0]
  have hp_add_ne : ∀ z ∈ ball (0 : ℂ) 1, p z + 1 ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [hp_re_pos z hz]
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; dsimp only [g]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hp_add_ne z hz))]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    linarith [hp_re_pos z hz]
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z) / (1 - z)) (ball (0 : ℂ) 1) :=
      ((differentiableOn_const 1).add differentiableOn_id).div
        ((differentiableOn_const 1).sub differentiableOn_id) fun z hz h0 ↦
          ne_one_of_mem_ball hz (sub_eq_zero.mp h0).symm
    have hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1) :=
      ((h1.const_mul (α⁻¹ : ℂ)).add (differentiableOn_const _)).add
        σ.differentiableOn_herglotzTransform
    exact (hp_diff.sub (differentiableOn_const 1)).div
      (hp_diff.add (differentiableOn_const 1)) hp_add_ne
  have hg_cayley : ∀ z ∈ ball (0 : ℂ) 1, (1 + g z) / (1 - g z) = p z := fun z hz ↦ by
    have hne := hp_add_ne z hz; dsimp only [g]; field_simp [hne]; ring
  have hrep : HasDiskHerglotzRep g 1 α b σ :=
    ⟨inferInstance, fun h1 ↦ by rwa [show (⟨(1 : ℂ), h1⟩ : Circle) = 1 from Circle.ext rfl],
      fun z hz ↦ by simpa only [map_one, one_mul] using hg_cayley z hz⟩
  let f : ℂ → ℂ := cayleyDiskToUhp ∘ g ∘ cayleyUhpToDisk
  let μ : Measure ℝ := σ.map cayleyCircleToReal
  have _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map σ cayleyCircleToReal
  have hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = ((-b : ℝ) : ℂ) + (α⁻¹ : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ :=
    fun w hw ↦ by
      have hfw : f w = Complex.I * p (cayleyUhpToDisk w) := by
        simp only [f, Function.comp_apply, cayleyDiskToUhp_def, mul_div_assoc,
          hg_cayley _ (cayleyUhpToDisk_mapsTo hw)]
      have hint : Complex.I * σ.herglotzTransform (cayleyUhpToDisk w) =
          ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ := by
        calc Complex.I * σ.herglotzTransform (cayleyUhpToDisk w)
            = ∫ ζ : Circle, Complex.I *
                (((ζ : ℂ) + cayleyUhpToDisk w) / ((ζ : ℂ) - cayleyUhpToDisk w)) ∂σ := by
              rw [σ.herglotzTransform_def, integral_const_mul]
          _ = ∫ ζ : Circle, TauCeti.nevanlinnaKernel w (cayleyCircleToReal ζ) ∂σ := by
              refine integral_congr_ae ?_
              filter_upwards [show ∀ᵐ ζ ∂σ, ζ ≠ 1 by rw [ae_iff]; simpa using hσ1] with ζ hζ
              exact (nevanlinnaKernel_cayleyCircleToReal hw hζ).symm
          _ = ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ :=
              (integral_map cayleyCircleToReal_measurable.aemeasurable
                (TauCeti.continuous_nevanlinnaKernel hw.ne').aestronglyMeasurable).symm
      rw [hfw]; dsimp only [p]
      rw [mul_add, mul_add, hint, ← mul_assoc, mul_comm Complex.I (α⁻¹ : ℂ), mul_assoc,
        ← mul_div_assoc, ← cayleyDiskToUhp_def, cayleyDiskToUhp_cayleyUhpToDisk hw, ← mul_assoc,
        Complex.I_mul_I]
      simp only [Complex.ofReal_neg]; ring
  have hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w)
      (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 ((α⁻¹ : ℝ) : ℂ)) := fun c _ ↦ by
    have h1 : Tendsto (fun w : ℂ ↦ ((-b : ℝ) : ℂ) / w)
        (cobounded ℂ ⊓ 𝓟 (Complex.uhpSector c)) (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := ((-b : ℝ) : ℂ))).mul
        (tendsto_inv₀_cobounded.mono_left (inf_le_left (b := 𝓟 (Complex.uhpSector c))))
    have hsum := (h1.add (tendsto_const_nhds (x := ((α⁻¹ : ℝ) : ℂ)))).add
      (tendsto_integral_nevanlinnaKernel_div_zero μ c)
    rw [zero_add, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.mem_inf_of_right (mem_principal_self (Complex.uhpSector c))] with w hw
    have hw_im : 0 < w.im := (Complex.mem_uhpSector_iff.mp hw).1
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
    rw [hf_rep w hw_im, add_div, add_div, Complex.ofReal_inv, mul_div_cancel_right₀ _ hw_ne]
  exact ⟨g, (Complex.isHyperbolicDiskMap_iff_hasAngularDerivAt hg_diff hg_maps).mpr
    ⟨(hasAngularDerivAt_one_iff_tendsto_cayley_slope hg_maps hα0.ne').mpr hslope, hα1⟩, hrep⟩

end ConverseRealization

end Papers.arxiv_2608_18781
