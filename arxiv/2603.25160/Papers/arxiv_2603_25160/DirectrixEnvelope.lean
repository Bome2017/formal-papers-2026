module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masayo Fujimura, Matti Vuorinen, "The
   Ptolemy-Alhazen problem with source at infinity", arXiv:2603.25160,
   https://arxiv.org/abs/2603.25160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Envelope of Parabola Directrices and Limaçon Teardrop Curve

Formalization of Section 4 (*Envelope of parabola directrices: tear drop curve*) of
Masayo Fujimura and Matti Vuorinen, *The Ptolemy–Alhazen problem with source at infinity*
(`arXiv:2603.25160`), proved under standard Lean axioms.

Given a fixed real focus `a > 1` and a reflection point `w` on the unit circle, the tangent line
`l_w` to the unit circle at `w` reflects `a` to `a* = w(2 - a * w)`. The parabola with focus `a`
that is tangent to `l_w` at `w` has directrix passing through `a*` perpendicular to `w - a*`. As
`w` varies over the unit circle, the envelope of this family of directrices is the limaçon of
Pascal `z = 2 * e^{iθ} - a * e^{2iθ}`, whose inner teardrop loop corresponds to the visible arc
`Re(e^{iθ}) ≥ 1 / a`, equivalently `|θ| ≤ arcsin(sqrt(a^2 - 1) / a)`, and equals the homothetic
image under scaling by `2` centered at `a` of the pedal curve of the unit circle with respect to
`a`.

## Main declarations

- `unitCircleTangentLine`, `reflectAcrossUnitTangent`, `reflectAcrossUnitTangent_spec`: the unit
  circle tangent line `l_w` at `w` and the reflection `a* = w(2 - a * w)` of `a` across `l_w`.
- `parabolaDirectrixPoly`, `parabolaDirectrix`, `parabolaDirectrixPoly_eq_conj_form`,
  `parabolaDirectrix_characterization`, `parabolaDirectrix_tangent_parabola`: equation of the
  parabola directrix and proof that the parabola with focus `a` and this directrix passes through
  `w` and is strictly tangent to `l_w` at `w`.
- `envelopeFactorE1`, `envelopeFactorE2`, `envelopeFactorE1_rect`, `envelopeFactorE1_eq_zero_iff`,
  `envelopeFactorE1_ne_zero`, `directrix_envelope_tangency_point`, `directrix_envelope_iff_E2`:
  eliminant factors `e₁` and `e₂` of the directrix family, characterization of the unit-circle
  envelope by `e₂(z) = 0`, and tangency point `z = 2w - a w^2`.
- `envelopeFactorE2_eq_limacon`, `limaconParam`, `mem_envelope_iff_exists_limaconParam`,
  `teardrop_arc_iff_exterior_visibility`, `limaconParam_eq_focus_iff`: Cartesian limaçon equation,
  trigonometric parametrization, exterior-visibility arc, and self-intersection at `a`.
- `unitCirclePedal`, `unitCirclePedal_is_orthogonal_projection`, `limaconParam_eq_homothety_pedal`:
  orthogonal projection of `a` onto `l_w` and homothety relating the pedal curve to the limaçon.

## Source correspondence

- `unitCircleTangentLine` — `\eqref{eq:tangent}`, tangent line `l_w` to the unit circle at `w`.
- `reflectAcrossUnitTangent`, `reflectAcrossUnitTangent_spec` — reflection `a* = w(2 - aw)` of `a`
  across `l_w` and perpendicular-bisector characterization.
- `parabolaDirectrixPoly`, `parabolaDirectrix`, `parabolaDirectrixPoly_eq_conj_form`,
  `parabolaDirectrix_characterization`, `parabolaDirectrix_tangent_parabola` —
  `\eqref{eq:directrix}`, directrix equation and tangency of the parabola to `l_w` at `w`.
- `envelopeFactorE1`, `envelopeFactorE2`, `envelopeFactorE1_rect`, `directrix_envelope_iff_E2` —
  `\eqref{eq:envelope}`, resultant factorization `e₁ * e₂ = 0` and envelope locus `E₂`.
- `envelopeFactorE2_eq_limacon`, `limaconParam`, `mem_envelope_iff_exists_limaconParam`,
  `teardrop_arc_iff_exterior_visibility` — `\eqref{eq:limacon}`, parametric limaçon of Pascal
  `z = 2e^{iθ} - a e^{2iθ}`, and teardrop visibility condition.
- `unitCirclePedal`, `unitCirclePedal_is_orthogonal_projection`, `limaconParam_eq_homothety_pedal`
  — pedal curve of the unit circle with respect to `a` and its homothety to the limaçon.

## Formalization Notes

None. (Note: strict tangency in `parabolaDirectrix_tangent_parabola` requires `(a : ℂ) ∉ l_w`,
excluding the two grazing-incidence points `Re(w) = 1 / a` where the reflected parabola degenerates
to a ray; similarly, for `a > 1`, the real locus of `e₁(z) = 0` is the single isolated point
`z = 9a / (8a^2 + 1)`, which arises from real double roots `w ∉ S^1` rather than the unit-circle
envelope `e₂(z) = 0`.)
-/

public section

namespace Papers.arxiv_2603_25160

open Complex Real Set

@[simp] private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

@[simp] private lemma star_I_complex : star Complex.I = -Complex.I :=
  Complex.conj_I

private lemma sphere_zero_one_mul_star {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w * star w = 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hw
  have hsq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hmul : w * star w = (Complex.normSq w : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [hmul, hsq, Complex.ofReal_one]

private lemma sphere_zero_one_star_eq_inv {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    star w = w⁻¹ :=
  eq_inv_of_mul_eq_one_right (sphere_zero_one_mul_star hw)

private lemma sphere_zero_one_ne_zero {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w ≠ 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hw
  intro h0
  rw [h0, norm_zero] at hw
  exact zero_ne_one hw

/-! ### Tangent Line and Symmetric Reflection -/

/-- The tangent line `l_w` to the unit circle at `w`, defined by `z + w^2 * star z - 2 * w = 0`. -/
def unitCircleTangentLine (w : ℂ) : Set ℂ :=
  {z : ℂ | z + w ^ 2 * star z - 2 * w = 0}

/-- The reflection `a* = w * (2 - a * w)` of `a` across the tangent line `l_w`. -/
def reflectAcrossUnitTangent (w a : ℂ) : ℂ :=
  w * (2 - a * w)

private lemma mem_unitCircleTangentLine_self {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w ∈ unitCircleTangentLine w := by
  have hw0 := sphere_zero_one_ne_zero hw
  change w + w ^ 2 * star w - 2 * w = 0
  rw [sphere_zero_one_star_eq_inv hw]
  field_simp [hw0]
  ring

/-- The tangent line `unitCircleTangentLine w` is the perpendicular bisector of `[a, a*]`, where
`a* = reflectAcrossUnitTangent w a`: the midpoint lies on `unitCircleTangentLine w` and every
point on `unitCircleTangentLine w` is equidistant from `a` and `a*`. -/
theorem reflectAcrossUnitTangent_spec {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) (a : ℝ) :
    (((a : ℂ) + reflectAcrossUnitTangent w a) / 2) ∈ unitCircleTangentLine w ∧
      ∀ z ∈ unitCircleTangentLine w, ‖z - (a : ℂ)‖ = ‖z - reflectAcrossUnitTangent w a‖ := by
  have hw0 := sphere_zero_one_ne_zero hw
  have hinv := sphere_zero_one_star_eq_inv hw
  refine ⟨?_, ?_⟩
  · change ((a : ℂ) + w * (2 - (a : ℂ) * w)) / 2 +
        w ^ 2 * star (((a : ℂ) + w * (2 - (a : ℂ) * w)) / 2) - 2 * w = 0
    simp only [star_div₀, star_add, star_mul, star_sub, star_ofReal_complex, star_ofNat, hinv]
    field_simp [hw0]
    ring
  · intro z hz
    change z + w ^ 2 * star z - 2 * w = 0 at hz
    have hconj : star z + star w ^ 2 * z - 2 * star w = 0 := by
      have h := congrArg star hz
      simp only [star_sub, star_add, star_mul, star_pow, star_star, star_ofNat, star_zero] at h
      linear_combination h
    have hnsq :
        Complex.normSq (z - (a : ℂ)) = Complex.normSq (z - reflectAcrossUnitTangent w a) := by
      apply Complex.ofReal_injective
      rw [← Complex.mul_conj, ← Complex.mul_conj]
      simp only [← Complex.star_def, reflectAcrossUnitTangent, star_sub, star_mul,
        star_ofReal_complex, star_ofNat]
      have hz' : w ^ 2 * star z = 2 * w - z := by linear_combination hz
      have hconj' : star w ^ 2 * z = 2 * star w - star z := by linear_combination hconj
      calc
        (z - (a : ℂ)) * (star z - (a : ℂ))
          = z * star z - (a : ℂ) * (z + star z) + (a : ℂ) ^ 2 := by ring
        _ = (z - w * (2 - (a : ℂ) * w)) * (star z - star w * (2 - (a : ℂ) * star w)) +
              2 * star w * (z + w ^ 2 * star z - 2 * w) -
              (a : ℂ) *
                ((w ^ 2 * star z - (2 * w - z)) + (star w ^ 2 * z - (2 * star w - star z))) := by
            rw [hinv]
            field_simp [hw0]
            ring
        _ = (z - w * (2 - (a : ℂ) * w)) * (star z - star w * (2 - (a : ℂ) * star w)) := by
            rw [hz, hz', hconj']
            ring
        _ = (z - w * (2 - (a : ℂ) * w)) * (star z - (2 - star w * (a : ℂ)) * star w) := by ring
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, hnsq]

/-! ### Directrix of the Reflected Parabola -/

/-- The left-hand side polynomial of the directrix equation for focus `a` and reflection point
`w` on the unit circle. -/
def parabolaDirectrixPoly (a : ℝ) (w z : ℂ) : ℂ :=
  ((a : ℂ) - w) * z + w ^ 3 * (w * (a : ℂ) - 1) * star z +
    2 * w ^ 2 * (a : ℂ) ^ 2 - 3 * w * (w ^ 2 + 1) * (a : ℂ) + 4 * w ^ 2

/-- The directrix of the parabola with focus `a` that is tangent to the unit circle at `w`. -/
def parabolaDirectrix (a : ℝ) (w : ℂ) : Set ℂ :=
  {z : ℂ | parabolaDirectrixPoly a w z = 0}

/-- Conjugate-symmetric form of `parabolaDirectrixPoly` for `w` on the unit circle. -/
theorem parabolaDirectrixPoly_eq_conj_form {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1)
    (a : ℝ) (z : ℂ) :
    parabolaDirectrixPoly a w z =
      w ^ 2 * (((a : ℂ) * star w ^ 2 - star w) * z +
        ((a : ℂ) * w ^ 2 - w) * star z + 2 * (a : ℂ) ^ 2 - 3 * (w + star w) * (a : ℂ) + 4) := by
  have hw0 := sphere_zero_one_ne_zero hw
  unfold parabolaDirectrixPoly
  rw [sphere_zero_one_star_eq_inv hw]
  field_simp [hw0]

/-- Characterization of `parabolaDirectrix a w` as the line passing through `a*` perpendicular to
the segment joining `a*` and `w`. -/
theorem parabolaDirectrix_characterization (a : ℝ) {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) (z : ℂ) :
    z ∈ parabolaDirectrix a w ↔
      (star w - star (reflectAcrossUnitTangent w a)) * (z - reflectAcrossUnitTangent w a) +
        (w - reflectAcrossUnitTangent w a) *
          (star z - star (reflectAcrossUnitTangent w a)) = 0 := by
  have hw0 := sphere_zero_one_ne_zero hw
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  change parabolaDirectrixPoly a w z = 0 ↔ _
  rw [parabolaDirectrixPoly_eq_conj_form hw, mul_eq_zero, or_iff_right hw2]
  have hid :
      ((a : ℂ) * star w ^ 2 - star w) * z + ((a : ℂ) * w ^ 2 - w) * star z +
        2 * (a : ℂ) ^ 2 - 3 * (w + star w) * (a : ℂ) + 4 =
      (star w - star (reflectAcrossUnitTangent w a)) * (z - reflectAcrossUnitTangent w a) +
        (w - reflectAcrossUnitTangent w a) * (star z - star (reflectAcrossUnitTangent w a)) := by
    simp only [reflectAcrossUnitTangent, star_mul, star_sub, star_ofReal_complex,
      star_ofNat, sphere_zero_one_star_eq_inv hw]
    field_simp [hw0]
    ring
  rw [hid]

private noncomputable def directrixProj (a : ℝ) (w z : ℂ) : ℂ :=
  let n := w - reflectAcrossUnitTangent w a
  z - (((z - reflectAcrossUnitTangent w a) * star n).re / Complex.normSq n : ℝ) * n

private lemma reflectAcrossUnitTangent_mem_parabolaDirectrix (a : ℝ)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    reflectAcrossUnitTangent w a ∈ parabolaDirectrix a w := by
  rw [parabolaDirectrix_characterization a hw]
  ring

private lemma directrixNormal_ne_zero {a : ℝ} (ha : 1 < a)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w - reflectAcrossUnitTangent w a ≠ 0 := by
  have hw0 := sphere_zero_one_ne_zero hw
  rw [Metric.mem_sphere, dist_zero_right] at hw
  intro h0
  have hfac : w - reflectAcrossUnitTangent w a = w * ((a : ℂ) * w - 1) := by
    unfold reflectAcrossUnitTangent
    ring
  rw [hfac, mul_eq_zero, or_iff_right hw0, sub_eq_zero] at h0
  have hnorm := congrArg norm h0
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hw, mul_one,
    norm_one] at hnorm
  linarith

private lemma directrixProj_mem {a : ℝ} (ha : 1 < a)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) (z : ℂ) :
    directrixProj a w z ∈ parabolaDirectrix a w := by
  rw [parabolaDirectrix_characterization a hw]
  set a' := reflectAcrossUnitTangent w a
  set n := w - a'
  have hn : n ≠ 0 := directrixNormal_ne_zero ha hw
  have hnsq : Complex.normSq n ≠ 0 := (Complex.normSq_pos.mpr hn).ne'
  set t : ℝ := ((z - a') * star n).re / Complex.normSq n
  have hproj : directrixProj a w z - a' = (z - a') - (t : ℂ) * n := by
    simp only [directrixProj, a', n, t]
    ring
  have hmul_conj : n * star n = (Complex.normSq n : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hre : ((directrixProj a w z - a') * star n).re = 0 := by
    rw [hproj, sub_mul, sub_re, mul_assoc, hmul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [t]
    field_simp [hnsq]
    ring
  have hsum : star n * (directrixProj a w z - a') + n * star (directrixProj a w z - a') =
      2 * (((directrixProj a w z - a') * star n).re : ℂ) := by
    apply Complex.ext <;> simp [mul_comm] <;> ring
  have hrew :
      (star w - star a') * (directrixProj a w z - a') +
        n * (star (directrixProj a w z) - star a') =
      star n * (directrixProj a w z - a') + n * star (directrixProj a w z - a') := by
    simp only [n, star_sub]
  rw [hrew, hsum, hre, Complex.ofReal_zero, mul_zero]

private lemma normSq_sub_eq_pythagoras {a : ℝ} (ha : 1 < a)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) (z : ℂ) {u : ℂ}
    (hu : u ∈ parabolaDirectrix a w) :
    Complex.normSq (z - u) =
      Complex.normSq (z - directrixProj a w z) + Complex.normSq (directrixProj a w z - u) := by
  set a' := reflectAcrossUnitTangent w a
  set n := w - a'
  have hp : directrixProj a w z ∈ parabolaDirectrix a w := directrixProj_mem ha hw z
  rw [parabolaDirectrix_characterization a hw] at hu hp
  have horth : star n * (directrixProj a w z - u) + n * star (directrixProj a w z - u) = 0 := by
    have hdiff : directrixProj a w z - u = (directrixProj a w z - a') - (u - a') := by ring
    rw [hdiff, star_sub]
    simp only [n, star_sub] at hp hu ⊢
    linear_combination hp - hu
  set t : ℝ := ((z - a') * star n).re / Complex.normSq n
  have hzp : z - directrixProj a w z = (t : ℂ) * n := by
    simp only [directrixProj, a', n, t]
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
  have hsplit : z - u = (z - directrixProj a w z) + (directrixProj a w z - u) := by ring
  rw [hsplit, hzp]
  simp only [← Complex.star_def, star_add, star_mul, star_ofReal_complex]
  linear_combination (t : ℂ) * horth

private lemma infDist_parabolaDirectrix_eq {a : ℝ} (ha : 1 < a)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) (z : ℂ) :
    Metric.infDist z (parabolaDirectrix a w) = ‖z - directrixProj a w z‖ := by
  have hp : directrixProj a w z ∈ parabolaDirectrix a w := directrixProj_mem ha hw z
  have hne : Nonempty ↑(parabolaDirectrix a w) := ⟨⟨directrixProj a w z, hp⟩⟩
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hp).trans_eq (dist_eq_norm z _)
  · rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun u ↦ ?_
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      normSq_sub_eq_pythagoras ha hw z u.2]
    linarith [Complex.normSq_nonneg (directrixProj a w z - u.1)]

/-- Every point on `unitCircleTangentLine w` has distance to `parabolaDirectrix a w` at most
its distance to the focus `a`. -/
theorem parabolaDirectrix_infDist_le (a : ℝ)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ unitCircleTangentLine w) :
    Metric.infDist z (parabolaDirectrix a w) ≤ ‖z - (a : ℂ)‖ := by
  have ha' : reflectAcrossUnitTangent w a ∈ parabolaDirectrix a w :=
    reflectAcrossUnitTangent_mem_parabolaDirectrix a hw
  rw [(reflectAcrossUnitTangent_spec hw a).2 z hz, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ha'

/-- The parabola with focus `a` and directrix `parabolaDirectrix a w` passes through `w` and,
whenever `(a : ℂ) ∉ unitCircleTangentLine w`, is strictly tangent to `unitCircleTangentLine w`
at `w`. -/
theorem parabolaDirectrix_tangent_parabola {a : ℝ} (ha : 1 < a)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1)
    (ha_nontang : (a : ℂ) ∉ unitCircleTangentLine w) :
    Metric.infDist w (parabolaDirectrix a w) = ‖w - (a : ℂ)‖ ∧
      ∀ z ∈ unitCircleTangentLine w, z ≠ w →
        ‖z - (a : ℂ)‖ > Metric.infDist z (parabolaDirectrix a w) := by
  have ha' : reflectAcrossUnitTangent w a ∈ parabolaDirectrix a w :=
    reflectAcrossUnitTangent_mem_parabolaDirectrix a hw
  refine ⟨?_, ?_⟩
  · have hn : w - reflectAcrossUnitTangent w a ≠ 0 := directrixNormal_ne_zero ha hw
    have hnsq : Complex.normSq (w - reflectAcrossUnitTangent w a) ≠ 0 :=
      (Complex.normSq_pos.mpr hn).ne'
    have hproj_w : directrixProj a w w = reflectAcrossUnitTangent w a := by
      dsimp only [directrixProj]
      set n := w - reflectAcrossUnitTangent w a
      have hre : (n * star n).re = Complex.normSq n := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hre, div_self hnsq, Complex.ofReal_one, one_mul]
      ring
    rw [infDist_parabolaDirectrix_eq ha hw w, hproj_w,
      (reflectAcrossUnitTangent_spec hw a).2 w (mem_unitCircleTangentLine_self hw)]
  · intro z hz hzw
    rw [gt_iff_lt, infDist_parabolaDirectrix_eq ha hw z,
      (reflectAcrossUnitTangent_spec hw a).2 z hz,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      normSq_sub_eq_pythagoras ha hw z ha']
    suffices hne : directrixProj a w z ≠ reflectAcrossUnitTangent w a by
      have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
      linarith
    intro heq
    set a' := reflectAcrossUnitTangent w a
    set n := w - a'
    set t : ℝ := ((z - a') * star n).re / Complex.normSq n
    have hza' : z - a' = (t : ℂ) * n := by
      have h0 : directrixProj a w z - a' = 0 := sub_eq_zero.mpr heq
      simp only [directrixProj, a'] at h0
      linear_combination h0
    have ht1 : t ≠ 1 := by
      intro ht
      apply hzw
      have : z - a' = w - a' := by rw [hza', ht, Complex.ofReal_one, one_mul]
      linear_combination this
    have hw_mem := mem_unitCircleTangentLine_self hw
    change z + w ^ 2 * star z - 2 * w = 0 at hz
    change w + w ^ 2 * star w - 2 * w = 0 at hw_mem
    have hdiff_line : (z - w) + w ^ 2 * star (z - w) = 0 := by
      rw [star_sub]
      linear_combination hz - hw_mem
    have hzw_eq : z - w = ((t - 1 : ℝ) : ℂ) * n := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      have : z - w = (z - a') - (w - a') := by ring
      rw [this, hza']
      ring
    rw [hzw_eq, star_mul, star_ofReal_complex] at hdiff_line
    have hfac : ((t - 1 : ℝ) : ℂ) * (n + w ^ 2 * star n) = 0 := by
      linear_combination hdiff_line
    have ht1c : ((t - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht1)
    have hn_line : n + w ^ 2 * star n = 0 := (mul_eq_zero.mp hfac).resolve_left ht1c
    have hw0 := sphere_zero_one_ne_zero hw
    apply ha_nontang
    change (a : ℂ) + w ^ 2 * star (a : ℂ) - 2 * w = 0
    rw [star_ofReal_complex]
    have hn_expand : n + w ^ 2 * star n = (a : ℂ) + w ^ 2 * (a : ℂ) - 2 * w := by
      simp only [n, a', reflectAcrossUnitTangent, star_sub, star_mul,
        star_ofReal_complex, star_ofNat, sphere_zero_one_star_eq_inv hw]
      field_simp [hw0]
      ring
    rw [← hn_expand]
    exact hn_line

/-! ### Envelope of the Directrix Family -/

/-- The first factor `e₁` in the resultant of `parabolaDirectrixPoly` and its `w`-derivative. -/
def envelopeFactorE1 (a : ℝ) (z : ℂ) : ℂ :=
  27 * (a : ℂ) ^ 2 * z ^ 2 +
    (-256 * (a : ℂ) ^ 6 + 192 * (a : ℂ) ^ 4 + 6 * (a : ℂ) ^ 2 + 4) * z * star z +
    27 * (a : ℂ) ^ 2 * star z ^ 2 +
    (288 * (a : ℂ) ^ 5 - 252 * (a : ℂ) ^ 3 - 36 * (a : ℂ)) * z +
    (288 * (a : ℂ) ^ 5 - 252 * (a : ℂ) ^ 3 - 36 * (a : ℂ)) * star z -
    324 * (a : ℂ) ^ 4 + 324 * (a : ℂ) ^ 2

/-- The second factor `e₂` in the resultant, defining the envelope of the parabola directrices. -/
def envelopeFactorE2 (a : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 * star z ^ 2 - 2 * ((a : ℂ) ^ 2 + 2) * z * star z +
    4 * (a : ℂ) * (z + star z) + (a : ℂ) ^ 4 - 4 * (a : ℂ) ^ 2

/-- Rectangular coordinate expression for `envelopeFactorE1 a (x + i y)`. -/
theorem envelopeFactorE1_rect (a x y : ℝ) :
    envelopeFactorE1 a ((x : ℂ) + (y : ℂ) * Complex.I) =
      -4 * (((a ^ 2 - 1) * ((8 * a ^ 2 + 1) * x - 9 * a) ^ 2 +
        (4 * a ^ 2 - 1) ^ 3 * y ^ 2 : ℝ) : ℂ) := by
  unfold envelopeFactorE1
  simp only [star_add, star_mul, star_ofReal_complex, star_I_complex, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For `a > 1`, `envelopeFactorE1 a z = 0` holds only at the isolated real point
`z = 9 * a / (8 * a ^ 2 + 1)`. -/
theorem envelopeFactorE1_eq_zero_iff {a : ℝ} (ha : 1 < a) (z : ℂ) :
    envelopeFactorE1 a z = 0 ↔ z = ((9 * a / (8 * a ^ 2 + 1) : ℝ) : ℂ) := by
  have hz_split : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have ha1 : 0 < a ^ 2 - 1 := by nlinarith
  have ha4 : 0 < (4 * a ^ 2 - 1) ^ 3 := by
    have : 0 < 4 * a ^ 2 - 1 := by nlinarith
    positivity
  have hd : 8 * a ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · intro hsum
    rw [hz_split, envelopeFactorE1_rect, mul_eq_zero, or_iff_right (by norm_num),
      Complex.ofReal_eq_zero] at hsum
    have h1 : 0 ≤ (a ^ 2 - 1) * ((8 * a ^ 2 + 1) * z.re - 9 * a) ^ 2 := by positivity
    have h2 : 0 ≤ (4 * a ^ 2 - 1) ^ 3 * z.im ^ 2 := by positivity
    have hzero1 : (a ^ 2 - 1) * ((8 * a ^ 2 + 1) * z.re - 9 * a) ^ 2 = 0 := by linarith
    have hzero2 : (4 * a ^ 2 - 1) ^ 3 * z.im ^ 2 = 0 := by linarith
    have hre : z.re = 9 * a / (8 * a ^ 2 + 1) := by
      have := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero1).resolve_left ha1.ne')
      field_simp [hd]
      linarith
    have him : z.im = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero2).resolve_left ha4.ne')
    rw [hz_split, hre, him, Complex.ofReal_zero, zero_mul, add_zero]
  · intro hz
    have hre : z.re = 9 * a / (8 * a ^ 2 + 1) := by
      have := congrArg Complex.re hz
      rwa [Complex.ofReal_re] at this
    have him : z.im = 0 := by
      have := congrArg Complex.im hz
      rwa [Complex.ofReal_im] at this
    rw [hz_split, envelopeFactorE1_rect, mul_eq_zero, or_iff_right (by norm_num),
      Complex.ofReal_eq_zero, hre, him]
    field_simp [hd]
    ring

/-- Away from `z = 9 * a / (8 * a ^ 2 + 1)`, `envelopeFactorE1 a z` is nonzero for `a > 1`. -/
theorem envelopeFactorE1_ne_zero {a : ℝ} (ha : 1 < a) {z : ℂ}
    (hz : z ≠ ((9 * a / (8 * a ^ 2 + 1) : ℝ) : ℂ)) :
    envelopeFactorE1 a z ≠ 0 :=
  mt (envelopeFactorE1_eq_zero_iff ha z).mp hz

private lemma hasDerivAt_parabolaDirectrixPoly (a : ℝ) (w z : ℂ) :
    HasDerivAt (fun u ↦ parabolaDirectrixPoly a u z)
      (-z + (4 * (a : ℂ) * w ^ 3 - 3 * w ^ 2) * star z +
        4 * w * (a : ℂ) ^ 2 - 3 * (3 * w ^ 2 + 1) * (a : ℂ) + 8 * w) w := by
  have heq : (fun u ↦ parabolaDirectrixPoly a u z) =
      fun u ↦ (a : ℂ) * z - z * u + (a : ℂ) * star z * u ^ 4 - star z * u ^ 3 +
        (2 * (a : ℂ) ^ 2 + 4) * u ^ 2 - 3 * (a : ℂ) * u ^ 3 - 3 * (a : ℂ) * u := by
    ext u
    unfold parabolaDirectrixPoly
    ring
  rw [heq]
  have hid : HasDerivAt (fun u : ℂ ↦ u) 1 w := hasDerivAt_id' w
  have hd := ((((((hasDerivAt_const w ((a : ℂ) * z)).fun_sub
      (hid.const_mul z)).fun_add
      ((hasDerivAt_pow 4 w).const_mul ((a : ℂ) * star z))).fun_sub
      ((hasDerivAt_pow 3 w).const_mul (star z))).fun_add
      ((hasDerivAt_pow 2 w).const_mul (2 * (a : ℂ) ^ 2 + 4))).fun_sub
      ((hasDerivAt_pow 3 w).const_mul (3 * (a : ℂ)))).fun_sub
      (hid.const_mul (3 * (a : ℂ)))
  convert hd using 1
  norm_num
  ring

private lemma deriv_parabolaDirectrixPoly (a : ℝ) (w z : ℂ) :
    deriv (fun u ↦ parabolaDirectrixPoly a u z) w =
      -z + (4 * (a : ℂ) * w ^ 3 - 3 * w ^ 2) * star z +
        4 * w * (a : ℂ) ^ 2 - 3 * (3 * w ^ 2 + 1) * (a : ℂ) + 8 * w :=
  (hasDerivAt_parabolaDirectrixPoly a w z).deriv

private lemma quadratic_E1_root_real {a : ℝ} (ha : 1 < a) {w : ℂ}
    (hq : 3 * (a : ℂ) * w ^ 2 - (4 * (a : ℂ) ^ 2 + 2) * w + 3 * (a : ℂ) = 0) :
    w.im = 0 := by
  have hq_conj : 3 * (a : ℂ) * star w ^ 2 - (4 * (a : ℂ) ^ 2 + 2) * star w + 3 * (a : ℂ) = 0 := by
    have h := congrArg star hq
    simp only [star_add, star_sub, star_mul, star_pow, star_ofReal_complex, star_ofNat,
      star_zero] at h
    linear_combination h
  have hdiff : (w - star w) * (3 * (a : ℂ) * (w + star w) - (4 * (a : ℂ) ^ 2 + 2)) = 0 := by
    linear_combination hq - hq_conj
  rcases mul_eq_zero.mp hdiff with hws | hsum
  · have him := congrArg Complex.im hws
    simp only [sub_im, Complex.star_def, conj_im, zero_im] at him
    linarith
  · exfalso
    have hsum' : 3 * (a : ℂ) * (w + star w) = 4 * (a : ℂ) ^ 2 + 2 := sub_eq_zero.mp hsum
    have hprod' : 9 * (a : ℂ) ^ 2 * (w * star w) = 9 * (a : ℂ) ^ 2 := by
      linear_combination
        -(3 * (a : ℂ) / 2) * hq - (3 * (a : ℂ) / 2) * hq_conj +
        (3 * (a : ℂ) * (w + star w) / 2) * hsum'
    have hsq : 9 * (a : ℂ) ^ 2 * (w - star w) ^ 2 =
        (3 * (a : ℂ) * (w + star w)) ^ 2 - 4 * (9 * (a : ℂ) ^ 2 * (w * star w)) := by ring
    rw [hsum', hprod'] at hsq
    have hre := congrArg Complex.re hsq
    have hws_re : ((w - star w) ^ 2).re = -4 * w.im ^ 2 := by
      have : w - star w = (2 * w.im : ℝ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp
          ring
      rw [this, mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
      simp only [mul_neg, mul_one, Complex.neg_re, Complex.ofReal_re]
      ring
    have ha2_re : ((9 * (a : ℂ) ^ 2 * (w - star w) ^ 2)).re = 9 * a ^ 2 * (-4 * w.im ^ 2) := by
      have : (9 * (a : ℂ) ^ 2 : ℂ) = ((9 * a ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, hws_re]
    have hrhs_re : (((4 * (a : ℂ) ^ 2 + 2) ^ 2 - 4 * (9 * (a : ℂ) ^ 2))).re =
        4 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) := by
      have : ((4 * (a : ℂ) ^ 2 + 2) ^ 2 - 4 * (9 * (a : ℂ) ^ 2) : ℂ) =
          ((4 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [ha2_re, hrhs_re] at hre
    have h1 : 0 < a ^ 2 - 1 := by nlinarith
    have h2 : 0 < 4 * a ^ 2 - 1 := by nlinarith
    have hpos : 0 < 4 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) := by positivity
    have hnonpos : 9 * a ^ 2 * (-4 * w.im ^ 2) ≤ 0 := by nlinarith [sq_nonneg w.im]
    linarith

private lemma quadratic_E1_not_on_sphere {a : ℝ} (ha : 1 < a) {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    3 * (a : ℂ) * w ^ 2 - (4 * (a : ℂ) ^ 2 + 2) * w + 3 * (a : ℂ) ≠ 0 := by
  intro hq
  have him := quadratic_E1_root_real ha hq
  have h1 := sphere_zero_one_mul_star hw
  have hw_real : star w = w := by
    apply Complex.ext <;> simp [him]
  rw [hw_real] at h1
  have hw' : w = (w.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hw'] at hq h1
  norm_cast at hq h1
  rcases mul_self_eq_one_iff.mp h1 with hre1 | hre_neg1
  · rw [hre1] at hq
    nlinarith
  · rw [hre_neg1] at hq
    nlinarith

/-- At any common zero `(w, z)` on the unit circle of `parabolaDirectrixPoly` and its
`w`-derivative, the tangency point is `z = 2 * w - a * w^2`. -/
theorem directrix_envelope_tangency_point {a : ℝ} (ha : 1 < a) {w z : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) 1)
    (h1 : parabolaDirectrixPoly a w z = 0)
    (h2 : deriv (fun u ↦ parabolaDirectrixPoly a u z) w = 0) :
    z = 2 * w - (a : ℂ) * w ^ 2 := by
  rw [deriv_parabolaDirectrixPoly] at h2
  have helim :
      (4 * (a : ℂ) * w - 3) * parabolaDirectrixPoly a w z -
        w * ((a : ℂ) * w - 1) *
          (-z + (4 * (a : ℂ) * w ^ 3 - 3 * w ^ 2) * star z +
            4 * w * (a : ℂ) ^ 2 - 3 * (3 * w ^ 2 + 1) * (a : ℂ) + 8 * w) =
      (-3 * (a : ℂ) * w ^ 2 + (4 * (a : ℂ) ^ 2 + 2) * w - 3 * (a : ℂ)) *
        (z - (2 * w - (a : ℂ) * w ^ 2)) := by
    unfold parabolaDirectrixPoly
    ring
  rw [h1, h2, mul_zero, mul_zero, sub_self, eq_comm, mul_eq_zero] at helim
  rcases helim with hq | hz
  · exfalso
    apply quadratic_E1_not_on_sphere ha hw
    linear_combination -hq
  · exact sub_eq_zero.mp hz

private lemma envelopeFactorE2_tangency_point (a : ℝ) {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    envelopeFactorE2 a (2 * w - (a : ℂ) * w ^ 2) = 0 := by
  have hw0 := sphere_zero_one_ne_zero hw
  unfold envelopeFactorE2
  simp only [star_sub, star_mul, star_pow, star_ofReal_complex, star_ofNat,
    sphere_zero_one_star_eq_inv hw]
  field_simp [hw0]
  ring

private lemma parabolaDirectrixPoly_tangency_point (a : ℝ) {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    parabolaDirectrixPoly a w (2 * w - (a : ℂ) * w ^ 2) = 0 ∧
      deriv (fun u ↦ parabolaDirectrixPoly a u (2 * w - (a : ℂ) * w ^ 2)) w = 0 := by
  have hw0 := sphere_zero_one_ne_zero hw
  rw [deriv_parabolaDirectrixPoly]
  unfold parabolaDirectrixPoly
  simp only [star_sub, star_mul, star_pow, star_ofReal_complex, star_ofNat,
    sphere_zero_one_star_eq_inv hw]
  refine ⟨?_, ?_⟩
  · field_simp [hw0]
    ring
  · field_simp [hw0]
    ring

/-! ### Limaçon of Pascal, Teardrop Visibility Arc, and Pedal Curve -/

/-- Cartesian equation of the limaçon of Pascal `\eqref{eq:limacon}`. -/
theorem envelopeFactorE2_eq_limacon (a x y : ℝ) :
    envelopeFactorE2 a ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((((x - a) ^ 2 + y ^ 2 + 2 * a * (x - a)) ^ 2 - 4 * ((x - a) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  unfold envelopeFactorE2
  simp only [star_add, star_mul, star_ofReal_complex, star_I_complex, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring_nf
  have hI4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by ring
  rw [hI4, Complex.I_sq]
  ring

/-- Trigonometric parametrization `z = 2 * exp(i θ) - a * exp(2 i θ)` of the envelope `E₂`. -/
noncomputable def limaconParam (a θ : ℝ) : ℂ :=
  2 * Complex.exp ((θ : ℂ) * Complex.I) - (a : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)

private lemma limaconParam_sub_focus (a θ : ℝ) :
    limaconParam a θ - (a : ℂ) =
      (2 * (1 - a * Real.cos θ) : ℝ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  unfold limaconParam
  have h2θ : Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    ring_nf
  have hcos : ((Real.cos θ : ℝ) : ℂ) + ((Real.cos θ : ℝ) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_neg]
      ring
    rw [hneg]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
  have hexp_neg : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h2θ, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hmul_cos : 2 * (1 - (a : ℂ) * (Real.cos θ : ℂ)) =
      2 - (a : ℂ) * ((Real.cos θ : ℂ) + (Real.cos θ : ℂ)) := by ring
  rw [hmul_cos, hcos]
  linear_combination (a : ℂ) * hexp_neg

/-- A complex number `z` satisfies `envelopeFactorE2 a z = 0` (for `a > 1`) if and only if
`z = limaconParam a θ` for some `θ ∈ (-π, π]`. -/
theorem mem_envelope_iff_exists_limaconParam {a : ℝ} (ha : 1 < a) (z : ℂ) :
    envelopeFactorE2 a z = 0 ↔ ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, z = limaconParam a θ := by
  constructor
  · intro hz
    have hz_split : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    rw [hz_split, envelopeFactorE2_eq_limacon, Complex.ofReal_eq_zero] at hz
    set X := z.re - a
    set Y := z.im
    set R := ‖z - (a : ℂ)‖
    have hR2 : R ^ 2 = X ^ 2 + Y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [X, Y, sq]
    by_cases hR0 : R = 0
    · have hza : z = (a : ℂ) := sub_eq_zero.mp (norm_eq_zero.mp hR0)
      have hinv_le : 1 / a ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hinv_ge : -1 ≤ 1 / a := by
        have : 0 ≤ 1 / a := by positivity
        linarith
      refine ⟨Real.arccos (1 / a), ?_, ?_⟩
      · refine ⟨?_, Real.arccos_le_pi _⟩
        have hnonneg : 0 ≤ Real.arccos (1 / a) := Real.arccos_nonneg _
        linarith [Real.pi_pos]
      · symm
        rw [hza, ← sub_eq_zero, limaconParam_sub_focus, Real.cos_arccos hinv_ge hinv_le]
        have ha0 : a ≠ 0 := by linarith
        have hzero : 2 * (1 - a * (1 / a)) = 0 := by field_simp [ha0]; ring
        rw [hzero, Complex.ofReal_zero, zero_mul]
    · have hza_ne : z - (a : ℂ) ≠ 0 := norm_ne_zero_iff.mp hR0
      have hquad : (R ^ 2 + 2 * a * X) ^ 2 = (2 * R) ^ 2 := by
        rw [← hR2] at hz
        linear_combination hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hplus | hminus
      · refine ⟨Complex.arg (z - (a : ℂ)), Complex.arg_mem_Ioc _, ?_⟩
        rw [← sub_eq_zero]
        have hsub : z - limaconParam a (Complex.arg (z - (a : ℂ))) =
            (z - (a : ℂ)) - (limaconParam a (Complex.arg (z - (a : ℂ))) - (a : ℂ)) := by ring
        rw [hsub, limaconParam_sub_focus, Complex.cos_arg hza_ne]
        have hXre : (z - (a : ℂ)).re = X := by simp [X]
        rw [hXre]
        have hcoeff : 2 * (1 - a * (X / R)) = R := by
          field_simp [hR0]
          linarith
        rw [hcoeff, Complex.norm_mul_exp_arg_mul_I, sub_self]
      · have hneg_ne : -(z - (a : ℂ)) ≠ 0 := neg_ne_zero.mpr hza_ne
        refine ⟨Complex.arg (-(z - (a : ℂ))), Complex.arg_mem_Ioc _, ?_⟩
        rw [← sub_eq_zero]
        have hsub : z - limaconParam a (Complex.arg (-(z - (a : ℂ)))) =
            (z - (a : ℂ)) - (limaconParam a (Complex.arg (-(z - (a : ℂ)))) - (a : ℂ)) := by ring
        rw [hsub, limaconParam_sub_focus, Complex.cos_arg hneg_ne, norm_neg]
        have hXneg : (-(z - (a : ℂ))).re = -X := by simp [X]
        rw [hXneg]
        have hcoeff : 2 * (1 - a * (-X / R)) = -R := by
          field_simp [hR0]
          linarith
        have hneg_norm : ‖-(z - (a : ℂ))‖ = R := norm_neg (z - (a : ℂ))
        rw [hcoeff, Complex.ofReal_neg, neg_mul, ← hneg_norm,
          Complex.norm_mul_exp_arg_mul_I]
        ring
  · rintro ⟨θ, _, rfl⟩
    have hw : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact Complex.norm_exp_ofReal_mul_I θ
    have h2θ : Complex.exp (2 * (θ : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      ring_nf
    unfold limaconParam
    rw [h2θ]
    exact envelopeFactorE2_tangency_point a hw

/-- Equivalence between `envelopeFactorE2 a z = 0` and the existence of a common zero `w` on the
unit circle of `parabolaDirectrixPoly` and its `w`-derivative. -/
theorem directrix_envelope_iff_E2 {a : ℝ} (ha : 1 < a) (z : ℂ) :
    (∃ w ∈ Metric.sphere (0 : ℂ) 1,
      parabolaDirectrixPoly a w z = 0 ∧
      deriv (fun u ↦ parabolaDirectrixPoly a u z) w = 0) ↔
    envelopeFactorE2 a z = 0 := by
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    rw [directrix_envelope_tangency_point ha hw h1 h2]
    exact envelopeFactorE2_tangency_point a hw
  · intro hz
    rcases (mem_envelope_iff_exists_limaconParam ha z).mp hz with ⟨θ, _, rfl⟩
    refine ⟨Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      exact Complex.norm_exp_ofReal_mul_I θ
    · have h2θ : Complex.exp (2 * (θ : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
        rw [← Complex.exp_nat_mul]
        ring_nf
      have hlim : limaconParam a θ =
          2 * Complex.exp ((θ : ℂ) * Complex.I) -
            (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
        unfold limaconParam
        rw [h2θ]
      rw [hlim]
      exact parabolaDirectrixPoly_tangency_point a
        (by rw [Metric.mem_sphere, dist_zero_right]; exact Complex.norm_exp_ofReal_mul_I θ)

private lemma alpha_spec {a : ℝ} (ha : 1 < a) :
    let α := Real.arcsin (Real.sqrt (a ^ 2 - 1) / a)
    0 ≤ α ∧ α ≤ Real.pi ∧ Real.cos α = 1 / a := by
  have ha0 : 0 < a := by linarith
  have hsq_pos : 0 < a ^ 2 - 1 := by nlinarith
  have hratio_nonneg : 0 ≤ Real.sqrt (a ^ 2 - 1) / a := by positivity
  set α := Real.arcsin (Real.sqrt (a ^ 2 - 1) / a)
  have hα_nonneg : 0 ≤ α := Real.arcsin_nonneg.mpr hratio_nonneg
  have hα_le_pi : α ≤ Real.pi := by
    linarith [Real.arcsin_le_pi_div_two (Real.sqrt (a ^ 2 - 1) / a), Real.pi_pos]
  have hcos : Real.cos α = 1 / a := by
    rw [Real.cos_arcsin, div_pow, Real.sq_sqrt hsq_pos.le]
    have : 1 - (a ^ 2 - 1) / a ^ 2 = (1 / a) ^ 2 := by
      field_simp [ha0.ne']
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  exact ⟨hα_nonneg, hα_le_pi, hcos⟩

/-- Exterior-visibility condition: for `a > 1` and `θ ∈ (-π, π]`, the reflection point `e^{iθ}`
lies in the visible exterior arc `Re(e^{iθ}) ≥ 1 / a` if and only if
`|θ| ≤ arcsin(sqrt(a^2 - 1) / a)`. -/
theorem teardrop_arc_iff_exterior_visibility {a : ℝ} (ha : 1 < a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re ≥ 1 / a ↔
      |θ| ≤ Real.arcsin (Real.sqrt (a ^ 2 - 1) / a) := by
  rcases alpha_spec ha with ⟨hα0, hαπ, hcosα⟩
  set α := Real.arcsin (Real.sqrt (a ^ 2 - 1) / a)
  have habs_mem : |θ| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg θ, abs_le.mpr ⟨hθ.1.le, hθ.2⟩⟩
  have hα_mem : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hα0, hαπ⟩
  have hre : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos |θ| := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_abs]
  rw [ge_iff_le, hre, ← hcosα]
  exact Real.strictAntiOn_cos.le_iff_ge hα_mem habs_mem

/-- Self-intersection node of the teardrop loop: for `a > 1` and `θ ∈ (-π, π]`,
`limaconParam a θ = a` if and only if `|θ| = arcsin(sqrt(a^2 - 1) / a)`. -/
theorem limaconParam_eq_focus_iff {a : ℝ} (ha : 1 < a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    limaconParam a θ = (a : ℂ) ↔
      |θ| = Real.arcsin (Real.sqrt (a ^ 2 - 1) / a) := by
  rcases alpha_spec ha with ⟨hα0, hαπ, hcosα⟩
  set α := Real.arcsin (Real.sqrt (a ^ 2 - 1) / a)
  have habs_mem : |θ| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg θ, abs_le.mpr ⟨hθ.1.le, hθ.2⟩⟩
  have hα_mem : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hα0, hαπ⟩
  rw [← sub_eq_zero, limaconParam_sub_focus, mul_eq_zero,
    or_iff_left (Complex.exp_ne_zero _), Complex.ofReal_eq_zero]
  have ha0 : a ≠ 0 := by linarith
  have hcos_iff : 2 * (1 - a * Real.cos θ) = 0 ↔ Real.cos |θ| = Real.cos α := by
    rw [Real.cos_abs, hcosα]
    constructor
    · intro h
      field_simp [ha0]
      linarith
    · intro h
      have : a * Real.cos θ = 1 := by
        rw [h]
        field_simp [ha0]
      linarith
  rw [hcos_iff]
  exact (Real.strictAntiOn_cos.eq_iff_eq habs_mem hα_mem).trans eq_comm

/-- The orthogonal projection (pedal point) of `a` onto the tangent line `unitCircleTangentLine w`
at `w` on the unit circle. -/
noncomputable def unitCirclePedal (a : ℝ) (w : ℂ) : ℂ :=
  (a : ℂ) / 2 + w - (a : ℂ) / 2 * w ^ 2

/-- For `w` on the unit circle, `unitCirclePedal a w` lies on `unitCircleTangentLine w` and the
vector `unitCirclePedal a w - a` is orthogonal to `unitCircleTangentLine w`. -/
theorem unitCirclePedal_is_orthogonal_projection {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1)
    (a : ℝ) :
    unitCirclePedal a w ∈ unitCircleTangentLine w ∧
      ∀ z ∈ unitCircleTangentLine w,
        ((z - unitCirclePedal a w) * star (unitCirclePedal a w - (a : ℂ))).re = 0 := by
  have hw0 := sphere_zero_one_ne_zero hw
  have hinv := sphere_zero_one_star_eq_inv hw
  have hp_mem : unitCirclePedal a w ∈ unitCircleTangentLine w := by
    change unitCirclePedal a w + w ^ 2 * star (unitCirclePedal a w) - 2 * w = 0
    simp only [unitCirclePedal, star_sub, star_add, star_div₀, star_mul, star_pow,
      star_ofReal_complex, star_ofNat, hinv]
    field_simp [hw0]
    ring
  refine ⟨hp_mem, ?_⟩
  intro z hz
  change z + w ^ 2 * star z - 2 * w = 0 at hz
  have hp_eq : unitCirclePedal a w + w ^ 2 * star (unitCirclePedal a w) - 2 * w = 0 := hp_mem
  have hdiff : (z - unitCirclePedal a w) + w ^ 2 * star (z - unitCirclePedal a w) = 0 := by
    rw [star_sub]
    linear_combination hz - hp_eq
  have horth :
      (z - unitCirclePedal a w) * star (unitCirclePedal a w - (a : ℂ)) +
        star (z - unitCirclePedal a w) * (unitCirclePedal a w - (a : ℂ)) = 0 := by
    have hdiff' : star (z - unitCirclePedal a w) = -w⁻¹ ^ 2 * (z - unitCirclePedal a w) := by
      have : w ^ 2 * star (z - unitCirclePedal a w) = -(z - unitCirclePedal a w) := by
        linear_combination hdiff
      field_simp [hw0]
      linear_combination this
    rw [hdiff']
    simp only [unitCirclePedal, star_sub, star_add, star_div₀, star_mul, star_pow,
      star_ofReal_complex, star_ofNat, hinv]
    field_simp [hw0]
    ring
  have hre :
      ((z - unitCirclePedal a w) * star (unitCirclePedal a w - (a : ℂ)) +
        star (z - unitCirclePedal a w) * (unitCirclePedal a w - (a : ℂ))).re =
      2 * ((z - unitCirclePedal a w) * star (unitCirclePedal a w - (a : ℂ))).re := by
    simp only [add_re, mul_re, Complex.star_def, conj_re, conj_im, mul_neg, sub_neg_eq_add]
    ring
  rw [horth, zero_re] at hre
  linarith

/-- Homothety relating the pedal curve of the unit circle with respect to `a` to the limaçon
envelope: `limaconParam a θ - a = 2 * (unitCirclePedal a (exp(i θ)) - a)`. -/
theorem limaconParam_eq_homothety_pedal (a θ : ℝ) :
    limaconParam a θ - (a : ℂ) =
      2 * (unitCirclePedal a (Complex.exp ((θ : ℂ) * Complex.I)) - (a : ℂ)) := by
  have h2θ : Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    ring_nf
  unfold limaconParam unitCirclePedal
  rw [h2θ]
  ring

end Papers.arxiv_2603_25160
