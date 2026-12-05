module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Volume Saddle Equation, Tilted Exponential Family, and Box Bounds (`arXiv:2608.00081v1`)

This module establishes the existence and uniqueness of the positive volume saddle point `c_*`,
analyzes the associated truncated-exponential family and free-energy functional, and proves the
exponential Markov upper bound and Chebyshev lower bound on clipped-cube volumes for Alexey
Yashunsky and Dmitrii Tabalin, *Value distributions for read-once polynomials on finite fields*
(`arXiv:2608.00081v1`), under standard Lean axioms, and is re-exported by
`Papers.«arxiv-2608.00081».VolumeAsymptotics`.

## Main Declarations

* `existsUnique_isVolumeSaddle` and `mem_Ioo_one_two_of_isVolumeSaddle`: unique solvability of
  `IsVolumeSaddle` on `(0, ∞)` and enclosure of the root in `(1, 2)`.
* `saddleLimitWidth`, `tiltedNorm`, `tiltedMean`, and `saddleObjective`: limiting chamber width,
  truncated-exponential normalization and mean, and free-energy functional, together with
  `saddle_identities`, `saddleObjective_le_at_saddle`, and `tiltedMean_lt_exp_neg_saddle`.
* `clippedCube` and `scaledBoxVol`, with exponential Markov upper bound
  `scaledBoxVol_le_exp_mul_tiltedNorm_pow` and truncated-exponential Chebyshev lower bound
  `scaledBoxVol_chebyshev_lower`.

## Source Correspondence

* `prop:B-volume-exact`, `eq:B-volume-saddle`, `eq:B-volume-rate`
  (`all_q_standalone.tex:2194-2204, 2259-2340`): `existsUnique_isVolumeSaddle`,
  `mem_Ioo_one_two_of_isVolumeSaddle`, `saddle_identities`, `saddleObjective_le_at_saddle`,
  `scaledBoxVol_le_exp_mul_tiltedNorm_pow`, `scaledBoxVol_chebyshev_lower`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00081

open MeasureTheory
open scoped BigOperators Interval

/-! ## Existence and uniqueness of the positive volume saddle point -/

private noncomputable def saddleGap (c : ℝ) : ℝ :=
  (1 - Real.exp (-c)) / c + c / (Real.exp c - 1) - 1

private lemma isVolumeSaddle_iff_saddleGap {c : ℝ} :
    IsVolumeSaddle c ↔ 0 < c ∧ saddleGap c = 0 := by
  rw [isVolumeSaddle_iff]
  unfold saddleGap
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma add_one_mul_exp_neg_sub_one_neg {c : ℝ} (hc : 0 < c) :
    (c + 1) * Real.exp (-c) - 1 < 0 := by
  have hmul := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hc.ne') (Real.exp_pos (-c))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma exp_mul_one_sub_sub_one_neg {c : ℝ} (hc : 0 < c) :
    Real.exp c * (1 - c) - 1 < 0 := by
  have hexp : 1 - c < Real.exp (-c) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hc.ne')]
  have hmul := mul_lt_mul_of_pos_left hexp (Real.exp_pos c)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma exp_sub_one_pos {c : ℝ} (hc : 0 < c) : 0 < Real.exp c - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)

private lemma hasDerivAt_one_sub_exp_neg_div {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) / x)
      (((c + 1) * Real.exp (-c) - 1) / c ^ 2) c := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-c)) c := by
    convert (hasDerivAt_neg' c).exp.const_sub (1 : ℝ) using 1; ring
  convert hnum.fun_div (hasDerivAt_id' c) hc.ne' using 1; ring

private lemma hasDerivAt_self_div_exp_sub_one {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ x / (Real.exp x - 1))
      ((Real.exp c * (1 - c) - 1) / (Real.exp c - 1) ^ 2) c := by
  have hden : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1) (Real.exp c) c := by
    simpa using (Real.hasDerivAt_exp c).sub_const (1 : ℝ)
  convert (hasDerivAt_id' c).fun_div hden (exp_sub_one_pos hc).ne' using 1; ring

private lemma strictAntiOn_self_div_exp_sub_one :
    StrictAntiOn (fun x : ℝ ↦ x / (Real.exp x - 1)) (Set.Ioi 0) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_self_div_exp_sub_one hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_self_div_exp_sub_one (interior_subset hx)).hasDerivWithinAt)
    fun _ hx ↦ div_neg_of_neg_of_pos (exp_mul_one_sub_sub_one_neg (interior_subset hx))
      (sq_pos_of_pos (exp_sub_one_pos (interior_subset hx)))

private lemma hasDerivAt_saddleGap {c : ℝ} (hc : 0 < c) :
    HasDerivAt saddleGap
      (((c + 1) * Real.exp (-c) - 1) / c ^ 2 +
        (Real.exp c * (1 - c) - 1) / (Real.exp c - 1) ^ 2) c := by
  unfold saddleGap
  simpa using ((hasDerivAt_one_sub_exp_neg_div hc).fun_add
    (hasDerivAt_self_div_exp_sub_one hc)).sub_const (1 : ℝ)

private lemma strictAntiOn_saddleGap : StrictAntiOn saddleGap (Set.Ioi 0) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_saddleGap hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_saddleGap (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ by
    have hx' : 0 < x := interior_subset hx
    linarith [div_neg_of_neg_of_pos (add_one_mul_exp_neg_sub_one_neg hx') (sq_pos_of_pos hx'),
      div_neg_of_neg_of_pos (exp_mul_one_sub_sub_one_neg hx')
        (sq_pos_of_pos (exp_sub_one_pos hx'))]

private lemma saddleGap_one_pos : 0 < saddleGap 1 := by
  unfold saddleGap
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_pos : 0 < Real.exp 1 - 1 := exp_sub_one_pos zero_lt_one
  have hident : (1 - Real.exp (-1)) / 1 + 1 / (Real.exp 1 - 1) - 1 =
      1 / (Real.exp 1 * (Real.exp 1 - 1)) := by
    rw [Real.exp_neg]; field_simp [he_pos.ne', he1_pos.ne']; ring
  rw [hident]; positivity

private lemma saddleGap_two_neg : saddleGap 2 < 0 := by
  unfold saddleGap
  have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have he2_sub : 0 < Real.exp 2 - 1 := exp_sub_one_pos zero_lt_two
  have hident : (1 - Real.exp (-2)) / 2 + 2 / (Real.exp 2 - 1) - 1 =
      (-(Real.exp 2) ^ 2 + 4 * Real.exp 2 + 1) / (2 * Real.exp 2 * (Real.exp 2 - 1)) := by
    rw [Real.exp_neg]; field_simp [he2_pos.ne', he2_sub.ne']; ring
  rw [hident]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have he2_gt : 7 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  nlinarith

/-- Every positive solution of `IsVolumeSaddle` lies strictly between `1` and `2`. -/
theorem mem_Ioo_one_two_of_isVolumeSaddle {c : ℝ} (hc : IsVolumeSaddle c) :
    c ∈ Set.Ioo 1 2 := by
  rcases isVolumeSaddle_iff_saddleGap.mp hc with ⟨hc_pos, hgap⟩
  refine ⟨by by_contra hle; push Not at hle; linarith [
      strictAntiOn_saddleGap.antitoneOn hc_pos (zero_lt_one : (0 : ℝ) < 1) hle, saddleGap_one_pos],
    by by_contra hge; push Not at hge; linarith [
      strictAntiOn_saddleGap.antitoneOn (zero_lt_two : (0 : ℝ) < 2) hc_pos hge, saddleGap_two_neg]⟩

/-- There exists a unique positive real number satisfying `IsVolumeSaddle`. -/
theorem existsUnique_isVolumeSaddle : ∃! c : ℝ, IsVolumeSaddle c := by
  have hcont : ContinuousOn saddleGap (Set.Icc 1 2) := fun x hx ↦
    (hasDerivAt_saddleGap (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont
    ⟨saddleGap_two_neg.le, saddleGap_one_pos.le⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hcIcc.1
  refine ⟨c, isVolumeSaddle_iff_saddleGap.mpr ⟨hc_pos, hc0⟩, fun d hd ↦ ?_⟩
  rcases isVolumeSaddle_iff_saddleGap.mp hd with ⟨hd_pos, hd0⟩
  exact strictAntiOn_saddleGap.injOn hd_pos hc_pos (hd0.trans hc0.symm)

/-! ## Saddle identities and global maximum of the tilted free-energy functional -/

/-- Limiting scaled coordinate width `c - 1 + exp (-c)` associated with `c > 0`. -/
noncomputable def saddleLimitWidth (c : ℝ) : ℝ := c - 1 + Real.exp (-c)

/-- Explicit formula for `saddleLimitWidth`. -/
theorem saddleLimitWidth_eq (c : ℝ) : saddleLimitWidth c = c - 1 + Real.exp (-c) := by rfl

/-- Normalization constant `(1 - exp (-lam * w)) / lam` of the truncated exponential law on
`[0, w]`. -/
noncomputable def tiltedNorm (lam w : ℝ) : ℝ := (1 - Real.exp (-lam * w)) / lam

/-- Explicit formula for `tiltedNorm`. -/
theorem tiltedNorm_eq (lam w : ℝ) : tiltedNorm lam w = (1 - Real.exp (-lam * w)) / lam := by rfl

/-- Mean `1 / lam - w / (exp (lam * w) - 1)` of the truncated exponential law on `[0, w]`. -/
noncomputable def tiltedMean (lam w : ℝ) : ℝ :=
  1 / lam - w / (Real.exp (lam * w) - 1)

/-- Explicit formula for `tiltedMean`. -/
theorem tiltedMean_eq (lam w : ℝ) :
    tiltedMean lam w = 1 / lam - w / (Real.exp (lam * w) - 1) := by rfl

/-- Tilted free-energy functional `lam * exp (-c) + log (tiltedNorm lam (saddleLimitWidth c))`. -/
noncomputable def saddleObjective (lam c : ℝ) : ℝ :=
  lam * Real.exp (-c) + Real.log (tiltedNorm lam (saddleLimitWidth c))

/-- Explicit formula for `saddleObjective`. -/
theorem saddleObjective_eq (lam c : ℝ) :
    saddleObjective lam c =
      lam * Real.exp (-c) + Real.log (tiltedNorm lam (saddleLimitWidth c)) := by rfl

/-- The limiting chamber width `saddleLimitWidth c` is strictly positive for `0 < c`. -/
theorem saddleLimitWidth_pos {c : ℝ} (hc : 0 < c) : 0 < saddleLimitWidth c := by
  rw [saddleLimitWidth_eq]; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hc.ne')]

/-- Continuity of `saddleLimitWidth`. -/
theorem continuous_saddleLimitWidth : Continuous saddleLimitWidth := by
  unfold saddleLimitWidth; fun_prop

private lemma hasDerivAt_saddleLimitWidth (c : ℝ) :
    HasDerivAt saddleLimitWidth (1 - Real.exp (-c)) c := by
  unfold saddleLimitWidth
  convert ((hasDerivAt_id' c).sub_const (1 : ℝ)).fun_add (hasDerivAt_neg' c).exp using 1; ring

/-- Strict positivity of `tiltedNorm lam w` for `0 < lam` and `0 < w`. -/
theorem tiltedNorm_pos {lam w : ℝ} (hlam : 0 < lam) (hw : 0 < w) :
    0 < tiltedNorm lam w :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) hlam

/-- Nonnegativity of `tiltedNorm lam w` for `0 < lam` and `0 ≤ w`. -/
theorem tiltedNorm_nonneg {lam w : ℝ} (hlam : 0 < lam) (hw : 0 ≤ w) :
    0 ≤ tiltedNorm lam w :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hlam.le

/-- Monotonicity of `w ↦ tiltedNorm lam w` for `0 < lam`. -/
theorem monotone_tiltedNorm {lam : ℝ} (hlam : 0 < lam) :
    Monotone (tiltedNorm lam) := fun w₁ w₂ hw ↦ by
  unfold tiltedNorm
  exact div_le_div_of_nonneg_right
    (by linarith [Real.exp_le_exp.mpr (by nlinarith : -lam * w₂ ≤ -lam * w₁)]) hlam.le

/-- Continuity of `w ↦ tiltedNorm lam w` for `0 < lam`. -/
theorem continuousAt_tiltedNorm {lam w : ℝ} (hlam : 0 < lam) :
    ContinuousAt (tiltedNorm lam) w := by
  have : lam ≠ 0 := hlam.ne'
  unfold tiltedNorm; fun_prop (disch := assumption)

/-- Continuity of `w ↦ tiltedMean lam w` for `0 < lam` and `0 < w`. -/
theorem continuousAt_tiltedMean {lam w : ℝ} (hlam : 0 < lam) (hw : 0 < w) :
    ContinuousAt (tiltedMean lam) w := by
  have : lam ≠ 0 := hlam.ne'
  have : Real.exp (lam * w) - 1 ≠ 0 := (exp_sub_one_pos (mul_pos hlam hw)).ne'
  unfold tiltedMean; fun_prop (disch := assumption)

private lemma integral_exp_neg_mul_Icc {lam w : ℝ} (hlam : 0 < lam) (hw : 0 ≤ w) :
    ∫ x in Set.Icc 0 w, Real.exp (-lam * x) = tiltedNorm lam w := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw]
  have hderiv : ∀ x ∈ Set.uIcc 0 w,
      HasDerivAt (fun y : ℝ ↦ -Real.exp (-lam * y) / lam) (Real.exp (-lam * x)) x := fun x _ ↦ by
    convert (hasDerivAt_const_mul (-lam) (x := x)).exp.fun_neg.div_const lam using 1
    field_simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 w)]
  unfold tiltedNorm; simp [sub_div]; ring

private lemma saddle_sq_mul_exp_neg {c : ℝ} (hc : IsVolumeSaddle c) :
    c ^ 2 * Real.exp (-c) = (1 - Real.exp (-c)) * saddleLimitWidth c := by
  rcases isVolumeSaddle_iff.mp hc with ⟨hc_pos, hsad⟩
  have he1 : 0 < Real.exp c - 1 := exp_sub_one_pos hc_pos
  have hcross : (1 - Real.exp (-c)) * (Real.exp c - 1) = c * (Real.exp c - 1 - c) := by
    have h := hsad; field_simp [hc_pos.ne', he1.ne'] at h; linarith
  have hmul := congr_arg (fun z : ℝ ↦ z * Real.exp (-c)) hcross
  have hexp_mul : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [saddleLimitWidth_eq]
  calc
    c ^ 2 * Real.exp (-c) =
        c * (Real.exp c * Real.exp (-c) - Real.exp (-c)) -
          (c * (Real.exp c - 1 - c)) * Real.exp (-c) := by ring
    _ = c * (1 - Real.exp (-c)) -
          ((1 - Real.exp (-c)) * (Real.exp c - 1)) * Real.exp (-c) := by rw [hexp_mul, hmul]
    _ = c * (1 - Real.exp (-c)) -
          (1 - Real.exp (-c)) * (Real.exp c * Real.exp (-c) - Real.exp (-c)) := by ring
    _ = (1 - Real.exp (-c)) * (c - 1 + Real.exp (-c)) := by rw [hexp_mul]; ring

/-- Identities satisfied by the tilted mean, normalization, and free-energy functional at a
solution of `IsVolumeSaddle`. -/
theorem saddle_identities {c : ℝ} (hc : IsVolumeSaddle c) :
    let wStar := saddleLimitWidth c
    let lamStar := c / wStar
    tiltedMean lamStar wStar = Real.exp (-c) ∧
      tiltedNorm lamStar wStar = c * Real.exp (-c) ∧
      lamStar * Real.exp (-c) = (1 - Real.exp (-c)) / c ∧
      saddleObjective lamStar c = volumeLogRate c + 1 := by
  rcases isVolumeSaddle_iff.mp hc with ⟨hc_pos, hsad⟩
  dsimp only
  set wStar := saddleLimitWidth c
  set lamStar := c / wStar
  have hw_pos : 0 < wStar := saddleLimitWidth_pos hc_pos
  have hlw : lamStar * wStar = c := div_mul_cancel₀ c hw_pos.ne'
  have hsq : c ^ 2 * Real.exp (-c) = (1 - Real.exp (-c)) * wStar := saddle_sq_mul_exp_neg hc
  have hid2 : tiltedNorm lamStar wStar = c * Real.exp (-c) := by
    unfold tiltedNorm; rw [neg_mul, hlw]
    change (1 - Real.exp (-c)) / (c / wStar) = c * Real.exp (-c)
    field_simp [hc_pos.ne', hw_pos.ne']; linarith [hsq]
  have hid3 : lamStar * Real.exp (-c) = (1 - Real.exp (-c)) / c := by
    change (c / wStar) * Real.exp (-c) = (1 - Real.exp (-c)) / c
    field_simp [hc_pos.ne', hw_pos.ne']; linarith [hsq]
  have hid1 : tiltedMean lamStar wStar = Real.exp (-c) := by
    unfold tiltedMean; rw [hlw]
    change 1 / (c / wStar) - wStar / (Real.exp c - 1) = Real.exp (-c)
    rw [one_div_div]
    have hrew : wStar / c - wStar / (Real.exp c - 1) =
        (wStar / c) * (1 - c / (Real.exp c - 1)) := by
      field_simp [hc_pos.ne', (exp_sub_one_pos hc_pos).ne']
    rw [hrew, ← hsad]; field_simp [hc_pos.ne']; linarith [hsq]
  refine ⟨hid1, hid2, hid3, ?_⟩
  unfold saddleObjective
  rw [hid2, hid3, Real.log_mul hc_pos.ne' (Real.exp_pos (-c)).ne', Real.log_exp, volumeLogRate_eq]
  ring

private lemma strictAntiOn_div_saddleLimitWidth :
    StrictAntiOn (fun c : ℝ ↦ c / saddleLimitWidth c) (Set.Ioi 0) := by
  have hderiv : ∀ x > 0, HasDerivAt (fun c : ℝ ↦ c / saddleLimitWidth c)
      (((x + 1) * Real.exp (-x) - 1) / (saddleLimitWidth x) ^ 2) x := fun x hx ↦ by
    convert (hasDerivAt_id' x).fun_div (hasDerivAt_saddleLimitWidth x)
      (saddleLimitWidth_pos hx).ne' using 1
    rw [saddleLimitWidth_eq]; ring
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦
    div_neg_of_neg_of_pos (add_one_mul_exp_neg_sub_one_neg (interior_subset hx))
      (sq_pos_of_pos (saddleLimitWidth_pos (interior_subset hx)))

private lemma hasDerivAt_saddleObjective {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (saddleObjective lam)
      (lam * Real.exp (-x) * (Real.exp x - Real.exp (lam * saddleLimitWidth x)) /
        (Real.exp (lam * saddleLimitWidth x) - 1)) x := by
  have hw_pos : 0 < saddleLimitWidth x := saddleLimitWidth_pos hx
  have hZ_pos : 0 < tiltedNorm lam (saddleLimitWidth x) := tiltedNorm_pos hlam hw_pos
  have h1 : HasDerivAt (fun y : ℝ ↦ lam * Real.exp (-y)) (-lam * Real.exp (-x)) x := by
    convert (hasDerivAt_neg' x).exp.const_mul lam using 1; ring
  have hZ : HasDerivAt (fun y : ℝ ↦ tiltedNorm lam (saddleLimitWidth y))
      ((1 - Real.exp (-x)) * Real.exp (-lam * saddleLimitWidth x)) x := by
    unfold tiltedNorm
    have hmul : HasDerivAt (fun y : ℝ ↦ -lam * saddleLimitWidth y)
        (-lam * (1 - Real.exp (-x))) x := (hasDerivAt_saddleLimitWidth x).const_mul (-lam)
    convert (hmul.exp.const_sub (1 : ℝ)).div_const lam using 1
    field_simp [hlam.ne']
  unfold saddleObjective
  convert h1.fun_add (hZ.log hZ_pos.ne') using 1
  unfold tiltedNorm
  have heA_pos : 0 < Real.exp (lam * saddleLimitWidth x) - 1 :=
    exp_sub_one_pos (mul_pos hlam hw_pos)
  rw [neg_mul lam (saddleLimitWidth x), Real.exp_neg (lam * saddleLimitWidth x), Real.exp_neg x]
  have heA_ne : Real.exp (lam * saddleLimitWidth x) ≠ 0 := (Real.exp_pos _).ne'
  have hex_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1sub_ne : 1 - (Real.exp (lam * saddleLimitWidth x))⁻¹ ≠ 0 := fun h0 ↦ by
    have : Real.exp (lam * saddleLimitWidth x) = 1 := inv_eq_one.mp (by linarith)
    linarith
  field_simp [hlam.ne', heA_pos.ne', heA_ne, hex_ne, h1sub_ne]
  ring

/-- Global maximization of `c ↦ saddleObjective (cStar / saddleLimitWidth cStar) c` on `(0, ∞)`
at a saddle point `cStar`. -/
theorem saddleObjective_le_at_saddle {cStar c : ℝ}
    (hcStar : IsVolumeSaddle cStar) (hc : 0 < c) :
    let lamStar := cStar / saddleLimitWidth cStar
    saddleObjective lamStar c ≤ saddleObjective lamStar cStar := by
  dsimp only
  set lamStar := cStar / saddleLimitWidth cStar
  have hcStar_pos : 0 < cStar := (isVolumeSaddle_iff.mp hcStar).1
  have hlam_pos : 0 < lamStar := div_pos hcStar_pos (saddleLimitWidth_pos hcStar_pos)
  rcases le_total c cStar with hle | hge
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c cStar)
      (fun x hx ↦ (hasDerivAt_saddleObjective hlam_pos
        (lt_of_lt_of_le hc hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_saddleObjective hlam_pos
        (lt_of_lt_of_le hc (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ ?_) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    have hxIoo : x ∈ Set.Ioo c cStar := by simpa [interior_Icc] using hx
    have hx_pos : 0 < x := lt_trans hc hxIoo.1
    have hmul_lt : lamStar * saddleLimitWidth x < x :=
      (lt_div_iff₀ (saddleLimitWidth_pos hx_pos)).mp
        (strictAntiOn_div_saddleLimitWidth hx_pos hcStar_pos hxIoo.2)
    exact div_nonneg (mul_nonneg (mul_pos hlam_pos (Real.exp_pos (-x))).le
      (sub_pos.mpr (Real.exp_lt_exp.mpr hmul_lt)).le)
      (exp_sub_one_pos (mul_pos hlam_pos (saddleLimitWidth_pos hx_pos))).le
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc cStar c)
      (fun x hx ↦ (hasDerivAt_saddleObjective hlam_pos
        (lt_of_lt_of_le hcStar_pos hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_saddleObjective hlam_pos
        (lt_of_lt_of_le hcStar_pos (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ ?_) ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    have hxIoo : x ∈ Set.Ioo cStar c := by simpa [interior_Icc] using hx
    have hx_pos : 0 < x := lt_trans hcStar_pos hxIoo.1
    have hmul_lt : x < lamStar * saddleLimitWidth x :=
      (div_lt_iff₀ (saddleLimitWidth_pos hx_pos)).mp
        (strictAntiOn_div_saddleLimitWidth hcStar_pos hx_pos hxIoo.1)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos hlam_pos (Real.exp_pos (-x))).le
        (sub_nonpos.mpr (Real.exp_lt_exp.mpr hmul_lt).le))
      (exp_sub_one_pos (mul_pos hlam_pos (saddleLimitWidth_pos hx_pos))).le

/-- For `0 < w₀ < saddleLimitWidth cStar`, the tilted mean at `w₀` is strictly below
`exp (-cStar)`. -/
theorem tiltedMean_lt_exp_neg_saddle {cStar w₀ : ℝ} (hcStar : IsVolumeSaddle cStar)
    (hw₀ : w₀ ∈ Set.Ioo 0 (saddleLimitWidth cStar)) :
    let lamStar := cStar / saddleLimitWidth cStar
    tiltedMean lamStar w₀ < Real.exp (-cStar) := by
  dsimp only
  set wStar := saddleLimitWidth cStar
  set lamStar := cStar / wStar
  have hcStar_pos : 0 < cStar := (isVolumeSaddle_iff.mp hcStar).1
  have hlam_pos : 0 < lamStar := div_pos hcStar_pos (saddleLimitWidth_pos hcStar_pos)
  have hid1 : tiltedMean lamStar wStar = Real.exp (-cStar) := (saddle_identities hcStar).1
  rw [← hid1]
  unfold tiltedMean
  have hanti := strictAntiOn_self_div_exp_sub_one (mul_pos hlam_pos hw₀.1)
    (mul_pos hlam_pos (hw₀.1.trans hw₀.2)) (mul_lt_mul_of_pos_left hw₀.2 hlam_pos)
  have hdiv := div_lt_div_of_pos_right hanti hlam_pos
  have hrew : ∀ u : ℝ, (lamStar * u / (Real.exp (lamStar * u) - 1)) / lamStar =
      u / (Real.exp (lamStar * u) - 1) := fun u ↦ by field_simp [hlam_pos.ne']
  rw [hrew wStar, hrew w₀] at hdiv
  linarith

/-! ## Clipped-cube volume, Markov upper bound, and Chebyshev lower bound -/

/-- The cube `[0, w]^m` intersected with the half-space `∑ i, x i ≤ L`. -/
def clippedCube (m : ℕ) (w L : ℝ) : Set (Fin m → ℝ) :=
  {x : Fin m → ℝ | (∀ i, x i ∈ Set.Icc 0 w) ∧ ∑ i, x i ≤ L}

/-- Explicit set-builder formula for `clippedCube`. -/
theorem clippedCube_def (m : ℕ) (w L : ℝ) :
    clippedCube m w L = {x : Fin m → ℝ | (∀ i, x i ∈ Set.Icc 0 w) ∧ ∑ i, x i ≤ L} := by rfl

@[simp, grind =]
theorem mem_clippedCube_iff {m : ℕ} {w L : ℝ} {x : Fin m → ℝ} :
    x ∈ clippedCube m w L ↔ (∀ i, x i ∈ Set.Icc 0 w) ∧ ∑ i, x i ≤ L := Iff.rfl

/-- Real Lebesgue volume of the scaled clipped cube `clippedCube m w (m * α)`. -/
noncomputable def scaledBoxVol (m : ℕ) (w α : ℝ) : ℝ :=
  volume.real (clippedCube m w ((m : ℝ) * α))

/-- Explicit formula for `scaledBoxVol`. -/
theorem scaledBoxVol_eq (m : ℕ) (w α : ℝ) :
    scaledBoxVol m w α = volume.real (clippedCube m w ((m : ℝ) * α)) := by rfl

private lemma volume_clippedCube_lt_top (m : ℕ) {w : ℝ} (L : ℝ) :
    volume (clippedCube m w L) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (s := clippedCube m w L)
    (t := Set.univ.pi fun _ : Fin m ↦ Set.Icc 0 w) fun x hx i _ ↦ hx.1 i) ?_
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]

/-- Monotonicity of `scaledBoxVol m w α` in both the box width `w` and average cap `α`. -/
theorem scaledBoxVol_mono {m : ℕ} {w₁ w₂ α₁ α₂ : ℝ} (hw : w₁ ≤ w₂) (hα : α₁ ≤ α₂) :
    scaledBoxVol m w₁ α₁ ≤ scaledBoxVol m w₂ α₂ :=
  measureReal_mono
    (fun _ ⟨hbox, hsum⟩ ↦ ⟨fun i ↦ ⟨(hbox i).1, (hbox i).2.trans hw⟩,
      hsum.trans (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg m))⟩)
    (volume_clippedCube_lt_top m _).ne

/-- Exponential Markov upper bound on `scaledBoxVol m w α` in terms of `tiltedNorm`. -/
theorem scaledBoxVol_le_exp_mul_tiltedNorm_pow (m : ℕ) {w : ℝ} (hw : 0 ≤ w) (α : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    scaledBoxVol m w α ≤ Real.exp (lam * ((m : ℝ) * α)) * tiltedNorm lam w ^ m := by
  let g : ℝ → ℝ := (Set.Icc 0 w).indicator fun _ ↦ (1 : ℝ)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hmul_eq : (fun x : ℝ ↦ Real.exp (-(lam * x)) * g x) =
      (Set.Icc 0 w).indicator (fun x ↦ Real.exp (-lam * x)) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 w <;> simp [g, hx, neg_mul]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(lam * x)) * g x) := by
    rw [hmul_eq, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-lam * x))).integrableOn_Icc
  have h1d : ∫ x : ℝ, Real.exp (-(lam * x)) * g x = tiltedNorm lam w := by
    rw [hmul_eq, integral_indicator measurableSet_Icc, integral_exp_neg_mul_Icc hlam hw]
  have hprod_eq : (fun x : Fin m → ℝ ↦ ∏ i : Fin m, g (x i)) =
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc 0 w).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : ∀ i : Fin m, x i ∈ Set.Icc 0 w
    · rw [Set.indicator_of_mem fun i _ ↦ hx i]
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hx i) _
    · have hxpi : x ∉ Set.univ.pi fun _ : Fin m ↦ Set.Icc 0 w := fun h ↦ hx fun i ↦ h i trivial
      push Not at hx; rcases hx with ⟨i₀, hi₀⟩
      rw [Set.indicator_of_notMem hxpi,
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)]
  have hbox_meas : MeasurableSet (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) w) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hset : {x : Fin m → ℝ | ∑ i, x i ≤ (m : ℝ) * α} ∩
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc 0 w) = clippedCube m w ((m : ℝ) * α) := by
    ext x
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨fun i ↦ hx2 i trivial, hx1⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨hx2, fun i _ ↦ hx1 i⟩⟩
  have hlhs : ∫ x in {x : Fin m → ℝ | ∑ i, x i ≤ (m : ℝ) * α}, ∏ i, g (x i) =
      scaledBoxVol m w α := by
    rw [hprod_eq, setIntegral_indicator hbox_meas, setIntegral_one_eq_measureReal, hset]; rfl
  have hbound := TauCeti.setIntegral_prod_le_exp_mul_pow (ι := Fin m) hg_nn hlam.le hint
    ((m : ℝ) * α)
  rwa [hlhs, h1d, Fintype.card_fin] at hbound

private noncomputable def tiltedDensity (lam w₀ x : ℝ) : ℝ :=
  (Set.Icc 0 w₀).indicator (fun u ↦ Real.exp (-lam * u) / tiltedNorm lam w₀) x

private lemma tiltedDensity_nonneg {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : 0 < w₀) (x : ℝ) :
    0 ≤ tiltedDensity lam w₀ x :=
  Set.indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (tiltedNorm_pos hlam hw₀).le) x

private lemma integrable_pow_mul_tiltedDensity {lam w₀ : ℝ} (r : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ r * tiltedDensity lam w₀ x) := by
  have heq : (fun x : ℝ ↦ x ^ r * tiltedDensity lam w₀ x) =
      (Set.Icc 0 w₀).indicator
        (fun u ↦ u ^ r * (Real.exp (-lam * u) / tiltedNorm lam w₀)) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 w₀ <;> simp [tiltedDensity, hx]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous _).integrableOn_Icc

private lemma integrable_tiltedDensity {lam w₀ : ℝ} :
    Integrable (tiltedDensity lam w₀) := by
  simpa using integrable_pow_mul_tiltedDensity (lam := lam) (w₀ := w₀) 0

private lemma integral_tiltedDensity {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : 0 < w₀) :
    ∫ x : ℝ, tiltedDensity lam w₀ x = 1 := by
  unfold tiltedDensity
  rw [integral_indicator measurableSet_Icc, integral_div,
    integral_exp_neg_mul_Icc hlam hw₀.le, div_self (tiltedNorm_pos hlam hw₀).ne']

private lemma integral_id_mul_tiltedDensity {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : 0 < w₀) :
    ∫ x : ℝ, x * tiltedDensity lam w₀ x = tiltedMean lam w₀ := by
  have heq : (fun x : ℝ ↦ x * tiltedDensity lam w₀ x) =
      (Set.Icc 0 w₀).indicator (fun u ↦ u * Real.exp (-lam * u) / tiltedNorm lam w₀) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 w₀ <;> simp [tiltedDensity, hx, mul_div_assoc]
  rw [heq, integral_indicator measurableSet_Icc, integral_div,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw₀.le]
  have hderiv : ∀ x ∈ Set.uIcc 0 w₀,
      HasDerivAt (fun u : ℝ ↦ -((lam * u + 1) * Real.exp (-lam * u)) / lam ^ 2)
        (x * Real.exp (-lam * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ lam * u + 1) lam x := by
      simpa using (hasDerivAt_const_mul lam (x := x)).add_const (1 : ℝ)
    convert (hlin.fun_mul (hasDerivAt_const_mul (-lam) (x := x)).exp).fun_neg.div_const
      (lam ^ 2) using 1
    field_simp [hlam.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 w₀)]
  unfold tiltedNorm tiltedMean
  have hZ_pos : 0 < (1 - Real.exp (-lam * w₀)) / lam := tiltedNorm_pos hlam hw₀
  have h1sub_ne : 1 - Real.exp (-lam * w₀) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hZ_pos; exact lt_irrefl 0 hZ_pos
  have he_pos : 0 < Real.exp (lam * w₀) - 1 := exp_sub_one_pos (mul_pos hlam hw₀)
  have hexp_neg : Real.exp (-lam * w₀) = (Real.exp (lam * w₀))⁻¹ := by rw [neg_mul, Real.exp_neg]
  simp only [mul_zero, zero_add, Real.exp_zero, mul_one]
  rw [hexp_neg] at h1sub_ne ⊢
  field_simp [hlam.ne', h1sub_ne, he_pos.ne', (Real.exp_pos (lam * w₀)).ne']
  ring

private lemma tiltedMean_mem_Icc {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : 0 < w₀) :
    tiltedMean lam w₀ ∈ Set.Icc 0 w₀ := by
  rw [← integral_id_mul_tiltedDensity hlam hw₀]
  refine ⟨integral_nonneg fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Set.Icc 0 w₀
    · exact mul_nonneg hx.1 (tiltedDensity_nonneg hlam hw₀ x)
    · simp [tiltedDensity, hx]
  · calc
      ∫ x : ℝ, x * tiltedDensity lam w₀ x ≤ ∫ x : ℝ, w₀ * tiltedDensity lam w₀ x := by
        refine integral_mono (by simpa using integrable_pow_mul_tiltedDensity 1)
          (integrable_tiltedDensity.const_mul w₀) fun x ↦ ?_
        by_cases hx : x ∈ Set.Icc 0 w₀
        · exact mul_le_mul_of_nonneg_right hx.2 (tiltedDensity_nonneg hlam hw₀ x)
        · simp [tiltedDensity, hx]
      _ = w₀ := by rw [integral_const_mul, integral_tiltedDensity hlam hw₀, mul_one]

private lemma integrable_sub_tiltedMean_mul {lam w₀ : ℝ} :
    Integrable (fun x : ℝ ↦ (x - tiltedMean lam w₀) * tiltedDensity lam w₀ x) := by
  have heq : (fun x : ℝ ↦ (x - tiltedMean lam w₀) * tiltedDensity lam w₀ x) =
      fun x : ℝ ↦ x ^ 1 * tiltedDensity lam w₀ x -
        tiltedMean lam w₀ * tiltedDensity lam w₀ x := by ext x; ring
  rw [heq]
  exact (integrable_pow_mul_tiltedDensity 1).sub (integrable_tiltedDensity.const_mul _)

private lemma integral_sub_tiltedMean_mul {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : 0 < w₀) :
    ∫ x : ℝ, (x - tiltedMean lam w₀) * tiltedDensity lam w₀ x = 0 := by
  have heq : (fun x : ℝ ↦ (x - tiltedMean lam w₀) * tiltedDensity lam w₀ x) =
      fun x : ℝ ↦ x * tiltedDensity lam w₀ x -
        tiltedMean lam w₀ * tiltedDensity lam w₀ x := by ext x; ring
  rw [heq, integral_sub (by simpa using integrable_pow_mul_tiltedDensity 1)
    (integrable_tiltedDensity.const_mul _), integral_id_mul_tiltedDensity hlam hw₀,
    integral_const_mul, integral_tiltedDensity hlam hw₀, mul_one, sub_self]

private lemma integrable_sq_sub_tiltedMean_mul {lam w₀ : ℝ} :
    Integrable (fun x : ℝ ↦ (x - tiltedMean lam w₀) ^ 2 * tiltedDensity lam w₀ x) := by
  have heq : (fun x : ℝ ↦ (x - tiltedMean lam w₀) ^ 2 * tiltedDensity lam w₀ x) =
      fun x : ℝ ↦ x ^ 2 * tiltedDensity lam w₀ x -
        2 * tiltedMean lam w₀ * (x ^ 1 * tiltedDensity lam w₀ x) +
        tiltedMean lam w₀ ^ 2 * tiltedDensity lam w₀ x := by ext x; ring
  rw [heq]
  exact ((integrable_pow_mul_tiltedDensity 2).sub
    ((integrable_pow_mul_tiltedDensity 1).const_mul _)).add
    (integrable_tiltedDensity.const_mul _)

private lemma integral_sq_sub_tiltedMean_le {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : 0 < w₀) :
    ∫ x : ℝ, (x - tiltedMean lam w₀) ^ 2 * tiltedDensity lam w₀ x ≤ w₀ ^ 2 := by
  have hμ := tiltedMean_mem_Icc hlam hw₀
  calc
    ∫ x : ℝ, (x - tiltedMean lam w₀) ^ 2 * tiltedDensity lam w₀ x ≤
        ∫ x : ℝ, w₀ ^ 2 * tiltedDensity lam w₀ x := by
      refine integral_mono integrable_sq_sub_tiltedMean_mul
        (integrable_tiltedDensity.const_mul (w₀ ^ 2)) fun x ↦ ?_
      by_cases hx : x ∈ Set.Icc 0 w₀
      · exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hx.2, hμ.1, hμ.2])
          (tiltedDensity_nonneg hlam hw₀ x)
      · simp [tiltedDensity, hx]
    _ = w₀ ^ 2 := by rw [integral_const_mul, integral_tiltedDensity hlam hw₀, mul_one]

private lemma integrable_and_secondMoment_sum_tiltedDensity (m : ℕ) {lam w₀ : ℝ}
    (hlam : 0 < lam) (hw₀ : 0 < w₀) :
    Integrable (fun x : Fin m → ℝ ↦
      (∑ i : Fin m, (x i - tiltedMean lam w₀)) ^ 2 * ∏ k : Fin m, tiltedDensity lam w₀ (x k)) ∧
    ∫ x : Fin m → ℝ,
      (∑ i : Fin m, (x i - tiltedMean lam w₀)) ^ 2 * ∏ k : Fin m, tiltedDensity lam w₀ (x k) ≤
      (m : ℝ) * w₀ ^ 2 := by
  set μ₀ := tiltedMean lam w₀
  set q := tiltedDensity lam w₀
  let f : Fin m → Fin m → Fin m → ℝ → ℝ := fun i j k u ↦
    if i = j then
      if k = i then (u - μ₀) ^ 2 * q u else q u
    else
      if k = i then (u - μ₀) * q u else if k = j then (u - μ₀) * q u else q u
  have hf_int : ∀ i j k, Integrable (f i j k) := fun i j k ↦ by
    dsimp [f]; split_ifs
    exacts [integrable_sq_sub_tiltedMean_mul, integrable_tiltedDensity,
      integrable_sub_tiltedMean_mul, integrable_sub_tiltedMean_mul, integrable_tiltedDensity]
  have hterm_eq : ∀ (i j : Fin m) (x : Fin m → ℝ),
      (x i - μ₀) * (x j - μ₀) * (∏ k : Fin m, q (x k)) = ∏ k : Fin m, f i j k (x k) := by
    intro i j x
    by_cases hij : i = j
    · subst hij
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ q (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ f i i k (x k)) (Finset.mem_univ i)]
      have hhead : (x i - μ₀) * (x i - μ₀) * q (x i) = f i i i (x i) := by dsimp [f]; simp [sq]
      have htail : ∏ k ∈ Finset.univ.erase i, q (x k) =
          ∏ k ∈ Finset.univ.erase i, f i i k (x k) :=
        Finset.prod_congr rfl fun k hk ↦ by dsimp [f]; simp [(Finset.mem_erase.mp hk).1]
      rw [← mul_assoc, hhead, htail]
    · have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ q (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ q (x k)) hj_er,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ f i j k (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ f i j k (x k)) hj_er]
      have hfi : f i j i (x i) = (x i - μ₀) * q (x i) := by dsimp [f]; simp [hij]
      have hfj : f i j j (x j) = (x j - μ₀) * q (x j) := by dsimp [f]; simp [hij, Ne.symm hij]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, q (x k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, f i j k (x k) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        dsimp [f]; simp [hij, hki, hkj]
      rw [hfi, hfj, ← hrest]; ring
  have hexpand : (fun x : Fin m → ℝ ↦
      (∑ i : Fin m, (x i - μ₀)) ^ 2 * ∏ k : Fin m, q (x k)) =
      fun x : Fin m → ℝ ↦ ∑ i : Fin m, ∑ j : Fin m, ∏ k : Fin m, f i j k (x k) := by
    ext x; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ hterm_eq i j x
  have hint_all : Integrable (fun x : Fin m → ℝ ↦
      ∑ i : Fin m, ∑ j : Fin m, ∏ k : Fin m, f i j k (x k)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      Integrable.fintype_prod fun k ↦ hf_int i j k
  rw [hexpand]; refine ⟨hint_all, ?_⟩
  rw [integral_finsetSum (μ := volume) Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ Integrable.fintype_prod fun k ↦ hf_int i j k]
  have hsum_le : ∀ i : Fin m,
      ∫ x : Fin m → ℝ, ∑ j : Fin m, ∏ k : Fin m, f i j k (x k) ≤ w₀ ^ 2 := fun i ↦ by
    rw [integral_finsetSum (μ := volume) Finset.univ fun j _ ↦
      Integrable.fintype_prod fun k ↦ hf_int i j k]
    calc
      ∑ j : Fin m, ∫ x : Fin m → ℝ, ∏ k : Fin m, f i j k (x k) =
          ∑ j : Fin m, if i = j then ∫ u : ℝ, (u - μ₀) ^ 2 * q u else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_fintype_prod_volume_eq_prod]
        split_ifs with hij
        · subst hij
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ u : ℝ, f i i k u)
            (Finset.mem_univ i)]
          have hi_eq : ∫ u : ℝ, f i i i u = ∫ u : ℝ, (u - μ₀) ^ 2 * q u := by dsimp [f]; simp
          have her_eq : ∏ k ∈ Finset.univ.erase i, ∫ u : ℝ, f i i k u = 1 :=
            Finset.prod_eq_one fun k hk ↦ by
              dsimp [f]; simp [(Finset.mem_erase.mp hk).1, q, integral_tiltedDensity hlam hw₀]
          rw [hi_eq, her_eq, mul_one]
        · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp [f]; simp [hij, μ₀, q, integral_sub_tiltedMean_mul hlam hw₀]
      _ = ∫ u : ℝ, (u - μ₀) ^ 2 * q u := by simp
      _ ≤ w₀ ^ 2 := integral_sq_sub_tiltedMean_le hlam hw₀
  calc
    ∑ i : Fin m, ∫ x : Fin m → ℝ, ∑ j : Fin m, ∏ k : Fin m, f i j k (x k) ≤
        ∑ _ : Fin m, w₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ hsum_le i
    _ = (m : ℝ) * w₀ ^ 2 := by simp

/-- Truncated-exponential Chebyshev lower bound on `scaledBoxVol m w₀ (tiltedMean lam w₀ + ε)`. -/
theorem scaledBoxVol_chebyshev_lower {m : ℕ} (hm : 0 < m) {lam w₀ ε : ℝ}
    (hlam : 0 < lam) (hw₀ : 0 < w₀) (hε : 0 < ε)
    (hm_large : 2 * w₀ ^ 2 / ε ^ 2 ≤ (m : ℝ)) :
    let Z₀ := tiltedNorm lam w₀
    let μ₀ := tiltedMean lam w₀
    (1 / 2 : ℝ) * (Z₀ * Real.exp (lam * (μ₀ - ε))) ^ m ≤
      scaledBoxVol m w₀ (μ₀ + ε) := by
  dsimp only
  set Z₀ := tiltedNorm lam w₀
  set μ₀ := tiltedMean lam w₀
  set q := tiltedDensity lam w₀
  let Q : (Fin m → ℝ) → ℝ := fun x ↦ ∏ k : Fin m, q (x k)
  let E : Set (Fin m → ℝ) :=
    {x : Fin m → ℝ | (∀ i, x i ∈ Set.Icc 0 w₀) ∧ |∑ i, x i - (m : ℝ) * μ₀| ≤ (m : ℝ) * ε}
  have hbox_eq : {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc 0 w₀} =
      ⋂ i : Fin m, (fun x : Fin m → ℝ ↦ x i) ⁻¹' Set.Icc 0 w₀ := by ext x; simp
  have hE_meas : MeasurableSet E := by
    change MeasurableSet ({x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc 0 w₀} ∩
      {x : Fin m → ℝ | |∑ i, x i - (m : ℝ) * μ₀| ≤ (m : ℝ) * ε})
    rw [hbox_eq]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hQ_int : Integrable Q := Integrable.fintype_prod fun _ ↦ integrable_tiltedDensity
  have hQ_nn : ∀ x, 0 ≤ Q x := fun x ↦
    Finset.prod_nonneg fun k _ ↦ tiltedDensity_nonneg hlam hw₀ (x k)
  have hQ_tot : ∫ x : Fin m → ℝ, Q x = 1 := by
    dsimp [Q]; rw [integral_fintype_prod_volume_eq_pow, integral_tiltedDensity hlam hw₀, one_pow]
  have hmε_pos : 0 < (m : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hm) hε
  obtain ⟨hS2_int, hmom⟩ := integrable_and_secondMoment_sum_tiltedDensity m hlam hw₀
  let S2 : (Fin m → ℝ) → ℝ := fun x ↦ (∑ i : Fin m, (x i - μ₀)) ^ 2 * Q x
  have hcheb_pt : ∀ x : Fin m → ℝ,
      Q x - E.indicator Q x ≤ S2 x / ((m : ℝ) * ε) ^ 2 := fun x ↦ by
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE, sub_self]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (hQ_nn x)) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hxE, sub_zero]
      by_cases hbox : ∀ i, x i ∈ Set.Icc 0 w₀
      · have hdev : (m : ℝ) * ε < |∑ i, x i - (m : ℝ) * μ₀| := by
          by_contra hle; push Not at hle; exact hxE ⟨hbox, hle⟩
        have hsum_sub : ∑ i : Fin m, (x i - μ₀) = ∑ i : Fin m, x i - (m : ℝ) * μ₀ := by
          simp [Finset.sum_sub_distrib]
        have hsq : ((m : ℝ) * ε) ^ 2 ≤ (∑ i : Fin m, (x i - μ₀)) ^ 2 := by
          rw [hsum_sub, ← sq_abs (∑ i, x i - (m : ℝ) * μ₀)]
          exact pow_le_pow_left₀ hmε_pos.le hdev.le 2
        rw [le_div_iff₀ (sq_pos_of_pos hmε_pos), mul_comm (Q x)]
        exact mul_le_mul_of_nonneg_right hsq (hQ_nn x)
      · push Not at hbox; rcases hbox with ⟨i₀, hi₀⟩
        have hQ0 : Q x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [q, tiltedDensity, hi₀])
        simp [S2, hQ0]
  have hE_int : Integrable (E.indicator Q) := hQ_int.indicator hE_meas
  have hhalf_le_E : (1 / 2 : ℝ) ≤ ∫ x in E, Q x := by
    have hint_ineq := integral_mono (hQ_int.sub hE_int) (hS2_int.div_const _) hcheb_pt
    rw [integral_sub' hQ_int hE_int, hQ_tot, integral_indicator hE_meas, integral_div] at hint_ineq
    have hdiv_le : (∫ x, S2 x) / ((m : ℝ) * ε) ^ 2 ≤
        ((m : ℝ) * w₀ ^ 2) / ((m : ℝ) * ε) ^ 2 :=
      div_le_div_of_nonneg_right hmom (sq_nonneg _)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hhalf : ((m : ℝ) * w₀ ^ 2) / ((m : ℝ) * ε) ^ 2 ≤ 1 / 2 := by
      have hsimp : ((m : ℝ) * w₀ ^ 2) / ((m : ℝ) * ε) ^ 2 = w₀ ^ 2 / ((m : ℝ) * ε ^ 2) := by
        field_simp [hm_ne, hε.ne']
      rw [hsimp, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (sq_pos_of_pos hε)] at hm_large
      linarith
    linarith [hint_ineq.trans hdiv_le]
  have hZ₀_pos : 0 < Z₀ := tiltedNorm_pos hlam hw₀
  let r : ℝ := Z₀ * Real.exp (lam * (μ₀ - ε))
  have hr_pos : 0 < r := mul_pos hZ₀_pos (Real.exp_pos _)
  have hQ_upper_on_E : ∀ x ∈ E, Q x ≤ (r ^ m)⁻¹ := fun x ⟨hx_box, hx_abs⟩ ↦ by
    have hQ_val : Q x = Real.exp (-lam * ∑ k : Fin m, x k) / Z₀ ^ m := by
      have hprod : Q x = ∏ k : Fin m, (Real.exp (-lam * x k) / Z₀) :=
        Finset.prod_congr rfl fun k _ ↦ Set.indicator_of_mem (hx_box k) _
      rw [hprod, Finset.prod_div_distrib, ← Real.exp_sum]; simp [Finset.mul_sum]
    have hsum_low : (m : ℝ) * (μ₀ - ε) ≤ ∑ k : Fin m, x k := by linarith [(abs_le.mp hx_abs).1]
    have hexp_le : Real.exp (-lam * ∑ k : Fin m, x k) ≤
        Real.exp (-(lam * ((m : ℝ) * (μ₀ - ε)))) := Real.exp_le_exp.mpr (by nlinarith)
    rw [hQ_val]
    calc
      Real.exp (-lam * ∑ k : Fin m, x k) / Z₀ ^ m ≤
          Real.exp (-(lam * ((m : ℝ) * (μ₀ - ε)))) / Z₀ ^ m :=
        div_le_div_of_nonneg_right hexp_le (pow_nonneg hZ₀_pos.le m)
      _ = (r ^ m)⁻¹ := by
        dsimp [r]
        rw [mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg, div_eq_mul_inv, mul_comm]
        congr 2; ring
  have hE_fin : volume E < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (s := E)
      (t := Set.univ.pi fun _ : Fin m ↦ Set.Icc 0 w₀) fun x hx i _ ↦ hx.1 i) ?_
    rw [volume_pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]
  have hE_int_le : ∫ x in E, Q x ≤ (r ^ m)⁻¹ * volume.real E := by
    calc
      ∫ x in E, Q x ≤ ∫ _ in E, (r ^ m)⁻¹ :=
        setIntegral_mono_on hQ_int.integrableOn (integrableOn_const (hs := hE_fin.ne))
          hE_meas hQ_upper_on_E
      _ = (r ^ m)⁻¹ * volume.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hvol_E : (1 / 2 : ℝ) * r ^ m ≤ volume.real E := by
    have hmul := mul_le_mul_of_nonneg_left (hhalf_le_E.trans hE_int_le) (pow_nonneg hr_pos.le m)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hr_pos m).ne', one_mul, mul_comm] at hmul
    exact hmul
  have hE_sub : E ⊆ clippedCube m w₀ ((m : ℝ) * (μ₀ + ε)) := fun x ⟨hx_box, hx_abs⟩ ↦
    ⟨hx_box, by linarith [(abs_le.mp hx_abs).2]⟩
  exact hvol_E.trans (measureReal_mono hE_sub (volume_clippedCube_lt_top m _).ne)

end Papers.arxiv_2608_00081

end
