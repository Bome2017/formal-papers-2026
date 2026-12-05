module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Circle Haar Measure, Arc Integrals, and Character Orthogonality

Provides the measure-theoretic bridge on `Circle` used throughout `arXiv:2608.17197`:

* Identification of `AddCircle.haarAddCircle.map AddCircle.homeomorphCircle'` with
  `TauCeti.haarProb Circle`.
* Exact evaluation of `TauCeti.haarProb Circle` integrals and set integrals over open arcs
  `Circle.exp '' Set.Ioo a₀ b₀` as normalized Lebesgue interval integrals `dθ / (2π)`.
* Identification of Euclidean circle neighborhoods `{w : Circle | ‖(w : ℂ) - 1‖ < 2 * sin (δ / 2)}`
  with `Circle.centeredArc δ` for `0 < δ ≤ π`.
* Orthogonality of characters on `[-π, π]`.

## Source correspondence

* `main.tex` (`arXiv:2608.17197`):
  * Section 2: equivalence between arc integrals `\eqref{Mdef}` and
    symmetric interval integrals `\eqref{Mdef2}`, and radius `ε = 2 |sin(δ / 2)|`.
  * Section 3: orthogonality of characters in `\label{coeffProp}` and
    change of variables in `\label{CoeffCor}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Set
open scoped Real

noncomputable section

/-- Pushforward of `AddCircle.haarAddCircle` under `AddCircle.homeomorphCircle'` equals
`TauCeti.haarProb Circle`. -/
theorem map_homeomorphCircle'_haarAddCircle_eq_haarProb :
    (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ :
        Measure (AddCircle (2 * Real.pi))).map AddCircle.homeomorphCircle' =
      TauCeti.haarProb Circle := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let h : AddCircle (2 * Real.pi) ≃ₜ Circle := AddCircle.homeomorphCircle'
  let ν : Measure Circle :=
    (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩).map h
  have hadd (a b : AddCircle (2 * Real.pi)) : h (a + b) = h a * h b :=
    Real.Angle.toCircle_add a b
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply h.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hinv : ν.IsMulLeftInvariant := ⟨fun z ↦ by
    let a : AddCircle (2 * Real.pi) := h.symm z
    have hcomp : (z * ·) ∘ h = h ∘ (a + ·) := by
      funext x
      simp only [Function.comp_apply, hadd, a, h.apply_symm_apply]
    dsimp only [ν]
    rw [Measure.map_map (continuous_const_mul z).measurable h.continuous.measurable, hcomp,
      ← Measure.map_map h.continuous.measurable (continuous_const_add a).measurable,
      map_add_left_eq_self]⟩
  have hhaar : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν (TauCeti.haarProb Circle)

/-- Integral over `Circle` with respect to `TauCeti.haarProb Circle` equals the normalized
interval integral `(2π)⁻¹ • ∫ θ in c..(c + 2π), F (Circle.exp θ)` for any `c : ℝ`. -/
theorem integral_haarProb_circle_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Circle → E) (c : ℝ) :
    ∫ w : Circle, F w ∂(TauCeti.haarProb Circle) =
      (2 * Real.pi)⁻¹ • ∫ θ in c..(c + 2 * Real.pi), F (Circle.exp θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let e : AddCircle (2 * Real.pi) ≃ᵐ Circle :=
    AddCircle.homeomorphCircle'.toMeasurableEquiv
  have hmap :
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).map e =
        TauCeti.haarProb Circle :=
    map_homeomorphCircle'_haarAddCircle_eq_haarProb
  rw [← hmap, integral_map_equiv e F, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) c
      (fun θ : AddCircle (2 * Real.pi) ↦ F (e θ))]
  congr 1

/-- Integral over `Circle` with respect to `TauCeti.haarProb Circle` equals the normalized
interval integral `(2π)⁻¹ • ∫ θ in (-π)..π, F (Circle.exp θ)`. -/
theorem integral_haarProb_circle_eq_neg_pi_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Circle → E) :
    ∫ w : Circle, F w ∂(TauCeti.haarProb Circle) =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, F (Circle.exp θ) := by
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    integral_haarProb_circle_eq_intervalIntegral F (-Real.pi)

/-- Every `Circle.exp '' Set.Ioo a₀ b₀` is Borel measurable in `Circle`. -/
theorem measurableSet_exp_image_Ioo (a₀ b₀ : ℝ) :
    MeasurableSet (Circle.exp '' Set.Ioo a₀ b₀) := by
  by_cases hab : a₀ < b₀
  · have hEq :
        Set.Ioo a₀ b₀ = ⋃ m : ℕ, Set.Icc (a₀ + 1 / (m + 1 : ℝ)) (b₀ - 1 / (m + 1 : ℝ)) := by
      ext x
      simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨hx1, hx2⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2))
        exact ⟨m, by linarith [hm.trans_le (min_le_left _ _)],
          by linarith [hm.trans_le (min_le_right _ _)]⟩
      · rintro ⟨m, h1, h2⟩
        have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
        exact ⟨by linarith, by linarith⟩
    rw [hEq, Set.image_iUnion]
    refine MeasurableSet.iUnion fun m ↦ ?_
    exact (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet
  · have hEmpty : Set.Ioo a₀ b₀ = ∅ := Set.Ioo_eq_empty hab
    rw [hEmpty, Set.image_empty]
    exact MeasurableSet.empty

/-- Set integral over `Circle.exp '' Set.Ioo a₀ b₀` with respect to `TauCeti.haarProb Circle`
equals `(2π)⁻¹ • ∫ θ in a₀..b₀, F (Circle.exp θ)` whenever `a₀ ≤ b₀` and `b₀ - a₀ ≤ 2π`. -/
theorem setIntegral_haarProb_circle_exp_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (h2pi : b₀ - a₀ ≤ 2 * Real.pi)
    (F : Circle → E) :
    ∫ w in Circle.exp '' Set.Ioo a₀ b₀, F w ∂(TauCeti.haarProb Circle) =
      (2 * Real.pi)⁻¹ • ∫ θ in a₀..b₀, F (Circle.exp θ) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  have hmU : MeasurableSet (Circle.exp '' Set.Ioo a₀ b₀) := measurableSet_exp_image_Ioo a₀ b₀
  rw [← integral_indicator hmU, integral_haarProb_circle_eq_intervalIntegral _ a₀]
  congr 1
  have hcongr :
      ∀ θ ∈ Set.uIoc a₀ (a₀ + 2 * Real.pi),
        (Circle.exp '' Set.Ioo a₀ b₀).indicator F (Circle.exp θ) =
          (Set.Ioo a₀ b₀).indicator (fun t ↦ F (Circle.exp t)) θ := by
    intro θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.two_pi_pos])] at hθ
    by_cases hθ_in : θ ∈ Set.Ioo a₀ b₀
    · rw [Set.indicator_of_mem hθ_in, Set.indicator_of_mem (Set.mem_image_of_mem _ hθ_in)]
    · rw [Set.indicator_of_notMem hθ_in, Set.indicator_of_notMem]
      rintro ⟨t, ht, hEq⟩
      have ht_ioc : t ∈ Set.Ioc a₀ (a₀ + 2 * Real.pi) :=
        ⟨ht.1, ht.2.le.trans (by linarith)⟩
      have hinj := Circle.exp_injOn_Ioc (a := a₀) (b := a₀ + 2 * Real.pi) (by linarith)
      have ht_eq : t = θ := hinj ht_ioc hθ hEq
      exact hθ_in (ht_eq ▸ ht)
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
    intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos]),
    intervalIntegral.integral_of_le hab_lt.le,
    setIntegral_indicator measurableSet_Ioo]
  have hinter : Set.Ioc a₀ (a₀ + 2 * Real.pi) ∩ Set.Ioo a₀ b₀ = Set.Ioo a₀ b₀ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.le.trans (by linarith)⟩, h⟩⟩
  rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Norm formula for `Circle.exp θ - 1`: `‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)|`. -/
theorem norm_circleExp_sub_one (θ : ℝ) :
    ‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re =
        Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im =
        Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have hsq1 := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin2 := Real.sin_sq_add_cos_sq θ
    rw [mul_pow, sq_abs]
    nlinarith [hcos, hsin2]
  have h1 : 0 ≤ ‖(Circle.exp θ : ℂ) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

/-- Identification of `{w : Circle | ‖(w : ℂ) - 1‖ < 2 * Real.sin (δ / 2)}` with
`Circle.centeredArc δ` for `0 < δ ≤ π`. -/
theorem circleArc_one_eq_centeredArc {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    {w : Circle | ‖(w : ℂ) - 1‖ < 2 * Real.sin (δ / 2)} = Circle.centeredArc δ := by
  ext w
  rw [Set.mem_ofPred_eq, Circle.mem_centeredArc hδpi]
  let θ : ℝ := Complex.arg (w : ℂ)
  have hθ_eq : Circle.exp θ = w := Circle.exp_arg w
  have hθ_abs : |θ| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨(Complex.neg_pi_lt_arg (w : ℂ)).le, Complex.arg_le_pi (w : ℂ)⟩
  change ‖(w : ℂ) - 1‖ < 2 * Real.sin (δ / 2) ↔ |θ| < δ
  rw [← hθ_eq, norm_circleExp_sub_one, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  have hhalf_le : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hθ_abs (by norm_num)
  have hδ_half_le : δ / 2 ≤ Real.pi / 2 := div_le_div_of_nonneg_right hδpi (by norm_num)
  have hsin_abs : |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
    rcases le_or_gt 0 (θ / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos
        ((abs_of_nonneg hpos ▸ hhalf_le).trans (by linarith [Real.pi_pos])))]
    · have hnn : 0 ≤ Real.sin (-(θ / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_pos.mpr hneg).le
          ((abs_of_neg hneg ▸ hhalf_le).trans (by linarith [Real.pi_pos]))
      rw [abs_of_neg hneg, Real.sin_neg]
      rw [Real.sin_neg] at hnn
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs]
  have hIcc1 : |θ / 2| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg (θ / 2), Real.pi_pos], hhalf_le⟩
  have hIcc2 : δ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hδ0, Real.pi_pos], hδ_half_le⟩
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hge_half : δ / 2 ≤ |θ / 2| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hge (by norm_num)
    exact hlt.not_ge (Real.strictMonoOn_sin.monotoneOn hIcc2 hIcc1 hge_half)
  · intro hlt
    have hlt_half : |θ / 2| < δ / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_lt_div_of_pos_right hlt (by norm_num)
    exact Real.strictMonoOn_sin hIcc1 hIcc2 hlt_half

/-- Characterization of `Circle.centeredArc δ` as `Circle.exp '' Set.Ioo (-δ) δ` for `0 < δ ≤ π`.
-/
theorem centeredArc_eq_exp_Ioo {δ : ℝ} (hδpi : δ ≤ Real.pi) :
    Circle.centeredArc δ = Circle.exp '' Set.Ioo (-δ) δ :=
  (Circle.bijOn_exp_Ioo_centeredArc hδpi).image_eq.symm

/-- Character orthogonality integral over `[-π, π]` for an integer frequency `m : ℤ`. -/
theorem intervalIntegral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hmI : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℂ) * (x : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const
          Complex.I
      have h2 := ((Complex.hasDerivAt_exp _).comp θ h1).div_const ((m : ℂ) * Complex.I)
      have hsimp : Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * ((m : ℂ) * Complex.I) /
          ((m : ℂ) * Complex.I) = Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
        field_simp [hmI]
      simpa [F, hsimp] using h2
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi := by
      exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpi : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ m := by
      rw [show (m : ℂ) * (Real.pi : ℂ) * Complex.I = m * ((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hnpi : Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) = (-1 : ℂ) ^ (-m) := by
      rw [Complex.ofReal_neg,
        show (m : ℂ) * (-(Real.pi : ℂ)) * Complex.I = (-m : ℤ) * ((Real.pi : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    have heq : ((-1 : ℂ) ^ m) = ((-1 : ℂ) ^ (-m)) := by
      rw [zpow_neg]
      exact (inv_eq_of_mul_eq_one_right hsq).symm
    simp only [F, hpi, hnpi, heq, sub_self]

/-- Character orthogonality on `[-π, π]` for two integers `m k : ℤ`. -/
theorem character_orthogonality_circle (m k : ℤ) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (((m - k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      if m = k then 1 else 0 := by
  rw [intervalIntegral_exp_int_mul_I (m - k)]
  split_ifs with h1 h2 h2
  · rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  · exfalso; exact h2 (sub_eq_zero.mp h1)
  · exfalso; exact h1 (sub_eq_zero.mpr h2)
  · simp

end

end Papers.arxiv_2608_17197
