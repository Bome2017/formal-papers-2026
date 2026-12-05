module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Minchev, "On a moment determinacy
   conjecture of Bertoin and Yor", arXiv:2607.00132v1, https://arxiv.org/abs/2607.00132v1, DOI:
   https://doi.org/10.1214/26-ecp829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.CanonicalCompoundPoisson
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Papers.arxiv_2607_00132.Defs

import PaperLib.Probability.LevyProcess.ConvSemigroup
import PaperLib.Probability.LevyProcess.RealExponentialMoments
import PaperLib.Probability.LevyProcess.RealLevySemigroup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_00132.BertoinYorMoments
import Papers.arxiv_2607_00132.GroupOfJumps
import Papers.arxiv_2607_00132.SubKrein
import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Main Moment Determinacy Characterization and Joint Positive-Jump Witness

Formalizes Section 4 (`thm:main`) of Martin Minchev, *"On a moment determinacy conjecture of
Bertoin and Yor"* (`arXiv:2607.00132`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.00132».exists_ne_same_moments_Ioi_of_levyMeasure_Ioi_pos`:
  constructs a distinct probability measure supported on `(0, ∞)` sharing all moments with
  `1 / I_ξ` when `Π ((0, ∞)) > 0`.
* `Papers.«arxiv-2607.00132».not_isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_pos`:
  forward implication of `thm:main`: if `Π ((0, ∞)) > 0`, pushing the subdensity `h_I` forward via
  `x = 1 / y` gives `h_X(x) = x⁻² h_I(x⁻¹)`, which satisfies the subdensity Krein criterion
  (`Papers.«arxiv-2607.00132».not_isMomentDeterminate_of_subdensity_lintegral`).
* `Papers.«arxiv-2607.00132».isMomentDeterminate_lawRecipExpFunctional_iff`:
  complete characterization (`thm:main`): under `IsStandingLevy P ξ`, `1 / I_ξ` is
  moment-determinate iff `Π ((0, ∞)) = 0`.
* `Papers.«arxiv-2607.00132».not_isMomentDeterminate_compoundPoisson_dirac_two_witness`:
  joint non-vacuity witness in the positive-jump indeterminate regime via the canonical unit-rate
  compound Poisson process with jumps of size `2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_00132

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section MainTheoremProof

private lemma withDensity_inv_le_lawRecipExpFunctional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsStandingLevy P ξ)
    {h_I : ℝ → ℝ} (hsub_I : (volume.restrict (Set.Ioi 0)).withDensity
      (fun y ↦ ENNReal.ofReal (h_I y)) ≤ (lawExpFunctional hξ : Measure ℝ)) :
    let h_X : ℝ → ℝ := fun x ↦ if 0 < x then (x ^ 2)⁻¹ * h_I x⁻¹ else 0
    (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h_X x)) ≤
      (lawRecipExpFunctional hξ : Measure ℝ) := by
  intro h_X S
  obtain ⟨A, hSA, hAm, hμA⟩ := exists_measurable_superset (lawRecipExpFunctional hξ : Measure ℝ) S
  refine (measure_mono hSA).trans ?_
  rw [← hμA, withDensity_apply _ hAm, Measure.restrict_restrict hAm]
  let A' : Set ℝ := A ∩ Set.Ioi 0
  let s : Set ℝ := (fun y : ℝ ↦ y⁻¹) ⁻¹' A' ∩ Set.Ioi 0
  have hs : MeasurableSet s :=
    (measurable_inv (hAm.inter measurableSet_Ioi)).inter measurableSet_Ioi
  have him : (fun y : ℝ ↦ y⁻¹) '' s = A' := by
    ext x; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy.1
    · refine ⟨x⁻¹, ⟨?_, inv_pos.mpr hx.2⟩, inv_inv x⟩
      simpa only [Set.mem_preimage, inv_inv] using hx
  have hf' : ∀ y ∈ s, HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(y ^ 2)⁻¹) s y :=
    fun y hy ↦ hasDerivWithinAt_inv hy.2.ne' s
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs hf'
    ((inv_injective).injOn) (fun x ↦ ENNReal.ofReal (h_X x))
  rw [him] at hjac
  have hcongr : Set.EqOn (fun y : ℝ ↦ ENNReal.ofReal (|-(y ^ 2)⁻¹|) * ENNReal.ofReal (h_X y⁻¹))
      (fun y : ℝ ↦ ENNReal.ofReal (h_I y)) s := by
    intro y hy
    have hy0 : 0 < y := hy.2
    have hyinv : 0 < y⁻¹ := inv_pos.mpr hy0
    have hX_eval : h_X y⁻¹ = ((y⁻¹) ^ 2)⁻¹ * h_I y := by
      simp only [h_X, hyinv, ↓reduceIte, inv_inv]
    have habs : |-(y ^ 2)⁻¹| = (y ^ 2)⁻¹ := by
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y))]
    have hmul : (y ^ 2)⁻¹ * (((y⁻¹) ^ 2)⁻¹ * h_I y) = h_I y := by
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
      rw [inv_pow, inv_inv]
      field_simp [hy2]
    dsimp only
    rw [← ENNReal.ofReal_mul (abs_nonneg _), habs, hX_eval, hmul]
  have hs_sub : s ⊆ (fun y : ℝ ↦ y⁻¹) ⁻¹' A ∩ Set.Ioi 0 :=
    fun y hy ↦ ⟨hy.1.1, hy.2⟩
  calc ∫⁻ x in A', ENNReal.ofReal (h_X x)
      = ∫⁻ y in s, ENNReal.ofReal (|-(y ^ 2)⁻¹|) * ENNReal.ofReal (h_X y⁻¹) := hjac
    _ = ∫⁻ y in s, ENNReal.ofReal (h_I y) := setLIntegral_congr_fun hs hcongr
    _ ≤ ∫⁻ y in (fun y : ℝ ↦ y⁻¹) ⁻¹' A ∩ Set.Ioi 0, ENNReal.ofReal (h_I y) :=
        lintegral_mono_set hs_sub
    _ = ((volume.restrict (Set.Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (h_I y)))
          ((fun y : ℝ ↦ y⁻¹) ⁻¹' A) := by
        rw [withDensity_apply _ (measurable_inv hAm),
          Measure.restrict_restrict (measurable_inv hAm)]
    _ ≤ (lawExpFunctional hξ : Measure ℝ) ((fun y : ℝ ↦ y⁻¹) ⁻¹' A) :=
        hsub_I ((fun y : ℝ ↦ y⁻¹) ⁻¹' A)
    _ = (lawRecipExpFunctional hξ : Measure ℝ) A := by
        rw [lawRecipExpFunctional_eq_map_inv, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply measurable_inv hAm]

private lemma exists_ne_same_moments_Ioi_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsStandingLevy P ξ) (hpos : 0 < levyMeasureOf hξ (Set.Ioi 0)) :
    ∃ ν : ProbabilityMeasure ℝ, ν ≠ lawRecipExpFunctional hξ ∧
      ((lawRecipExpFunctional hξ : Measure ℝ) (Set.Iic 0) = 0 →
        (ν : Measure ℝ) (Set.Iic 0) = 0) ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) =
          ∫ x : ℝ, x ^ k ∂(lawRecipExpFunctional hξ : Measure ℝ) := by
  obtain ⟨h_I, c₁, c₂, δ₀, hm_hI, hnn_hI, hsub_I, hc₁, hc₂, hδ₀, hlower⟩ :=
    exists_subdensity_expFunctional_lower_bound hξ hpos
  let h_X : ℝ → ℝ := fun x ↦ if 0 < x then (x ^ 2)⁻¹ * h_I x⁻¹ else 0
  have hm_hX : Measurable h_X :=
    ((measurable_id.pow_const 2).inv.mul (hm_hI.comp measurable_inv)).ite
      (measurableSet_lt measurable_const measurable_id) measurable_const
  have hnn_hX (x : ℝ) : 0 ≤ h_X x := by
    by_cases hx : 0 < x
    · simp only [h_X, hx, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg x)) (hnn_hI x⁻¹)
    · simp only [h_X, hx, ite_false, le_rfl]
  have hsub_X := withDensity_inv_le_lawRecipExpFunctional hξ hsub_I
  let c : ℝ := max 2 (Real.sqrt δ₀⁻¹ + 1)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc : 0 < c := by linarith
  have hδ₀_sq : δ₀⁻¹ < c ^ 2 := by
    have h1 : Real.sqrt δ₀⁻¹ < c := by
      have : Real.sqrt δ₀⁻¹ + 1 ≤ c := le_max_right _ _
      linarith
    have h2 : (Real.sqrt δ₀⁻¹) ^ 2 < c ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (inv_nonneg.mpr hδ₀.le)] at h2
  have hpos_X : ∀ y ∈ Set.Ioi (c ^ 2), 0 < h_X y := by
    intro y hy
    have hy_gt : c ^ 2 < y := Set.mem_Ioi.mp hy
    have hy0 : 0 < y := (sq_pos_of_pos hc).trans hy_gt
    have hy_inv_pos : 0 < y⁻¹ := inv_pos.mpr hy0
    have hy_inv_le : y⁻¹ ≤ δ₀ := (inv_lt_of_inv_lt₀ hδ₀ (hδ₀_sq.trans hy_gt)).le
    have hlow := hlower y⁻¹ ⟨hy_inv_pos, hy_inv_le⟩
    have hpos_rhs : 0 < c₁ * Real.exp (-c₂ * (Real.log (1 / y⁻¹)) ^ 2) :=
      mul_pos hc₁ (Real.exp_pos _)
    simp only [h_X, hy0, ↓reduceIte]
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos hy0)) (hpos_rhs.trans_le hlow)
  let C_k : ℝ := |Real.log c₁| + 16 + 64 * c₂
  have hC_k : 0 ≤ C_k := by dsimp only [C_k]; positivity
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ C_k * x ^ (-3 / 2 : ℝ)) (Set.Ioi c) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul C_k
  have hlog_X :
      (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h_X (x ^ 2))) / (1 + x ^ 2))) < ∞ := by
    have hmono :
        (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h_X (x ^ 2))) / (1 + x ^ 2))) ≤
          ∫⁻ x in Set.Ioi c, ENNReal.ofReal (C_k * x ^ (-3 / 2 : ℝ)) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      have hcx : c < x := Set.mem_Ioi.mp hx
      have hx2 : 2 < x := lt_of_le_of_lt hc2 hcx
      have hx1 : 1 ≤ x := by linarith
      have hx_pos : 0 < x := by linarith
      have hx_sq_gt : c ^ 2 < x ^ 2 := pow_lt_pow_left₀ hcx hc.le two_ne_zero
      have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      have hx_inv_mem : (x ^ 2)⁻¹ ∈ Set.Ioc 0 δ₀ :=
        ⟨inv_pos.mpr hx_sq_pos, (inv_lt_of_inv_lt₀ hδ₀ (hδ₀_sq.trans hx_sq_gt)).le⟩
      have hlow_I := hlower (x ^ 2)⁻¹ hx_inv_mem
      have hlog_sq : Real.log (1 / (x ^ 2)⁻¹) = 2 * Real.log x := by
        rw [one_div, inv_inv, Real.log_pow, Nat.cast_ofNat]
      have hlow_X : c₁ * (x ^ 4)⁻¹ * Real.exp (-4 * c₂ * (Real.log x) ^ 2) ≤ h_X (x ^ 2) := by
        simp only [h_X, hx_sq_pos, ↓reduceIte]
        rw [hlog_sq] at hlow_I
        have hlow_I' : c₁ * Real.exp (-4 * c₂ * (Real.log x) ^ 2) ≤ h_I (x ^ 2)⁻¹ := by
          refine le_trans (le_of_eq ?_) hlow_I
          congr 2; ring
        calc c₁ * (x ^ 4)⁻¹ * Real.exp (-4 * c₂ * (Real.log x) ^ 2)
            = ((x ^ 2) ^ 2)⁻¹ * (c₁ * Real.exp (-4 * c₂ * (Real.log x) ^ 2)) := by ring
          _ ≤ ((x ^ 2) ^ 2)⁻¹ * h_I (x ^ 2)⁻¹ := by
              have hinv_nn : 0 ≤ ((x ^ 2) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
              simpa [pow_two] using mul_le_mul_of_nonneg_left hlow_I' hinv_nn
      have hprod_pos : 0 < c₁ * (x ^ 4)⁻¹ * Real.exp (-4 * c₂ * (Real.log x) ^ 2) := by positivity
      have hlog_neg :
          -Real.log (h_X (x ^ 2)) ≤ |Real.log c₁| + 4 * Real.log x + 4 * c₂ * (Real.log x) ^ 2 := by
        have h1 : -Real.log (h_X (x ^ 2)) ≤
            -Real.log (c₁ * (x ^ 4)⁻¹ * Real.exp (-4 * c₂ * (Real.log x) ^ 2)) :=
          neg_le_neg (Real.log_le_log hprod_pos hlow_X)
        rw [Real.log_mul (mul_pos hc₁ (inv_pos.mpr (pow_pos hx_pos 4))).ne' (Real.exp_pos _).ne',
          Real.log_mul hc₁.ne' (inv_pos.mpr (pow_pos hx_pos 4)).ne', Real.log_inv,
          Real.log_pow, Real.log_exp] at h1
        have hneg_c₁ : -Real.log c₁ ≤ |Real.log c₁| := neg_le_abs _
        push_cast at h1
        linarith
      have hlog_bd : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
        linarith [show x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * x ^ (1 / 4 : ℝ) by ring]
      have hlog_sq_bd : (Real.log x) ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hsq := pow_le_pow_left₀ hlog_nn hlog_bd 2
        have hrp : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
          rw [sq, ← Real.rpow_add hx_pos]
          norm_num
        linarith [show (4 * x ^ (1 / 4 : ℝ)) ^ 2 = 16 * (x ^ (1 / 4 : ℝ)) ^ 2 by ring, hrp]
      have hrp1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have hrp14 : x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hnum_le : -Real.log (h_X (x ^ 2)) ≤ C_k * x ^ (1 / 2 : ℝ) := by
        have h_c1 : |Real.log c₁| ≤ |Real.log c₁| * x ^ (1 / 2 : ℝ) :=
          le_mul_of_one_le_right (abs_nonneg _) hrp1
        have h_l1 : 4 * Real.log x ≤ 16 * x ^ (1 / 2 : ℝ) := by linarith
        have h_l2 : 4 * c₂ * (Real.log x) ^ 2 ≤ (64 * c₂) * x ^ (1 / 2 : ℝ) := by
          have : 4 * c₂ * (Real.log x) ^ 2 ≤ 4 * c₂ * (16 * x ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sq_bd (by positivity)
          linarith
        dsimp only [C_k]
        linarith
      have hden_le : x ^ 2 ≤ 1 + x ^ 2 := by linarith
      have hdiv_le : (-Real.log (h_X (x ^ 2))) / (1 + x ^ 2) ≤ C_k * x ^ (-3 / 2 : ℝ) := by
        calc (-Real.log (h_X (x ^ 2))) / (1 + x ^ 2)
            ≤ (C_k * x ^ (1 / 2 : ℝ)) / (1 + x ^ 2) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ (C_k * x ^ (1 / 2 : ℝ)) / x ^ 2 := by
              refine div_le_div_of_nonneg_left ?_ hx_sq_pos hden_le
              exact mul_nonneg hC_k (Real.rpow_nonneg hx_pos.le _)
          _ = C_k * x ^ (-3 / 2 : ℝ) := by
              rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_natCast x 2,
                ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
              norm_num
      exact ENNReal.ofReal_le_ofReal hdiv_le
    have hint_lt : (∫⁻ x in Set.Ioi c, ENNReal.ofReal (C_k * x ^ (-3 / 2 : ℝ))) < ∞ := by
      have hle : (∫⁻ x in Set.Ioi c, ENNReal.ofReal (C_k * x ^ (-3 / 2 : ℝ))) ≤
          ∫⁻ x in Set.Ioi c, ‖C_k * x ^ (-3 / 2 : ℝ)‖ₑ :=
        lintegral_mono_ae (Eventually.of_forall fun x ↦ Real.ofReal_le_eNorm _)
      exact hle.trans_lt hint_rpow.2
    exact hmono.trans_lt hint_lt
  exact exists_ne_same_moments_of_subdensity_lintegral (lawRecipExpFunctional hξ)
    (fun k _ ↦ integrable_pow_lawRecipExpFunctional hξ k) hm_hX hnn_hX hsub_X hc hpos_X hlog_X

/-- **Half-line counter-measure in the forward direction of `thm:main`**: under the standing
assumptions, if the Lévy measure `Π` gives positive mass to `(0, ∞)`, then there exists a
distinct Borel probability measure `ν ≠ lawRecipExpFunctional hξ` concentrated on `(0, ∞)`
(`ν (-∞, 0] = 0`) sharing all polynomial moments with `lawRecipExpFunctional hξ`. -/
theorem exists_ne_same_moments_Ioi_of_levyMeasure_Ioi_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsStandingLevy P ξ) (hpos : 0 < levyMeasureOf hξ (Set.Ioi 0)) :
    ∃ ν : ProbabilityMeasure ℝ, ν ≠ lawRecipExpFunctional hξ ∧
      (ν : Measure ℝ) (Set.Iic 0) = 0 ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) =
          ∫ x : ℝ, x ^ k ∂(lawRecipExpFunctional hξ : Measure ℝ) := by
  obtain ⟨ν, hne, hIic, hmom⟩ :=
    exists_ne_same_moments_Ioi_aux hξ hpos
  exact ⟨ν, hne, hIic (lawRecipExpFunctional_Iic_zero hξ), hmom⟩

/-- **Forward direction of `thm:main`**: under the standing assumptions, if the Lévy measure `Π`
gives positive mass to `(0, ∞)`, then the reciprocal exponential functional `1 / I_ξ` is not
moment-determinate. -/
theorem not_isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsStandingLevy P ξ) (hpos : 0 < levyMeasureOf hξ (Set.Ioi 0)) :
    ¬ IsMomentDeterminate (lawRecipExpFunctional hξ) := by
  intro hdet
  obtain ⟨ν, hne, -, hmom⟩ :=
    exists_ne_same_moments_Ioi_of_levyMeasure_Ioi_pos hξ hpos
  exact hne (hdet.eq_of_forall_integral_pow_eq hmom)

/-- **Main characterization theorem (`thm:main` in `arXiv:2607.00132`)**:
under the standing assumptions (`eq:standing`), the reciprocal exponential functional
`X_ξ = 1 / I_ξ` is moment-determinate if and only if the Lévy measure `Π` of `ξ` assigns zero
mass to `(0, ∞)` (i.e., `ξ` has no positive jumps). -/
theorem isMomentDeterminate_lawRecipExpFunctional_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsStandingLevy P ξ) :
    IsMomentDeterminate (lawRecipExpFunctional hξ) ↔ levyMeasureOf hξ (Set.Ioi 0) = 0 := by
  refine ⟨fun hdet ↦ ?_, isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_eq_zero hξ⟩
  by_contra hne
  exact not_isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_pos hξ
    (pos_iff_ne_zero.mpr hne) hdet

/-- Joint non-vacuity witness for the positive-jump indeterminate regime: the unit-rate canonical
compound Poisson process `ξ t := canonicalCompoundPoisson 1 t` with jump distribution `δ₂`
satisfies `IsStandingLevy`, has `levyMeasureOf h (0, ∞) = 1 > 0`, and yields a
moment-indeterminate reciprocal exponential functional `lawRecipExpFunctional h`. -/
theorem not_isMomentDeterminate_compoundPoisson_dirac_two_witness :
    ∃ h : IsStandingLevy (canonicalCompoundPoissonLaw (Measure.dirac (2 : ℝ)))
        (canonicalCompoundPoisson 1),
      0 < levyMeasureOf h (Set.Ioi 0) ∧ ¬ IsMomentDeterminate (lawRecipExpFunctional h) := by
  let P₀ := canonicalCompoundPoissonLaw (Measure.dirac (2 : ℝ))
  let ξ₀ := canonicalCompoundPoisson (1 : ℝ≥0)
  have hlevy₀ : IsLevyProcess P₀ ξ₀ :=
    isLevyProcess_canonicalCompoundPoisson 1 (Measure.dirac (2 : ℝ))
  let τ₀ : RealLevyTriplet :=
    { drift := 0
      var := 0
      var_nonneg := le_rfl
      levyMeasure := Measure.dirac (2 : ℝ)
      isLevyMeasure := isLevyMeasure_dirac (by norm_num) }
  have hlaw1 : P₀.map (ξ₀ 1) = (poissonMeasure 1).map (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)) := by
    have hsub := hasLaw_canonicalCompoundPoisson_sub 1 (Measure.dirac (2 : ℝ)) le_rfl zero_le_one
    simp only [canonicalCompoundPoisson_zero_time, sub_zero] at hsub
    have hmap := hsub.map_eq
    change P₀.map (ξ₀ 1) =
      compoundPoissonSemigroup ((1 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) (1 : ℝ).toNNReal at hmap
    rw [one_smul, compoundPoissonSemigroup_def, measure_univ, ENNReal.toNNReal_one,
      Real.toNNReal_one, one_mul, show ProbabilityTheory.cond (Measure.dirac (2 : ℝ)) Set.univ =
        Measure.dirac (2 : ℝ) by simp [ProbabilityTheory.cond],
      TauCeti.Probability.compoundPoissonMeasure_dirac] at hmap
    refine hmap.trans ?_
    congr 1; ext n; rw [nsmul_eq_mul, mul_comm]
  have hreal_eq : realLevyMeasure τ₀ = P₀.map (ξ₀ 1) := by
    have haff := realLevyMeasure_poisson_affine τ₀ (c := 0) (lam := 1) (b := 2) zero_le_one
      (by norm_num) rfl (by simp [τ₀]) (by norm_num [τ₀])
    have h1 : (1 : ℝ).toNNReal = 1 := Real.toNNReal_one
    rw [h1] at haff
    rw [haff, hlaw1]
    congr 1; ext n; simp
  have htrip : hlevy₀.realLevyTriplet = τ₀ := by
    rw [IsLevyProcess.realLevyTriplet_def]
    refine RealLevyTriplet.ofInfinitelyDivisible_eq _ ?_
    simpa [IsLevyProcess.isConvSemigroup_map] using hreal_eq.symm
  have hexp_mul : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ₀ 1 ω)) P₀ := by
    intro q _
    have hm_exp : Measurable (fun ω ↦ Real.exp (q * ξ₀ 1 ω)) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_canonicalCompoundPoisson 1 1)))
    have hint_real : Integrable (fun x : ℝ ↦ Real.exp (q * x)) (P₀.map (ξ₀ 1)) := by
      rw [← hreal_eq, integrable_exp_mul_realLevyMeasure_iff]
      exact (integrable_dirac eNorm_lt_top).mono_measure Measure.restrict_le_self
    exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (measurable_canonicalCompoundPoisson 1 1).aemeasurable).mp hint_real
  have hint_one : Integrable (ξ₀ 1) P₀ := by
    have hm1 : Measurable (ξ₀ 1) := measurable_canonicalCompoundPoisson 1 1
    have hint_map : Integrable id (P₀.map (ξ₀ 1)) := by
      have hae_nn : ∀ᵐ x : ℝ ∂(P₀.map (ξ₀ 1)), 0 ≤ x := by
        rw [hlaw1, ae_map_iff measurable_from_top.aemeasurable measurableSet_Ici]
        exact Eventually.of_forall fun n ↦ by positivity
      have hexp1 : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (P₀.map (ξ₀ 1)) :=
        (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
          hm1.aemeasurable).mpr (hexp_mul 1 zero_le_one)
      refine hexp1.mono' aestronglyMeasurable_id ?_
      filter_upwards [hae_nn] with x hx
      dsimp only [id]
      rw [Real.norm_of_nonneg hx, one_mul]
      linarith [Real.add_one_le_exp x]
    exact (integrable_map_measure aestronglyMeasurable_id hm1.aemeasurable).mp hint_map
  have hmean_pos : 0 < ∫ ω, ξ₀ 1 ω ∂P₀ := by
    have hm1 : Measurable (ξ₀ 1) := measurable_canonicalCompoundPoisson 1 1
    have hmap_int : ∫ ω, ξ₀ 1 ω ∂P₀ =
        ∫ n : ℕ, (2 : ℝ) * (n : ℝ) ∂poissonMeasure 1 := by
      change ∫ ω, id (ξ₀ 1 ω) ∂P₀ = ∫ n : ℕ, id ((2 : ℝ) * (n : ℝ)) ∂poissonMeasure 1
      rw [← integral_map hm1.aemeasurable aestronglyMeasurable_id, hlaw1,
        integral_map measurable_from_top.aemeasurable aestronglyMeasurable_id]
    have hint_po : Integrable (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)) (poissonMeasure 1) := by
      have hint_map : Integrable id ((poissonMeasure 1).map (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ))) := by
        rw [← hlaw1]
        exact (integrable_map_measure aestronglyMeasurable_id hm1.aemeasurable).mpr hint_one
      exact (integrable_map_measure aestronglyMeasurable_id
        measurable_from_top.aemeasurable).mp hint_map
    have hpos_sing : 0 < 2 * (poissonMeasure 1).real {1} := by
      rw [Measure.real, poissonMeasure_singleton]
      have hre : 0 < Real.exp (-(1 : ℝ)) * (1 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) := by positivity
      have := ENNReal.toReal_ofReal hre.le
      simp only [NNReal.coe_one]
      linarith [this]
    have hle_sing : 2 * (poissonMeasure 1).real {1} ≤
        ∫ n : ℕ, (2 : ℝ) * (n : ℝ) ∂poissonMeasure 1 := by
      calc 2 * (poissonMeasure 1).real {1}
          = ∫ n in ({1} : Set ℕ), (2 : ℝ) * (n : ℝ) ∂poissonMeasure 1 := by
            rw [integral_singleton, smul_eq_mul, Nat.cast_one, mul_one, mul_comm]
        _ ≤ ∫ n : ℕ, (2 : ℝ) * (n : ℝ) ∂poissonMeasure 1 :=
            setIntegral_le_integral hint_po (Eventually.of_forall fun n ↦ by positivity)
    rw [hmap_int]
    exact hpos_sing.trans_le hle_sing
  let hstand : IsStandingLevy P₀ ξ₀ :=
    { isLevyProcess := hlevy₀
      integrable_exp_mul := hexp_mul
      integrable_one := hint_one
      mean_one_pos := hmean_pos }
  have hpos_levy : 0 < levyMeasureOf hstand (Set.Ioi 0) := by
    rw [levyMeasureOf_def]
    change 0 < hlevy₀.realLevyTriplet.levyMeasure (Set.Ioi 0)
    rw [htrip]
    simp [τ₀, Measure.dirac_apply' _ measurableSet_Ioi]
  exact ⟨hstand, hpos_levy,
    not_isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_pos hstand hpos_levy⟩

end MainTheoremProof

end Papers.arxiv_2607_00132
