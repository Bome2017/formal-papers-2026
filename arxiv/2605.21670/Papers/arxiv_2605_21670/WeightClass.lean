module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pokou Nagacy, Berenger Akon Kpata, Nouffou
   Diarra, "Boundedness of the Hardy-Littlewood maximal operator on generalized fofana spaces",
   arXiv:2605.21670, https://arxiv.org/abs/2605.21670v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Generalized Fofana Weight Class, Doubling, Monotonicity, and Dyadic Integral Lemma

This module formalizes the weight class $\mathcal{G}_{q,p}$ (`IsFofanaWeight`, `fofanaWeightSet`),
its doubling and monotonicity properties, the tail integral integrand `fofanaTailIntegrand` and
its automatic local integrability on compact and dyadic subintervals of `(0, ∞)`, the dyadic
integral lower bound, the equivalence between the extended-real and Bochner forms of the tail
integral condition, and canonical benchmark and sharpness weights (`powerFofanaWeight`,
`logFofanaWeight`).

## Main declarations

* `IsFofanaWeight`, `fofanaWeightSet`, `isFofanaWeight_def`, `fofanaWeightSet_def`,
  `mem_fofanaWeightSet_iff`, `IsFofanaWeight.measurable_restrict`,
  `IsFofanaWeight.measurableOn_Ioi`, `IsFofanaWeight.aemeasurable_Ioi`,
  `IsFofanaWeight.aestronglyMeasurable_Ioi`, `IsFofanaWeight.pos`,
  `IsFofanaWeight.exists_almostDecreasing`, `IsFofanaWeight.exists_almostIncreasing`,
  `IsFofanaWeight.congr_Ioi`, `isFofanaWeight_congr_Ioi`:
  weight class $\mathcal{G}_{q,p}$ and its projection and congruence API.
* `IsFofanaWeight.exists_doubling`, `IsFofanaWeight.mono_q`, `fofanaWeightSet_anti_left`,
  `IsFofanaWeight.mono_p`, `fofanaWeightSet_mono_right`,
  `IsFofanaWeight.exists_global_bounds_of_top_top`:
  doubling condition, monotonicity in `q` and `p`, and global two-sided bounds at `q = p = ∞`.
* `fofanaTailIntegrand`, `fofanaTailIntegrand_def`, `fofanaTailIntegrand_apply`,
  `IsFofanaWeight.aestronglyMeasurable_fofanaTailIntegrand`,
  `IsFofanaWeight.integrableOn_fofanaTailIntegrand_Icc`,
  `IsFofanaWeight.integrableOn_fofanaTailIntegrand_Ioc`,
  `IsFofanaWeight.exists_dyadic_rpow_mul_le_setIntegral`,
  `IsFofanaWeight.exists_dyadic_rpow_mul_le_intervalIntegral`,
  `IsFofanaWeight.exists_dyadic_rpow_mul_le_setLIntegral`, `tsum_setLIntegral_dyadic_le_Ioi`,
  `IsFofanaWeight.setLIntegral_fofanaTailIntegrand_le_iff_integrableOn`:
  tail integral integrand, local Bochner integrability on `(0, ∞)`, dyadic lower bounds,
  dyadic `tsum` bound, and extended-real/Bochner tail integral equivalence.
* `powerFofanaWeight`, `powerFofanaWeight_def`, `powerFofanaWeight_apply`,
  `powerFofanaWeight_mem_fofanaWeightSet`, `exists_tailIntegral_powerFofanaWeight`,
  `not_integrableOn_powerFofanaWeight_diag`, `powerFofanaWeight_diag_mem_and_not_integrableOn`,
  `logFofanaWeight`, `logFofanaWeight_def`, `logFofanaWeight_apply`,
  `logFofanaWeight_mem_fofanaWeightSet`, `exists_tailIntegral_logFofanaWeight`,
  `not_proportional_logFofanaWeight_rpow`, `not_proportional_logFofanaWeight_powerFofanaWeight`:
  pure-power and logarithmic benchmark weights, tail integral sharpness, and non-power-law
  witnesses.

## Source correspondence

Read against `arXiv:2605.21670`
(`Nagacy-Kpata-Diarra_manuscript-generalized-Fofana-spaces.tex`, `arXiv:2605.21670v1`):

* Definition 2.2 (lines 184–190): `IsFofanaWeight`, `fofanaWeightSet`.
* Remark 2.3 (`\label{eq 1}`, lines 192–203): `IsFofanaWeight.exists_doubling`,
  `fofanaWeightSet_anti_left`, `fofanaWeightSet_mono_right`,
  `IsFofanaWeight.exists_global_bounds_of_top_top`.
* Remark 2.5(4) & Remark 3.2 (lines 225, 355–357): `powerFofanaWeight`,
  `powerFofanaWeight_mem_fofanaWeightSet`, `exists_tailIntegral_powerFofanaWeight`,
  `not_integrableOn_powerFofanaWeight_diag`.
* Tail integral condition (3.1) (`\label{eqq 2}`, lines 348–352) and Lemma 3.3 (`\label{lem 1}`,
  lines 361–372; generalized to drop the unnecessary ordering `q ≤ p` and `1 ≤ i`):
  `fofanaTailIntegrand`, `IsFofanaWeight.integrableOn_fofanaTailIntegrand_Icc`,
  `IsFofanaWeight.integrableOn_fofanaTailIntegrand_Ioc`,
  `IsFofanaWeight.exists_dyadic_rpow_mul_le_setIntegral`,
  `IsFofanaWeight.exists_dyadic_rpow_mul_le_intervalIntegral`,
  `IsFofanaWeight.exists_dyadic_rpow_mul_le_setLIntegral`, `tsum_setLIntegral_dyadic_le_Ioi`,
  `IsFofanaWeight.setLIntegral_fofanaTailIntegrand_le_iff_integrableOn`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2605_21670

/-! ### 1. Generalized Fofana Weight Class -/

/-- A function `φ : ℝ → ℝ` belongs to the generalized Fofana weight class `𝒢_{q,p}` in dimension
`d` if `φ|_{(0, ∞)}` is Borel measurable and strictly positive, `t ↦ t ^ (d / p) * φ t` is
almost decreasing on `(0, ∞)`, and `t ↦ t ^ (d / q) * φ t` is almost increasing on `(0, ∞)`
(with the convention `1 / ∞ = 0` realized by `(·⁻¹).toReal`). -/
def IsFofanaWeight (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) : Prop :=
  (Measurable fun t : Set.Ioi (0 : ℝ) ↦ φ t.1) ∧
  (∀ t : ℝ, 0 < t → 0 < φ t) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
    s ^ ((d : ℝ) * (p⁻¹).toReal) * φ s ≤ C * (r ^ ((d : ℝ) * (p⁻¹).toReal) * φ r)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
    r ^ ((d : ℝ) * (q⁻¹).toReal) * φ r ≤ C * (s ^ ((d : ℝ) * (q⁻¹).toReal) * φ s))

/-- The set `𝒢_{q,p}` of generalized Fofana weights in dimension `d` with exponents `q, p`. -/
def fofanaWeightSet (d : ℕ) (q p : ℝ≥0∞) : Set (ℝ → ℝ) :=
  {φ | IsFofanaWeight d q p φ}

/-- Definitional unfolding of `IsFofanaWeight`. -/
theorem isFofanaWeight_def (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) :
    IsFofanaWeight d q p φ =
      ((Measurable fun t : Set.Ioi (0 : ℝ) ↦ φ t.1) ∧
      (∀ t : ℝ, 0 < t → 0 < φ t) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
        s ^ ((d : ℝ) * (p⁻¹).toReal) * φ s ≤ C * (r ^ ((d : ℝ) * (p⁻¹).toReal) * φ r)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
        r ^ ((d : ℝ) * (q⁻¹).toReal) * φ r ≤ C * (s ^ ((d : ℝ) * (q⁻¹).toReal) * φ s))) :=
  rfl

/-- Definitional unfolding of `fofanaWeightSet`. -/
theorem fofanaWeightSet_def (d : ℕ) (q p : ℝ≥0∞) :
    fofanaWeightSet d q p = {φ | IsFofanaWeight d q p φ} :=
  rfl

@[simp, grind =]
theorem mem_fofanaWeightSet_iff (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) :
    φ ∈ fofanaWeightSet d q p ↔ IsFofanaWeight d q p φ :=
  Iff.rfl

namespace IsFofanaWeight

/-- A generalized Fofana weight is Borel measurable when restricted to `(0, ∞)`. -/
theorem measurable_restrict {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) :
    Measurable fun t : Set.Ioi (0 : ℝ) ↦ φ t.1 :=
  hφ.1

/-- Extending a generalized Fofana weight by zero outside `(0, ∞)` produces a Borel measurable
function on `ℝ`. -/
theorem measurableOn_Ioi {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) :
    Measurable ((Set.Ioi (0 : ℝ)).indicator φ) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a := (0 : ℝ))) ?_ ?_
  · have h_eq : (Set.Ioi (0 : ℝ)).domRestrict ((Set.Ioi (0 : ℝ)).indicator φ) =
        fun t : Set.Ioi (0 : ℝ) ↦ φ t.1 := by
      ext t
      exact Set.indicator_of_mem t.2 φ
    rw [h_eq]
    exact hφ.1
  · have h_eq : (Set.Ioi (0 : ℝ))ᶜ.domRestrict ((Set.Ioi (0 : ℝ)).indicator φ) =
        fun _ ↦ 0 := by
      ext t
      exact Set.indicator_of_notMem t.2 φ
    rw [h_eq]
    exact measurable_const

/-- A generalized Fofana weight is `AEMeasurable` on `(0, ∞)` with respect to any measure. -/
theorem aemeasurable_Ioi {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) (μ : Measure ℝ) :
    AEMeasurable φ (μ.restrict (Set.Ioi 0)) :=
  aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi hφ.1

/-- A generalized Fofana weight is `AEStronglyMeasurable` on `(0, ∞)` with respect to any
measure. -/
theorem aestronglyMeasurable_Ioi {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) (μ : Measure ℝ) :
    AEStronglyMeasurable φ (μ.restrict (Set.Ioi 0)) :=
  (hφ.aemeasurable_Ioi μ).aestronglyMeasurable

/-- A generalized Fofana weight is strictly positive on `(0, ∞)`. -/
theorem pos {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) {t : ℝ} (ht : 0 < t) :
    0 < φ t :=
  hφ.2.1 t ht

/-- A generalized Fofana weight satisfies the almost-decreasing condition for
`t ↦ t ^ (d * (p⁻¹).toReal) * φ t` on `(0, ∞)`. -/
theorem exists_almostDecreasing {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
      s ^ ((d : ℝ) * (p⁻¹).toReal) * φ s ≤ C * (r ^ ((d : ℝ) * (p⁻¹).toReal) * φ r) :=
  hφ.2.2.1

/-- A generalized Fofana weight satisfies the almost-increasing condition for
`t ↦ t ^ (d * (q⁻¹).toReal) * φ t` on `(0, ∞)`. -/
theorem exists_almostIncreasing {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
      r ^ ((d : ℝ) * (q⁻¹).toReal) * φ r ≤ C * (s ^ ((d : ℝ) * (q⁻¹).toReal) * φ s) :=
  hφ.2.2.2

/-- Membership in the generalized Fofana weight class depends only on values on `(0, ∞)`. -/
theorem congr_Ioi {d : ℕ} {q p : ℝ≥0∞} {φ ψ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) (hfg : ∀ ⦃t : ℝ⦄, 0 < t → φ t = ψ t) :
    IsFofanaWeight d q p ψ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_eq : (fun t : Set.Ioi (0 : ℝ) ↦ ψ t.1) = fun t : Set.Ioi (0 : ℝ) ↦ φ t.1 := by
      ext t
      exact (hfg t.2).symm
    rw [h_eq]
    exact hφ.1
  · intro t ht
    rw [← hfg ht]
    exact hφ.pos ht
  · obtain ⟨C, hC, hdec⟩ := hφ.exists_almostDecreasing
    refine ⟨C, hC, fun r s hr hrs ↦ ?_⟩
    rw [← hfg hr, ← hfg (hr.trans_le hrs)]
    exact hdec hr hrs
  · obtain ⟨C, hC, hinc⟩ := hφ.exists_almostIncreasing
    refine ⟨C, hC, fun r s hr hrs ↦ ?_⟩
    rw [← hfg hr, ← hfg (hr.trans_le hrs)]
    exact hinc hr hrs

end IsFofanaWeight

/-- Congruence equivalence for `IsFofanaWeight` on `(0, ∞)`. -/
theorem isFofanaWeight_congr_Ioi {d : ℕ} {q p : ℝ≥0∞} {φ ψ : ℝ → ℝ}
    (hfg : ∀ ⦃t : ℝ⦄, 0 < t → φ t = ψ t) :
    IsFofanaWeight d q p φ ↔ IsFofanaWeight d q p ψ :=
  ⟨fun h ↦ h.congr_Ioi hfg, fun h ↦ h.congr_Ioi fun _ ht ↦ (hfg ht).symm⟩

/-! ### 2. Doubling, Monotonicity in Exponents, and Global Bounds at `(∞, ∞)` -/

private lemma rpow_le_rpow_of_le_of_nonneg {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hα : 0 ≤ α) : a ^ α ≤ b ^ α :=
  Real.rpow_le_rpow ha.le hab hα

private lemma inv_toReal_le_inv_toReal {x y : ℝ≥0∞} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (y⁻¹).toReal ≤ (x⁻¹).toReal := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hx0) (ENNReal.inv_le_inv.mpr hxy)

private lemma inv_toReal_lt_inv_toReal {x y : ℝ≥0∞} (hx : 0 < x) (hxy : x < y) :
    (y⁻¹).toReal < (x⁻¹).toReal :=
  ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr hx.ne') (ENNReal.inv_lt_inv.mpr hxy)

namespace IsFofanaWeight

/-- Every generalized Fofana weight satisfies a two-sided doubling condition on `(0, ∞)`. -/
theorem exists_doubling {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r s : ℝ⦄, 0 < r → 0 < s → 1 / 2 ≤ r / s → r / s ≤ 2 →
      1 / C ≤ φ r / φ s ∧ φ r / φ s ≤ C := by
  obtain ⟨C₁, hC₁, hdec⟩ := hφ.exists_almostDecreasing
  obtain ⟨C₂, hC₂, hinc⟩ := hφ.exists_almostIncreasing
  let a : ℝ := (d : ℝ) * (p⁻¹).toReal
  let b : ℝ := (d : ℝ) * (q⁻¹).toReal
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  let C : ℝ := max C₁ (C₂ * (2 : ℝ) ^ b)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hordered : ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → v ≤ 2 * u →
      1 / C₁ ≤ φ u / φ v ∧ φ u / φ v ≤ C₂ * (2 : ℝ) ^ b := by
    intro u v hu huv hv2u
    have hv : 0 < v := hu.trans_le huv
    have hφu : 0 < φ u := hφ.pos hu
    have hφv : 0 < φ v := hφ.pos hv
    have h1 : 1 / C₁ ≤ φ u / φ v := by
      have hd := hdec hu huv
      have hpow : u ^ a ≤ v ^ a := rpow_le_rpow_of_le_of_nonneg hu huv ha
      have hvs : φ v ≤ C₁ * φ u := by
        have hvpos : 0 < v ^ a := Real.rpow_pos_of_pos hv _
        have h1' : v ^ a * φ v ≤ v ^ a * (C₁ * φ u) := by
          calc v ^ a * φ v
            _ ≤ C₁ * (u ^ a * φ u) := hd
            _ ≤ C₁ * (v ^ a * φ u) := by gcongr
            _ = v ^ a * (C₁ * φ u) := by ring
        exact le_of_mul_le_mul_left h1' hvpos
      rw [div_le_div_iff₀ hC₁ hφv]
      linarith [hvs]
    have h2 : φ u / φ v ≤ C₂ * (2 : ℝ) ^ b := by
      have hi := hinc hu huv
      have hpow : (v / u) ^ b ≤ (2 : ℝ) ^ b := by
        refine rpow_le_rpow_of_le_of_nonneg (div_pos hv hu) ?_ hb
        exact (div_le_iff₀ hu).mpr hv2u
      have hvu : v ^ b = u ^ b * (v / u) ^ b := by
        rw [← Real.mul_rpow hu.le (div_pos hv hu).le, mul_div_cancel₀ _ hu.ne']
      have hφu_le : φ u ≤ C₂ * (2 : ℝ) ^ b * φ v := by
        have hupos : 0 < u ^ b := Real.rpow_pos_of_pos hu _
        have h2' : u ^ b * φ u ≤ u ^ b * (C₂ * (2 : ℝ) ^ b * φ v) := by
          calc u ^ b * φ u
            _ ≤ C₂ * (v ^ b * φ v) := hi
            _ = u ^ b * (C₂ * (v / u) ^ b * φ v) := by rw [hvu]; ring
            _ ≤ u ^ b * (C₂ * (2 : ℝ) ^ b * φ v) := by gcongr
        exact le_of_mul_le_mul_left h2' hupos
      exact (div_le_iff₀ hφv).mpr hφu_le
    exact ⟨h1, h2⟩
  refine ⟨C, hC, fun r s hr hs hlo hhi ↦ ?_⟩
  have hrs_le : r ≤ 2 * s := (div_le_iff₀ hs).mp hhi
  have hsr_le : s ≤ 2 * r := by
    have h1 : s ≤ 2 * r ↔ 1 / 2 ≤ r / s := by
      rw [one_div, le_div_iff₀ hs, inv_mul_le_iff₀ two_pos]
    exact h1.mpr hlo
  rcases le_total r s with hrs | hsr
  · obtain ⟨h1, h2⟩ := hordered hr hrs hsr_le
    have hC1_le : 1 / C ≤ 1 / C₁ := one_div_le_one_div_of_le hC₁ (le_max_left _ _)
    exact ⟨hC1_le.trans h1, h2.trans (le_max_right _ _)⟩
  · obtain ⟨h1, h2⟩ := hordered hs hsr hrs_le
    have hφr : 0 < φ r := hφ.pos hr
    have hφs : 0 < φ s := hφ.pos hs
    have hpos_sr : 0 < φ s / φ r := div_pos hφs hφr
    have hinv1 : (C₂ * (2 : ℝ) ^ b)⁻¹ ≤ φ r / φ s := by
      rw [← inv_div (φ s) (φ r)]
      exact inv_anti₀ hpos_sr h2
    have hinv2 : φ r / φ s ≤ C₁ := by
      rw [← inv_div (φ s) (φ r)]
      have h1' : C₁⁻¹ ≤ φ s / φ r := by simpa [one_div] using h1
      exact (inv_le_comm₀ hC₁ hpos_sr).mp h1'
    have hC2_le : 1 / C ≤ (C₂ * (2 : ℝ) ^ b)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (le_max_right _ _)
    exact ⟨hC2_le.trans hinv1, hinv2.trans (le_max_left _ _)⟩

/-- Weight classes `𝒢_{q,p}` are antitone in the left exponent `q` (for `1 ≤ q₁ ≤ q₂`). -/
theorem mono_q {d : ℕ} {q₁ q₂ p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q₂ p φ) (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) :
    IsFofanaWeight d q₁ p φ := by
  refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, ?_⟩
  obtain ⟨C, hC, hinc⟩ := hφ.exists_almostIncreasing
  have hinv : (q₂⁻¹).toReal ≤ (q₁⁻¹).toReal := inv_toReal_le_inv_toReal hq₁ hq
  let δ : ℝ := (d : ℝ) * (q₁⁻¹).toReal - (d : ℝ) * (q₂⁻¹).toReal
  have hδ : 0 ≤ δ := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg d))
  refine ⟨C, hC, fun r s hr hrs ↦ ?_⟩
  have hpow : r ^ δ ≤ s ^ δ := rpow_le_rpow_of_le_of_nonneg hr hrs hδ
  have hs : 0 < s := hr.trans_le hrs
  have hr_eq : r ^ ((d : ℝ) * (q₁⁻¹).toReal) = r ^ δ * r ^ ((d : ℝ) * (q₂⁻¹).toReal) := by
    rw [← Real.rpow_add hr]
    congr 1
    dsimp [δ]
    ring
  have hs_eq : s ^ ((d : ℝ) * (q₁⁻¹).toReal) = s ^ δ * s ^ ((d : ℝ) * (q₂⁻¹).toReal) := by
    rw [← Real.rpow_add hs]
    congr 1
    dsimp [δ]
    ring
  calc r ^ ((d : ℝ) * (q₁⁻¹).toReal) * φ r
    _ = r ^ δ * (r ^ ((d : ℝ) * (q₂⁻¹).toReal) * φ r) := by rw [hr_eq]; ring
    _ ≤ s ^ δ * (C * (s ^ ((d : ℝ) * (q₂⁻¹).toReal) * φ s)) := by
        have hnn1 : 0 ≤ r ^ ((d : ℝ) * (q₂⁻¹).toReal) * φ r :=
          mul_nonneg (Real.rpow_nonneg hr.le _) (hφ.pos hr).le
        exact mul_le_mul hpow (hinc hr hrs) hnn1 (Real.rpow_nonneg hs.le _)
    _ = C * (s ^ ((d : ℝ) * (q₁⁻¹).toReal) * φ s) := by rw [hs_eq]; ring

/-- Weight classes `𝒢_{q,p}` are monotone in the right exponent `p` (for `1 ≤ p₁ ≤ p₂`). -/
theorem mono_p {d : ℕ} {q p₁ p₂ : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p₁ φ) (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    IsFofanaWeight d q p₂ φ := by
  refine ⟨hφ.1, hφ.2.1, ?_, hφ.2.2.2⟩
  obtain ⟨C, hC, hdec⟩ := hφ.exists_almostDecreasing
  have hinv : (p₂⁻¹).toReal ≤ (p₁⁻¹).toReal := inv_toReal_le_inv_toReal hp₁ hp
  let δ : ℝ := (d : ℝ) * (p₁⁻¹).toReal - (d : ℝ) * (p₂⁻¹).toReal
  have hδ : 0 ≤ δ := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg d))
  refine ⟨C, hC, fun r s hr hrs ↦ ?_⟩
  have hpow : r ^ δ ≤ s ^ δ := rpow_le_rpow_of_le_of_nonneg hr hrs hδ
  have hs : 0 < s := hr.trans_le hrs
  have hr_eq : r ^ ((d : ℝ) * (p₁⁻¹).toReal) = r ^ δ * r ^ ((d : ℝ) * (p₂⁻¹).toReal) := by
    rw [← Real.rpow_add hr]
    congr 1
    dsimp [δ]
    ring
  have hs_eq : s ^ ((d : ℝ) * (p₁⁻¹).toReal) = s ^ δ * s ^ ((d : ℝ) * (p₂⁻¹).toReal) := by
    rw [← Real.rpow_add hs]
    congr 1
    dsimp [δ]
    ring
  have hrδ_pos : 0 < r ^ δ := Real.rpow_pos_of_pos hr _
  have hmul : r ^ δ * (s ^ ((d : ℝ) * (p₂⁻¹).toReal) * φ s) ≤
      r ^ δ * (C * (r ^ ((d : ℝ) * (p₂⁻¹).toReal) * φ r)) := by
    have hnn : 0 ≤ s ^ ((d : ℝ) * (p₂⁻¹).toReal) * φ s :=
      mul_nonneg (Real.rpow_nonneg hs.le _) (hφ.pos hs).le
    calc r ^ δ * (s ^ ((d : ℝ) * (p₂⁻¹).toReal) * φ s)
      _ ≤ s ^ δ * (s ^ ((d : ℝ) * (p₂⁻¹).toReal) * φ s) := mul_le_mul_of_nonneg_right hpow hnn
      _ = s ^ ((d : ℝ) * (p₁⁻¹).toReal) * φ s := by rw [hs_eq]; ring
      _ ≤ C * (r ^ ((d : ℝ) * (p₁⁻¹).toReal) * φ r) := hdec hr hrs
      _ = r ^ δ * (C * (r ^ ((d : ℝ) * (p₂⁻¹).toReal) * φ r)) := by rw [hr_eq]; ring
  exact le_of_mul_le_mul_left hmul hrδ_pos

/-- Any weight in `𝒢_{∞,∞}` is globally bounded above and below by positive constants on
`(0, ∞)`. -/
theorem exists_global_bounds_of_top_top {d : ℕ} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d ⊤ ⊤ φ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r > 0, c ≤ φ r ∧ φ r ≤ C := by
  obtain ⟨C₁, hC₁, hdec⟩ := hφ.exists_almostDecreasing
  obtain ⟨C₂, hC₂, hinc⟩ := hφ.exists_almostIncreasing
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero, one_mul]
    at hdec hinc
  have hφ1 : 0 < φ 1 := hφ.pos one_pos
  let c : ℝ := min (φ 1 / C₁) (φ 1 / C₂)
  let C : ℝ := max (C₁ * φ 1) (C₂ * φ 1)
  have hc : 0 < c := lt_min (div_pos hφ1 hC₁) (div_pos hφ1 hC₂)
  have hC : 0 < C := lt_of_lt_of_le (mul_pos hC₁ hφ1) (le_max_left _ _)
  refine ⟨c, C, hc, hC, fun r hr ↦ ?_⟩
  rcases le_total r 1 with hr1 | h1r
  · have hlo : φ 1 / C₁ ≤ φ r := (div_le_iff₀' hC₁).mpr (hdec hr hr1)
    have hhi : φ r ≤ C₂ * φ 1 := hinc hr hr1
    exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _)⟩
  · have hlo : φ 1 / C₂ ≤ φ r := (div_le_iff₀' hC₂).mpr (hinc one_pos h1r)
    have hhi : φ r ≤ C₁ * φ 1 := hdec one_pos h1r
    exact ⟨(min_le_right _ _).trans hlo, hhi.trans (le_max_left _ _)⟩

end IsFofanaWeight

/-- Set inclusion `𝒢_{q₂,p} ⊆ 𝒢_{q₁,p}` for `1 ≤ q₁ ≤ q₂`. -/
theorem fofanaWeightSet_anti_left (d : ℕ) {q₁ q₂ : ℝ≥0∞} (p : ℝ≥0∞)
    (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) :
    fofanaWeightSet d q₂ p ⊆ fofanaWeightSet d q₁ p :=
  fun _ hφ ↦ (mem_fofanaWeightSet_iff d q₁ p _).2
    (((mem_fofanaWeightSet_iff d q₂ p _).1 hφ).mono_q hq₁ hq)

/-- Set inclusion `𝒢_{q,p₁} ⊆ 𝒢_{q,p₂}` for `1 ≤ p₁ ≤ p₂`. -/
theorem fofanaWeightSet_mono_right (d : ℕ) (q : ℝ≥0∞) {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    fofanaWeightSet d q p₁ ⊆ fofanaWeightSet d q p₂ :=
  fun _ hφ ↦ (mem_fofanaWeightSet_iff d q p₂ _).2
    (((mem_fofanaWeightSet_iff d q p₁ _).1 hφ).mono_p hp₁ hp)

/-! ### 3. Tail Integral Integrand, Local Integrability, and Dyadic Lemma -/

/-- The integrand `φ(t) ^ q * t ^ (d * q / p - 1)` appearing in the tail integral condition
for boundedness of the Hardy–Littlewood maximal operator on generalized Fofana spaces. -/
noncomputable def fofanaTailIntegrand (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ t ^ q.toReal * t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1)

/-- Definitional unfolding of `fofanaTailIntegrand`. -/
theorem fofanaTailIntegrand_def (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) :
    fofanaTailIntegrand d q p φ =
      fun t ↦ φ t ^ q.toReal * t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1) :=
  rfl

@[simp, grind =]
theorem fofanaTailIntegrand_apply (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) (t : ℝ) :
    fofanaTailIntegrand d q p φ t =
      φ t ^ q.toReal * t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1) :=
  rfl

namespace IsFofanaWeight

/-- The tail integrand `fofanaTailIntegrand d q p φ` is `AEStronglyMeasurable` on `(0, ∞)`
whenever `φ ∈ 𝒢_{q,p}`. -/
theorem aestronglyMeasurable_fofanaTailIntegrand {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) :
    AEStronglyMeasurable (fofanaTailIntegrand d q p φ) (volume.restrict (Set.Ioi 0)) := by
  have hm1 : AEMeasurable (fun t : ℝ ↦ φ t ^ q.toReal) (volume.restrict (Set.Ioi 0)) :=
    (hφ.aemeasurable_Ioi volume).pow_const q.toReal
  have hm2 : AEMeasurable (fun t : ℝ ↦ t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1))
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_id.pow_const _).aemeasurable
  exact (hm1.mul hm2).aestronglyMeasurable

/-- The tail integrand `fofanaTailIntegrand d q p φ` is Bochner integrable on every compact
subinterval `[a, b]` with `0 < a`. -/
theorem integrableOn_fofanaTailIntegrand_Icc {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Icc a b) volume := by
  obtain ⟨C, hC, hdec⟩ := hφ.exists_almostDecreasing
  let α : ℝ := (d : ℝ) * q.toReal * (p⁻¹).toReal - 1
  let M : ℝ := (C * φ a) ^ q.toReal * max (a ^ α) (b ^ α)
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ha.trans_le ht.1
  have hmeas : AEStronglyMeasurable (fofanaTailIntegrand d q p φ)
      (volume.restrict (Set.Icc a b)) :=
    (hφ.aestronglyMeasurable_fofanaTailIntegrand).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hat : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have ht0 : 0 < t := ha.trans_le hat
  have hφt : 0 < φ t := hφ.pos ht0
  have hφa : 0 < φ a := hφ.pos ha
  have hφ_le : φ t ≤ C * φ a := by
    have ha_pow_pos : 0 < t ^ ((d : ℝ) * (p⁻¹).toReal) := Real.rpow_pos_of_pos ht0 _
    have ha_le_t : a ^ ((d : ℝ) * (p⁻¹).toReal) ≤ t ^ ((d : ℝ) * (p⁻¹).toReal) :=
      rpow_le_rpow_of_le_of_nonneg ha hat (by positivity)
    have hmul : t ^ ((d : ℝ) * (p⁻¹).toReal) * φ t ≤
        t ^ ((d : ℝ) * (p⁻¹).toReal) * (C * φ a) := by
      calc t ^ ((d : ℝ) * (p⁻¹).toReal) * φ t
        _ ≤ C * (a ^ ((d : ℝ) * (p⁻¹).toReal) * φ a) := hdec ha hat
        _ ≤ C * (t ^ ((d : ℝ) * (p⁻¹).toReal) * φ a) := by gcongr
        _ = t ^ ((d : ℝ) * (p⁻¹).toReal) * (C * φ a) := by ring
    exact le_of_mul_le_mul_left hmul ha_pow_pos
  have hq_nn : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  have hpow_φ : φ t ^ q.toReal ≤ (C * φ a) ^ q.toReal :=
    Real.rpow_le_rpow hφt.le hφ_le hq_nn
  have hpow_t : t ^ α ≤ max (a ^ α) (b ^ α) := by
    rcases le_total α 0 with hα | hα
    · exact le_trans (Real.rpow_le_rpow_of_nonpos ha hat hα) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow ht0.le htb hα) (le_max_right _ _)
  have hval_nn : 0 ≤ fofanaTailIntegrand d q p φ t :=
    mul_nonneg (Real.rpow_nonneg hφt.le _) (Real.rpow_nonneg ht0.le _)
  rw [Real.norm_of_nonneg hval_nn, fofanaTailIntegrand_apply]
  exact mul_le_mul hpow_φ hpow_t (Real.rpow_nonneg ht0.le _)
    (Real.rpow_nonneg (mul_pos hC hφa).le _)

/-- The tail integrand `fofanaTailIntegrand d q p φ` is Bochner integrable on every half-open
subinterval `(a, b]` with `0 < a`. -/
theorem integrableOn_fofanaTailIntegrand_Ioc {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Ioc a b) volume :=
  (hφ.integrableOn_fofanaTailIntegrand_Icc ha b).mono_set Ioc_subset_Icc_self

/-- Dyadic lower bound (`Set.Ioc` Bochner integral form): for `1 < q`, `q ≠ ⊤`, and
`φ ∈ 𝒢_{q,p}`, there exists `C > 0` (uniform in `r > 0` and `i : ℕ`) such that
`(2 ^ i * r) ^ (d * q / p) * φ (2 ^ (i + 1) * r) ^ q ≤
  C * ∫ t in Ioc (2 ^ i * r) (2 ^ (i + 1) * r), fofanaTailIntegrand d q p φ t`. -/
theorem exists_dyadic_rpow_mul_le_setIntegral {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) (hq : 1 < q) (hq_top : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r → ∀ i : ℕ,
      ((2 : ℝ) ^ i * r) ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) *
          φ ((2 : ℝ) ^ (i + 1) * r) ^ q.toReal ≤
        C * ∫ t in Set.Ioc ((2 : ℝ) ^ i * r) ((2 : ℝ) ^ (i + 1) * r),
          fofanaTailIntegrand d q p φ t := by
  obtain ⟨Cd, hCd, hdbl⟩ := hφ.exists_doubling
  have hq_real_gt : 1 < q.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hq
    simpa using h1
  have hq_real_pos : 0 < q.toReal := zero_lt_one.trans hq_real_gt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c0 : ℝ := (1 / Cd) ^ q.toReal
  have hc0 : 0 < c0 := Real.rpow_pos_of_pos (one_div_pos.mpr hCd) _
  let C : ℝ := (c0 * Real.log 2)⁻¹
  have hC : 0 < C := inv_pos.mpr (mul_pos hc0 hlog2)
  refine ⟨C, hC, fun r hr i ↦ ?_⟩
  let a : ℝ := (2 : ℝ) ^ i * r
  let b : ℝ := (2 : ℝ) ^ (i + 1) * r
  have ha : 0 < a := by dsimp [a]; positivity
  have hb_eq : b = 2 * a := by dsimp [a, b]; rw [pow_succ']; ring
  have hab : a ≤ b := by rw [hb_eq]; linarith
  have hb : 0 < b := ha.trans_le hab
  have h_inv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc a b) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono fun t ht ↦ (ha.trans_le ht.1).ne'
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_tail_int : IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Ioc a b) volume :=
    hφ.integrableOn_fofanaTailIntegrand_Ioc ha b
  let K : ℝ := c0 * a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * φ b ^ q.toReal
  have hpt : ∀ t ∈ Set.Ioc a b, K * t⁻¹ ≤ fofanaTailIntegrand d q p φ t := by
    intro t ht
    have hat : a < t := ht.1
    have htb : t ≤ b := ht.2
    have ht0 : 0 < t := ha.trans hat
    have htb_div1 : 1 / 2 ≤ t / b := by
      rw [hb_eq, one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a)]
      linarith
    have htb_div2 : t / b ≤ 2 := by
      rw [div_le_iff₀ hb]
      linarith
    have hφ_dbl := (hdbl ht0 hb htb_div1 htb_div2).1
    have hφb_pos : 0 < φ b := hφ.pos hb
    have hφt_pos : 0 < φ t := hφ.pos ht0
    have hφ_lower : (1 / Cd) * φ b ≤ φ t := by
      rwa [le_div_iff₀ hφb_pos] at hφ_dbl
    have hφq_lower : c0 * φ b ^ q.toReal ≤ φ t ^ q.toReal := by
      dsimp [c0]
      rw [← Real.mul_rpow (one_div_pos.mpr hCd).le hφb_pos.le]
      exact Real.rpow_le_rpow (mul_pos (one_div_pos.mpr hCd) hφb_pos).le hφ_lower hq_real_pos.le
    have hα_nn : 0 ≤ (d : ℝ) * q.toReal * (p⁻¹).toReal := by
      have hp0 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hq_real_pos.le) hp0
    have h_tpow : a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * t⁻¹ ≤
        t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1) := by
      have ha_le : a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) ≤
          t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) :=
        rpow_le_rpow_of_le_of_nonneg ha hat.le hα_nn
      have h_eq : t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * t⁻¹ =
          t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, sub_eq_add_neg]
      rw [← h_eq]
      exact mul_le_mul_of_nonneg_right ha_le (inv_nonneg.mpr ht0.le)
    rw [fofanaTailIntegrand_apply]
    have hK_step : K * t⁻¹ =
        (c0 * φ b ^ q.toReal) * (a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * t⁻¹) := by
      dsimp [K]
      ring
    rw [hK_step]
    exact mul_le_mul hφq_lower h_tpow
      (mul_nonneg (Real.rpow_nonneg ha.le _) (inv_nonneg.mpr ht0.le))
      (Real.rpow_nonneg hφt_pos.le _)
  have hint_mono : ∫ t in Set.Ioc a b, K * t⁻¹ ≤
      ∫ t in Set.Ioc a b, fofanaTailIntegrand d q p φ t :=
    setIntegral_mono_on (h_inv_int.const_mul K) h_tail_int measurableSet_Ioc hpt
  have hint_inv_val : ∫ t in Set.Ioc a b, t⁻¹ = Real.log 2 := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv]
    · rw [hb_eq, mul_div_cancel_right₀ _ ha.ne']
    · intro h0
      rw [Set.uIcc_of_le hab] at h0
      exact (ha.trans_le h0.1).ne' rfl
  have hint_lhs : ∫ t in Set.Ioc a b, K * t⁻¹ = K * Real.log 2 := by
    rw [integral_const_mul, hint_inv_val]
  rw [hint_lhs] at hint_mono
  have hmul : (c0 * Real.log 2) * (a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * φ b ^ q.toReal) ≤
      ∫ t in Set.Ioc a b, fofanaTailIntegrand d q p φ t := by
    have h_eq : (c0 * Real.log 2) * (a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * φ b ^ q.toReal) =
        K * Real.log 2 := by
      dsimp [K]
      ring
    rw [h_eq]
    exact hint_mono
  have hc0log_pos : 0 < c0 * Real.log 2 := mul_pos hc0 hlog2
  calc a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * φ b ^ q.toReal
    _ = C * ((c0 * Real.log 2) *
          (a ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) * φ b ^ q.toReal)) := by
        dsimp [C]
        rw [← mul_assoc, inv_mul_cancel₀ hc0log_pos.ne', one_mul]
    _ ≤ C * ∫ t in Set.Ioc a b, fofanaTailIntegrand d q p φ t :=
        mul_le_mul_of_nonneg_left hmul hC.le

/-- Dyadic lower bound (`intervalIntegral` form): for `1 < q`, `q ≠ ⊤`, and
`φ ∈ 𝒢_{q,p}`, there exists `C > 0` (uniform in `r > 0` and `i : ℕ`) such that
`(2 ^ i * r) ^ (d * q / p) * φ (2 ^ (i + 1) * r) ^ q ≤
  C * ∫ t in (2 ^ i * r)..(2 ^ (i + 1) * r), fofanaTailIntegrand d q p φ t`. -/
theorem exists_dyadic_rpow_mul_le_intervalIntegral {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) (hq : 1 < q) (hq_top : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r → ∀ i : ℕ,
      ((2 : ℝ) ^ i * r) ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) *
          φ ((2 : ℝ) ^ (i + 1) * r) ^ q.toReal ≤
        C * ∫ t in ((2 : ℝ) ^ i * r)..((2 : ℝ) ^ (i + 1) * r),
          fofanaTailIntegrand d q p φ t := by
  obtain ⟨C, hC, hbound⟩ := hφ.exists_dyadic_rpow_mul_le_setIntegral hq hq_top
  refine ⟨C, hC, fun r hr i ↦ ?_⟩
  have hle : (2 : ℝ) ^ i * r ≤ (2 : ℝ) ^ (i + 1) * r := by
    rw [pow_succ']
    have hpos : 0 < (2 : ℝ) ^ i * r := by positivity
    linarith
  rw [intervalIntegral.integral_of_le hle]
  exact hbound hr i

/-- Dyadic lower bound (`ℝ≥0∞` `lintegral` form): for `1 < q`, `q ≠ ⊤`, and
`φ ∈ 𝒢_{q,p}`, there exists `C > 0` (uniform in `r > 0` and `i : ℕ`) such that
`ENNReal.ofReal (((2 ^ i * r) ^ (d * q / p) * φ (2 ^ (i + 1) * r) ^ q)) ≤
  ENNReal.ofReal C * ∫⁻ t in Ioc (2 ^ i * r) (2 ^ (i + 1) * r),
    ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume`. -/
theorem exists_dyadic_rpow_mul_le_setLIntegral {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : IsFofanaWeight d q p φ) (hq : 1 < q) (hq_top : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r → ∀ i : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) *
          φ ((2 : ℝ) ^ (i + 1) * r) ^ q.toReal) ≤
        ENNReal.ofReal C * ∫⁻ t in Set.Ioc ((2 : ℝ) ^ i * r) ((2 : ℝ) ^ (i + 1) * r),
          ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume := by
  obtain ⟨C, hC, hbound⟩ := hφ.exists_dyadic_rpow_mul_le_setIntegral hq hq_top
  refine ⟨C, hC, fun r hr i ↦ ?_⟩
  have ha : 0 < (2 : ℝ) ^ i * r := by positivity
  have hint : IntegrableOn (fofanaTailIntegrand d q p φ)
      (Set.Ioc ((2 : ℝ) ^ i * r) ((2 : ℝ) ^ (i + 1) * r)) volume :=
    hφ.integrableOn_fofanaTailIntegrand_Ioc ha _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc ((2 : ℝ) ^ i * r) ((2 : ℝ) ^ (i + 1) * r))]
      fofanaTailIntegrand d q p φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ha.trans ht.1
    exact mul_nonneg (Real.rpow_nonneg (hφ.pos ht0).le _) (Real.rpow_nonneg ht0.le _)
  have h_le := ENNReal.ofReal_le_ofReal (hbound hr i)
  rwa [ENNReal.ofReal_mul hC.le, ofReal_integral_eq_lintegral_ofReal hint hnn] at h_le

end IsFofanaWeight

/-- Dyadic summation bound on `(r, ∞)`: the `tsum` of `lintegral`s of the tail integrand over
`(2 ^ (i + 1) * r, 2 ^ (i + 2) * r]` for `i : ℕ` is at most the `lintegral` over `(r, ∞)`. -/
theorem tsum_setLIntegral_dyadic_le_Ioi (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∑' i : ℕ,
        ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (i + 1) * r) ((2 : ℝ) ^ (i + 2) * r),
          ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume ≤
      ∫⁻ t in Set.Ioi r, ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume := by
  let S : ℕ → Set ℝ := fun i ↦ Set.Ioc ((2 : ℝ) ^ (i + 1) * r) ((2 : ℝ) ^ (i + 2) * r)
  have hm : ∀ i, MeasurableSet (S i) := fun _ ↦ measurableSet_Ioc
  have hdisj_lt : ∀ {i j : ℕ}, i < j → Disjoint (S i) (S j) := by
    intro i j hlt
    rw [Set.disjoint_left]
    intro t hti htj
    have hij' : i + 2 ≤ j + 1 := by omega
    have hpow : (2 : ℝ) ^ (i + 2) * r ≤ (2 : ℝ) ^ (j + 1) * r := by
      gcongr
      norm_num
    exact not_le_of_gt htj.1 (hti.2.trans hpow)
  have hd : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  rw [← lintegral_iUnion hm hd]
  refine lintegral_mono_set (Set.iUnion_subset fun i t ht ↦ ?_)
  have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (i + 1) := by
    gcongr
    · norm_num
    · omega
  have hlt : r < (2 : ℝ) ^ (i + 1) * r := by
    have h2r : r < 2 * r := by linarith
    have h2r' : 2 * r ≤ (2 : ℝ) ^ (i + 1) * r := by
      simpa using mul_le_mul_of_nonneg_right h1 hr.le
    exact h2r.trans_le h2r'
  exact hlt.trans ht.1

namespace IsFofanaWeight

/-- Equivalence between the extended-real `lintegral` tail bound and the conjunction of Bochner
`IntegrableOn` and the real-valued tail bound on `Set.Ioi r`. -/
theorem setLIntegral_fofanaTailIntegrand_le_iff_integrableOn {d : ℕ} {q p : ℝ≥0∞}
    {φ : ℝ → ℝ} (hφ : IsFofanaWeight d q p φ) {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∫⁻ t in Set.Ioi r, ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume ≤
        ENNReal.ofReal (C * φ r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal)) ↔
      IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, fofanaTailIntegrand d q p φ t ≤
          C * φ r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) := by
  let B : ℝ := C * φ r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (hφ.pos hr).le _)) (Real.rpow_nonneg hr.le _)
  have hmeas : AEStronglyMeasurable (fofanaTailIntegrand d q p φ) (volume.restrict (Set.Ioi r)) :=
    (hφ.aestronglyMeasurable_fofanaTailIntegrand).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi hr.le) le_rfl)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi r)] fofanaTailIntegrand d q p φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hr.trans ht
    exact mul_nonneg (Real.rpow_nonneg (hφ.pos ht0).le _) (Real.rpow_nonneg ht0.le _)
  constructor
  · intro hle
    have hfin : HasFiniteIntegral (fofanaTailIntegrand d q p φ) (volume.restrict (Set.Ioi r)) :=
      (hasFiniteIntegral_iff_ofReal hnn).2 (hle.trans_lt ENNReal.ofReal_lt_top)
    have hint : IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Ioi r) volume := ⟨hmeas, hfin⟩
    refine ⟨hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).1 hle
  · rintro ⟨hint, hle⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_le_ofReal hle

end IsFofanaWeight

/-! ### 4. Canonical Benchmark and Sharpness Weights -/

/-- Pure-power generalized Fofana weight `r ↦ r ^ (-d / α)` (with `1 / ∞ = 0`). -/
noncomputable def powerFofanaWeight (d : ℕ) (α : ℝ≥0∞) (r : ℝ) : ℝ :=
  r ^ (-(d : ℝ) * (α⁻¹).toReal)

/-- Definitional unfolding of `powerFofanaWeight`. -/
theorem powerFofanaWeight_def (d : ℕ) (α : ℝ≥0∞) :
    powerFofanaWeight d α = fun r ↦ r ^ (-(d : ℝ) * (α⁻¹).toReal) :=
  rfl

@[simp, grind =]
theorem powerFofanaWeight_apply (d : ℕ) (α : ℝ≥0∞) (r : ℝ) :
    powerFofanaWeight d α r = r ^ (-(d : ℝ) * (α⁻¹).toReal) :=
  rfl

/-- For `1 ≤ q ≤ α ≤ p`, the pure-power weight `r ↦ r ^ (-d / α)` lies in `𝒢_{q,p}`. -/
theorem powerFofanaWeight_mem_fofanaWeightSet {d : ℕ} {q α p : ℝ≥0∞}
    (hq : 1 ≤ q) (hqα : q ≤ α) (hαp : α ≤ p) :
    powerFofanaWeight d α ∈ fofanaWeightSet d q p := by
  rw [mem_fofanaWeightSet_iff, isFofanaWeight_def]
  have hα1 : 1 ≤ α := hq.trans hqα
  have hinv_p : (p⁻¹).toReal ≤ (α⁻¹).toReal := inv_toReal_le_inv_toReal hα1 hαp
  have hinv_q : (α⁻¹).toReal ≤ (q⁻¹).toReal := inv_toReal_le_inv_toReal hq hqα
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact measurable_subtype_coe.pow_const _
  · intro t ht
    exact Real.rpow_pos_of_pos ht _
  · refine ⟨1, one_pos, fun r s hr hrs ↦ ?_⟩
    have hs : 0 < s := hr.trans_le hrs
    have hexp : (d : ℝ) * (p⁻¹).toReal + -(d : ℝ) * (α⁻¹).toReal ≤ 0 := by
      have hsub : (p⁻¹).toReal - (α⁻¹).toReal ≤ 0 := sub_nonpos.mpr hinv_p
      calc (d : ℝ) * (p⁻¹).toReal + -(d : ℝ) * (α⁻¹).toReal
        _ = (d : ℝ) * ((p⁻¹).toReal - (α⁻¹).toReal) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hsub
    rw [powerFofanaWeight_apply, powerFofanaWeight_apply, one_mul,
      ← Real.rpow_add hs, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_nonpos hr hrs hexp
  · refine ⟨1, one_pos, fun r s hr hrs ↦ ?_⟩
    have hs : 0 < s := hr.trans_le hrs
    have hexp : 0 ≤ (d : ℝ) * (q⁻¹).toReal + -(d : ℝ) * (α⁻¹).toReal := by
      have hsub : 0 ≤ (q⁻¹).toReal - (α⁻¹).toReal := sub_nonneg.mpr hinv_q
      calc 0 ≤ (d : ℝ) * ((q⁻¹).toReal - (α⁻¹).toReal) :=
          mul_nonneg (Nat.cast_nonneg d) hsub
        _ = (d : ℝ) * (q⁻¹).toReal + -(d : ℝ) * (α⁻¹).toReal := by ring
    rw [powerFofanaWeight_apply, powerFofanaWeight_apply, one_mul,
      ← Real.rpow_add hr, ← Real.rpow_add hs]
    exact rpow_le_rpow_of_le_of_nonneg hr hrs hexp

/-- For `1 ≤ d`, `1 < q`, `q ≠ ⊤`, `q ≤ α`, and `α < p`, the pure-power weight
`powerFofanaWeight d α` satisfies the tail integral condition on `(r, ∞)` for every `r > 0`. -/
theorem exists_tailIntegral_powerFofanaWeight {d : ℕ} {q α p : ℝ≥0∞}
    (hd : 1 ≤ d) (hq : 1 < q) (hq_top : q ≠ ⊤) (hqα : q ≤ α) (hαp : α < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r →
      IntegrableOn (fofanaTailIntegrand d q p (powerFofanaWeight d α)) (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, fofanaTailIntegrand d q p (powerFofanaWeight d α) t ≤
          C * powerFofanaWeight d α r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) := by
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hq_top
  have hα0 : 0 < α := (zero_lt_one.trans hq).trans_le hqα
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hinv_lt : (p⁻¹).toReal < (α⁻¹).toReal := inv_toReal_lt_inv_toReal hα0 hαp
  let β : ℝ := (d : ℝ) * q.toReal * ((p⁻¹).toReal - (α⁻¹).toReal)
  have hβ_neg : β < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hd_pos hq_pos) (sub_neg.mpr hinv_lt)
  have h_lt : β - 1 < -1 := by linarith
  let C : ℝ := (-β)⁻¹
  have hC : 0 < C := inv_pos.mpr (neg_pos.mpr hβ_neg)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have h_eq : ∀ t : ℝ, 0 < t →
      fofanaTailIntegrand d q p (powerFofanaWeight d α) t = t ^ (β - 1) := by
    intro t ht
    rw [fofanaTailIntegrand_apply, powerFofanaWeight_apply, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]
    congr 1
    dsimp [β]
    ring
  have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1)) (Set.Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt h_lt hr
  have hint : IntegrableOn (fofanaTailIntegrand d q p (powerFofanaWeight d α))
      (Set.Ioi r) volume :=
    hint_pow.congr_fun (fun t ht ↦ (h_eq t (hr.trans ht)).symm) measurableSet_Ioi
  have hval : ∫ t in Set.Ioi r, fofanaTailIntegrand d q p (powerFofanaWeight d α) t =
      C * powerFofanaWeight d α r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ h_eq t (hr.trans ht)),
      integral_Ioi_rpow_of_lt h_lt hr, powerFofanaWeight_apply, ← Real.rpow_mul hr.le,
      mul_assoc, ← Real.rpow_add hr]
    have hexp : -(d : ℝ) * (α⁻¹).toReal * q.toReal + (d : ℝ) * q.toReal * (p⁻¹).toReal = β := by
      dsimp [β]
      ring
    rw [show β - 1 + 1 = β by ring, hexp]
    dsimp [C]
    field_simp [hβ_neg.ne]
  exact ⟨hint, hval.le⟩

/-- Along the diagonal `α = p`, the tail integrand of `powerFofanaWeight d p` simplifies to `t⁻¹`
on `(r, ∞)` and is therefore not integrable on `Set.Ioi r` for any `r > 0`. -/
theorem not_integrableOn_powerFofanaWeight_diag (d : ℕ) (q p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fofanaTailIntegrand d q p (powerFofanaWeight d p)) (Set.Ioi r) volume := by
  intro hint
  have h_inv : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioi r) volume := by
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := hr.trans ht
    rw [fofanaTailIntegrand_apply, powerFofanaWeight_apply, ← Real.rpow_mul ht0.le,
      ← Real.rpow_add ht0]
    congr 1
    ring
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := r) (s := -1) le_rfl h_inv

/-- For `1 ≤ q ≤ p`, `powerFofanaWeight d p ∈ 𝒢_{q,p}` yet fails the tail integrability condition
on `(r, ∞)` for every `r > 0`, showing the tail integral assumption is non-redundant. -/
theorem powerFofanaWeight_diag_mem_and_not_integrableOn {d : ℕ} {q p : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    powerFofanaWeight d p ∈ fofanaWeightSet d q p ∧
      ∀ ⦃r : ℝ⦄, 0 < r →
        ¬ IntegrableOn (fofanaTailIntegrand d q p (powerFofanaWeight d p)) (Set.Ioi r) volume :=
  ⟨powerFofanaWeight_mem_fofanaWeightSet hq hqp le_rfl,
    fun _ hr ↦ not_integrableOn_powerFofanaWeight_diag d q p hr⟩

/-- Non-power-law logarithmic Nakai–Fofana weight `r ↦ r ^ (-d / α) * (2 + |log r|)⁻¹`. -/
noncomputable def logFofanaWeight (d : ℕ) (α : ℝ≥0∞) (r : ℝ) : ℝ :=
  r ^ (-(d : ℝ) * (α⁻¹).toReal) * (2 + |Real.log r|)⁻¹

/-- Definitional unfolding of `logFofanaWeight`. -/
theorem logFofanaWeight_def (d : ℕ) (α : ℝ≥0∞) :
    logFofanaWeight d α = fun r ↦ r ^ (-(d : ℝ) * (α⁻¹).toReal) * (2 + |Real.log r|)⁻¹ :=
  rfl

@[simp, grind =]
theorem logFofanaWeight_apply (d : ℕ) (α : ℝ≥0∞) (r : ℝ) :
    logFofanaWeight d α r = r ^ (-(d : ℝ) * (α⁻¹).toReal) * (2 + |Real.log r|)⁻¹ :=
  rfl

private lemma two_add_abs_log_le_mul_rpow {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 < δ) :
    2 + |Real.log x| ≤
      (2 + |Real.log y|) * (1 + δ⁻¹) * (max (x / y) (y / x)) ^ δ := by
  let u : ℝ := max (x / y) (y / x)
  have hu1 : 1 ≤ u := by
    rcases le_total x y with hxy | hyx
    · exact le_trans ((one_le_div hx).mpr hxy) (le_max_right _ _)
    · exact le_trans ((one_le_div hy).mpr hyx) (le_max_left _ _)
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hu_pow1 : 1 ≤ u ^ δ := Real.one_le_rpow hu1 hδ.le
  have hlog_u : Real.log u ≤ δ⁻¹ * u ^ δ := by
    have hlog_pow : δ * Real.log u ≤ u ^ δ - 1 := by
      have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 δ)
      rwa [Real.log_rpow hu0] at h1
    have h2 : δ * Real.log u ≤ u ^ δ := by linarith
    calc Real.log u
      _ = δ⁻¹ * (δ * Real.log u) := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
      _ ≤ δ⁻¹ * u ^ δ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)
  have h_abs_diff : |Real.log x - Real.log y| ≤ Real.log u := by
    rcases le_total x y with hxy | hyx
    · have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hlog_le), neg_sub, ← Real.log_div hy.ne' hx.ne']
      exact Real.log_le_log (div_pos hy hx) (le_max_right _ _)
    · have hlog_le : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hlog_le), ← Real.log_div hx.ne' hy.ne']
      exact Real.log_le_log (div_pos hx hy) (le_max_left _ _)
  have hlog_x : |Real.log x| ≤ |Real.log y| + Real.log u := by
    calc |Real.log x|
      _ = |Real.log y + (Real.log x - Real.log y)| := by ring_nf
      _ ≤ |Real.log y| + |Real.log x - Real.log y| := abs_add_le _ _
      _ ≤ |Real.log y| + Real.log u := by linarith
  have hy_ge1 : 1 ≤ 2 + |Real.log y| := by linarith [abs_nonneg (Real.log y)]
  have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
  calc 2 + |Real.log x|
    _ ≤ 2 + |Real.log y| + Real.log u := by linarith
    _ ≤ (2 + |Real.log y|) * (1 + Real.log u) := by
        nlinarith [hy_ge1, hlog_u_nn]
    _ ≤ (2 + |Real.log y|) * (1 + δ⁻¹ * u ^ δ) := by gcongr
    _ ≤ (2 + |Real.log y|) * ((1 + δ⁻¹) * u ^ δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [abs_nonneg (Real.log y)])
        calc 1 + δ⁻¹ * u ^ δ
          _ ≤ u ^ δ + δ⁻¹ * u ^ δ := by linarith [hu_pow1]
          _ = (1 + δ⁻¹) * u ^ δ := by ring
    _ = (2 + |Real.log y|) * (1 + δ⁻¹) * u ^ δ := by ring

private lemma inv_two_add_abs_log_le {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 < δ) :
    (2 + |Real.log y|)⁻¹ ≤
      (1 + δ⁻¹) * (max (x / y) (y / x)) ^ δ * (2 + |Real.log x|)⁻¹ := by
  have hx_log : 0 < 2 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
  have hy_log : 0 < 2 + |Real.log y| := by linarith [abs_nonneg (Real.log y)]
  have hlog_bd := two_add_abs_log_le_mul_rpow hx hy hδ
  rw [le_mul_inv_iff₀ hx_log, inv_mul_le_iff₀ hy_log]
  linarith [hlog_bd]

/-- For `1 ≤ d`, `1 ≤ q < α < p`, the logarithmic Nakai–Fofana weight `logFofanaWeight d α`
belongs to `𝒢_{q,p}`. -/
theorem logFofanaWeight_mem_fofanaWeightSet {d : ℕ} {q α p : ℝ≥0∞}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hqα : q < α) (hαp : α < p) :
    logFofanaWeight d α ∈ fofanaWeightSet d q p := by
  rw [mem_fofanaWeightSet_iff, isFofanaWeight_def]
  have hα0 : 0 < α := (zero_lt_one.trans_le hq).trans hqα
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hinv_p : (p⁻¹).toReal < (α⁻¹).toReal := inv_toReal_lt_inv_toReal hα0 hαp
  have hinv_q : (α⁻¹).toReal < (q⁻¹).toReal := inv_toReal_lt_inv_toReal hq0 hqα
  let δ₁ : ℝ := (d : ℝ) * ((α⁻¹).toReal - (p⁻¹).toReal)
  let δ₂ : ℝ := (d : ℝ) * ((q⁻¹).toReal - (α⁻¹).toReal)
  have hδ₁ : 0 < δ₁ := mul_pos hd_pos (sub_pos.mpr hinv_p)
  have hδ₂ : 0 < δ₂ := mul_pos hd_pos (sub_pos.mpr hinv_q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (measurable_subtype_coe.pow_const _).mul ?_
    exact (measurable_const.add
      (continuous_abs.measurable.comp (Real.measurable_log.comp measurable_subtype_coe))).inv
  · intro t ht
    have hlog_pos : 0 < 2 + |Real.log t| := by linarith [abs_nonneg (Real.log t)]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (inv_pos.mpr hlog_pos)
  · refine ⟨1 + δ₁⁻¹, by positivity, fun r s hr hrs ↦ ?_⟩
    have hs : 0 < s := hr.trans_le hrs
    have hmax : max (r / s) (s / r) = s / r :=
      max_eq_right ((div_le_one hs).mpr hrs |>.trans ((one_le_div hr).mpr hrs))
    have hinv_bd := inv_two_add_abs_log_le hr hs hδ₁
    rw [hmax, Real.div_rpow hs.le hr.le] at hinv_bd
    have hs_pow : s ^ ((d : ℝ) * (p⁻¹).toReal) * s ^ (-(d : ℝ) * (α⁻¹).toReal) = s ^ (-δ₁) := by
      rw [← Real.rpow_add hs]; congr 1; dsimp [δ₁]; ring
    have hr_pow : r ^ ((d : ℝ) * (p⁻¹).toReal) * r ^ (-(d : ℝ) * (α⁻¹).toReal) = r ^ (-δ₁) := by
      rw [← Real.rpow_add hr]; congr 1; dsimp [δ₁]; ring
    rw [logFofanaWeight_apply, logFofanaWeight_apply]
    calc s ^ ((d : ℝ) * (p⁻¹).toReal) * (s ^ (-(d : ℝ) * (α⁻¹).toReal) * (2 + |Real.log s|)⁻¹)
      _ = s ^ (-δ₁) * (2 + |Real.log s|)⁻¹ := by rw [← mul_assoc, hs_pow]
      _ ≤ s ^ (-δ₁) * ((1 + δ₁⁻¹) * (s ^ δ₁ / r ^ δ₁) * (2 + |Real.log r|)⁻¹) := by gcongr
      _ = (1 + δ₁⁻¹) * (r ^ (-δ₁) * (2 + |Real.log r|)⁻¹) := by
          rw [Real.rpow_neg hs.le, Real.rpow_neg hr.le]
          have hsδ : s ^ δ₁ ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
          field_simp [hsδ]
      _ = (1 + δ₁⁻¹) *
            (r ^ ((d : ℝ) * (p⁻¹).toReal) *
              (r ^ (-(d : ℝ) * (α⁻¹).toReal) * (2 + |Real.log r|)⁻¹)) := by
          rw [← mul_assoc (r ^ ((d : ℝ) * (p⁻¹).toReal)), hr_pow]
  · refine ⟨1 + δ₂⁻¹, by positivity, fun r s hr hrs ↦ ?_⟩
    have hs : 0 < s := hr.trans_le hrs
    have hmax : max (s / r) (r / s) = s / r :=
      max_eq_left ((div_le_one hs).mpr hrs |>.trans ((one_le_div hr).mpr hrs))
    have hinv_bd := inv_two_add_abs_log_le hs hr hδ₂
    rw [hmax, Real.div_rpow hs.le hr.le] at hinv_bd
    have hr_pow : r ^ ((d : ℝ) * (q⁻¹).toReal) * r ^ (-(d : ℝ) * (α⁻¹).toReal) = r ^ δ₂ := by
      rw [← Real.rpow_add hr]; congr 1; dsimp [δ₂]; ring
    have hs_pow : s ^ ((d : ℝ) * (q⁻¹).toReal) * s ^ (-(d : ℝ) * (α⁻¹).toReal) = s ^ δ₂ := by
      rw [← Real.rpow_add hs]; congr 1; dsimp [δ₂]; ring
    rw [logFofanaWeight_apply, logFofanaWeight_apply]
    calc r ^ ((d : ℝ) * (q⁻¹).toReal) * (r ^ (-(d : ℝ) * (α⁻¹).toReal) * (2 + |Real.log r|)⁻¹)
      _ = r ^ δ₂ * (2 + |Real.log r|)⁻¹ := by rw [← mul_assoc, hr_pow]
      _ ≤ r ^ δ₂ * ((1 + δ₂⁻¹) * (s ^ δ₂ / r ^ δ₂) * (2 + |Real.log s|)⁻¹) := by gcongr
      _ = (1 + δ₂⁻¹) * (s ^ δ₂ * (2 + |Real.log s|)⁻¹) := by
          have hrδ : r ^ δ₂ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
          field_simp [hrδ]
      _ = (1 + δ₂⁻¹) *
            (s ^ ((d : ℝ) * (q⁻¹).toReal) *
              (s ^ (-(d : ℝ) * (α⁻¹).toReal) * (2 + |Real.log s|)⁻¹)) := by
          rw [← mul_assoc (s ^ ((d : ℝ) * (q⁻¹).toReal)), hs_pow]

/-- For `1 ≤ d`, `1 < q < α < p`, the logarithmic Nakai–Fofana weight `logFofanaWeight d α`
satisfies the tail integral condition on `(r, ∞)` for every `r > 0`. -/
theorem exists_tailIntegral_logFofanaWeight {d : ℕ} {q α p : ℝ≥0∞}
    (hd : 1 ≤ d) (hq : 1 < q) (hqα : q < α) (hαp : α < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r →
      IntegrableOn (fofanaTailIntegrand d q p (logFofanaWeight d α)) (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, fofanaTailIntegrand d q p (logFofanaWeight d α) t ≤
          C * logFofanaWeight d α r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) := by
  have hmem : logFofanaWeight d α ∈ fofanaWeightSet d q p :=
    logFofanaWeight_mem_fofanaWeightSet hd hq.le hqα hαp
  have hφ : IsFofanaWeight d q p (logFofanaWeight d α) :=
    (mem_fofanaWeightSet_iff d q p _).1 hmem
  have hq_top : q ≠ ⊤ := (lt_of_lt_of_le (hqα.trans hαp) le_top).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hq_top
  have hα0 : 0 < α := (zero_lt_one.trans hq).trans hqα
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hinv_lt : (p⁻¹).toReal < (α⁻¹).toReal := inv_toReal_lt_inv_toReal hα0 hαp
  let δ : ℝ := (d : ℝ) * q.toReal * ((α⁻¹).toReal - (p⁻¹).toReal)
  have hδ : 0 < δ := mul_pos (mul_pos hd_pos hq_pos) (sub_pos.mpr hinv_lt)
  let ε : ℝ := δ / (2 * q.toReal)
  have hε : 0 < ε := by positivity
  let C : ℝ := (1 + ε⁻¹) ^ q.toReal * (δ / 2)⁻¹
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  let A : ℝ := (1 + ε⁻¹) ^ q.toReal * (2 + |Real.log r|)⁻¹ ^ q.toReal * r ^ (-(δ / 2))
  have hA_nn : 0 ≤ A := by positivity
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ A * t ^ (-(δ / 2) - 1)) (Set.Ioi r) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr).const_mul A
  have hpt : ∀ t ∈ Set.Ioi r,
      fofanaTailIntegrand d q p (logFofanaWeight d α) t ≤ A * t ^ (-(δ / 2) - 1) := by
    intro t ht
    have ht0 : 0 < t := hr.trans ht
    have hmax : max (r / t) (t / r) = t / r :=
      max_eq_right ((div_le_one ht0).mpr ht.le |>.trans ((one_le_div hr).mpr ht.le))
    have h_inv_le := inv_two_add_abs_log_le hr ht0 hε
    rw [hmax] at h_inv_le
    have hr_log : 0 < 2 + |Real.log r| := by linarith [abs_nonneg (Real.log r)]
    have ht_log : 0 < 2 + |Real.log t| := by linarith [abs_nonneg (Real.log t)]
    have h_inv_q : (2 + |Real.log t|)⁻¹ ^ q.toReal ≤
        (1 + ε⁻¹) ^ q.toReal * (2 + |Real.log r|)⁻¹ ^ q.toReal *
          r ^ (-(δ / 2)) * t ^ (δ / 2) := by
      have hq_step := Real.rpow_le_rpow (inv_pos.mpr ht_log).le h_inv_le hq_pos.le
      have h_rhs : ((1 + ε⁻¹) * (t / r) ^ ε * (2 + |Real.log r|)⁻¹) ^ q.toReal =
          (1 + ε⁻¹) ^ q.toReal * (2 + |Real.log r|)⁻¹ ^ q.toReal *
            r ^ (-(δ / 2)) * t ^ (δ / 2) := by
        have hεq : ε * q.toReal = δ / 2 := by
          dsimp [ε]
          field_simp [hq_pos.ne']
        rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hr_log.le),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (div_pos ht0 hr).le _),
          Real.div_rpow ht0.le hr.le, Real.div_rpow (Real.rpow_nonneg ht0.le _)
            (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul ht0.le, ← Real.rpow_mul hr.le, hεq,
          div_eq_mul_inv, ← Real.rpow_neg hr.le]
        ring
      exact hq_step.trans_eq h_rhs
    have h_full : fofanaTailIntegrand d q p (logFofanaWeight d α) t =
        t ^ (-δ - 1) * (2 + |Real.log t|)⁻¹ ^ q.toReal := by
      rw [fofanaTailIntegrand_apply, logFofanaWeight_apply,
        Real.mul_rpow (Real.rpow_nonneg ht0.le _) (inv_nonneg.mpr ht_log.le),
        ← Real.rpow_mul ht0.le]
      have hmul : t ^ (-(d : ℝ) * (α⁻¹).toReal * q.toReal) *
            t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1) =
          t ^ (-δ - 1) := by
        rw [← Real.rpow_add ht0]
        congr 1
        dsimp [δ]
        ring
      calc t ^ (-(d : ℝ) * (α⁻¹).toReal * q.toReal) * (2 + |Real.log t|)⁻¹ ^ q.toReal *
            t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1)
        _ = (t ^ (-(d : ℝ) * (α⁻¹).toReal * q.toReal) *
              t ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal - 1)) *
              (2 + |Real.log t|)⁻¹ ^ q.toReal := by ring
        _ = t ^ (-δ - 1) * (2 + |Real.log t|)⁻¹ ^ q.toReal := by rw [hmul]
    rw [h_full]
    calc t ^ (-δ - 1) * (2 + |Real.log t|)⁻¹ ^ q.toReal
      _ ≤ t ^ (-δ - 1) * ((1 + ε⁻¹) ^ q.toReal * (2 + |Real.log r|)⁻¹ ^ q.toReal *
            r ^ (-(δ / 2)) * t ^ (δ / 2)) := by gcongr
      _ = A * (t ^ (-δ - 1) * t ^ (δ / 2)) := by dsimp [A]; ring
      _ = A * t ^ (-(δ / 2) - 1) := by
          rw [← Real.rpow_add ht0]
          congr 2
          ring
  have hmeas : AEStronglyMeasurable (fofanaTailIntegrand d q p (logFofanaWeight d α))
      (volume.restrict (Set.Ioi r)) :=
    (hφ.aestronglyMeasurable_fofanaTailIntegrand).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi hr.le) le_rfl)
  have hint : IntegrableOn (fofanaTailIntegrand d q p (logFofanaWeight d α))
      (Set.Ioi r) volume := by
    refine hint_rpow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hr.trans ht
    have hnn : 0 ≤ fofanaTailIntegrand d q p (logFofanaWeight d α) t :=
      mul_nonneg (Real.rpow_nonneg (hφ.pos ht0).le _) (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_of_nonneg hnn]
    exact hpt t ht
  refine ⟨hint, ?_⟩
  have hmono : ∫ t in Set.Ioi r, fofanaTailIntegrand d q p (logFofanaWeight d α) t ≤
      ∫ t in Set.Ioi r, A * t ^ (-(δ / 2) - 1) :=
    setIntegral_mono_on hint hint_rpow measurableSet_Ioi hpt
  have hrhs_val : ∫ t in Set.Ioi r, A * t ^ (-(δ / 2) - 1) =
      C * logFofanaWeight d α r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) := by
    have hr_log_nn : 0 ≤ (2 + |Real.log r|)⁻¹ :=
      inv_nonneg.mpr (by linarith [abs_nonneg (Real.log r)])
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr, logFofanaWeight_apply,
      Real.mul_rpow (Real.rpow_nonneg hr.le _) hr_log_nn, ← Real.rpow_mul hr.le]
    have h_exp : -(δ / 2) - 1 + 1 = -(δ / 2) := by ring
    rw [h_exp]
    have h_r_comb : r ^ (-(δ / 2)) * r ^ (-(δ / 2)) =
        r ^ (-(d : ℝ) * (α⁻¹).toReal * q.toReal) * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      dsimp [δ]
      ring
    calc A * (-r ^ (-(δ / 2)) / -(δ / 2))
      _ = (1 + ε⁻¹) ^ q.toReal * (δ / 2)⁻¹ * (2 + |Real.log r|)⁻¹ ^ q.toReal *
            (r ^ (-(δ / 2)) * r ^ (-(δ / 2))) := by
          dsimp [A]
          field_simp [hδ.ne']
      _ = C * (r ^ (-(d : ℝ) * (α⁻¹).toReal * q.toReal) * (2 + |Real.log r|)⁻¹ ^ q.toReal) *
            r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) := by
          rw [h_r_comb]
          dsimp [C]
          ring
  exact hmono.trans_eq hrhs_val

/-- The logarithmic Nakai–Fofana weight `logFofanaWeight d α` is not proportional on `(0, ∞)`
to any real power function `r ↦ r ^ s`. -/
theorem not_proportional_logFofanaWeight_rpow (d : ℕ) (α : ℝ≥0∞) (s c : ℝ) :
    ¬ (∀ r : ℝ, 0 < r → logFofanaWeight d α r = c * r ^ s) := by
  intro h
  have h1 := h 1 one_pos
  have he1 := h (Real.exp 1) (Real.exp_pos 1)
  have he2 := h (Real.exp (-1)) (Real.exp_pos (-1))
  simp only [logFofanaWeight_apply, Real.log_one, abs_zero, add_zero, Real.one_rpow,
    one_mul] at h1
  simp only [logFofanaWeight_apply, Real.log_exp, abs_one] at he1
  simp only [logFofanaWeight_apply, Real.log_exp, abs_neg, abs_one] at he2
  have hc : c = 1 / 2 := by simpa [one_div] using h1.symm
  have hexp1 : (Real.exp 1) ^ (-(d : ℝ) * (α⁻¹).toReal) =
      Real.exp (-(d : ℝ) * (α⁻¹).toReal) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have hexp2 : (Real.exp (-1)) ^ (-(d : ℝ) * (α⁻¹).toReal) =
      Real.exp ((d : ℝ) * (α⁻¹).toReal) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
    congr 1
    ring
  have hs1 : (Real.exp 1) ^ s = Real.exp s := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have hs2 : (Real.exp (-1)) ^ s = Real.exp (-s) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
    congr 1
    ring
  rw [hexp1, hs1, hc] at he1
  rw [hexp2, hs2, hc] at he2
  have hprod := congr_arg₂ (· * ·) he1 he2
  have hleft :
      Real.exp (-(d : ℝ) * (α⁻¹).toReal) * (2 + 1)⁻¹ *
          (Real.exp ((d : ℝ) * (α⁻¹).toReal) * (2 + 1)⁻¹) = 1 / 9 := by
    calc Real.exp (-(d : ℝ) * (α⁻¹).toReal) * (2 + 1)⁻¹ *
          (Real.exp ((d : ℝ) * (α⁻¹).toReal) * (2 + 1)⁻¹)
      _ = (Real.exp (-(d : ℝ) * (α⁻¹).toReal) * Real.exp ((d : ℝ) * (α⁻¹).toReal)) *
            ((2 + 1)⁻¹ * (2 + 1)⁻¹) := by ring
      _ = Real.exp 0 * (1 / 9) := by
          rw [← Real.exp_add, show -(d : ℝ) * (α⁻¹).toReal + (d : ℝ) * (α⁻¹).toReal = 0 by ring]
          norm_num
      _ = 1 / 9 := by simp
  have hright : 1 / 2 * Real.exp s * (1 / 2 * Real.exp (-s)) = 1 / 4 := by
    calc 1 / 2 * Real.exp s * (1 / 2 * Real.exp (-s))
      _ = (1 / 4) * (Real.exp s * Real.exp (-s)) := by ring
      _ = 1 / 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hleft, hright] at hprod
  norm_num at hprod

/-- The logarithmic Nakai–Fofana weight `logFofanaWeight d α` is not proportional on `(0, ∞)`
to any pure-power weight `powerFofanaWeight d β`. -/
theorem not_proportional_logFofanaWeight_powerFofanaWeight (d : ℕ) (α β : ℝ≥0∞) (c : ℝ) :
    ¬ (∀ r : ℝ, 0 < r → logFofanaWeight d α r = c * powerFofanaWeight d β r) :=
  not_proportional_logFofanaWeight_rpow d α (-(d : ℝ) * (β⁻¹).toReal) c

end Papers.arxiv_2605_21670
