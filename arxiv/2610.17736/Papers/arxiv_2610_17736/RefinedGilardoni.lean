module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "Distribution-Dependent Improvements of McDiarmid's
   Inequality via Rényi Divergence", arXiv:2610.17736 (v1), https://arxiv.org/abs/2610.17736.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17736.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Distribution-Dependent Gilardoni Inequality and Explicit Coordinate Constants

Formalizes Section 4.1 (and $\alpha = 1$ coordinate bounds in Sections 4.2 and 5) of
`arXiv:2610.17736v1`: refined Hoeffding (`eq:refined-hoeffding`), the Rényi variational bound
(`eq:renyi-variational-test`), Proposition 2 (`prop:refined-pinsker`, `eq:refined-expectation`),
Corollary 1 (`cor:refined-gilardoni`, `eq:refined-gilardoni`), Gilardoni's inequality
(`eq:gilardoni`), and explicit coordinate transport bounds (`eq:explicit-coordinate-constant`,
lines 405–415, 521, 585).

## Main declarations

* `cgf_sub_integral_le_logMeanWeight`: refined Hoeffding log-MGF inequality
  (`eq:refined-hoeffding`).
* `renyiDiv_div_ge_variational_test`: Rényi variational lower bound (`eq:renyi-variational-test`).
* `sq_integral_sub_le_logMeanWeight_renyiDiv`: **Proposition 2** (`prop:refined-pinsker`).
* `probTvDist_sq_le_gilardoniWeight_renyiDiv`: **Corollary 1** (`cor:refined-gilardoni`).
* `gilardoniWeight_lt_half_of_ne`: strict improvement $\Gamma_\alpha(\nu, \mu) < 1 / 2$ when
  $\nu \neq \mu$.
* `ofReal_two_mul_alpha_mul_probTvDist_sq_le_renyiDiv`: Gilardoni's inequality (`eq:gilardoni`).
* `coordTransportConst_le_explicit`, `coordTransportConst_one_le_logMeanWeight`,
  `totalTransportConst_le_explicit`: explicit coordinate and product transport upper bounds.

## Source correspondence

* `main.tex` (`arXiv:2610.17736v1`):
  - `eq:refined-hoeffding`: `cgf_sub_integral_le_logMeanWeight`.
  - `eq:renyi-variational-test`: `renyiDiv_div_ge_variational_test`.
  - `prop:refined-pinsker` (`eq:refined-expectation`): `sq_integral_sub_le_logMeanWeight_renyiDiv`.
  - `cor:refined-gilardoni` (`eq:refined-gilardoni`):
    `probTvDist_sq_le_gilardoniWeight_renyiDiv`, `gilardoniWeight_lt_half_of_ne`.
  - `eq:gilardoni`: `ofReal_two_mul_alpha_mul_probTvDist_sq_le_renyiDiv`.
  - `eq:explicit-coordinate-constant`: `coordTransportConst_le_explicit`,
    `totalTransportConst_le_explicit`.
  - Lines 521, 585: `coordTransportConst_le_span_sq_div_four_alpha`,
    `coordTransportConst_one_le_logMeanWeight`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_17736

private lemma abs_mul_sub_le_of_mem_Icc {X : Type*} {g : X → ℝ} {a b : ℝ}
    (hab : ∀ x, g x ∈ Icc a b) (s c : ℝ) (x : X) :
    |s * (g x - c)| ≤ |s| * (max |a| |b| + |c|) := by
  have hgx : |g x| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [(hab x).1, le_max_left |a| |b|, neg_abs_le a],
     by linarith [(hab x).2, le_max_right |a| |b|, le_abs_self b]⟩
  rw [abs_mul]; gcongr; exact (abs_sub _ _).trans (by gcongr)

private lemma sq_le_mul_of_forall_linear_sub_quad_le {Δ B C : ℝ} (hB : 0 ≤ B)
    (h : ∀ l : ℝ, l * Δ - l ^ 2 / 4 * B ≤ C) : Δ ^ 2 ≤ B * C := by
  rcases hB.eq_or_lt with rfl | hBpos
  · have hC : 0 ≤ C := by simpa using h 0
    have hΔ : Δ = 0 := by
      by_contra hne; have hspec := h ((C + 1) / Δ)
      rw [mul_zero, sub_zero, div_mul_cancel₀ _ hne] at hspec; linarith
    simp [hΔ]
  · have hspec := h (2 * Δ / B)
    rw [show 2 * Δ / B * Δ - (2 * Δ / B) ^ 2 / 4 * B = Δ ^ 2 / B by field_simp [hBpos.ne']; ring,
      div_le_iff₀ hBpos] at hspec; linarith

private lemma bernoulliCenteredCgf_le_logMeanWeight {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    bernoulliCenteredCgf r s ≤ s ^ 2 / 4 * logMeanWeight r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [bernoulliCenteredCgf_apply]
  rcases hr.2.eq_or_lt with rfl | hr1
  · simp [bernoulliCenteredCgf_apply, Real.log_exp]
  rw [logMeanWeight_eq_four_mul_kearnsSaulConst hr]
  linarith [bernoulliCenteredCgf_le_kearnsSaul ⟨hr0, hr1⟩ s]

section Space

variable {X : Type*} [MeasurableSpace X]

private lemma le_of_mem_Icc_of_prob (η : Measure X) [IsProbabilityMeasure η] {g : X → ℝ}
    {a b : ℝ} (hab : ∀ x, g x ∈ Icc a b) : a ≤ b := by
  by_cases hne : Nonempty X
  · obtain ⟨x⟩ := hne; exact (hab x).1.trans (hab x).2
  · have hη0 : η univ = 0 := by simp [univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]
    simp at hη0

private lemma integral_mem_Icc_of_mem_Icc (η : Measure X) [IsProbabilityMeasure η] {g : X → ℝ}
    (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Icc a b) : ∫ x, g x ∂η ∈ Icc a b := by
  have hg_int : Integrable g η := integrable_of_mem_Icc hg hab
  exact ⟨(by simp [probReal_univ] : a = ∫ _, a ∂η).trans_le
      (integral_mono (integrable_const a) hg_int fun x ↦ (hab x).1),
    (integral_mono hg_int (integrable_const b) fun x ↦ (hab x).2).trans_eq
      (by simp [probReal_univ])⟩

private lemma integrable_exp_sub_of_mem_Icc (η : Measure X) [IsFiniteMeasure η] {g : X → ℝ}
    (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Icc a b) (s c : ℝ) :
    Integrable (fun x ↦ Real.exp (s * (g x - c))) η := by
  refine Integrable.of_bound (((hg.sub_const c).const_mul s).exp).aestronglyMeasurable
    (Real.exp (|s| * (max |a| |b| + |c|))) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_mul_sub_le_of_mem_Icc hab s c x))

private lemma integral_exp_sub_pos (η : Measure X) [IsProbabilityMeasure η] {g : X → ℝ}
    (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Icc a b) (s c : ℝ) :
    0 < ∫ x, Real.exp (s * (g x - c)) ∂η := by
  let M : ℝ := |s| * (max |a| |b| + |c|)
  exact (Real.exp_pos (-M)).trans_le <|
    (by simp [probReal_univ] : Real.exp (-M) = ∫ _, Real.exp (-M) ∂η).trans_le <|
      integral_mono (integrable_const _) (integrable_exp_sub_of_mem_Icc η hg hab s c) fun x ↦
        Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_mul_sub_le_of_mem_Icc hab s c x))

/-! ### 1. Refined Hoeffding (`eq:refined-hoeffding`) and Rényi variational bound -/

/-- **Refined Hoeffding / Kearns–Saul CGF bound (`eq:refined-hoeffding`)** for `[0, 1]`-valued `g`.
-/
theorem cgf_sub_integral_le_logMeanWeight (η : Measure X) [IsProbabilityMeasure η] {g : X → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    Real.log (∫ x, Real.exp (s * (g x - ∫ y, g y ∂η)) ∂η) ≤
      s ^ 2 / 4 * logMeanWeight (∫ x, g x ∂η) := by
  set r : ℝ := ∫ y, g y ∂η
  have hr : r ∈ Icc (0 : ℝ) 1 := integral_mem_Icc_of_mem_Icc η hg hg01
  have hg_int : Integrable g η := integrable_of_mem_Icc hg hg01
  have hpt (x : X) :
      Real.exp (s * (g x - r)) ≤ (1 - g x) * Real.exp (-s * r) + g x * Real.exp (s * (1 - r)) := by
    have hconv := convexOn_exp.2 (mem_univ (-s * r)) (mem_univ (s * (1 - r)))
      (sub_nonneg.mpr (hg01 x).2) (hg01 x).1 (sub_add_cancel 1 (g x))
    simp only [smul_eq_mul] at hconv
    rwa [show (1 - g x) * (-s * r) + g x * (s * (1 - r)) = s * (g x - r) by ring] at hconv
  have hint1 : Integrable (fun x ↦ (1 - g x) * Real.exp (-s * r)) η :=
    (show Integrable (fun x ↦ 1 - g x) η from (integrable_const (1 : ℝ)).sub hg_int).mul_const _
  have hint2 : Integrable (fun x ↦ g x * Real.exp (s * (1 - r))) η := hg_int.mul_const _
  have hint_le : ∫ x, Real.exp (s * (g x - r)) ∂η ≤
      (1 - r) * Real.exp (-s * r) + r * Real.exp (s * (1 - r)) := by
    refine (integral_mono (integrable_exp_sub_of_mem_Icc η hg hg01 s r)
      (show Integrable (fun x ↦ (1 - g x) * Real.exp (-s * r) + g x * Real.exp (s * (1 - r))) η
        from hint1.add hint2) hpt).trans_eq ?_
    rw [integral_add hint1 hint2, integral_mul_const, integral_mul_const,
      integral_sub (integrable_const (1 : ℝ)) hg_int, integral_const, probReal_univ, one_smul]
  have hinner : 0 < 1 - r + r * Real.exp s := by
    rcases hr.1.eq_or_lt with hr0 | hr0
    · rw [← hr0]; simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) (mul_pos hr0 (Real.exp_pos s))
  have hbern : (1 - r) * Real.exp (-s * r) + r * Real.exp (s * (1 - r)) =
      Real.exp (bernoulliCenteredCgf r s) := by
    rw [bernoulliCenteredCgf_apply, Real.exp_add, Real.exp_log hinner,
      show Real.exp (-r * s) * (1 - r + r * Real.exp s) =
        (1 - r) * Real.exp (-r * s) + r * (Real.exp (-r * s) * Real.exp s) by ring,
      ← Real.exp_add, show -r * s = -s * r by ring, show -s * r + s = s * (1 - r) by ring]
  refine le_trans ?_ (bernoulliCenteredCgf_le_logMeanWeight hr s)
  rw [← Real.log_exp (bernoulliCenteredCgf r s)]
  exact Real.log_le_log (integral_exp_sub_pos η hg hg01 s r) (hint_le.trans_eq hbern)

private lemma log_integral_exp_mul_le_logMeanWeight (η : Measure X) [IsProbabilityMeasure η]
    {g : X → ℝ} (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    Real.log (∫ x, Real.exp (s * g x) ∂η) ≤
      s * ∫ x, g x ∂η + s ^ 2 / 4 * logMeanWeight (∫ x, g x ∂η) := by
  set r : ℝ := ∫ y, g y ∂η
  have hsplit : ∫ x, Real.exp (s * g x) ∂η =
      Real.exp (s * r) * ∫ x, Real.exp (s * (g x - r)) ∂η := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, Real.log_mul (Real.exp_pos _).ne' (integral_exp_sub_pos η hg hg01 s r).ne',
    Real.log_exp]
  linarith [cgf_sub_integral_le_logMeanWeight η hg hg01 s]

private lemma toReal_renyiDiv_ofReal_eq_of_ne_top {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hfin : renyiDiv (ENNReal.ofReal α) ν μ ≠ ∞) :
    0 < (hellingerIntegral α ν μ).toReal ∧ (renyiDiv (ENNReal.ofReal α) ν μ).toReal =
      (α - 1)⁻¹ * Real.log (hellingerIntegral α ν μ).toReal := by
  set H : ℝ≥0∞ := hellingerIntegral α ν μ
  have hH1 : H ≤ 1 := hellingerIntegral_le_one hα.2.le
  have hH_top : H ≠ ∞ := (hH1.trans_lt ENNReal.one_lt_top).ne
  have hH0 : H ≠ 0 := fun h0 ↦ hfin ((renyiDiv_eq_top_iff_mutuallySingular
    (ENNReal.ofReal_lt_one.mpr hα.2)).mpr ((hellingerIntegral_eq_zero_iff hα.1.le hα.2.le).mp h0))
  have hH_pos : 0 < H.toReal := ENNReal.toReal_pos hH0 hH_top
  have hH_le : H.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hH1
  have hlog : ENNReal.log H = (Real.log H.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hH_top]
    exact ENNReal.log_ofReal_of_pos hH_pos
  have hnn : 0 ≤ (α - 1)⁻¹ * Real.log H.toReal := mul_nonneg_of_nonpos_of_nonpos
    (inv_nonpos.mpr (sub_nonpos.mpr hα.2.le)) (Real.log_nonpos hH_pos.le hH_le)
  have hcoe : (((α - 1)⁻¹ * Real.log H.toReal : ℝ) : EReal) =
      (ENNReal.ofReal ((α - 1)⁻¹ * Real.log H.toReal) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn]
  refine ⟨hH_pos, ?_⟩
  rw [renyiDiv_ofReal hα.1 hα.2.ne ν μ, show hellingerIntegral α ν μ = H from rfl,
    hlog, ← EReal.coe_mul, hcoe, EReal.toENNReal_coe, ENNReal.toReal_ofReal hnn]

private lemma renyiDiv_div_ge_variational_test_of_ne_top {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hfin : renyiDiv (ENNReal.ofReal α) ν μ ≠ ∞)
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Icc a b) (l : ℝ) :
    1 / (α - 1) * Real.log (∫ x, Real.exp ((α - 1) * l * g x) ∂ν) -
        1 / α * Real.log (∫ x, Real.exp (α * l * g x) ∂μ) ≤
      (renyiDiv (ENNReal.ofReal α) ν μ).toReal / α := by
  obtain ⟨hH_pos, hrenyi_eq⟩ := toReal_renyiDiv_ofReal_eq_of_ne_top hα hfin
  set ρ : Measure X := ν + μ
  have hν_ac : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right μ
  have hμ_ac : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' ν
  let eν : X → ℝ := fun x ↦ Real.exp ((α - 1) * l * g x)
  let eμ : X → ℝ := fun x ↦ Real.exp (α * l * g x)
  let u : X → ℝ≥0∞ := fun x ↦ ν.rnDeriv ρ x * ENNReal.ofReal (eν x)
  let v : X → ℝ≥0∞ := fun x ↦ μ.rnDeriv ρ x * ENNReal.ofReal (eμ x)
  have heν_int : Integrable eν ν := by
    simpa [eν] using integrable_exp_sub_of_mem_Icc ν hg hab ((α - 1) * l) 0
  have heμ_int : Integrable eμ μ := by
    simpa [eμ] using integrable_exp_sub_of_mem_Icc μ hg hab (α * l) 0
  have hIν : 0 < ∫ x, eν x ∂ν := by simpa [eν] using integral_exp_sub_pos ν hg hab ((α - 1) * l) 0
  have hIμ : 0 < ∫ x, eμ x ∂μ := by simpa [eμ] using integral_exp_sub_pos μ hg hab (α * l) 0
  have heν_m : Measurable (fun x ↦ ENNReal.ofReal (eν x)) :=
    ((hg.const_mul ((α - 1) * l)).exp).ennreal_ofReal
  have heμ_m : Measurable (fun x ↦ ENNReal.ofReal (eμ x)) :=
    ((hg.const_mul (α * l)).exp).ennreal_ofReal
  have hu_m : AEMeasurable u ρ := ((Measure.measurable_rnDeriv ν ρ).mul heν_m).aemeasurable
  have hv_m : AEMeasurable v ρ := ((Measure.measurable_rnDeriv μ ρ).mul heμ_m).aemeasurable
  have hpt (x : X) : ν.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α) = u x ^ α * v x ^ (1 - α) := by
    have hexp1 : ENNReal.ofReal (eν x) ^ α * ENNReal.ofReal (eμ x) ^ (1 - α) = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      simp [show (α - 1) * l * g x * α + α * l * g x * (1 - α) = 0 by ring]
    dsimp [u, v]; rw [ENNReal.mul_rpow_of_nonneg _ _ hα.1.le,
      ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.mpr hα.2).le, ← mul_one (_ * _), ← hexp1]; ring
  have hlu : ∫⁻ x, u x ∂ρ = ENNReal.ofReal (∫ x, eν x ∂ν) := by
    rw [lintegral_rnDeriv_mul hν_ac heν_m.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal heν_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hlv : ∫⁻ x, v x ∂ρ = ENNReal.ofReal (∫ x, eμ x ∂μ) := by
    rw [lintegral_rnDeriv_mul hμ_ac heμ_m.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal heμ_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hholder : hellingerIntegral α ν μ ≤
      ENNReal.ofReal ((∫ x, eν x ∂ν) ^ α * (∫ x, eμ x ∂μ) ^ (1 - α)) := by
    rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hμ_ac hα.1 hα.2, lintegral_congr hpt]
    refine (ENNReal.lintegral_mul_norm_pow_le hu_m hv_m hα.1.le (sub_pos.mpr hα.2).le
      (add_sub_cancel α 1)).trans_eq ?_
    rw [hlu, hlv, ENNReal.ofReal_rpow_of_pos hIν, ENNReal.ofReal_rpow_of_pos hIμ,
      ENNReal.ofReal_mul (Real.rpow_nonneg hIν.le _)]
  have hreal : (hellingerIntegral α ν μ).toReal ≤
      (∫ x, eν x ∂ν) ^ α * (∫ x, eμ x ∂μ) ^ (1 - α) := by
    simpa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hIν.le _)
      (Real.rpow_nonneg hIμ.le _))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hholder
  have hlog : Real.log (hellingerIntegral α ν μ).toReal ≤
      α * Real.log (∫ x, eν x ∂ν) + (1 - α) * Real.log (∫ x, eμ x ∂μ) :=
    (Real.log_le_log hH_pos hreal).trans_eq <| by
      rw [Real.log_mul (Real.rpow_pos_of_pos hIν _).ne' (Real.rpow_pos_of_pos hIμ _).ne',
        Real.log_rpow hIν, Real.log_rpow hIμ]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.2.ne
  have hdiv := div_le_div_of_nonneg_right (neg_le_neg hlog) (mul_pos hα.1 h1α).le
  rwa [show -(α * Real.log (∫ x, eν x ∂ν) + (1 - α) * Real.log (∫ x, eμ x ∂μ)) / (α * (1 - α)) =
      1 / (α - 1) * Real.log (∫ x, eν x ∂ν) - 1 / α * Real.log (∫ x, eμ x ∂μ) by
        field_simp [hα.1.ne', h1α.ne', hα1]; ring,
    show -Real.log (hellingerIntegral α ν μ).toReal / (α * (1 - α)) =
      (renyiDiv (ENNReal.ofReal α) ν μ).toReal / α by
        rw [hrenyi_eq]; field_simp [hα.1.ne', h1α.ne', hα1]; ring] at hdiv

/-- **Variational lower bound for Rényi divergence (`eq:renyi-variational-test`)**. -/
theorem renyiDiv_div_ge_variational_test {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Icc a b) (l : ℝ) :
    1 / (α - 1) * Real.log (∫ x, Real.exp ((α - 1) * l * g x) ∂ν) -
        1 / α * Real.log (∫ x, Real.exp (α * l * g x) ∂μ) ≤
      (renyiDiv (ENNReal.ofReal α) ν μ).toReal / α :=
  renyiDiv_div_ge_variational_test_of_ne_top hα (renyiDiv_ofReal_ne_top_of_ac hνμ hα.2) hg hab l

/-! ### 2. Proposition 2: distribution-dependent expectation bound (`prop:refined-pinsker`) -/

private lemma renyiDiv_div_ge_linear_sub_quad_of_ne_top {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hfin : renyiDiv (ENNReal.ofReal α) ν μ ≠ ∞)
    {g : X → ℝ} (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    l * (∫ x, g x ∂ν - ∫ x, g x ∂μ) -
        l ^ 2 / 4 * (α * logMeanWeight (∫ x, g x ∂μ) + (1 - α) * logMeanWeight (∫ x, g x ∂ν)) ≤
      (renyiDiv (ENNReal.ofReal α) ν μ).toReal / α := by
  have hvar := renyiDiv_div_ge_variational_test_of_ne_top hα hfin hg hg01 l
  have hν_b := log_integral_exp_mul_le_logMeanWeight ν hg hg01 ((α - 1) * l)
  have hμ_b := log_integral_exp_mul_le_logMeanWeight μ hg hg01 (α * l)
  have hα1 : α - 1 < 0 := sub_lt_zero.mpr hα.2
  have ht1 : l * ∫ x, g x ∂ν - (1 - α) * (l ^ 2 / 4) * logMeanWeight (∫ x, g x ∂ν) ≤
      1 / (α - 1) * Real.log (∫ x, Real.exp ((α - 1) * l * g x) ∂ν) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_left hν_b (one_div_neg.mpr hα1).le)
    field_simp [hα1.ne]; ring
  have ht2 : -(l * ∫ x, g x ∂μ + α * (l ^ 2 / 4) * logMeanWeight (∫ x, g x ∂μ)) ≤
      -(1 / α * Real.log (∫ x, Real.exp (α * l * g x) ∂μ)) := by
    refine le_trans (le_of_eq ?_)
      (neg_le_neg (mul_le_mul_of_nonneg_left hμ_b (one_div_pos.mpr hα.1).le))
    field_simp [hα.1.ne']
  linarith

private lemma sq_integral_sub_le_logMeanWeight_renyiDiv_of_ne_top {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hfin : renyiDiv (ENNReal.ofReal α) ν μ ≠ ∞)
    {g : X → ℝ} (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (∫ x, g x ∂ν - ∫ x, g x ∂μ) ^ 2 ≤
      (α * logMeanWeight (∫ x, g x ∂μ) + (1 - α) * logMeanWeight (∫ x, g x ∂ν)) *
        ((renyiDiv (ENNReal.ofReal α) ν μ).toReal / α) :=
  sq_le_mul_of_forall_linear_sub_quad_le
    (add_nonneg (mul_nonneg hα.1.le (logMeanWeight_nonneg _))
      (mul_nonneg (sub_pos.mpr hα.2).le (logMeanWeight_nonneg _)))
    (renyiDiv_div_ge_linear_sub_quad_of_ne_top hα hfin hg hg01)

/-- **Proposition 2 (`prop:refined-pinsker`, `eq:refined-expectation`)**: for `0 < α < 1`,
probability measures `ν ≪ μ`, and measurable `g : X → ℝ` taking values in `[0, 1]`,
`(∫ g ∂ν - ∫ g ∂μ) ^ 2 ≤ (α * ψ(∫ g ∂μ) + (1 - α) * ψ(∫ g ∂ν)) * (D_α(ν ‖ μ) / α)`. -/
theorem sq_integral_sub_le_logMeanWeight_renyiDiv {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {g : X → ℝ} (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (∫ x, g x ∂ν - ∫ x, g x ∂μ) ^ 2 ≤
      (α * logMeanWeight (∫ x, g x ∂μ) + (1 - α) * logMeanWeight (∫ x, g x ∂ν)) *
        ((renyiDiv (ENNReal.ofReal α) ν μ).toReal / α) := by
  set B : ℝ := α * logMeanWeight (∫ x, g x ∂μ) + (1 - α) * logMeanWeight (∫ x, g x ∂ν)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hα.1.le (logMeanWeight_nonneg _))
    (mul_nonneg (sub_pos.mpr hα.2).le (logMeanWeight_nonneg _))
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hmul0 : α * logMeanWeight (∫ x, g x ∂μ) = 0 := by
      linarith [hB0.symm, mul_nonneg hα.1.le (logMeanWeight_nonneg (∫ x, g x ∂μ)),
        mul_nonneg (sub_pos.mpr hα.2).le (logMeanWeight_nonneg (∫ x, g x ∂ν))]
    have hψμ := (mul_eq_zero.mp hmul0).resolve_left hα.1.ne'
    have hg_int_μ : Integrable g μ := integrable_of_mem_Icc hg hg01
    have heq : ∫ x, g x ∂ν = ∫ x, g x ∂μ := by
      rcases (logMeanWeight_eq_zero_iff_of_mem_Icc
          (integral_mem_Icc_of_mem_Icc μ hg hg01)).mp hψμ with h0 | h1
      · have hae_ν :=
          hνμ.ae_eq ((integral_eq_zero_iff_of_nonneg (fun x ↦ (hg01 x).1) hg_int_μ).mp h0)
        rw [integral_congr_ae hae_ν, h0, Pi.zero_def, integral_const, smul_zero]
      · have hsub0 : ∫ x, (1 - g x) ∂μ = 0 := by
          rw [integral_sub (integrable_const 1) hg_int_μ, integral_const, probReal_univ, one_smul,
            h1, sub_self]
        have hae_ν := hνμ.ae_eq ((integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hg01 x).2)
          ((integrable_const 1).sub hg_int_μ)).mp hsub0)
        rw [integral_congr_ae (hae_ν.mono fun _ hx ↦ show _ = (1 : ℝ) by dsimp at hx; linarith),
          h1, integral_const, probReal_univ, one_smul]
    rw [heq, sub_self, ← hB0]; simp
  · exact sq_le_mul_of_forall_linear_sub_quad_le hBpos.le
      (renyiDiv_div_ge_linear_sub_quad_of_ne_top hα (renyiDiv_ofReal_ne_top_of_ac hνμ hα.2) hg hg01)

/-! ### 3. Corollary 1 (`cor:refined-gilardoni`) and Gilardoni's inequality (`eq:gilardoni`) -/

private lemma probTvDist_eq_zero_iff {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] : probTvDist ν μ = 0 ↔ ν = μ := by
  refine ⟨fun h0 ↦ Measure.ext fun B hB ↦ ?_, fun h ↦ by simp [h]⟩
  have habs := abs_measureReal_sub_le_probTvDist ν μ hB
  rw [h0, abs_nonpos_iff, sub_eq_zero] at habs
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν B), ← ENNReal.ofReal_toReal (measure_ne_top μ B),
    ← measureReal_def, ← measureReal_def, habs]

/-- **Total-variation attainment on `gilardoniSet ν μ`** for probability measures `ν ≪ μ`. -/
theorem probTvDist_eq_measureReal_gilardoniSet_sub {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    probTvDist ν μ = ν.real (gilardoniSet ν μ) - μ.real (gilardoniSet ν μ) := by
  set A : Set X := gilardoniSet ν μ
  have hA : MeasurableSet A := measurableSet_gilardoniSet ν μ
  have hmemA (x : X) : x ∈ A ↔ (1 : ℝ≥0∞) ≤ ν.rnDeriv μ x := by simp [A, gilardoniSet_def]
  have hdom (B : Set X) (hB : MeasurableSet B) : ν.real B - μ.real B ≤ ν.real A - μ.real A := by
    have hBA : ν (B \ A) ≤ μ (B \ A) := by
      rw [← Measure.setLIntegral_rnDeriv' hνμ (hB.diff hA)]
      exact (setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun x (hx : x ∈ B \ A) ↦
        (le_of_not_ge fun hge ↦ hx.2 ((hmemA x).mpr hge) : _ ≤ (1 : ℝ≥0∞)))).trans_eq (by simp)
    have hAB : μ (A \ B) ≤ ν (A \ B) := by
      rw [← Measure.setLIntegral_rnDeriv' hνμ (hA.diff hB)]
      exact (by simp : μ (A \ B) = ∫⁻ _ in A \ B, (1 : ℝ≥0∞) ∂μ).trans_le
        (setLIntegral_mono_ae (Measure.measurable_rnDeriv ν μ).aemeasurable
          (ae_of_all _ fun x (hx : x ∈ A \ B) ↦ (hmemA x).mp hx.1))
    have hspB (η : Measure X) : η B = η (B ∩ A) + η (B \ A) := by
      rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.diff hA),
        inter_union_sdiff]
    have hspA (η : Measure X) : η A = η (B ∩ A) + η (A \ B) := by
      rw [inter_comm, ← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hA.diff hB), inter_union_sdiff]
    have henn : ν B + μ A ≤ ν A + μ B := by
      rw [hspB ν, hspA μ, hspA ν, hspB μ]
      calc ν (B ∩ A) + ν (B \ A) + (μ (B ∩ A) + μ (A \ B))
          ≤ ν (B ∩ A) + μ (B \ A) + (μ (B ∩ A) + ν (A \ B)) := by gcongr
        _ = ν (B ∩ A) + ν (A \ B) + (μ (B ∩ A) + μ (B \ A)) := by ac_rfl
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, measure_ne_top μ B⟩) henn
    rw [ENNReal.toReal_add (measure_ne_top ν B) (measure_ne_top μ A),
      ENNReal.toReal_add (measure_ne_top ν A) (measure_ne_top μ B),
      ← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def] at hreal
    linarith
  have hnn : 0 ≤ ν.real A - μ.real A := by simpa using hdom ∅ MeasurableSet.empty
  have hge : ν.real A - μ.real A ≤ probTvDist ν μ := by
    rw [show ν.real A - μ.real A = |μ.real A - ν.real A| by rw [abs_sub_comm, abs_of_nonneg hnn],
      probTvDist_comm ν μ]
    exact abs_measureReal_sub_le_probTvDist μ ν hA
  refine le_antisymm ?_ hge
  rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]; refine abs_sub_le_iff.mpr ⟨hdom B hB, ?_⟩
    have hc := hdom Bᶜ hB.compl
    rw [measureReal_compl hB, measureReal_compl hB, probReal_univ, probReal_univ] at hc; linarith
  · simp [hB, hnn]

/-- **Corollary 1 (`cor:refined-gilardoni`, `eq:refined-gilardoni`)**. -/
theorem probTvDist_sq_le_gilardoniWeight_renyiDiv {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) : probTvDist ν μ ^ 2 ≤
      gilardoniWeight α ν μ * ((renyiDiv (ENNReal.ofReal α) ν μ).toReal / α) := by
  let A : Set X := gilardoniSet ν μ
  have hA : MeasurableSet A := measurableSet_gilardoniSet ν μ
  let g : X → ℝ := A.indicator 1
  have hg : Measurable g := measurable_const.indicator hA
  have hg01 (x : X) : g x ∈ Icc (0 : ℝ) 1 := by dsimp [g]; by_cases hx : x ∈ A <;> simp [hx]
  have hprop := sq_integral_sub_le_logMeanWeight_renyiDiv hνμ hα hg hg01
  rwa [show ∫ x, g x ∂ν = ν.real A from integral_indicator_one hA,
    show ∫ x, g x ∂μ = μ.real A from integral_indicator_one hA,
    ← probTvDist_eq_measureReal_gilardoniSet_sub hνμ, ← gilardoniWeight_def α ν μ] at hprop

/-- **Strict improvement `gilardoniWeight α ν μ < 1 / 2`** for `ν ≪ μ`, `ν ≠ μ` (line 403). -/
theorem gilardoniWeight_lt_half_of_ne {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) (hne : ν ≠ μ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : gilardoniWeight α ν μ < 1 / 2 := by
  by_contra hnot
  have hge : 1 / 2 ≤ gilardoniWeight α ν μ := not_lt.mp hnot
  have hμ_half : μ.real (gilardoniSet ν μ) = 1 / 2 := by
    by_contra hμ_ne
    linarith [gilardoniWeight_def α ν μ ▸ hge,
      mul_lt_mul_of_pos_left (logMeanWeight_lt_half_of_ne hμ_ne) hα.1,
      mul_le_mul_of_nonneg_left (logMeanWeight_le_half (ν.real (gilardoniSet ν μ)))
        (sub_pos.mpr hα.2).le]
  have hν_half : ν.real (gilardoniSet ν μ) = 1 / 2 := by
    by_contra hν_ne
    linarith [gilardoniWeight_def α ν μ ▸ hge,
      mul_le_mul_of_nonneg_left (logMeanWeight_le_half (μ.real (gilardoniSet ν μ))) hα.1.le,
      mul_lt_mul_of_pos_left (logMeanWeight_lt_half_of_ne hν_ne) (sub_pos.mpr hα.2)]
  exact hne (probTvDist_eq_zero_iff.mp <| by
    rw [probTvDist_eq_measureReal_gilardoniSet_sub hνμ, hν_half, hμ_half, sub_self])

/-- **Strict classical Gilardoni inequality** when `ν ≪ μ` and `ν ≠ μ`. -/
theorem two_mul_alpha_mul_probTvDist_sq_lt_renyiDiv_of_ne {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) (hne : ν ≠ μ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    2 * α * probTvDist ν μ ^ 2 < (renyiDiv (ENNReal.ofReal α) ν μ).toReal := by
  have hpos : 0 < (renyiDiv (ENNReal.ofReal α) ν μ).toReal :=
    ENNReal.toReal_pos (renyiDiv_ofReal_pos_of_ne hne hα.1).ne'
      (renyiDiv_ofReal_ne_top_of_ac hνμ hα.2)
  have hstrict := (probTvDist_sq_le_gilardoniWeight_renyiDiv hνμ hα).trans_lt
    (mul_lt_mul_of_pos_right (gilardoniWeight_lt_half_of_ne hνμ hne hα) (div_pos hpos hα.1))
  refine (mul_lt_mul_of_pos_left hstrict (mul_pos two_pos hα.1)).trans_eq ?_
  field_simp [hα.1.ne']

/-- **Classical Gilardoni inequality (`eq:gilardoni`, absolutely continuous `.toReal` form)**. -/
theorem two_mul_alpha_mul_probTvDist_sq_le_renyiDiv {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    2 * α * probTvDist ν μ ^ 2 ≤ (renyiDiv (ENNReal.ofReal α) ν μ).toReal := by
  by_cases hne : ν = μ
  · subst hne; simp
  · exact (two_mul_alpha_mul_probTvDist_sq_lt_renyiDiv_of_ne hνμ hne hα).le

/-- **Classical Gilardoni inequality (`eq:gilardoni`, finite-divergence `.toReal` form)**. -/
theorem two_mul_alpha_mul_probTvDist_sq_le_renyiDiv_of_ne_top {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hfin : renyiDiv (ENNReal.ofReal α) ν μ ≠ ∞) :
    2 * α * probTvDist ν μ ^ 2 ≤ (renyiDiv (ENNReal.ofReal α) ν μ).toReal := by
  set D : ℝ := (renyiDiv (ENNReal.ofReal α) ν μ).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have htv : probTvDist ν μ ≤ √(D / (2 * α)) := by
    rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      let g : X → ℝ := B.indicator 1
      have hg : Measurable g := measurable_const.indicator hB
      have hg01 (x : X) : g x ∈ Icc (0 : ℝ) 1 := by dsimp [g]; by_cases hx : x ∈ B <;> simp [hx]
      have hprop := sq_integral_sub_le_logMeanWeight_renyiDiv_of_ne_top hα hfin hg hg01
      rw [show ∫ x, g x ∂ν = ν.real B from integral_indicator_one hB,
        show ∫ x, g x ∂μ = μ.real B from integral_indicator_one hB] at hprop
      have hw : α * logMeanWeight (μ.real B) + (1 - α) * logMeanWeight (ν.real B) ≤ 1 / 2 := by
        linarith [mul_le_mul_of_nonneg_left (logMeanWeight_le_half (μ.real B)) hα.1.le,
          mul_le_mul_of_nonneg_left (logMeanWeight_le_half (ν.real B)) (sub_pos.mpr hα.2).le]
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hprop.trans
        ((mul_le_mul_of_nonneg_right hw (div_nonneg hD hα.1.le)).trans_eq (by ring)))
    · simp [hB]
  have hsq : probTvDist ν μ ^ 2 ≤ D / (2 * α) := by
    simpa [Real.sq_sqrt (div_nonneg hD (mul_pos two_pos hα.1).le)] using
      pow_le_pow_left₀ (probTvDist_nonneg ν μ) htv 2
  refine (mul_le_mul_of_nonneg_left hsq (mul_pos two_pos hα.1).le).trans_eq ?_
  field_simp [hα.1.ne']

/-- **Classical Gilardoni inequality (`eq:gilardoni`, unconditional `ℝ≥0∞` form)**. -/
theorem ofReal_two_mul_alpha_mul_probTvDist_sq_le_renyiDiv (ν μ : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (2 * α * probTvDist ν μ ^ 2) ≤ renyiDiv (ENNReal.ofReal α) ν μ := by
  by_cases hfin : renyiDiv (ENNReal.ofReal α) ν μ = ∞
  · rw [hfin]; exact le_top
  · rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (two_mul_alpha_mul_probTvDist_sq_le_renyiDiv_of_ne_top hα hfin)

/-! ### 4. Explicit coordinate transport bounds (`eq:explicit-coordinate-constant`, KL cases) -/

private lemma coordTransportConst_rescale_le (μ : Measure X) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) {f : X → ℝ} (hf : Measurable f) {a b : ℝ} (hab_lt : a < b)
    (hfab : ∀ x, f x ∈ Icc a b) (Φ : ℝ → ℝ)
    (hunit : ∀ g : X → ℝ, Measurable g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      coordTransportConst α μ g ≤ Φ (∫ x, g x ∂μ)) :
    coordTransportConst α μ f ≤ (b - a) ^ 2 * Φ ((∫ x, f x ∂μ - a) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  let g : X → ℝ := fun x ↦ (f x - a) / (b - a)
  have hg : Measurable g := (hf.sub_const a).div_const (b - a)
  have hg01 (x : X) : g x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr (hfab x).1) hba.le,
    (div_le_one hba).mpr (sub_le_sub_right (hfab x).2 a)⟩
  have hint_g (η : Measure X) [IsProbabilityMeasure η] :
      ∫ x, g x ∂η = (∫ x, f x ∂η - a) / (b - a) := by
    dsimp [g]; rw [integral_div, integral_sub (integrable_of_mem_Icc hf hfab) (integrable_const a),
      integral_const, probReal_univ, one_smul]
  have hle : coordTransportConst α μ f ≤ (b - a) ^ 2 * coordTransportConst α μ g := by
    refine coordTransportConst_le_of_forall
      (mul_nonneg (sq_nonneg _) (coordTransportConst_nonneg α μ g)) fun ρ hρ hρμ _ hfin ↦ ?_
    have _ : IsProbabilityMeasure ρ := hρ
    rw [show ∫ x, f x ∂ρ - ∫ x, f x ∂μ = (b - a) * (∫ x, g x ∂ρ - ∫ x, g x ∂μ) by
      rw [hint_g ρ, hint_g μ]; field_simp [hba.ne']; ring, mul_pow]
    exact (mul_le_mul_of_nonneg_left (sq_integral_sub_le_two_mul_coordTransportConst hρμ hα hfin
      hg hg01) (sq_nonneg _)).trans_eq (by ring)
  exact hle.trans ((mul_le_mul_of_nonneg_left (hunit g hg hg01) (sq_nonneg _)).trans_eq
    (by rw [hint_g μ]))

/-- Explicit upper bound on `coordTransportConst α μ g` for `[0, 1]`-valued `g`. -/
theorem coordTransportConst_le_explicit_unit (μ : Measure X) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : X → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) : coordTransportConst α μ g ≤
      1 / (2 * α) * (α * logMeanWeight (∫ x, g x ∂μ) + (1 - α) / 2) := by
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα.2).le
  refine coordTransportConst_le_of_forall (mul_nonneg (one_div_nonneg.mpr (mul_pos two_pos hα.1).le)
    (add_nonneg (mul_nonneg hα.1.le (logMeanWeight_nonneg _)) (by positivity)))
    fun ρ hρ hρμ _ _ ↦ ?_
  have _ : IsProbabilityMeasure ρ := hρ
  have hw : α * logMeanWeight (∫ x, g x ∂μ) + (1 - α) * logMeanWeight (∫ x, g x ∂ρ) ≤
      α * logMeanWeight (∫ x, g x ∂μ) + (1 - α) / 2 := by
    linarith [mul_le_mul_of_nonneg_left (logMeanWeight_le_half (∫ x, g x ∂ρ)) h1α]
  refine (sq_integral_sub_le_logMeanWeight_renyiDiv hρμ hα hg hg01).trans
    ((mul_le_mul_of_nonneg_right hw (div_nonneg ENNReal.toReal_nonneg hα.1.le)).trans_eq ?_)
  field_simp [hα.1.ne']

/-- **Explicit coordinate transport bound (`eq:explicit-coordinate-constant`)** on `[a, b]`. -/
theorem coordTransportConst_le_explicit (μ : Measure X) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {f : X → ℝ} (hf : Measurable f)
    {a b : ℝ} (hab_lt : a < b) (hfab : ∀ x, f x ∈ Icc a b) :
    coordTransportConst α μ f ≤ (b - a) ^ 2 / (2 * α) *
        (α * logMeanWeight ((∫ x, f x ∂μ - a) / (b - a)) + (1 - α) / 2) :=
  (coordTransportConst_rescale_le μ hα.1 hf hab_lt hfab
    (fun r ↦ 1 / (2 * α) * (α * logMeanWeight r + (1 - α) / 2))
    fun _ hg hg01 ↦ coordTransportConst_le_explicit_unit μ hα hg hg01).trans_eq (by ring)

/-- Distribution-free span bound `coordTransportConst α μ f ≤ (b - a) ^ 2 / (4 * α)` on `[a, b]`. -/
theorem coordTransportConst_le_span_sq_div_four_alpha (μ : Measure X) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {f : X → ℝ} (hf : Measurable f)
    {a b : ℝ} (hfab : ∀ x, f x ∈ Icc a b) : coordTransportConst α μ f ≤ (b - a) ^ 2 / (4 * α) := by
  rcases (le_of_mem_Icc_of_prob μ hfab).eq_or_lt with rfl | hab_lt
  · rw [show f = Function.const X a from funext fun x ↦ le_antisymm (hfab x).2 (hfab x).1,
      coordTransportConst_const]; simp
  · refine (coordTransportConst_le_explicit μ hα hf hab_lt hfab).trans ?_
    have hw : α * logMeanWeight ((∫ x, f x ∂μ - a) / (b - a)) + (1 - α) / 2 ≤ 1 / 2 := by
      linarith [mul_le_mul_of_nonneg_left
        (logMeanWeight_le_half ((∫ x, f x ∂μ - a) / (b - a))) hα.1.le]
    exact (mul_le_mul_of_nonneg_left hw
      (div_nonneg (sq_nonneg _) (mul_pos two_pos hα.1).le)).trans_eq (by ring)

/-- **Ordentlich–Weinberger / Kearns–Saul KL expectation bound** (`α = 1` on `[0, 1]`). -/
theorem sq_integral_sub_le_logMeanWeight_klDiv {ρ μ : Measure X}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hfin : klDiv ρ μ ≠ ∞)
    {g : X → ℝ} (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 ≤ logMeanWeight (∫ x, g x ∂μ) * (klDiv ρ μ).toReal := by
  refine sq_le_mul_of_forall_linear_sub_quad_le (logMeanWeight_nonneg _) fun s ↦ ?_
  set r : ℝ := ∫ y, g y ∂μ
  let h : X → ℝ := fun x ↦ s * (g x - r)
  have hg_int_ρ : Integrable g ρ := integrable_of_mem_Icc hg hg01
  have hh_int : Integrable h ρ := (hg_int_ρ.sub (integrable_const r)).const_mul s
  have hdonsker := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ρ) (ν := μ)
    hh_int (integrable_exp_sub_of_mem_Icc μ hg hg01 s r)
  have hdonsker_real : ∫ x, h x ∂ρ - Real.log (∫ x, Real.exp (h x) ∂μ) ≤ (klDiv ρ μ).toReal := by
    by_cases hpos : 0 ≤ ∫ x, h x ∂ρ - Real.log (∫ x, Real.exp (h x) ∂μ)
    · have hm := ENNReal.toReal_mono hfin hdonsker; rwa [ENNReal.toReal_ofReal hpos] at hm
    · exact (not_le.mp hpos).le.trans ENNReal.toReal_nonneg
  have hint_h : ∫ x, h x ∂ρ = s * (∫ x, g x ∂ρ - r) := by
    dsimp [h]; rw [integral_const_mul, integral_sub hg_int_ρ (integrable_const r), integral_const,
      probReal_univ, one_smul]
  linarith [cgf_sub_integral_le_logMeanWeight μ hg hg01 s]

/-- **Ordentlich–Weinberger / Kearns–Saul KL coordinate bound on `[0, 1]`** (line 585). -/
theorem coordTransportConst_one_le_unit (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    coordTransportConst 1 μ g ≤ logMeanWeight (∫ x, g x ∂μ) / 2 := by
  refine coordTransportConst_le_of_forall (div_nonneg (logMeanWeight_nonneg _) zero_le_two)
    fun ρ hρ _ _ hfin ↦ ?_
  have _ : IsProbabilityMeasure ρ := hρ
  rw [ENNReal.ofReal_one, renyiDiv_one] at hfin ⊢
  linarith [sq_integral_sub_le_logMeanWeight_klDiv hfin hg hg01]

/-- **Ordentlich–Weinberger KL coordinate constant bound on `[a, b]`** (`α = 1` specialization). -/
theorem coordTransportConst_one_le_logMeanWeight (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Measurable f) {a b : ℝ} (hab_lt : a < b) (hfab : ∀ x, f x ∈ Icc a b) :
    coordTransportConst 1 μ f ≤
      (b - a) ^ 2 / 2 * logMeanWeight ((∫ x, f x ∂μ - a) / (b - a)) :=
  (coordTransportConst_rescale_le μ one_pos hf hab_lt hfab (fun r ↦ logMeanWeight r / 2)
    fun _ hg hg01 ↦ coordTransportConst_one_le_unit μ hg hg01).trans_eq (by ring)

end Space

/-- Product-level explicit upper bound on `totalTransportConst α μ f` (lines 413–415). -/
theorem totalTransportConst_le_explicit {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab_lt : ∀ i, a i < b i) (hfab : ∀ i x, f i x ∈ Icc (a i) (b i)) :
    totalTransportConst α μ f ≤ ∑ i : ι, (b i - a i) ^ 2 / (2 * α) *
      (α * logMeanWeight ((∫ x, f i x ∂μ i - a i) / (b i - a i)) + (1 - α) / 2) := by
  rw [totalTransportConst_def]
  exact Finset.sum_le_sum fun i _ ↦
    coordTransportConst_le_explicit (μ i) hα (hf i) (hab_lt i) (hfab i)

end Papers.arxiv_2610_17736
