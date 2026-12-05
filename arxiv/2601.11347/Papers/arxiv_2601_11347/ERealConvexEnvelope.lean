module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.ConvexEnvelope
public import Papers.arxiv_2601_11347.ExtendedEPower

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extended-Real Convex Envelope (`erealCEnvelope`) (arXiv:2601.11347)

Formalizes the extended-real convex envelope `erealCEnvelope` for `EReal`-valued integrands on
$[a, b]$ that may attain $\bot$ or $\top$ (such as $\log(1 + \alpha(x - \mu_0))$ and
$\log((1 + \alpha(x - \mu_0))/(1 + \beta(x - \mu_0)))$ at the interval endpoints $a, b$),
extending Appendix C, Lemma 1 (`\label{lemma:fc}`) of Sebastian Arnold and Eugenio Clerico,
*"Optimal e-values for testing the mean of a bounded random variable against a composite
alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- `erealCEnvelope`, `erealCEnvelope_def`, `erealCEnvelope_le_eExpectation`,
  `erealCEnvelope_le_self`, `erealCEnvelope_mono_fun`, `erealCEnvelope_left_endpoint`,
  `erealCEnvelope_right_endpoint`, `Monotone.erealCEnvelope`, `Antitone.erealCEnvelope`,
  `erealCEnvelope_eq_linear_of_concave`, `erealCEnvelope_eq_self_of_supporting`,
  `erealCEnvelope_eq_self_of_convexOn`, `erealCEnvelope_eq_self_of_convexOn_Ioo`,
  `erealCEnvelope_eq_twoPoint_sInf_of_bddBelow`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Appendix C (`\label{app:convex_envelope}`, Lemma 1 `\label{lemma:fc}`)**:
  Extended-real analogue `erealCEnvelope` used in Section 3 (`\label{Sec:Results}`) and Appendix D.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Convex-analysis and integral helpers -/

section Helpers

private lemma exists_supporting_slope_of_convexOn {s : Set ℝ} {F : ℝ → ℝ}
    (hF : ConvexOn ℝ s F) {x : ℝ} (hx : x ∈ s) (hlo : ∃ a' ∈ s, a' < x)
    (hhi : ∃ b' ∈ s, x < b') : ∃ m : ℝ, ∀ y ∈ s, F x + m * (y - x) ≤ F y := by
  let S : Set ℝ := { r : ℝ | ∃ y ∈ s, y < x ∧ r = (F x - F y) / (x - y) }
  have hS_ne : S.Nonempty := by obtain ⟨a', ha', ha'x⟩ := hlo; exact ⟨_, a', ha', ha'x, rfl⟩
  have hS_ub : ∀ z ∈ s, x < z → ∀ r ∈ S, r ≤ (F z - F x) / (z - x) := by
    rintro z hz hxz r ⟨y, hy, hyx, rfl⟩
    have hsec := hF.secant_mono hx hy hz hyx.ne hxz.ne' (hyx.trans hxz).le
    have heq : (F y - F x) / (y - x) = (F x - F y) / (x - y) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    linarith
  obtain ⟨b', hb', hxb'⟩ := hhi
  have hS_bdd : BddAbove S := ⟨(F b' - F x) / (b' - x), hS_ub b' hb' hxb'⟩
  refine ⟨sSup S, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hmul := (div_le_iff₀ (sub_pos.mpr hyx)).mp (le_csSup hS_bdd ⟨y, hy, hyx, rfl⟩); linarith
  · simp
  · have hmul := (le_div_iff₀ (sub_pos.mpr hxy)).mp (csSup_le hS_ne (hS_ub y hy hxy)); linarith

private lemma integrable_affine_sub {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc a b))
    (c m x₀ : ℝ) :
    Integrable (fun y : Set.Icc a b ↦ c + m * ((y : ℝ) - x₀)) (Q : Measure (Set.Icc a b)) :=
  (integrable_const c).add (((integrable_coe_Icc Q).sub (integrable_const x₀)).const_mul m)

private lemma integral_affine_sub_eq {a b : ℝ} {Q : ProbabilityMeasure (Set.Icc a b)}
    (c m x₀ : ℝ) (hQ : probMean Q = x₀) :
    ∫ y : Set.Icc a b, (c + m * ((y : ℝ) - x₀)) ∂(Q : Measure (Set.Icc a b)) = c := by
  have hc : Integrable (fun _ : Set.Icc a b ↦ c) (Q : Measure (Set.Icc a b)) := integrable_const c
  have hm : Integrable (fun y : Set.Icc a b ↦ m * ((y : ℝ) - x₀))
      (Q : Measure (Set.Icc a b)) :=
    ((integrable_coe_Icc Q).sub (integrable_const x₀)).const_mul m
  rw [integral_add hc hm, integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
    integral_sub (integrable_coe_Icc Q) (integrable_const x₀), integral_const, smul_eq_mul,
    probReal_univ, one_mul, ← probMean_def, hQ]; ring

private lemma integrable_linear_interp {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc a b))
    (ra rb : ℝ) :
    Integrable (fun y : Set.Icc a b ↦ (b - (y : ℝ)) / (b - a) * ra + ((y : ℝ) - a) / (b - a) * rb)
      (Q : Measure (Set.Icc a b)) :=
  (((integrable_const b).sub (integrable_coe_Icc Q)).div_const (b - a) |>.mul_const ra).add
    ((((integrable_coe_Icc Q).sub (integrable_const a)).div_const (b - a)).mul_const rb)

private lemma integral_linear_interp_eq {a b : ℝ} {Q : ProbabilityMeasure (Set.Icc a b)}
    (ra rb x₀ : ℝ) (hQ : probMean Q = x₀) :
    ∫ y : Set.Icc a b, ((b - (y : ℝ)) / (b - a) * ra + ((y : ℝ) - a) / (b - a) * rb)
        ∂(Q : Measure (Set.Icc a b)) = (b - x₀) / (b - a) * ra + (x₀ - a) / (b - a) * rb := by
  have h1 : Integrable (fun y : Set.Icc a b ↦ (b - (y : ℝ)) / (b - a) * ra)
      (Q : Measure (Set.Icc a b)) :=
    (((integrable_const b).sub (integrable_coe_Icc Q)).div_const (b - a)).mul_const ra
  have h2 : Integrable (fun y : Set.Icc a b ↦ ((y : ℝ) - a) / (b - a) * rb)
      (Q : Measure (Set.Icc a b)) :=
    (((integrable_coe_Icc Q).sub (integrable_const a)).div_const (b - a)).mul_const rb
  rw [integral_add h1 h2, integral_mul_const, integral_mul_const, integral_div, integral_div,
    integral_sub (integrable_const b) (integrable_coe_Icc Q),
    integral_sub (integrable_coe_Icc Q) (integrable_const a), integral_const, integral_const,
    smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul, ← probMean_def, hQ]

private lemma mix_left_probMean {a b : ℝ} {x₁ x₂ : Set.Icc a b} (hlt : x₁ < x₂)
    (Q₂ : ProbabilityMeasure (Set.Icc a b)) (hQ₂ : probMean Q₂ = (x₂ : ℝ)) :
    let w := ((x₁ : ℝ) - a) / ((x₂ : ℝ) - a)
    ∃ hw : w ∈ Set.Icc (0 : ℝ) 1,
      probMean (mixProbMeas w hw Q₂ (diracIcc ⟨a, left_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩)) =
        (x₁ : ℝ) := by
  have hden : 0 < (x₂ : ℝ) - a := sub_pos.mpr (lt_of_le_of_lt x₁.2.1 hlt)
  have hw : ((x₁ : ℝ) - a) / ((x₂ : ℝ) - a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr x₁.2.1) hden.le,
      (div_le_one hden).mpr (sub_le_sub_right (Subtype.coe_lt_coe.mpr hlt).le a)⟩
  refine ⟨hw, ?_⟩
  rw [probMean_mixProbMeas hw Q₂ (diracIcc ⟨a, left_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩), hQ₂,
    probMean_diracIcc]
  change ((x₁ : ℝ) - a) / ((x₂ : ℝ) - a) * (x₂ : ℝ) +
    (1 - ((x₁ : ℝ) - a) / ((x₂ : ℝ) - a)) * a = (x₁ : ℝ)
  field_simp [hden.ne']; ring

private lemma mix_right_probMean {a b : ℝ} {x₁ x₂ : Set.Icc a b} (hlt : x₁ < x₂)
    (Q₁ : ProbabilityMeasure (Set.Icc a b)) (hQ₁ : probMean Q₁ = (x₁ : ℝ)) :
    let w := (b - (x₂ : ℝ)) / (b - (x₁ : ℝ))
    ∃ hw : w ∈ Set.Icc (0 : ℝ) 1,
      probMean (mixProbMeas w hw Q₁ (diracIcc ⟨b, right_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩)) =
        (x₂ : ℝ) := by
  have hden : 0 < b - (x₁ : ℝ) := sub_pos.mpr (lt_of_lt_of_le hlt x₂.2.2)
  have hw : (b - (x₂ : ℝ)) / (b - (x₁ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr x₂.2.2) hden.le,
      (div_le_one hden).mpr (sub_le_sub_left (Subtype.coe_lt_coe.mpr hlt).le b)⟩
  refine ⟨hw, ?_⟩
  rw [probMean_mixProbMeas hw Q₁ (diracIcc ⟨b, right_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩), hQ₁,
    probMean_diracIcc]
  change (b - (x₂ : ℝ)) / (b - (x₁ : ℝ)) * (x₁ : ℝ) +
    (1 - (b - (x₂ : ℝ)) / (b - (x₁ : ℝ))) * b = (x₂ : ℝ)
  field_simp [hden.ne']; ring

end Helpers

/-! ### Extended-real convex envelope (`erealCEnvelope`) -/

section ERealCEnvelope

/-- Extended-real convex envelope of `g : Set.Icc a b → EReal` at `x : Set.Icc a b`, defined as
the infimum of `eExpectation Q g` over all Borel probability measures `Q` on `[a, b]` with mean
`x`. -/
noncomputable def erealCEnvelope {a b : ℝ} (g : Set.Icc a b → EReal) (x : Set.Icc a b) : EReal :=
  sInf { r : EReal | ∃ Q : ProbabilityMeasure (Set.Icc a b),
    probMean Q = (x : ℝ) ∧ r = eExpectation Q g }

/-- Definitional expansion of `erealCEnvelope`. -/
lemma erealCEnvelope_def {a b : ℝ} (g : Set.Icc a b → EReal) (x : Set.Icc a b) :
    erealCEnvelope g x = sInf { r : EReal | ∃ Q : ProbabilityMeasure (Set.Icc a b),
      probMean Q = (x : ℝ) ∧ r = eExpectation Q g } := rfl

/-- `erealCEnvelope g x` is bounded above by `eExpectation Q g` for any probability measure `Q`
with mean `x`. -/
theorem erealCEnvelope_le_eExpectation {a b : ℝ} (g : Set.Icc a b → EReal) (x : Set.Icc a b)
    {Q : ProbabilityMeasure (Set.Icc a b)} (hQ_mean : probMean Q = (x : ℝ)) :
    erealCEnvelope g x ≤ eExpectation Q g := sInf_le ⟨Q, hQ_mean, rfl⟩

/-- The extended-real convex envelope is pointwise dominated by `g`. -/
theorem erealCEnvelope_le_self {a b : ℝ} (g : Set.Icc a b → EReal) (x : Set.Icc a b) :
    erealCEnvelope g x ≤ g x := by
  have hle := erealCEnvelope_le_eExpectation g x (Q := diracIcc x) (probMean_diracIcc x)
  rwa [eExpectation_diracIcc] at hle

/-- Monotonicity of `erealCEnvelope` with respect to the integrand `g`. -/
theorem erealCEnvelope_mono_fun {a b : ℝ} {g₁ g₂ : Set.Icc a b → EReal} (hle : ∀ y, g₁ y ≤ g₂ y)
    (x : Set.Icc a b) : erealCEnvelope g₁ x ≤ erealCEnvelope g₂ x := by
  refine le_sInf ?_; rintro r ⟨Q, hQ_mean, rfl⟩
  exact (erealCEnvelope_le_eExpectation g₁ x hQ_mean).trans (eExpectation_mono Q hle)

/-- At the left endpoint `a`, `erealCEnvelope g` agrees with `g`. -/
@[simp] theorem erealCEnvelope_left_endpoint {a b : ℝ} (hab : a ≤ b) (g : Set.Icc a b → EReal) :
    erealCEnvelope g ⟨a, left_mem_Icc.mpr hab⟩ = g ⟨a, left_mem_Icc.mpr hab⟩ := by
  refine le_antisymm (erealCEnvelope_le_self g _) (le_sInf ?_); rintro r ⟨Q, hQ_mean, rfl⟩
  rw [eq_diracIcc_left_of_probMean_eq hab hQ_mean, eExpectation_diracIcc]

/-- At the right endpoint `b`, `erealCEnvelope g` agrees with `g`. -/
@[simp] theorem erealCEnvelope_right_endpoint {a b : ℝ} (hab : a ≤ b) (g : Set.Icc a b → EReal) :
    erealCEnvelope g ⟨b, right_mem_Icc.mpr hab⟩ = g ⟨b, right_mem_Icc.mpr hab⟩ := by
  refine le_antisymm (erealCEnvelope_le_self g _) (le_sInf ?_); rintro r ⟨Q, hQ_mean, rfl⟩
  rw [eq_diracIcc_right_of_probMean_eq hab hQ_mean, eExpectation_diracIcc]

private lemma convexComb_ereal_le_left {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {c E : EReal}
    (hc : c ≤ E) : (w : EReal) * E + ((1 - w : ℝ) : EReal) * c ≤ E := by
  have h1 := mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.mpr (sub_nonneg.mpr hw.2))
  calc
    (w : EReal) * E + ((1 - w : ℝ) : EReal) * c ≤ (w : EReal) * E + ((1 - w : ℝ) : EReal) * E :=
        add_le_add_right h1 _
    _ = ((w : EReal) + ((1 - w : ℝ) : EReal)) * E :=
        (EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr hw.1)
          (EReal.coe_nonneg.mpr (sub_nonneg.mpr hw.2))).symm
    _ = E := by norm_cast; simp

/-- If `g : Set.Icc a b → EReal` is monotone, then `erealCEnvelope g` is monotone. -/
theorem Monotone.erealCEnvelope {a b : ℝ} {g : Set.Icc a b → EReal} (hg : Monotone g) :
    Monotone (erealCEnvelope g) := by
  intro x₁ x₂ hx; rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  let x₀ : Set.Icc a b := ⟨a, left_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩
  refine le_sInf ?_; rintro r ⟨Q₂, hQ₂_mean, rfl⟩
  obtain ⟨hw, hQ₁_mean⟩ := mix_left_probMean hlt Q₂ hQ₂_mean
  have hmin := (eExpectation_const Q₂ (g x₀)).symm.trans_le
    (eExpectation_mono Q₂ fun y ↦ hg (Subtype.coe_le_coe.mp y.2.1))
  have hle := erealCEnvelope_le_eExpectation g x₁ hQ₁_mean
  rw [eExpectation_mixProbMeas, eExpectation_diracIcc] at hle
  exact hle.trans (convexComb_ereal_le_left hw hmin)

/-- If `g : Set.Icc a b → EReal` is antitone, then `erealCEnvelope g` is antitone. -/
theorem Antitone.erealCEnvelope {a b : ℝ} {g : Set.Icc a b → EReal} (hg : Antitone g) :
    Antitone (erealCEnvelope g) := by
  intro x₁ x₂ hx; rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  let x₀ : Set.Icc a b := ⟨b, right_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩
  refine le_sInf ?_; rintro r ⟨Q₁, hQ₁_mean, rfl⟩
  obtain ⟨hw, hQ₂_mean⟩ := mix_right_probMean hlt Q₁ hQ₁_mean
  have hmin := (eExpectation_const Q₁ (g x₀)).symm.trans_le
    (eExpectation_mono Q₁ fun y ↦ hg (Subtype.coe_le_coe.mp y.2.2))
  have hle := erealCEnvelope_le_eExpectation g x₂ hQ₂_mean
  rw [eExpectation_mixProbMeas, eExpectation_diracIcc] at hle
  exact hle.trans (convexComb_ereal_le_left hw hmin)

private lemma coe_nonneg_mul_ne_bot {r : ℝ} (hr : 0 ≤ r) {z : EReal} (hz : z ≠ ⊥) :
    (r : EReal) * z ≠ ⊥ := by
  intro h; rw [EReal.mul_eq_bot] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact EReal.coe_ne_bot _ h1
  · exact hz h2
  · exact EReal.coe_ne_top _ h1
  · exact (EReal.coe_nonneg.mpr hr).not_gt h1

private lemma lintegral_neg_ne_top_of_bddBelow {Ω : Type*} [MeasurableSpace Ω]
    (Q : ProbabilityMeasure Ω) {g : Ω → EReal} (hc : ∃ c : ℝ, ∀ y, (c : EReal) ≤ g y) :
    ∫⁻ y, (-g y).toENNReal ∂(Q : Measure Ω) ≠ ⊤ := by
  obtain ⟨c, hc⟩ := hc
  have hle : ∫⁻ y, (-g y).toENNReal ∂(Q : Measure Ω) ≤
      ∫⁻ _ : Ω, ENNReal.ofReal (-c) ∂(Q : Measure Ω) := lintegral_mono fun y ↦ by
    have h1 : -g y ≤ ((-c : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.neg_le_neg_iff]; exact hc y
    simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal h1
  rw [lintegral_const, measure_univ, mul_one] at hle
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

private lemma pos_measure_lt_of_probMean_lt {a b : ℝ} {Q : ProbabilityMeasure (Set.Icc a b)}
    (hx : probMean Q < b) : 0 < (Q : Measure (Set.Icc a b)) { y : Set.Icc a b | (y : ℝ) < b } :=
  pos_iff_ne_zero.mpr fun h0 ↦ hx.ne ((integral_congr_ae ((ae_iff.mpr (by simpa using h0)).mono
    fun y hy ↦ le_antisymm y.2.2 (not_lt.mp hy))).trans (by simp) : probMean Q = b)

private lemma pos_measure_gt_of_lt_probMean {a b : ℝ} {Q : ProbabilityMeasure (Set.Icc a b)}
    (hx : a < probMean Q) : 0 < (Q : Measure (Set.Icc a b)) { y : Set.Icc a b | a < (y : ℝ) } :=
  pos_iff_ne_zero.mpr fun h0 ↦ hx.ne' ((integral_congr_ae ((ae_iff.mpr (by simpa using h0)).mono
    fun y hy ↦ le_antisymm (not_lt.mp hy) y.2.1)).trans (by simp) : probMean Q = a)

private lemma eExpectation_linear_top_aux {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc a b))
    {g : Set.Icc a b → EReal} {s : Set (Set.Icc a b)} (hs_meas : MeasurableSet s)
    (hs_pos : 0 < (Q : Measure (Set.Icc a b)) s) (hs_top : ∀ y ∈ s, g y = ⊤)
    {x_end : Set.Icc a b} (hend : ∀ y ∉ s, y = x_end) (hx_ne : g x_end ≠ ⊥) :
    eExpectation Q g = ⊤ := by
  have hc : ∃ c : ℝ, ∀ y, (c : EReal) ≤ g y := ⟨min 0 (g x_end).toReal, fun y ↦ by
    by_cases hy : y ∈ s
    · rw [hs_top y hy]; exact le_top
    · rw [hend y hy]
      exact (EReal.coe_le_coe_iff.mpr (min_le_right 0 _)).trans (EReal.coe_toReal_le hx_ne)⟩
  have hneg_ne := lintegral_neg_ne_top_of_bddBelow Q hc
  have hpos_top : ∫⁻ y, (g y).toENNReal ∂(Q : Measure (Set.Icc a b)) = ⊤ := by
    refine top_unique ?_
    calc
      ⊤ = ∫⁻ _ : Set.Icc a b, (⊤ : ℝ≥0∞) ∂((Q : Measure (Set.Icc a b)).restrict s) := by
        rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hs_pos.ne']
      _ ≤ ∫⁻ y, (g y).toENNReal ∂((Q : Measure (Set.Icc a b)).restrict s) :=
        lintegral_mono_ae ((ae_restrict_mem hs_meas).mono fun y hy ↦ by simp [hs_top y hy])
      _ ≤ ∫⁻ y, (g y).toENNReal ∂(Q : Measure (Set.Icc a b)) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
  rw [eExpectation_def]; simp only [hneg_ne, ↓reduceIte, hpos_top, EReal.coe_ennreal_top]
  exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_ne)

/-- If `g : Set.Icc a b → EReal` dominates the affine interpolation between `g a` and `g b`
(`a < b`), then `erealCEnvelope g` equals that affine interpolation. -/
theorem erealCEnvelope_eq_linear_of_concave {a b : ℝ} (hab : a < b) {g : Set.Icc a b → EReal}
    (hg : ∀ x : Set.Icc a b,
      (((b - (x : ℝ)) / (b - a) : ℝ) : EReal) * g ⟨a, left_mem_Icc.mpr hab.le⟩ +
        ((((x : ℝ) - a) / (b - a) : ℝ) : EReal) * g ⟨b, right_mem_Icc.mpr hab.le⟩ ≤ g x)
    (x : Set.Icc a b) :
    erealCEnvelope g x =
      (((b - (x : ℝ)) / (b - a) : ℝ) : EReal) * g ⟨a, left_mem_Icc.mpr hab.le⟩ +
        ((((x : ℝ) - a) / (b - a) : ℝ) : EReal) * g ⟨b, right_mem_Icc.mpr hab.le⟩ := by
  let x_a : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let x_b : Set.Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  have hden : 0 < b - a := sub_pos.mpr hab; let w : ℝ := (b - (x : ℝ)) / (b - a)
  have hw : w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr x.2.2) hden.le, (div_le_one hden).mpr (sub_le_sub_left x.2.1 b)⟩
  have h1w : 1 - w = ((x : ℝ) - a) / (b - a) := by dsimp only [w]; rw [one_sub_div hden.ne']; ring
  have hle : erealCEnvelope g x ≤
      (((b - (x : ℝ)) / (b - a) : ℝ) : EReal) * g x_a +
        ((((x : ℝ) - a) / (b - a) : ℝ) : EReal) * g x_b := by
    have hQ₀_mean : probMean (twoPointIcc w hw x_a x_b) = (x : ℝ) := by
      rw [probMean_twoPointIcc, h1w]; change w * a + ((x : ℝ) - a) / (b - a) * b = (x : ℝ)
      dsimp only [w]; field_simp [hden.ne']; ring
    have hQ₀_val := erealCEnvelope_le_eExpectation g x hQ₀_mean
    rwa [eExpectation_twoPointIcc, h1w] at hQ₀_val
  refine le_antisymm hle (le_sInf ?_); rintro r ⟨Q, hQ_mean, rfl⟩
  rcases x.2.1.eq_or_lt with hxa | hax
  · rw [eq_diracIcc_left_of_probMean_eq hab.le (hQ_mean.trans hxa.symm), eExpectation_diracIcc,
      show x = x_a from Subtype.ext hxa.symm]; simp [x_a, hden.ne']
  rcases x.2.2.eq_or_lt with hxb | hxb
  · rw [eq_diracIcc_right_of_probMean_eq hab.le (hQ_mean.trans hxb), eExpectation_diracIcc,
      show x = x_b from Subtype.ext hxb]; simp [x_b, hden.ne']
  have hwa : 0 < (b - (x : ℝ)) / (b - a) := div_pos (sub_pos.mpr hxb) hden
  have hwb : 0 < ((x : ℝ) - a) / (b - a) := div_pos (sub_pos.mpr hax) hden
  by_cases hga_bot : g x_a = ⊥
  · rw [hga_bot, EReal.coe_mul_bot_of_pos hwa, EReal.bot_add]; exact bot_le
  by_cases hgb_bot : g x_b = ⊥
  · rw [hgb_bot, EReal.coe_mul_bot_of_pos hwb, EReal.add_bot]; exact bot_le
  by_cases hga_top : g x_a = ⊤
  · rw [hga_top, EReal.coe_mul_top_of_pos hwa,
      EReal.top_add_of_ne_bot (coe_nonneg_mul_ne_bot hwb.le hgb_bot),
      eExpectation_linear_top_aux Q (measurableSet_Iio.preimage measurable_subtype_coe)
        (pos_measure_lt_of_probMean_lt (hQ_mean.trans_lt hxb)) (fun y hy ↦ by
          have h1 := hg y
          rw [hga_top, EReal.coe_mul_top_of_pos (div_pos (sub_pos.mpr hy) hden),
            EReal.top_add_of_ne_bot (coe_nonneg_mul_ne_bot
              (div_nonneg (sub_nonneg.mpr y.2.1) hden.le) hgb_bot)] at h1
          exact top_unique h1)
        (fun y hy ↦ Subtype.ext (le_antisymm y.2.2
          (by simpa only [Set.mem_preimage, Set.mem_Iio, not_lt] using hy : b ≤ (y : ℝ))))
        hgb_bot]
  by_cases hgb_top : g x_b = ⊤
  · rw [hgb_top, EReal.coe_mul_top_of_pos hwb,
      EReal.add_top_of_ne_bot (coe_nonneg_mul_ne_bot hwa.le hga_bot),
      eExpectation_linear_top_aux Q (measurableSet_Ioi.preimage measurable_subtype_coe)
        (pos_measure_gt_of_lt_probMean (hax.trans_eq hQ_mean.symm)) (fun y hy ↦ by
          have h1 := hg y
          rw [hgb_top, EReal.coe_mul_top_of_pos (div_pos (sub_pos.mpr hy) hden),
            EReal.add_top_of_ne_bot (coe_nonneg_mul_ne_bot
              (div_nonneg (sub_nonneg.mpr y.2.2) hden.le) hga_bot)] at h1
          exact top_unique h1)
        (fun y hy ↦ Subtype.ext (le_antisymm
          (by simpa only [Set.mem_preimage, Set.mem_Ioi, not_lt] using hy : (y : ℝ) ≤ a) y.2.1))
        hga_bot]
  lift g x_a to ℝ using ⟨hga_top, hga_bot⟩ with ra hga
  lift g x_b to ℝ using ⟨hgb_top, hgb_bot⟩ with rb hgb
  let ℓ : Set.Icc a b → ℝ := fun y ↦ (b - (y : ℝ)) / (b - a) * ra + ((y : ℝ) - a) / (b - a) * rb
  have hℓ_le : ∀ y, (ℓ y : EReal) ≤ g y := fun y ↦ by
    have h1 := hg y; rwa [← hga, ← hgb, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at h1
  rw [← hga, ← hgb]
  calc
    (((b - (x : ℝ)) / (b - a) : ℝ) : EReal) * (ra : EReal) +
        ((((x : ℝ) - a) / (b - a) : ℝ) : EReal) * (rb : EReal)
      = ((∫ y, ℓ y ∂(Q : Measure (Set.Icc a b)) : ℝ) : EReal) := by
          rw [integral_linear_interp_eq ra rb (x : ℝ) hQ_mean]; norm_cast
    _ = eExpectation Q (fun y ↦ (ℓ y : EReal)) :=
          (eExpectation_coe_of_integrable Q (integrable_linear_interp Q ra rb)).symm
    _ ≤ eExpectation Q g := eExpectation_mono Q hℓ_le

/-- If `g : Set.Icc a b → EReal` admits an affine supporting minorant at every interior point of
`[a, b]`, then `erealCEnvelope g = g`. -/
theorem erealCEnvelope_eq_self_of_supporting {a b : ℝ} {g : Set.Icc a b → EReal}
    (hg : ∀ x₀ : Set.Icc a b, (x₀ : ℝ) ∈ Set.Ioo a b →
      ∃ m : ℝ, ∀ y : Set.Icc a b,
        g x₀ + (m : EReal) * (((y : ℝ) - (x₀ : ℝ) : ℝ) : EReal) ≤ g y)
    (x : Set.Icc a b) : erealCEnvelope g x = g x := by
  have hab : a ≤ b := x.2.1.trans x.2.2
  rcases x.2.1.eq_or_lt with hxa | hax
  · rw [show x = ⟨a, left_mem_Icc.mpr hab⟩ from Subtype.ext hxa.symm,
      erealCEnvelope_left_endpoint hab]
  rcases x.2.2.eq_or_lt with hxb | hxb
  · rw [show x = ⟨b, right_mem_Icc.mpr hab⟩ from Subtype.ext hxb,
      erealCEnvelope_right_endpoint hab]
  obtain ⟨m, hm⟩ := hg x ⟨hax, hxb⟩
  refine le_antisymm (erealCEnvelope_le_self g x) ?_
  cases hgx : g x using EReal.rec with
  | bot => exact bot_le
  | top =>
    refine le_sInf ?_; rintro r ⟨Q, _, rfl⟩
    have htop : ∀ y : Set.Icc a b, g y = ⊤ := fun y ↦ by
      have h1 := hm y; rw [hgx, ← EReal.coe_mul, EReal.top_add_coe] at h1; exact top_unique h1
    exact (eExpectation_const Q ⊤).symm.trans_le (eExpectation_mono Q fun y ↦ (htop y).ge)
  | coe r₀ =>
    refine le_sInf ?_; rintro r ⟨Q, hQ_mean, rfl⟩
    let ℓ : Set.Icc a b → ℝ := fun y ↦ r₀ + m * ((y : ℝ) - (x : ℝ))
    have hℓ_le : ∀ y, (ℓ y : EReal) ≤ g y := fun y ↦ by
      have h1 := hm y; rwa [hgx, ← EReal.coe_mul, ← EReal.coe_add] at h1
    calc
      (r₀ : EReal) = ((∫ y, ℓ y ∂(Q : Measure (Set.Icc a b)) : ℝ) : EReal) := by
          rw [integral_affine_sub_eq r₀ m (x : ℝ) hQ_mean]
      _ = eExpectation Q (fun y ↦ (ℓ y : EReal)) :=
          (eExpectation_coe_of_integrable Q (integrable_affine_sub Q r₀ m (x : ℝ))).symm
      _ ≤ eExpectation Q g := eExpectation_mono Q hℓ_le

/-- If `G : ℝ → ℝ` is convex on `[a, b]`, then `erealCEnvelope` of `(G · : EReal)` equals
`(G · : EReal)` on `[a, b]`. -/
theorem erealCEnvelope_eq_self_of_convexOn {a b : ℝ} {G : ℝ → ℝ}
    (hG : ConvexOn ℝ (Set.Icc a b) G) (x : Set.Icc a b) :
    erealCEnvelope (fun y : Set.Icc a b ↦ (G y : EReal)) x = (G x : EReal) := by
  refine erealCEnvelope_eq_self_of_supporting (fun x₀ hx₀ ↦ ?_) x
  have hab : a ≤ b := x₀.2.1.trans x₀.2.2
  obtain ⟨m, hm⟩ := exists_supporting_slope_of_convexOn hG x₀.2
    ⟨a, left_mem_Icc.mpr hab, hx₀.1⟩ ⟨b, right_mem_Icc.mpr hab, hx₀.2⟩
  exact ⟨m, fun y ↦ by rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hm y y.2⟩

/-- If `G : ℝ → ℝ` is convex on the open interval `(a, b)`, agrees with `g : Set.Icc a b → EReal`
on `(a, b)`, and its supporting lines on `(a, b)` extend to the endpoints `a` and `b`, then
`erealCEnvelope g = g` everywhere on `[a, b]`. -/
theorem erealCEnvelope_eq_self_of_convexOn_Ioo {a b : ℝ} {G : ℝ → ℝ}
    {g : Set.Icc a b → EReal} (hG : ConvexOn ℝ (Set.Ioo a b) G)
    (hmatch : ∀ x : Set.Icc a b, (x : ℝ) ∈ Set.Ioo a b → g x = (G x : EReal))
    (hbound : ∀ y : Set.Icc a b, (y : ℝ) = a ∨ (y : ℝ) = b →
      ∀ x₀ ∈ Set.Ioo a b, ∀ m : ℝ, (∀ z ∈ Set.Ioo a b, G x₀ + m * (z - x₀) ≤ G z) →
        ((G x₀ : ℝ) : EReal) + (m : EReal) * (((y : ℝ) - x₀ : ℝ) : EReal) ≤ g y)
    (x : Set.Icc a b) : erealCEnvelope g x = g x := by
  refine erealCEnvelope_eq_self_of_supporting (fun x₀ hx₀ ↦ ?_) x
  let a' : ℝ := (a + (x₀ : ℝ)) / 2; let b' : ℝ := ((x₀ : ℝ) + b) / 2
  have ha' : a' ∈ Set.Ioo a b := by dsimp only [a']; constructor <;> linarith [hx₀.1, hx₀.2]
  have hb' : b' ∈ Set.Ioo a b := by dsimp only [b']; constructor <;> linarith [hx₀.1, hx₀.2]
  obtain ⟨m, hm⟩ := exists_supporting_slope_of_convexOn hG hx₀
    ⟨a', ha', by dsimp only [a']; linarith [hx₀.1]⟩ ⟨b', hb', by dsimp only [b']; linarith [hx₀.2]⟩
  refine ⟨m, fun y ↦ ?_⟩; rw [hmatch x₀ hx₀]
  rcases y.2.1.eq_or_lt with hya | hay
  · exact hbound y (Or.inl hya.symm) (x₀ : ℝ) hx₀ m hm
  rcases y.2.2.eq_or_lt with hyb | hyb
  · exact hbound y (Or.inr hyb) (x₀ : ℝ) hx₀ m hm
  have hy_oo : (y : ℝ) ∈ Set.Ioo a b := ⟨hay, hyb⟩
  rw [hmatch y hy_oo, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hm _ hy_oo

private lemma enorm_ereal_toReal_le (z : EReal) :
    ‖z.toReal‖ₑ ≤ z.toENNReal + (-z).toENNReal := by
  cases z using EReal.rec with
  | bot | top => simp
  | coe r =>
    simp only [EReal.toReal_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      Real.eNorm_eq_ofReal_abs]
    rcases le_total r 0 with hr | hr
    · rw [abs_of_nonpos hr, ENNReal.ofReal_of_nonpos hr, zero_add]
    · rw [abs_of_nonneg hr]; exact le_self_add

/-- Two-point characterization of `erealCEnvelope` for measurable `g : Set.Icc a b → EReal`
bounded below by a finite real constant. -/
theorem erealCEnvelope_eq_twoPoint_sInf_of_bddBelow {a b : ℝ} {g : Set.Icc a b → EReal}
    (hg : Measurable g) (hbdd : ∃ c : ℝ, ∀ y, (c : EReal) ≤ g y) (x : Set.Icc a b) :
    erealCEnvelope g x = sInf { r : EReal | ∃ x₁ x₂ : Set.Icc a b, x₁ ≤ x ∧ x ≤ x₂ ∧
      r = (twoPointWeight (x : ℝ) x₁ x₂ : EReal) * g x₁ +
        ((1 - twoPointWeight (x : ℝ) x₁ x₂ : ℝ) : EReal) * g x₂ } := by
  let S₂ : Set EReal := { r : EReal | ∃ y₁ y₂ : Set.Icc a b, y₁ ≤ x ∧ x ≤ y₂ ∧
    r = (twoPointWeight (x : ℝ) y₁ y₂ : EReal) * g y₁ +
      ((1 - twoPointWeight (x : ℝ) y₁ y₂ : ℝ) : EReal) * g y₂ }
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro r ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    have hle := erealCEnvelope_le_eExpectation g x
      (Q := twoPointIcc (twoPointWeight (x : ℝ) x₁ x₂) (twoPointWeight_mem_Icc hx₁ hx₂) x₁ x₂)
      (probMean_twoPointIcc_weight hx₁ hx₂)
    rwa [eExpectation_twoPointIcc] at hle
  · rintro r ⟨Q, hQ_mean, rfl⟩
    by_cases htop : eExpectation Q g = ⊤
    · rw [htop]; exact le_top
    obtain ⟨c, hc⟩ := hbdd; have hneg_ne := lintegral_neg_ne_top_of_bddBelow Q ⟨c, hc⟩
    have hpos_ne : ∫⁻ y, (g y).toENNReal ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
      intro hpos_top; apply htop; rw [eExpectation_def]
      simp only [hneg_ne, ↓reduceIte, hpos_top, EReal.coe_ennreal_top]
      exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_ne)
    let T : Set (Set.Icc a b) := { y | g y = ⊤ }
    have hae_notT : ∀ᵐ y ∂(Q : Measure (Set.Icc a b)), y ∉ T :=
      (ae_lt_top hg.ereal_toENNReal hpos_ne).mono fun y hy hyT ↦ by
        have hgy : g y = ⊤ := hyT; rw [hgy] at hy; exact absurd hy (by simp)
    have hT : (Q : Measure (Set.Icc a b)) T = 0 := by simpa using ae_iff.mp hae_notT
    let f : Set.Icc a b → ℝ := fun y ↦ (g y).toReal
    have hf_fin : HasFiniteIntegral f (Q : Measure (Set.Icc a b)) := by
      refine lt_of_le_of_lt (lintegral_mono fun y ↦ enorm_ereal_toReal_le (g y)) ?_
      rw [lintegral_add_left hg.ereal_toENNReal]
      exact ENNReal.add_lt_top.mpr ⟨Ne.lt_top hpos_ne, Ne.lt_top hneg_ne⟩
    have hf_int : Integrable f (Q : Measure (Set.Icc a b)) :=
      ⟨hg.ereal_toReal.aestronglyMeasurable, hf_fin⟩
    have hae_eq : ∀ᵐ y ∂(Q : Measure (Set.Icc a b)), (f y : EReal) = g y :=
      hae_notT.mono fun y hyT ↦
        EReal.coe_toReal hyT (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (hc y))
    have hE_eq : eExpectation Q g = ((∫ y, f y ∂(Q : Measure (Set.Icc a b)) : ℝ) : EReal) := by
      rw [le_antisymm (eExpectation_mono_ae Q (hae_eq.mono fun _ h ↦ h.ge))
          (eExpectation_mono_ae Q (hae_eq.mono fun _ h ↦ h.le)),
        eExpectation_coe_of_integrable Q hf_int]
    obtain ⟨x₁, x₂, hx₁T, hx₂T, hx₁, hx₂, hle⟩ :=
      exists_twoPoint_le_integral Q T hT f hf_int x hQ_mean
    let w := twoPointWeight (x : ℝ) x₁ x₂
    have hval_eq : (w : EReal) * g x₁ + ((1 - w : ℝ) : EReal) * g x₂ =
        ((w * f x₁ + (1 - w) * f x₂ : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hx₁T (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (hc x₁)),
        ← EReal.coe_toReal hx₂T (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (hc x₂))]
      norm_cast
    rw [hE_eq]
    exact (sInf_le (s := S₂) ⟨x₁, x₂, hx₁, hx₂, rfl⟩).trans
      (by rw [hval_eq, EReal.coe_le_coe_iff]; exact hle)

end ERealCEnvelope

end Papers.arxiv_2601_11347
