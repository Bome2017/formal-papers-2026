module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.Preliminaries

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convex Envelope and Two-Point Characterization (arXiv:2601.11347)

Formalizes the convex envelope (c-envelope) of real-valued functions on a compact interval $[a, b]$
from Appendix C ("C-envelopes", `\label{app:convex_envelope}`, Lemma 1 `\label{lemma:fc}`) of
Sebastian Arnold and Eugenio Clerico, *"Optimal e-values for testing the mean of a bounded random
variable against a composite alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- **Two-point mixing weight (`0 / 0 = 1` convention)**:
  `twoPointWeight`, `twoPointWeight_def`, `twoPointWeight_self`, `twoPointWeight_of_ne`,
  `twoPointWeight_left`, `twoPointWeight_right`, `twoPointWeight_mem_Icc`,
  `twoPointWeight_convexComb`, `probMean_twoPointIcc_weight`.
- **Real c-envelope and properties**:
  `cEnvelope`, `cEnvelope_def`, `cEnvelope_le_integral_of_integrable`, `cEnvelope_le_self`,
  `cEnvelope_lt_top`, `cEnvelope_ne_top`, `cEnvelope_left_endpoint`, `cEnvelope_right_endpoint`,
  `cEnvelope_congr`, `Monotone.cEnvelope`, `Antitone.cEnvelope`,
  `cEnvelope_eq_self_of_convexOn`, `cEnvelope_eq_self_of_convex`,
  `cEnvelope_eq_linear_of_concaveOn`, `cEnvelope_eq_linear_of_concave`,
  `cEnvelope_eq_twoPoint_sInf`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Appendix C (`\label{app:convex_envelope}`, `\label{eq:deffc}`)**: `cEnvelope`.
- **Appendix C, Lemma 1 (`\label{lemma:fc}`)**:
  `cEnvelope_le_self`, `Monotone.cEnvelope`, `Antitone.cEnvelope`,
  `cEnvelope_eq_self_of_convexOn`, `cEnvelope_eq_linear_of_concaveOn`,
  `cEnvelope_eq_twoPoint_sInf` (`\label{eq:characterization_convex_envelope}`; stated without
  requiring `Measurable f` because `Integrable f Q` in `cEnvelope` already provides
  almost-everywhere measurability).
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Two-point mixing weight -/

section TwoPointWeight

/-- Mixing weight `(x₂ - x) / (x₂ - x₁)` placing mean `x` on `{x₁, x₂}`, using the convention
`0 / 0 = 1` when `x₁ = x₂`. -/
noncomputable def twoPointWeight (x x₁ x₂ : ℝ) : ℝ :=
  if x₁ = x₂ then 1 else (x₂ - x) / (x₂ - x₁)

/-- Definitional expansion of `twoPointWeight`. -/
lemma twoPointWeight_def (x x₁ x₂ : ℝ) :
    twoPointWeight x x₁ x₂ = if x₁ = x₂ then 1 else (x₂ - x) / (x₂ - x₁) := rfl

/-- When the two support points coincide, `twoPointWeight` equals `1`. -/
@[simp, grind =]
lemma twoPointWeight_self (x x₁ : ℝ) : twoPointWeight x x₁ x₁ = 1 := ite_eq_left rfl

/-- Evaluation of `twoPointWeight` for distinct endpoints. -/
lemma twoPointWeight_of_ne (x : ℝ) {x₁ x₂ : ℝ} (h : x₁ ≠ x₂) :
    twoPointWeight x x₁ x₂ = (x₂ - x) / (x₂ - x₁) := ite_eq_right h

/-- At the left support point `x₁`, `twoPointWeight` equals `1`. -/
@[simp, grind =]
lemma twoPointWeight_left (x₁ x₂ : ℝ) : twoPointWeight x₁ x₁ x₂ = 1 := by
  by_cases h : x₁ = x₂
  · simp [h]
  · rw [twoPointWeight_of_ne x₁ h, div_self (sub_ne_zero.mpr (Ne.symm h))]

/-- At the right support point `x₂` with `x₁ ≠ x₂`, `twoPointWeight` equals `0`. -/
@[simp]
lemma twoPointWeight_right {x₁ x₂ : ℝ} (h : x₁ ≠ x₂) : twoPointWeight x₂ x₁ x₂ = 0 := by
  rw [twoPointWeight_of_ne x₂ h, sub_self, zero_div]

/-- Whenever `x₁ ≤ x ≤ x₂`, `twoPointWeight x x₁ x₂` lies in `[0, 1]`. -/
theorem twoPointWeight_mem_Icc {x x₁ x₂ : ℝ} (h₁ : x₁ ≤ x) (h₂ : x ≤ x₂) :
    twoPointWeight x x₁ x₂ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : x₁ = x₂
  · simp [h]
  · rw [twoPointWeight_of_ne x h]
    have hden : 0 < x₂ - x₁ := sub_pos.mpr (lt_of_le_of_ne (h₁.trans h₂) h)
    exact ⟨div_nonneg (sub_nonneg.mpr h₂) hden.le, (div_le_one hden).mpr (sub_le_sub_left h₁ x₂)⟩

/-- Whenever `x₁ ≤ x ≤ x₂`, the two-point convex combination recovers `x`. -/
theorem twoPointWeight_convexComb {x x₁ x₂ : ℝ} (h₁ : x₁ ≤ x) (h₂ : x ≤ x₂) :
    twoPointWeight x x₁ x₂ * x₁ + (1 - twoPointWeight x x₁ x₂) * x₂ = x := by
  by_cases h : x₁ = x₂
  · simp [h, le_antisymm (h₂.trans_eq h.symm) h₁]
  · rw [twoPointWeight_of_ne x h]; field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring

/-- The two-point probability measure with weight `twoPointWeight (x : ℝ) x₁ x₂` has mean
`(x : ℝ)` whenever `x₁ ≤ x ≤ x₂`. -/
theorem probMean_twoPointIcc_weight {a b : ℝ} {x x₁ x₂ : Set.Icc a b} (h₁ : x₁ ≤ x)
    (h₂ : x ≤ x₂) :
    probMean (twoPointIcc (twoPointWeight (x : ℝ) x₁ x₂) (twoPointWeight_mem_Icc h₁ h₂) x₁ x₂) =
      (x : ℝ) := by
  rw [probMean_twoPointIcc]; exact twoPointWeight_convexComb h₁ h₂

end TwoPointWeight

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

/-! ### Real c-envelope and Lemma 1 -/

section CEnvelope

/-- The convex envelope (c-envelope) of `f : Set.Icc a b → ℝ` at `x : Set.Icc a b`, defined as
the infimum of `∫ y, f y ∂Q` over Borel probability measures `Q` on `[a, b]` with mean `x` for
which `f` is `Q`-integrable. -/
noncomputable def cEnvelope {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b) : EReal :=
  sInf { r : EReal | ∃ Q : ProbabilityMeasure (Set.Icc a b),
    Integrable f (Q : Measure (Set.Icc a b)) ∧ probMean Q = (x : ℝ) ∧
    r = ((∫ y, f y ∂(Q : Measure (Set.Icc a b)) : ℝ) : EReal) }

/-- Definitional expansion of `cEnvelope`. -/
lemma cEnvelope_def {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b) :
    cEnvelope f x = sInf { r : EReal | ∃ Q : ProbabilityMeasure (Set.Icc a b),
      Integrable f (Q : Measure (Set.Icc a b)) ∧ probMean Q = (x : ℝ) ∧
      r = ((∫ y, f y ∂(Q : Measure (Set.Icc a b)) : ℝ) : EReal) } := rfl

/-- Congruence under pointwise equality for `cEnvelope`. -/
lemma cEnvelope_congr {a b : ℝ} {f₁ f₂ : Set.Icc a b → ℝ} (h : ∀ x, f₁ x = f₂ x) :
    cEnvelope f₁ = cEnvelope f₂ := by rw [funext h]

/-- `cEnvelope f x` is bounded above by the integral of `f` against any `Q` with mean `x` for
which `f` is `Q`-integrable. -/
theorem cEnvelope_le_integral_of_integrable {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b)
    {Q : ProbabilityMeasure (Set.Icc a b)} (hQ_int : Integrable f (Q : Measure (Set.Icc a b)))
    (hQ_mean : probMean Q = (x : ℝ)) :
    cEnvelope f x ≤ ((∫ y, f y ∂(Q : Measure (Set.Icc a b)) : ℝ) : EReal) :=
  sInf_le ⟨Q, hQ_int, hQ_mean, rfl⟩

/-- The c-envelope of `f` is pointwise dominated by `f`. -/
theorem cEnvelope_le_self {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b) :
    cEnvelope f x ≤ (f x : EReal) := by
  have hle := cEnvelope_le_integral_of_integrable f x (Q := diracIcc x)
    (by rw [toMeasure_diracIcc]; exact integrable_dirac (by simp)) (probMean_diracIcc x)
  rwa [integral_diracIcc] at hle

/-- The c-envelope never attains `⊤`. -/
@[simp] theorem cEnvelope_lt_top {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b) :
    cEnvelope f x < ⊤ := (cEnvelope_le_self f x).trans_lt (EReal.coe_lt_top (f x))

/-- The c-envelope is never equal to `⊤`. -/
@[simp] theorem cEnvelope_ne_top {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b) :
    cEnvelope f x ≠ ⊤ := (cEnvelope_lt_top f x).ne

/-- At the left endpoint `a`, `cEnvelope f` agrees with `f`. -/
@[simp] theorem cEnvelope_left_endpoint {a b : ℝ} (hab : a ≤ b) (f : Set.Icc a b → ℝ) :
    cEnvelope f ⟨a, left_mem_Icc.mpr hab⟩ = (f ⟨a, left_mem_Icc.mpr hab⟩ : EReal) := by
  refine le_antisymm (cEnvelope_le_self f _) (le_sInf ?_); rintro r ⟨Q, _, hQ_mean, rfl⟩
  rw [eq_diracIcc_left_of_probMean_eq hab hQ_mean, integral_diracIcc]

/-- At the right endpoint `b`, `cEnvelope f` agrees with `f`. -/
@[simp] theorem cEnvelope_right_endpoint {a b : ℝ} (hab : a ≤ b) (f : Set.Icc a b → ℝ) :
    cEnvelope f ⟨b, right_mem_Icc.mpr hab⟩ = (f ⟨b, right_mem_Icc.mpr hab⟩ : EReal) := by
  refine le_antisymm (cEnvelope_le_self f _) (le_sInf ?_); rintro r ⟨Q, _, hQ_mean, rfl⟩
  rw [eq_diracIcc_right_of_probMean_eq hab hQ_mean, integral_diracIcc]

private lemma integrable_mixProbMeas_dirac {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {Q : ProbabilityMeasure (Set.Icc a b)} (x₀ : Set.Icc a b) {f : Set.Icc a b → ℝ}
    (hQ : Integrable f (Q : Measure (Set.Icc a b))) :
    Integrable f (mixProbMeas w hw Q (diracIcc x₀) : Measure (Set.Icc a b)) := by
  rw [toMeasure_mixProbMeas]
  exact (hQ.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((by rw [toMeasure_diracIcc]; exact integrable_dirac (by simp) :
      Integrable f (diracIcc x₀ : Measure (Set.Icc a b))).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_mixProbMeas_dirac {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {Q : ProbabilityMeasure (Set.Icc a b)} (x₀ : Set.Icc a b) {f : Set.Icc a b → ℝ}
    (hQ : Integrable f (Q : Measure (Set.Icc a b))) :
    ∫ y, f y ∂(mixProbMeas w hw Q (diracIcc x₀) : Measure (Set.Icc a b)) =
      w * ∫ y, f y ∂(Q : Measure (Set.Icc a b)) + (1 - w) * f x₀ := by
  rw [integral_mixProbMeas hw hQ (by rw [toMeasure_diracIcc]; exact integrable_dirac (by simp)),
    integral_diracIcc]

/-- If `f` is monotone (non-decreasing) on `Set.Icc a b`, then `cEnvelope f` is monotone. -/
theorem Monotone.cEnvelope {a b : ℝ} {f : Set.Icc a b → ℝ} (hf : Monotone f) :
    Monotone (cEnvelope f) := by
  intro x₁ x₂ hx; rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  let x₀ : Set.Icc a b := ⟨a, left_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩
  refine le_sInf ?_; rintro r ⟨Q₂, hQ₂_int, hQ₂_mean, rfl⟩
  obtain ⟨hw, hQ₁_mean⟩ := mix_left_probMean hlt Q₂ hQ₂_mean
  have hmin : f x₀ ≤ ∫ y, f y ∂(Q₂ : Measure (Set.Icc a b)) :=
    (by simp : f x₀ = ∫ _, f x₀ ∂(Q₂ : Measure (Set.Icc a b))).trans_le
      (integral_mono (integrable_const _) hQ₂_int fun y ↦ hf (Subtype.coe_le_coe.mp y.2.1))
  refine (cEnvelope_le_integral_of_integrable f x₁
    (integrable_mixProbMeas_dirac hw x₀ hQ₂_int) hQ₁_mean).trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [integral_mixProbMeas_dirac hw x₀ hQ₂_int]; nlinarith [hw.1, sub_nonneg.mpr hw.2]

/-- If `f` is antitone (non-increasing) on `Set.Icc a b`, then `cEnvelope f` is antitone. -/
theorem Antitone.cEnvelope {a b : ℝ} {f : Set.Icc a b → ℝ} (hf : Antitone f) :
    Antitone (cEnvelope f) := by
  intro x₁ x₂ hx; rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  let x₀ : Set.Icc a b := ⟨b, right_mem_Icc.mpr (x₁.2.1.trans x₁.2.2)⟩
  refine le_sInf ?_; rintro r ⟨Q₁, hQ₁_int, hQ₁_mean, rfl⟩
  obtain ⟨hw, hQ₂_mean⟩ := mix_right_probMean hlt Q₁ hQ₁_mean
  have hmin : f x₀ ≤ ∫ y, f y ∂(Q₁ : Measure (Set.Icc a b)) :=
    (by simp : f x₀ = ∫ _, f x₀ ∂(Q₁ : Measure (Set.Icc a b))).trans_le
      (integral_mono (integrable_const _) hQ₁_int fun y ↦ hf (Subtype.coe_le_coe.mp y.2.2))
  refine (cEnvelope_le_integral_of_integrable f x₂
    (integrable_mixProbMeas_dirac hw x₀ hQ₁_int) hQ₂_mean).trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [integral_mixProbMeas_dirac hw x₀ hQ₁_int]; nlinarith [hw.1, sub_nonneg.mpr hw.2]

/-- If `F : ℝ → ℝ` is convex on `[a, b]` (without any continuity assumption) and agrees with
`f : Set.Icc a b → ℝ`, then `cEnvelope f = f`. -/
theorem cEnvelope_eq_self_of_convexOn {a b : ℝ} {F : ℝ → ℝ} {f : Set.Icc a b → ℝ}
    (hF : ConvexOn ℝ (Set.Icc a b) F) (hf : ∀ y : Set.Icc a b, f y = F y) (x : Set.Icc a b) :
    cEnvelope f x = (f x : EReal) := by
  have hab : a ≤ b := x.2.1.trans x.2.2
  rcases x.2.1.eq_or_lt with hxa | hax
  · rw [show x = ⟨a, left_mem_Icc.mpr hab⟩ from Subtype.ext hxa.symm, cEnvelope_left_endpoint hab]
  rcases x.2.2.eq_or_lt with hxb | hxb
  · rw [show x = ⟨b, right_mem_Icc.mpr hab⟩ from Subtype.ext hxb, cEnvelope_right_endpoint hab]
  obtain ⟨m, hm⟩ := exists_supporting_slope_of_convexOn hF x.2
    ⟨a, left_mem_Icc.mpr hab, hax⟩ ⟨b, right_mem_Icc.mpr hab, hxb⟩
  refine le_antisymm (cEnvelope_le_self f x) (le_sInf ?_)
  rintro r ⟨Q, hQ_int, hQ_mean, rfl⟩; rw [EReal.coe_le_coe_iff]
  calc
    f x = F x := hf x
    _ = ∫ y : Set.Icc a b, (F x + m * ((y : ℝ) - (x : ℝ))) ∂(Q : Measure (Set.Icc a b)) :=
        (integral_affine_sub_eq (F x) m (x : ℝ) hQ_mean).symm
    _ ≤ ∫ y, f y ∂(Q : Measure (Set.Icc a b)) :=
        integral_mono (integrable_affine_sub Q (F x) m (x : ℝ)) hQ_int fun y ↦
          (hf y).symm ▸ hm y y.2

/-- Subtype-convexity form of `cEnvelope_eq_self_of_convexOn`: if `f : Set.Icc a b → ℝ` is
convex on `Set.Icc a b`, then `cEnvelope f x = (f x : EReal)`. -/
theorem cEnvelope_eq_self_of_convex {a b : ℝ} {f : Set.Icc a b → ℝ}
    (hf : ∀ x₁ x₂ : Set.Icc a b, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      ∀ hmem : w * (x₁ : ℝ) + (1 - w) * (x₂ : ℝ) ∈ Set.Icc a b,
        f ⟨w * (x₁ : ℝ) + (1 - w) * (x₂ : ℝ), hmem⟩ ≤ w * f x₁ + (1 - w) * f x₂)
    (x : Set.Icc a b) : cEnvelope f x = (f x : EReal) := by
  classical
  let F : ℝ → ℝ := fun z ↦ if hz : z ∈ Set.Icc a b then f ⟨z, hz⟩ else 0
  have hF : ConvexOn ℝ (Set.Icc a b) F := by
    refine ⟨convex_Icc a b, fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩
    have hv' : v = 1 - u := eq_sub_of_add_eq' huv; subst hv'
    have hcomb_mem : u * y₁ + (1 - u) * y₂ ∈ Set.Icc a b := convex_Icc a b hy₁ hy₂ hu hv huv
    simp only [smul_eq_mul, F, dite_eq_left hy₁, dite_eq_left hy₂, dite_eq_left hcomb_mem]
    exact hf ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ u ⟨hu, sub_nonneg.mp hv⟩ hcomb_mem
  exact cEnvelope_eq_self_of_convexOn hF (fun y ↦ (dite_eq_left y.2).symm) x

private lemma cEnvelope_eq_linear_of_affine_le {a b : ℝ} (hab : a < b) {f : Set.Icc a b → ℝ}
    (haff : ∀ y : Set.Icc a b,
      (b - (y : ℝ)) / (b - a) * f ⟨a, left_mem_Icc.mpr hab.le⟩ +
        ((y : ℝ) - a) / (b - a) * f ⟨b, right_mem_Icc.mpr hab.le⟩ ≤ f y)
    (x : Set.Icc a b) :
    cEnvelope f x =
      (((b - (x : ℝ)) / (b - a) * f ⟨a, left_mem_Icc.mpr hab.le⟩ +
        ((x : ℝ) - a) / (b - a) * f ⟨b, right_mem_Icc.mpr hab.le⟩ : ℝ) : EReal) := by
  let x_a : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let x_b : Set.Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  let w : ℝ := (b - (x : ℝ)) / (b - a); have hden : 0 < b - a := sub_pos.mpr hab
  have hw : w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr x.2.2) hden.le, (div_le_one hden).mpr (sub_le_sub_left x.2.1 b)⟩
  have h1w : 1 - w = ((x : ℝ) - a) / (b - a) := by dsimp only [w]; rw [one_sub_div hden.ne']; ring
  have hle : cEnvelope f x ≤
      (((b - (x : ℝ)) / (b - a) * f x_a + ((x : ℝ) - a) / (b - a) * f x_b : ℝ) : EReal) := by
    let Q₀ := twoPointIcc w hw x_a x_b
    have hQ₀_int : Integrable f (Q₀ : Measure (Set.Icc a b)) := by
      rw [toMeasure_twoPointIcc]
      exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hQ₀_mean : probMean Q₀ = (x : ℝ) := by
      rw [probMean_twoPointIcc, h1w]; change w * a + ((x : ℝ) - a) / (b - a) * b = (x : ℝ)
      dsimp only [w]; field_simp [hden.ne']; ring
    have hQ₀_val := cEnvelope_le_integral_of_integrable f x hQ₀_int hQ₀_mean
    rwa [integral_twoPointIcc, h1w] at hQ₀_val
  refine le_antisymm hle (le_sInf ?_); rintro r ⟨Q, hQ_int, hQ_mean, rfl⟩
  rw [EReal.coe_le_coe_iff]
  exact (integral_linear_interp_eq (f x_a) (f x_b) (x : ℝ) hQ_mean).symm.trans_le
    (integral_mono (integrable_linear_interp Q (f x_a) (f x_b)) hQ_int haff)

/-- If `F : ℝ → ℝ` is concave on `[a, b]` (`a < b`) and agrees with `f : Set.Icc a b → ℝ`, then
`cEnvelope f` is the linear interpolation between `f a` and `f b`. -/
theorem cEnvelope_eq_linear_of_concaveOn {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    {f : Set.Icc a b → ℝ} (hF : ConcaveOn ℝ (Set.Icc a b) F)
    (hf : ∀ y : Set.Icc a b, f y = F y) (x : Set.Icc a b) :
    cEnvelope f x =
      (((b - (x : ℝ)) / (b - a) * f ⟨a, left_mem_Icc.mpr hab.le⟩ +
        ((x : ℝ) - a) / (b - a) * f ⟨b, right_mem_Icc.mpr hab.le⟩ : ℝ) : EReal) := by
  refine cEnvelope_eq_linear_of_affine_le hab (fun y ↦ ?_) x
  have hden : 0 < b - a := sub_pos.mpr hab
  have hcomb : ((b - (y : ℝ)) / (b - a)) • a + (((y : ℝ) - a) / (b - a)) • b = (y : ℝ) := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']; ring
  have hconc := hF.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr y.2.2) hden.le) (div_nonneg (sub_nonneg.mpr y.2.1) hden.le)
    (by rw [← add_div, div_eq_one_iff_eq hden.ne']; ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  rwa [hf ⟨a, left_mem_Icc.mpr hab.le⟩, hf ⟨b, right_mem_Icc.mpr hab.le⟩, hf y]

/-- Subtype-concavity form of `cEnvelope_eq_linear_of_concaveOn`: if `f : Set.Icc a b → ℝ` is
concave on `Set.Icc a b` (`a < b`), then `cEnvelope f` is the linear interpolation between `f a`
and `f b`. -/
theorem cEnvelope_eq_linear_of_concave {a b : ℝ} (hab : a < b) {f : Set.Icc a b → ℝ}
    (hf : ∀ x₁ x₂ : Set.Icc a b, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      ∀ hmem : w * (x₁ : ℝ) + (1 - w) * (x₂ : ℝ) ∈ Set.Icc a b,
        w * f x₁ + (1 - w) * f x₂ ≤ f ⟨w * (x₁ : ℝ) + (1 - w) * (x₂ : ℝ), hmem⟩)
    (x : Set.Icc a b) :
    cEnvelope f x =
      (((b - (x : ℝ)) / (b - a) * f ⟨a, left_mem_Icc.mpr hab.le⟩ +
        ((x : ℝ) - a) / (b - a) * f ⟨b, right_mem_Icc.mpr hab.le⟩ : ℝ) : EReal) := by
  refine cEnvelope_eq_linear_of_affine_le hab (fun y ↦ ?_) x
  have hden : 0 < b - a := sub_pos.mpr hab; let w : ℝ := (b - (y : ℝ)) / (b - a)
  have h1w : 1 - w = ((y : ℝ) - a) / (b - a) := by dsimp only [w]; rw [one_sub_div hden.ne']; ring
  have hcomb : w * a + (1 - w) * b = (y : ℝ) := by
    rw [h1w]; dsimp only [w]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']; ring
  have hmem : w * a + (1 - w) * b ∈ Set.Icc a b := hcomb ▸ y.2
  have hle := hf ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨b, right_mem_Icc.mpr hab.le⟩ w
    ⟨div_nonneg (sub_nonneg.mpr y.2.2) hden.le, (div_le_one hden).mpr (sub_le_sub_left y.2.1 b)⟩
    hmem
  rw [show (⟨w * (⟨a, left_mem_Icc.mpr hab.le⟩ : Set.Icc a b) +
      (1 - w) * (⟨b, right_mem_Icc.mpr hab.le⟩ : Set.Icc a b), hmem⟩ : Set.Icc a b) = y from
    Subtype.ext hcomb] at hle
  rwa [h1w] at hle

/-! #### Two-point characterization (Fubini / conditioning proof) -/

private lemma integral_add_compl_singleton {a b : ℝ} (μ : Measure (Set.Icc a b))
    (x : Set.Icc a b) {g : Set.Icc a b → ℝ} (hg : Integrable g μ) :
    ∫ y in ({x}ᶜ : Set (Set.Icc a b)), g y ∂μ + (μ.real {x}) * g x = ∫ y, g y ∂μ := by
  have hsum := integral_add_compl (measurableSet_singleton x) hg
  have hsing : ∫ y in ({x} : Set (Set.Icc a b)), g y ∂μ = (μ.real {x}) * g x := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      measureReal_def]
  linarith

private lemma measure_ne_zero_of_side_balance {a b : ℝ} {μ : Measure (Set.Icc a b)}
    [IsProbabilityMeasure μ] (x : Set.Icc a b) (hμ_x : μ {x} = 0)
    {S₁ S₂ : Set (Set.Icc a b)} (hS₂_meas : MeasurableSet S₂)
    (hunion : S₁ ∪ S₂ = ({x} : Set (Set.Icc a b))ᶜ)
    {g₁ g₂ : Set.Icc a b → ℝ} (hg₂_int : Integrable g₂ (μ.restrict S₂))
    (hbal : ∫ y in S₁, g₁ y ∂μ = ∫ z in S₂, g₂ z ∂μ) (hg₂_pos : ∀ z ∈ S₂, 0 < g₂ z) :
    μ S₁ ≠ 0 := by
  intro hS₁_0
  have h1_0 : ∫ y in S₁, g₁ y ∂μ = 0 := by
    rw [Measure.restrict_eq_zero.mpr hS₁_0, integral_zero_measure]
  have h2_nn : 0 ≤ᵐ[μ.restrict S₂] g₂ :=
    (ae_restrict_mem hS₂_meas).mono fun z hz ↦ (hg₂_pos z hz).le
  have h2_ae0 := (integral_eq_zero_iff_of_nonneg_ae h2_nn hg₂_int).mp (hbal.symm.trans h1_0)
  have hS₂_0 : μ S₂ = 0 := by
    have h2_false : ∀ᵐ z ∂(μ.restrict S₂), False :=
      (ae_restrict_mem hS₂_meas).mp (h2_ae0.mono fun z hz0 hzS₂ ↦ (hg₂_pos z hzS₂).ne' hz0)
    simpa [Measure.restrict_apply_univ] using ae_iff.mp h2_false
  have huniv : μ Set.univ ≤ μ S₁ + μ S₂ + μ {x} :=
    calc
      μ Set.univ = μ (S₁ ∪ S₂ ∪ {x}) := by rw [hunion, Set.compl_union_self]
      _ ≤ μ (S₁ ∪ S₂) + μ {x} := measure_union_le _ _
      _ ≤ μ S₁ + μ S₂ + μ {x} := add_le_add (measure_union_le _ _) le_rfl
  rw [hS₁_0, hS₂_0, hμ_x, add_zero, add_zero, measure_univ] at huniv
  exact one_ne_zero (le_antisymm huniv bot_le)

private lemma integral_cond_compl_singleton {a b : ℝ} (μ₀ : Measure (Set.Icc a b))
    (x : Set.Icc a b) (hq_lt : μ₀ {x} < 1) {g : Set.Icc a b → ℝ} (hg : Integrable g μ₀) :
    ∫ y, g y ∂((1 - μ₀ {x})⁻¹ • μ₀.restrict {x}ᶜ) =
      (1 - μ₀.real {x})⁻¹ * (∫ y, g y ∂μ₀ - μ₀.real {x} * g x) := by
  have h1q_real : (1 - μ₀ {x}).toReal = 1 - μ₀.real {x} := by
    rw [ENNReal.toReal_sub_of_le hq_lt.le ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]
  have hcompl := integral_add_compl_singleton μ₀ x hg
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, h1q_real]
  congr 1; linarith

private lemma ae_mem_restrict_not_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hS : MeasurableSet S) (hT : μ T = 0) :
    ∀ᵐ y ∂(μ.restrict S), y ∈ S ∧ y ∉ T := by
  refine (ae_restrict_mem hS).and ?_
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_mem_eq] using
    le_antisymm ((Measure.restrict_apply_le S T).trans_eq hT) bot_le

/-- Existence of a two-point combination outside a `Q`-null set `T` with value at most
`∫ y, f y ∂Q`. -/
theorem exists_twoPoint_le_integral {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc a b))
    (T : Set (Set.Icc a b)) (hT : (Q : Measure (Set.Icc a b)) T = 0)
    (f : Set.Icc a b → ℝ) (hf : Integrable f (Q : Measure (Set.Icc a b)))
    (x : Set.Icc a b) (hx : probMean Q = (x : ℝ)) :
    ∃ x₁ x₂ : Set.Icc a b, x₁ ∉ T ∧ x₂ ∉ T ∧ x₁ ≤ x ∧ x ≤ x₂ ∧
      twoPointWeight (x : ℝ) x₁ x₂ * f x₁ + (1 - twoPointWeight (x : ℝ) x₁ x₂) * f x₂ ≤
        ∫ y, f y ∂(Q : Measure (Set.Icc a b)) := by
  let m : ℝ := ∫ y, f y ∂(Q : Measure (Set.Icc a b))
  by_cases hcase : x ∉ T ∧ f x ≤ m
  · exact ⟨x, x, hcase.1, hcase.1, le_rfl, le_rfl, by simpa [twoPointWeight_self] using hcase.2⟩
  have hlt_or_mem : x ∈ T ∨ m < f x := by rwa [not_and_or, not_not, not_le] at hcase
  let μ₀ : Measure (Set.Icc a b) := (Q : Measure (Set.Icc a b))
  have hq_lt : μ₀ {x} < 1 := by
    refine lt_of_le_of_ne ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) fun h1 ↦ ?_
    rcases hlt_or_mem with hxT | hmfx
    · have hle0 : μ₀ {x} ≤ 0 := (measure_mono (Set.singleton_subset_iff.mpr hxT)).trans_eq hT
      simp [h1] at hle0
    · have hcompl : μ₀ ({x}ᶜ) = 0 := by
        rw [measure_compl (measurableSet_singleton x) (measure_ne_top μ₀ _), measure_univ, h1,
          tsub_self]
      have hae : ∀ᵐ y ∂μ₀, y = x := by
        simpa [Set.compl_def, Set.mem_singleton_iff] using ae_iff.mpr hcompl
      have hconst : ∫ _ : Set.Icc a b, f x ∂μ₀ = f x := by
        simp only [integral_const, smul_eq_mul, μ₀, probReal_univ, one_mul]
      have hmeq : m = f x :=
        (integral_congr_ae (hae.mono fun y hy ↦ congrArg f hy)).trans hconst
      exact hmfx.ne hmeq
  have h1q_pos : 0 < 1 - μ₀ {x} := tsub_pos_iff_lt.mpr hq_lt
  have h1q_ne_top : 1 - μ₀ {x} ≠ ⊤ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  let c_e : ℝ≥0∞ := (1 - μ₀ {x})⁻¹; let μ : Measure (Set.Icc a b) := c_e • μ₀.restrict {x}ᶜ
  have hμ_univ : μ Set.univ = 1 := by
    change c_e * (μ₀.restrict {x}ᶜ) Set.univ = 1
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      measure_compl (measurableSet_singleton x) (measure_ne_top μ₀ _), measure_univ]
    exact ENNReal.inv_mul_cancel h1q_pos.ne' h1q_ne_top
  let _ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let Q' : ProbabilityMeasure (Set.Icc a b) := μ.toProbabilityMeasure
  have hμ_x : μ {x} = 0 := by simp [μ, Measure.restrict_apply (measurableSet_singleton x)]
  have hμ_T : μ T = 0 := by
    have hle : μ T ≤ c_e * μ₀ T := by
      simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
    rw [hT, mul_zero] at hle; exact le_antisymm hle bot_le
  have hμ_int : Integrable f μ := hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr h1q_pos.ne')
  have hc_pos : 0 < 1 - μ₀.real {x} := by
    rw [measureReal_def, ← ENNReal.toReal_one,
      ← ENNReal.toReal_sub_of_le hq_lt.le ENNReal.one_ne_top]
    exact ENNReal.toReal_pos h1q_pos.ne' h1q_ne_top
  have hμ_mean : probMean Q' = (x : ℝ) := by
    rw [probMean_def]; change ∫ y : Set.Icc a b, (y : ℝ) ∂μ = (x : ℝ)
    rw [integral_cond_compl_singleton μ₀ x hq_lt (integrable_coe_Icc Q), ← probMean_def, hx,
      show (x : ℝ) - μ₀.real {x} * (x : ℝ) = (1 - μ₀.real {x}) * (x : ℝ) by ring,
      inv_mul_cancel_left₀ hc_pos.ne']
  let m' : ℝ := ∫ y, f y ∂μ
  have hm'_le : m' ≤ m := by
    change ∫ y, f y ∂μ ≤ m; rw [integral_cond_compl_singleton μ₀ x hq_lt hf]
    rcases hlt_or_mem with hxT | hmfx
    · have hq0 : μ₀ {x} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hxT)).trans_eq hT) bot_le
      have hqr0 : μ₀.real {x} = 0 := by rw [measureReal_def, hq0, ENNReal.toReal_zero]
      rw [hqr0, sub_zero, inv_one, one_mul, zero_mul, sub_zero]
    · have hqr_nn : 0 ≤ μ₀.real {x} := measureReal_nonneg; rw [inv_mul_le_iff₀ hc_pos]; nlinarith
  let L : Set (Set.Icc a b) := { y | y < x }; let R : Set (Set.Icc a b) := { z | x < z }
  have hL_meas : MeasurableSet L :=
    (show L = Subtype.val ⁻¹' Set.Iio (x : ℝ) from by ext y; simp [L]) ▸
      measurableSet_Iio.preimage measurable_subtype_coe
  have hR_meas : MeasurableSet R :=
    (show R = Subtype.val ⁻¹' Set.Ioi (x : ℝ) from by ext z; simp [R]) ▸
      measurableSet_Ioi.preimage measurable_subtype_coe
  have hLR_disj : Disjoint L R := Set.disjoint_left.mpr fun _ hy hz ↦ by
    change _ < x at hy; change x < _ at hz; exact lt_asymm hy hz
  have hLR_union : L ∪ R = ({x} : Set (Set.Icc a b))ᶜ := by
    ext y; rcases lt_trichotomy y x with hyx | rfl | hxy
    · simp [L, R, hyx, hyx.ne, hyx.not_gt]
    · simp [L, R]
    · simp [L, R, hxy, hxy.ne', hxy.not_gt]
  have hsplit : ∀ (g : Set.Icc a b → ℝ), Integrable g μ →
      ∫ y in L, g y ∂μ + ∫ z in R, g z ∂μ = ∫ y, g y ∂μ := fun g hg ↦ by
    rw [← setIntegral_union hLR_disj hR_meas hg.integrableOn hg.integrableOn, hLR_union]
    have hsing := integral_add_compl_singleton μ x hg
    rwa [show μ.real {x} = 0 by simp [measureReal_def, hμ_x], zero_mul, add_zero] at hsing
  have hbal : ∫ z in R, ((z : ℝ) - (x : ℝ)) ∂μ = ∫ y in L, ((x : ℝ) - (y : ℝ)) ∂μ := by
    have hmean_split := hsplit (fun y : Set.Icc a b ↦ (y : ℝ) - (x : ℝ))
      ((integrable_coe_Icc Q').sub (integrable_const (x : ℝ)))
    have hmean0 : ∫ y : Set.Icc a b, ((y : ℝ) - (x : ℝ)) ∂μ = 0 := by
      change ∫ y : Set.Icc a b, ((y : ℝ) - (x : ℝ)) ∂(Q' : Measure (Set.Icc a b)) = 0
      rw [integral_sub (integrable_coe_Icc Q') (integrable_const (x : ℝ)), integral_const,
        smul_eq_mul, probReal_univ, one_mul, ← probMean_def, hμ_mean, sub_self]
    have hneg : ∫ y in L, ((x : ℝ) - (y : ℝ)) ∂μ = -∫ y in L, ((y : ℝ) - (x : ℝ)) ∂μ := by
      rw [← integral_neg]; congr 1; ext y; ring
    linarith
  have hL_int : Integrable (fun y : Set.Icc a b ↦ (x : ℝ) - (y : ℝ)) (μ.restrict L) :=
    ((integrable_const (x : ℝ)).sub (integrable_coe_Icc Q')).restrict
  have hR_int : Integrable (fun z : Set.Icc a b ↦ (z : ℝ) - (x : ℝ)) (μ.restrict R) :=
    ((integrable_coe_Icc Q').sub (integrable_const (x : ℝ))).restrict
  have hμL_ne := measure_ne_zero_of_side_balance x hμ_x hR_meas hLR_union hR_int hbal.symm
    (fun _ hz ↦ sub_pos.mpr (Subtype.coe_lt_coe.mpr hz))
  have hμR_ne := measure_ne_zero_of_side_balance x hμ_x hL_meas
    ((Set.union_comm L R) ▸ hLR_union) hL_int hbal
    (fun _ hy ↦ sub_pos.mpr (Subtype.coe_lt_coe.mpr hy))
  let μL := μ.restrict L; let μR := μ.restrict R
  let Φ : Set.Icc a b × Set.Icc a b → ℝ := fun p ↦
    ((p.2 : ℝ) - (x : ℝ)) * (f p.1 - m') + ((x : ℝ) - (p.1 : ℝ)) * (f p.2 - m')
  have h1_int : Integrable (fun p : Set.Icc a b × Set.Icc a b ↦
      (f p.1 - m') * ((p.2 : ℝ) - (x : ℝ))) (μL.prod μR) :=
    (hμ_int.sub (integrable_const m')).restrict.mul_prod hR_int
  have h2_int : Integrable (fun p : Set.Icc a b × Set.Icc a b ↦
      ((x : ℝ) - (p.1 : ℝ)) * (f p.2 - m')) (μL.prod μR) :=
    hL_int.mul_prod (hμ_int.sub (integrable_const m')).restrict
  have hΦ_eq : Φ = fun p ↦ (f p.1 - m') * ((p.2 : ℝ) - (x : ℝ)) +
      ((x : ℝ) - (p.1 : ℝ)) * (f p.2 - m') := by ext p; dsimp only [Φ]; ring
  have hΦ_int : Integrable Φ (μL.prod μR) := hΦ_eq ▸ h1_int.add h2_int
  have hΦ_zero : ∫ p, Φ p ∂(μL.prod μR) = 0 := by
    rw [hΦ_eq, integral_add h1_int h2_int, integral_prod _ h1_int, integral_prod _ h2_int]
    simp_rw [integral_const_mul, integral_mul_const]
    have hfm0 : ∫ y, (f y - m') ∂μ = 0 := by
      rw [integral_sub hμ_int (integrable_const m'), integral_const, smul_eq_mul, probReal_univ,
        one_mul, sub_self]
    have hf_split := (hsplit (fun y ↦ f y - m') (hμ_int.sub (integrable_const m'))).trans hfm0
    rw [← hbal]; linear_combination (∫ z, ((z : ℝ) - (x : ℝ)) ∂μR) * hf_split
  have hprod_ne : μL.prod μR ≠ 0 := by
    intro h0; have h0' : (μL.prod μR) Set.univ = 0 := by simp [h0]
    rw [← Set.univ_prod_univ, Measure.prod_prod] at h0'
    rcases mul_eq_zero.mp h0' with hL0 | hR0
    · exact hμL_ne (by simpa [μL] using hL0)
    · exact hμR_ne (by simpa [μR] using hR0)
  have _ : NeZero (μL.prod μR) := ⟨hprod_ne⟩
  have hex : ∃ y ∈ L, y ∉ T ∧ ∃ z ∈ R, z ∉ T ∧ Φ (y, z) ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hΦ_pos : ∀ᵐ p ∂(μL.prod μR), 0 < Φ p :=
      ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_restrict_not_mem hL_meas hμ_T)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_restrict_not_mem hR_meas hμ_T))).mono
        fun p ⟨⟨hp1L, hp1T⟩, ⟨hp2R, hp2T⟩⟩ ↦ hpos p.1 hp1L hp1T p.2 hp2R hp2T
    have hΦ_ae0 := (integral_eq_zero_iff_of_nonneg_ae (hΦ_pos.mono fun _ h ↦ h.le) hΦ_int).mp
      hΦ_zero
    exact absurd (hΦ_pos.mp (hΦ_ae0.mono fun p hp0 hp_pos ↦ hp_pos.ne' hp0)).exists
      (fun ⟨_, h⟩ ↦ h)
  obtain ⟨y, hyL, hyT, z, hzR, hzT, hΦ_le⟩ := hex
  have hyz_lt : (y : ℝ) < (z : ℝ) := (Subtype.coe_lt_coe.mpr hyL).trans (Subtype.coe_lt_coe.mpr hzR)
  have hden : 0 < (z : ℝ) - (y : ℝ) := sub_pos.mpr hyz_lt
  refine ⟨y, z, hyT, hzT, (Subtype.coe_lt_coe.mpr hyL).le, (Subtype.coe_lt_coe.mpr hzR).le, ?_⟩
  rw [twoPointWeight_of_ne (x : ℝ) hyz_lt.ne, one_sub_div hden.ne']
  have hnum : ((z : ℝ) - (x : ℝ)) * f y + ((x : ℝ) - (y : ℝ)) * f z ≤
      ((z : ℝ) - (y : ℝ)) * m' := by dsimp only [Φ] at hΦ_le; linarith
  calc
    ((z : ℝ) - (x : ℝ)) / ((z : ℝ) - (y : ℝ)) * f y +
        ((z : ℝ) - (y : ℝ) - ((z : ℝ) - (x : ℝ))) / ((z : ℝ) - (y : ℝ)) * f z
      = (((z : ℝ) - (x : ℝ)) * f y + ((x : ℝ) - (y : ℝ)) * f z) / ((z : ℝ) - (y : ℝ)) := by ring
    _ ≤ ((z : ℝ) - (y : ℝ)) * m' / ((z : ℝ) - (y : ℝ)) := div_le_div_of_nonneg_right hnum hden.le
    _ = m' := mul_div_cancel_left₀ m' hden.ne'
    _ ≤ m := hm'_le

/-- Two-point characterization of `cEnvelope`: for any `f : Set.Icc a b → ℝ` and `x : Set.Icc a b`,
`cEnvelope f x` is the infimum over two-point combinations supported on `x₁ ≤ x ≤ x₂`. -/
theorem cEnvelope_eq_twoPoint_sInf {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b) :
    cEnvelope f x = sInf { r : EReal | ∃ x₁ x₂ : Set.Icc a b, x₁ ≤ x ∧ x ≤ x₂ ∧
      r = ((twoPointWeight (x : ℝ) x₁ x₂ * f x₁ +
        (1 - twoPointWeight (x : ℝ) x₁ x₂) * f x₂ : ℝ) : EReal) } := by
  let S₂ : Set EReal := { r : EReal | ∃ x₁ x₂ : Set.Icc a b, x₁ ≤ x ∧ x ≤ x₂ ∧
    r = ((twoPointWeight (x : ℝ) x₁ x₂ * f x₁ +
      (1 - twoPointWeight (x : ℝ) x₁ x₂) * f x₂ : ℝ) : EReal) }
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro r ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    let Q := twoPointIcc (twoPointWeight (x : ℝ) x₁ x₂) (twoPointWeight_mem_Icc hx₁ hx₂) x₁ x₂
    have hQ_int : Integrable f (Q : Measure (Set.Icc a b)) := by
      rw [toMeasure_twoPointIcc]
      exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hle := cEnvelope_le_integral_of_integrable f x hQ_int
      (probMean_twoPointIcc_weight hx₁ hx₂)
    rwa [integral_twoPointIcc] at hle
  · rintro r ⟨Q, hQ_int, hQ_mean, rfl⟩
    obtain ⟨x₁, x₂, _, _, hx₁, hx₂, hle⟩ :=
      exists_twoPoint_le_integral Q ∅ (by simp) f hQ_int x hQ_mean
    exact (sInf_le (s := S₂) ⟨x₁, x₂, hx₁, hx₂, rfl⟩).trans (EReal.coe_le_coe_iff.mpr hle)

end CEnvelope

end Papers.arxiv_2601_11347
