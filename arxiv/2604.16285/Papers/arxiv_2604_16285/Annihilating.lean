module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter T. J. Bradshaw, Marcus Gouveia, Jonte
   R. Hance, "How to unitarily map between any two pure states with a single closed-form
   exponential", arXiv:2604.16285 (v1), https://arxiv.org/abs/2604.16285. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.SpectralProjectors
public import Papers.arxiv_2604_16285.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Annihilating Polynomials and Dichotomy for `t(a; b)`

Formalizes the universal cubic annihilating identity, integrality over `ℂ`, the non-vanishing
dichotomy (`H ≠ 0` vs `H = 0, ω ≠ 0`), eigenvalue factorizations in Case i, and the quadratic
annihilating identity in Case ii (`H = 0`) from Section 4 of `arXiv:2604.16285v1`, recalling
the canonical `PaperLib` theorems.

## Main declarations

- `Papers.«arxiv-2604.16285».unitaryGenerator_cubic_comp`,
  `Papers.«arxiv-2604.16285».aeval_annihilatingPoly`,
  `Papers.«arxiv-2604.16285».isIntegral_unitaryGenerator`.
- `Papers.«arxiv-2604.16285».bigMetric_pos_of_unitaryGenerator_ne_zero`,
  `Papers.«arxiv-2604.16285».symplecticForm_ne_zero_of_bigInner_eq_zero`.
- `Papers.«arxiv-2604.16285».eigOne_add_eigTwo`,
  `Papers.«arxiv-2604.16285».eigOne_mul_eigTwo`,
  `Papers.«arxiv-2604.16285».eigOne_sub_eigTwo`,
  `Papers.«arxiv-2604.16285».quadFactorPoly_eq_factor`,
  `Papers.«arxiv-2604.16285».annihilatingPoly_eq_factor`.
- `Papers.«arxiv-2604.16285».unitaryGenerator_apply_left_of_bigInner_eq_zero`,
  `Papers.«arxiv-2604.16285».unitaryGenerator_quadratic_comp`,
  `Papers.«arxiv-2604.16285».aeval_edgeAnnihilatingPoly`.

## Source correspondence

Formalizes Section 4 (`main.tex`, lines 107–137 and 151–156,
equations (10)–(13) and (16)) without requiring `[CompleteSpace H]`.
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace Polynomial
open scoped ComplexConjugate

section SharedAlgebraHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_self_eq_norm_sq_complex (x : H) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp

/-- When `a ≠ 0` and `H(a, b)² = 0`, `b` equals `(⟪a, b⟫_ℂ / ‖a‖²) • a`. -/
theorem eq_smul_of_bigInnerSq_eq_zero {a b : H} (ha : a ≠ 0)
    (hH : bigInnerSq a b = 0) :
    b = (⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
  have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  let α : ℂ := ⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)
  have hstar : star α = ⟪b, a⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply]
    simp only [α, map_div₀, Complex.conj_ofReal, inner_conj_symm]
  have hinner : ⟪b - α • a, b - α • a⟫_ℂ = 0 := by
    have hH' : (bigInnerSq a b : ℂ) = 0 := by exact_mod_cast hH
    rw [bigInnerSq_eq_inner, inner_self_eq_norm_sq_complex,
      inner_self_eq_norm_sq_complex] at hH'
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, hstar, inner_self_eq_norm_sq_complex]
    dsimp [α]
    field_simp [ha_sq]
    linear_combination hH'
  have hnorm : ‖b - α • a‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    simp
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

/-- `H(a, z • a)² = 0` for any complex scalar `z`. -/
theorem bigInnerSq_smul_right (a : H) (z : ℂ) :
    bigInnerSq a (z • a) = 0 := by
  have h : (bigInnerSq a (z • a) : ℂ) = 0 := by
    rw [bigInnerSq_eq_inner]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply]
    ring
  exact_mod_cast h

/-- If `H(a, b) ≠ 0`, then `a ≠ 0`. -/
theorem bigInner_ne_zero_left_ne_zero {a b : H} (hH : bigInner a b ≠ 0) : a ≠ 0 := by
  rintro rfl
  apply hH
  simp [bigInner_def, bigInnerSq_def]

/-- If `H(a, b) ≠ 0`, then `b ≠ 0`. -/
theorem bigInner_ne_zero_right_ne_zero {a b : H} (hH : bigInner a b ≠ 0) : b ≠ 0 := by
  rintro rfl
  apply hH
  simp [bigInner_def, bigInnerSq_def]

/-- If `H(a, b) = 0`, then `H(a, b)² = 0`. -/
theorem bigInnerSq_eq_zero_of_bigInner_eq_zero {a b : H} (hH : bigInner a b = 0) :
    bigInnerSq a b = 0 := by
  rw [← bigInner_sq, hH, sq, mul_zero]

/-- If `t(a; b) ≠ 0`, then `a ≠ 0`. -/
theorem left_ne_zero_of_unitaryGenerator_ne_zero {a b : H}
    (ht : unitaryGenerator a b ≠ 0) : a ≠ 0 := by
  rintro rfl
  apply ht
  ext c
  simp

/-- If `t(a; b) ≠ 0`, then `b ≠ 0`. -/
theorem right_ne_zero_of_unitaryGenerator_ne_zero {a b : H}
    (ht : unitaryGenerator a b ≠ 0) : b ≠ 0 := by
  rintro rfl
  apply ht
  ext c
  simp

private lemma aeval_C_mul (T : H →L[ℂ] H) (z : ℂ) (p : ℂ[X]) :
    Polynomial.aeval T (C z * p) = z • Polynomial.aeval T p := by
  rw [map_mul, aeval_C, Algebra.smul_def]

/-- Explicit application of `aeval (t(a; b)) (quadFactorPoly a b)` to a vector `c`. -/
theorem aeval_quadFactorPoly_apply (a b c : H) :
    (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) c =
      unitaryGenerator a b (unitaryGenerator a b c) +
        (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b c +
        (bigInnerSq a b : ℂ) • c := by
  rw [quadFactorPoly_def, map_add, map_add, aeval_C_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, add_apply, add_apply, smul_apply, smul_apply,
    one_apply_eq_self, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

end SharedAlgebraHelpers

section CubicAnnihilating

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `t(a; b)` maps every vector into `span ℂ {a, b}`. -/
theorem unitaryGenerator_apply_mem_span (a b c : H) :
    unitaryGenerator a b c ∈ Submodule.span ℂ ({a, b} : Set H) := by
  rw [unitaryGenerator_apply]
  refine Submodule.sub_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma quadFactorPoly_aeval_apply_gen (a b x : H) (hx : x = a ∨ x = b) :
    (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) x = 0 := by
  rw [aeval_quadFactorPoly_apply]
  have hω : 2 * Complex.I * (symplecticForm a b : ℂ) = ⟪b, a⟫_ℂ - ⟪a, b⟫_ℂ := by
    rw [symplecticForm_eq_div_two_I]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
  rw [hω, bigInnerSq_eq_inner]
  rcases hx with rfl | rfl <;>
    · simp only [unitaryGenerator_apply, map_sub, map_smul, smul_sub, smul_smul, sub_smul]
      module

/-- The quadratic factor `x² + 2iωx + H²` annihilates `t(a; b)` on `span ℂ {a, b}`. -/
theorem quadFactorPoly_aeval_apply_mem_span {a b c : H}
    (hc : c ∈ Submodule.span ℂ ({a, b} : Set H)) :
    (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) c = 0 := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    exact quadFactorPoly_aeval_apply_gen a b x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- On the orthogonal complement of `{a, b}`, `t(a; b)² + 2iω t(a; b) + H² I` acts as `H² I`. -/
theorem quadFactorPoly_aeval_apply_ortho {a b c : H}
    (ha : ⟪a, c⟫_ℂ = 0) (hb : ⟪b, c⟫_ℂ = 0) :
    (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) c =
      (bigInnerSq a b : ℂ) • c := by
  have htc : unitaryGenerator a b c = 0 := by
    simp [ha, hb]
  rw [aeval_quadFactorPoly_apply, htc, map_zero, smul_zero, add_zero, zero_add]

/-- The cubic operator identity `t(a; b) ∘ (t(a; b)² + 2iω t(a; b) + H² I) = 0` (eq. (10)). -/
theorem unitaryGenerator_cubic_comp (a b : H) :
    (unitaryGenerator a b).comp
      ((unitaryGenerator a b).comp (unitaryGenerator a b) +
        (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b +
        (bigInnerSq a b : ℂ) • ContinuousLinearMap.id ℂ H) = 0 := by
  ext c
  have h0 := quadFactorPoly_aeval_apply_mem_span (unitaryGenerator_apply_mem_span a b c)
  rw [aeval_quadFactorPoly_apply] at h0
  simpa [ContinuousLinearMap.comp_apply, map_add, map_smul] using h0

/-- `annihilatingPoly a b = x(x² + 2iωx + H²)` annihilates `t(a; b)` on any inner product
space. -/
theorem aeval_annihilatingPoly (a b : H) :
    Polynomial.aeval (unitaryGenerator a b) (annihilatingPoly a b) = 0 :=
  InnerProductSpace.aeval_annihilatingPoly a b

private lemma quadFactorPoly_deg_lt (a b : H) :
    (C (2 * Complex.I * (symplecticForm a b : ℂ)) * X +
      C (bigInnerSq a b : ℂ)).degree < (X ^ 2 : ℂ[X]).degree := by
  have h1 : (C (2 * Complex.I * (symplecticForm a b : ℂ)) * X).degree ≤ 1 := by
    refine (degree_mul_le _ _).trans ?_
    simpa using add_le_add (degree_C_le (a := 2 * Complex.I * (symplecticForm a b : ℂ)))
      (degree_X_le (R := ℂ))
  have h2 : (C (bigInnerSq a b : ℂ)).degree ≤ 0 := degree_C_le
  have h3 : (C (2 * Complex.I * (symplecticForm a b : ℂ)) * X +
      C (bigInnerSq a b : ℂ)).degree ≤ 1 :=
    (degree_add_le _ _).trans (max_le h1 (h2.trans (by decide)))
  rw [degree_X_pow]
  exact lt_of_le_of_lt h3 (by decide)

/-- `quadFactorPoly a b` is monic. -/
theorem quadFactorPoly_monic (a b : H) : (quadFactorPoly a b).Monic := by
  rw [quadFactorPoly_def, add_assoc]
  exact (monic_X_pow 2).add_of_left (quadFactorPoly_deg_lt a b)

/-- `quadFactorPoly a b` has natural degree `2`. -/
theorem quadFactorPoly_natDegree (a b : H) : (quadFactorPoly a b).natDegree = 2 := by
  rw [quadFactorPoly_def, add_assoc, natDegree_add_eq_left_of_degree_lt (quadFactorPoly_deg_lt a b),
    natDegree_X_pow]

/-- `annihilatingPoly a b` is monic. -/
theorem annihilatingPoly_monic (a b : H) : (annihilatingPoly a b).Monic := by
  rw [annihilatingPoly_def]
  exact monic_X.mul (quadFactorPoly_monic a b)

/-- `t(a; b)` is integral over `ℂ`. -/
theorem isIntegral_unitaryGenerator (a b : H) :
    IsIntegral ℂ (unitaryGenerator a b) :=
  ⟨annihilatingPoly a b, annihilatingPoly_monic a b, aeval_annihilatingPoly a b⟩

end CubicAnnihilating

section Dichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `t(a; b) ≠ 0`, then `G(a, b) > 0` and at least one of `H(a, b)` or `ω(a, b)` is
nonzero. -/
theorem bigMetric_pos_of_unitaryGenerator_ne_zero {a b : H} (ht : unitaryGenerator a b ≠ 0) :
    0 < bigMetric a b ∧ (bigInner a b ≠ 0 ∨ symplecticForm a b ≠ 0) := by
  have ha : a ≠ 0 := left_ne_zero_of_unitaryGenerator_ne_zero ht
  have hor : bigInner a b ≠ 0 ∨ symplecticForm a b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hH, hω⟩
    have hHsq : bigInnerSq a b = 0 := bigInnerSq_eq_zero_of_bigInner_eq_zero hH
    have hb : b = ((metricG a b : ℂ) / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
      have h := eq_smul_of_bigInnerSq_eq_zero ha hHsq
      rwa [inner_eq_metricG_sub_I_mul_symplecticForm, hω, Complex.ofReal_zero, mul_zero,
        sub_zero] at h
    apply ht
    ext c
    rw [unitaryGenerator_apply, hb]
    simp only [inner_smul_left, map_div₀, Complex.conj_ofReal, smul_smul, mul_comm, sub_self,
      zero_apply]
  have hsq_pos : 0 < bigMetricSq a b := by
    rw [bigMetricSq_def]
    rcases hor with hH | hω
    · exact add_pos_of_pos_of_nonneg (by rw [← bigInner_sq]; positivity) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (bigInnerSq_nonneg a b) (sq_pos_iff.mpr hω)
  refine ⟨?_, hor⟩
  rw [bigMetric_def]
  exact Real.sqrt_pos.mpr hsq_pos

/-- In the collinear case `H(a, b) = 0` with `t(a; b) ≠ 0`, the symplectic invariant
`ω(a, b) ≠ 0`. -/
theorem symplecticForm_ne_zero_of_bigInner_eq_zero {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    symplecticForm a b ≠ 0 :=
  InnerProductSpace.symplecticForm_ne_zero_of_bigInner_eq_zero hH ht

end Dichotomy

section CaseOneEigenvalues

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `λ₁ + λ₂ = -2iω`. -/
theorem eigOne_add_eigTwo (a b : H) :
    eigOne a b + eigTwo a b = -2 * Complex.I * (symplecticForm a b : ℂ) :=
  InnerProductSpace.eigOne_add_eigTwo a b

/-- `λ₁ * λ₂ = H²`. -/
theorem eigOne_mul_eigTwo (a b : H) :
    eigOne a b * eigTwo a b = (bigInnerSq a b : ℂ) :=
  InnerProductSpace.eigOne_mul_eigTwo a b

/-- `λ₁ - λ₂ = -2iG`. -/
theorem eigOne_sub_eigTwo (a b : H) :
    eigOne a b - eigTwo a b = -2 * Complex.I * (bigMetric a b : ℂ) :=
  InnerProductSpace.eigOne_sub_eigTwo a b

/-- When `H(a, b) ≠ 0`, `G(a, b) > 0`. -/
theorem bigMetric_pos_of_bigInner_ne_zero {a b : H} (hH : bigInner a b ≠ 0) :
    0 < bigMetric a b :=
  InnerProductSpace.bigMetric_pos_of_bigInner_ne_zero hH

/-- When `H(a, b) ≠ 0`, `λ₁ ≠ 0`. -/
theorem eigOne_ne_zero {a b : H} (hH : bigInner a b ≠ 0) : eigOne a b ≠ 0 :=
  InnerProductSpace.eigOne_ne_zero hH

/-- When `H(a, b) ≠ 0`, `λ₂ ≠ 0`. -/
theorem eigTwo_ne_zero {a b : H} (hH : bigInner a b ≠ 0) : eigTwo a b ≠ 0 :=
  InnerProductSpace.eigTwo_ne_zero hH

/-- When `H(a, b) ≠ 0`, `λ₁ ≠ λ₂`. -/
theorem eigOne_ne_eigTwo {a b : H} (hH : bigInner a b ≠ 0) : eigOne a b ≠ eigTwo a b :=
  InnerProductSpace.eigOne_ne_eigTwo hH

/-- `quadFactorPoly a b = (X - C λ₁) * (X - C λ₂)`. -/
theorem quadFactorPoly_eq_factor (a b : H) :
    quadFactorPoly a b = (X - C (eigOne a b)) * (X - C (eigTwo a b)) :=
  InnerProductSpace.quadFactorPoly_eq_factor a b

/-- `annihilatingPoly a b = X * (X - C λ₁) * (X - C λ₂)`. -/
theorem annihilatingPoly_eq_factor (a b : H) :
    annihilatingPoly a b = X * (X - C (eigOne a b)) * (X - C (eigTwo a b)) :=
  InnerProductSpace.annihilatingPoly_eq_factor a b

end CaseOneEigenvalues

section CaseTwoAnnihilating

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `edgeLinearPoly a b = X - C (-2iω)`. -/
theorem edgeLinearPoly_eq_X_sub_C (a b : H) :
    edgeLinearPoly a b = X - C (-2 * Complex.I * (symplecticForm a b : ℂ)) := by
  rw [edgeLinearPoly_def,
    show (-2 * Complex.I * (symplecticForm a b : ℂ)) =
      -(2 * Complex.I * (symplecticForm a b : ℂ)) by ring,
    map_neg, sub_neg_eq_add]

/-- `edgeLinearPoly a b` is monic. -/
theorem edgeLinearPoly_monic (a b : H) : (edgeLinearPoly a b).Monic := by
  rw [edgeLinearPoly_eq_X_sub_C]
  exact monic_X_sub_C _

/-- `edgeAnnihilatingPoly a b` is monic. -/
theorem edgeAnnihilatingPoly_monic (a b : H) : (edgeAnnihilatingPoly a b).Monic := by
  rw [edgeAnnihilatingPoly_def]
  exact monic_X.mul (edgeLinearPoly_monic a b)

/-- In Case ii (`H(a, b) = 0`), `t(a; b) a = -2iω • a`. -/
theorem unitaryGenerator_apply_left_of_bigInner_eq_zero {a b : H} (hH : bigInner a b = 0) :
    unitaryGenerator a b a = (-2 * Complex.I * (symplecticForm a b : ℂ)) • a := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hHsq : bigInnerSq a b = 0 := bigInnerSq_eq_zero_of_bigInner_eq_zero hH
    have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hb : b = (⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := eq_smul_of_bigInnerSq_eq_zero ha hHsq
    have hω : ⟪a, b⟫_ℂ - ⟪b, a⟫_ℂ = -2 * Complex.I * (symplecticForm a b : ℂ) := by
      rw [inner_eq_metricG_sub_I_mul_symplecticForm, inner_eq_metricG_add_I_mul_symplecticForm]
      ring
    rw [unitaryGenerator_apply, inner_self_eq_norm_sq_complex]
    nth_rw 1 [hb]
    rw [smul_smul, mul_div_cancel₀ _ ha_sq, ← sub_smul, hω]

/-- In Case ii (`H(a, b) = 0`), `t(a; b) ∘ (t(a; b) + 2iω I) = 0`. -/
theorem unitaryGenerator_quadratic_comp {a b : H} (hH : bigInner a b = 0) :
    (unitaryGenerator a b).comp
      (unitaryGenerator a b +
        (2 * Complex.I * (symplecticForm a b : ℂ)) • ContinuousLinearMap.id ℂ H) = 0 := by
  by_cases ha : a = 0
  · subst ha
    ext c
    simp
  · have hHsq : bigInnerSq a b = 0 := bigInnerSq_eq_zero_of_bigInner_eq_zero hH
    have hb : b = (⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := eq_smul_of_bigInnerSq_eq_zero ha hHsq
    have hta := unitaryGenerator_apply_left_of_bigInner_eq_zero hH
    ext c
    have htc : unitaryGenerator a b c =
        (⟪a, c⟫_ℂ * (⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) - ⟪b, c⟫_ℂ) • a := by
      rw [unitaryGenerator_apply]
      nth_rw 1 [hb]
      rw [smul_smul, mul_comm ⟪a, c⟫_ℂ, sub_smul]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, zero_apply, map_add, map_smul, htc, hta, smul_smul,
      ← add_smul]
    exact Eq.trans (congrArg (· • a) (by ring)) (zero_smul ℂ a)

/-- `edgeAnnihilatingPoly a b = x(x + 2iω)` annihilates `t(a; b)` whenever `H(a, b) = 0`. -/
theorem aeval_edgeAnnihilatingPoly {a b : H} (hH : bigInner a b = 0) :
    Polynomial.aeval (unitaryGenerator a b) (edgeAnnihilatingPoly a b) = 0 :=
  InnerProductSpace.aeval_edgeAnnihilatingPoly hH

end CaseTwoAnnihilating

end Papers.arxiv_2604_16285
