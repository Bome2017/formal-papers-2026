module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Yiming Liu, Yilun Tang, "On
   the Real Waring Rank of a Biharmonic Form", arXiv:2610.17565,
   https://arxiv.org/abs/2610.17565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_17565.MainCriteria

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.ComputeDegree

/-!
# Explicit Biharmonic Examples and Joint Non-Vacuity Witnesses

Formalizes Section 4.2 of *On the Real Waring Rank of a Biharmonic Form* (`arXiv:2610.17565`,
`documents/section-04.tex`) under standard Lean axioms, together
with concrete degree-`4` and degree-`6` witnesses confirming joint satisfiability of every branch
of `mainTheorem_dge4` and `corollary_realRooted_biharmonic`.

## Main declarations

- Section 4.2, Example 1 (`a = 0`, `b ≠ 0`, `d ≥ 4` and `d ≥ 6`):
  `rank_eq_sub_two_of_biharmonic_coeffA_zero`, `example1_rank_eq_sub_two_of_coeffA_zero`,
  `example1Form`, `example1Form_ranks`.
- Section 4.2, Example 2 (`\label{example:biharmform-1}`, `f₁` of degree `7`, `T = -5`):
  `example2Form`, `example2Form_isHomogeneous`, `example2Form_isBiharmonic`,
  `example2Form_ne_zero`, `example2Form_map_eq`, `example2Form_coeffs`, `example2_paramT`,
  `polyResP_five_neg_five`, `polyResQ_five_neg_five`, `example2_ranks`.
- Section 4.2, Example 3 (`\label{example:biharmform-2}`, `f₂` of degree `8`, `T = 6` common cusp):
  `example3Form`, `example3Form_isHomogeneous`, `example3Form_isBiharmonic`,
  `example3Form_ne_zero`, `example3Form_map_eq`, `example3Form_coeffs`, `example3_paramT`,
  `six_mem_epicycloid_and_hypocycloid_cusp`, `polyResP_six_six`, `polyResQ_six_six`,
  `example3_ranks`.
- Degree-`4` joint non-vacuity witnesses (`b = 0` and `b ≠ 0` branches):
  `quarticHarmonicForm`, `quarticHarmonicForm_ranks_and_realRooted`,
  `quarticNonHarmonicForm`, `quarticNonHarmonicForm_ranks`.

## Source correspondence

`documents/section-04.tex` (`arXiv:2610.17565`):
- Section 4.2, Example 1 (lines 210–216): `example1_rank_eq_sub_two_of_coeffA_zero`.
- Section 4.2, Example 2 (`\label{example:biharmform-1}`, lines 218–242): `example2Form`,
  `polyResP_five_neg_five`, `polyResQ_five_neg_five`, `example2_ranks`.
- Section 4.2, Example 3 (`\label{example:biharmform-2}`, lines 244–267): `example3Form`,
  `six_mem_epicycloid_and_hypocycloid_cusp`, `polyResP_six_six`, `polyResQ_six_six`,
  `example3_ranks`.
-/

public section

namespace Papers.arxiv_2610_17565

open MvPolynomial Set
open scoped Polynomial

/-! ### 1. Algebraic Helpers for Explicit Biharmonic Forms -/

section Helpers

private lemma map_laplacian_ex {p : MvPolynomial (Fin 2) ℝ} :
    (laplacian p).map (algebraMap ℝ ℂ) = laplacian (p.map (algebraMap ℝ ℂ)) := by
  simp only [laplacian_apply, map_sum, pderiv_map]

private lemma isBiharmonic_of_map_eq_biharmonicComplexForm {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    {a b : ℂ} (hmap : f.map (algebraMap ℝ ℂ) = biharmonicComplexForm d a b) :
    IsBiharmonic f := by
  rw [isBiharmonic_iff]
  apply MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [map_laplacian_ex, map_laplacian_ex, map_zero, hmap]
  exact isBiharmonic_iff.mp (isBiharmonic_biharmonicComplexForm d a b)

private lemma coeffs_of_map_eq_biharmonicComplexForm {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 3 ≤ d) (hf : f.IsHomogeneous d) {a b : ℂ}
    (hmap : f.map (algebraMap ℝ ℂ) = biharmonicComplexForm d a b) :
    biharmonicCoeffA d f = a ∧ biharmonicCoeffB d f = b := by
  have hb := isBiharmonic_of_map_eq_biharmonicComplexForm hmap
  rw [eq_biharmonicComplexForm hd hf hb] at hmap
  exact (biharmonicComplexForm_eq_iff hd).mp hmap

private lemma ne_zero_of_coeffB_ne_zero {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hb0 : biharmonicCoeffB d f ≠ 0) : f ≠ 0 := by
  intro h0
  rw [h0, biharmonicCoeffB_zero] at hb0
  exact hb0 rfl

private lemma ne_zero_of_coeffA_ne_zero {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (ha0 : biharmonicCoeffA d f ≠ 0) : f ≠ 0 := by
  intro h0
  rw [h0, biharmonicCoeffA_zero] at ha0
  exact ha0 rfl

private lemma isHomogeneous_C_mul_X0_pow_mul_X1_pow (c : ℝ) (i j : ℕ) :
    (C c * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ i * X 1 ^ j).IsHomogeneous (i + j) := by
  simpa only [zero_add, one_mul] using
    ((isHomogeneous_C (Fin 2) c).mul ((isHomogeneous_X ℝ 0).pow i)).mul
      ((isHomogeneous_X ℝ 1).pow j)

private lemma C_I_sq : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private lemma C_I_cube : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 3 = -C Complex.I := by
  rw [pow_succ, C_I_sq, neg_one_mul]

private lemma C_I_pow_four : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, C_I_sq, neg_sq, one_pow]

private lemma C_I_pow_five : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 5 = C Complex.I := by
  rw [pow_succ, C_I_pow_four, one_mul]

private lemma C_I_pow_six : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 6 = -1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, C_I_sq]; norm_num

private lemma C_I_pow_seven : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 7 = -C Complex.I := by
  rw [pow_succ, C_I_pow_six, neg_one_mul]

private lemma C_I_pow_eight : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 8 = 1 := by
  rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, C_I_sq]; norm_num

end Helpers

/-! ### 2. Example 1 (`a = 0`, `b ≠ 0`, `T_f = 0`) -/

section ExampleOne

/-- Any biharmonic binary form of degree `d ≥ 4` with `biharmonicCoeffA d f = 0` and
`biharmonicCoeffB d f ≠ 0` has `T_f = 0 ∈ regionHDist (d - 2)`, hence `waringRank f d = d - 2`
and `borderRank f d = d - 2`. -/
theorem rank_eq_sub_two_of_biharmonic_coeffA_zero {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 4 ≤ d) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f)
    (ha0 : biharmonicCoeffA d f = 0) (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η = 0 ∧
      (0 : ℂ) ∈ regionHDist (d - 2) ∧
      waringRank f d = d - 2 ∧ borderRank f d = d - 2 := by
  have hf0 : f ≠ 0 := ne_zero_of_coeffB_ne_zero hb0
  have hT0 : biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η = 0 := by
    simp [biharmonicParamT_apply, ha0]
  have hmemD : (0 : ℂ) ∈ regionHDist (d - 2) := zero_mem_regionHDist (by omega)
  have hmemH : (0 : ℂ) ∈ regionH (d - 2) := zero_mem_regionH (by omega)
  have hw := (waringRank_eq_sub_two_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr (hT0.symm ▸ hmemD)
  have hbr := (borderRank_eq_sub_two_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr (hT0.symm ▸ hmemH)
  exact ⟨hT0, hmemD, hw, hbr⟩

/-- **Section 4.2, Example 1 (`6 ≤ d`)**: a nonzero biharmonic binary form `f` of degree `d ≥ 6`
with `a = 0` and `b ≠ 0` satisfies `T_f = 0 ∈ TauCeti.jordanInside (hypocycloidCurve (d - 2))`,
`waringRank f d = d - 2`, and `borderRank f d = d - 2`. -/
theorem example1_rank_eq_sub_two_of_coeffA_zero {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 6 ≤ d) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f)
    (ha0 : biharmonicCoeffA d f = 0) (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η = 0 ∧
      (0 : ℂ) ∈ TauCeti.jordanInside (hypocycloidCurve (d - 2)) ∧
      waringRank f d = d - 2 ∧ borderRank f d = d - 2 := by
  obtain ⟨hT0, _, hw, hbr⟩ :=
    rank_eq_sub_two_of_biharmonic_coeffA_zero (by omega) hf hb ha0 hb0 hη
  exact ⟨hT0, zero_mem_jordanInside_hypocycloidCurve (by omega), hw, hbr⟩

/-- Concrete degree-`6` instance of Section 4.2, Example 1 (`a = 0`, `b = 1`):
`12 x^6 - 60 x^4 y^2 - 60 x^2 y^4 + 12 y^6 = 6 z^5 z̄ + 6 z z̄^5`. -/
noncomputable def example1Form : MvPolynomial (Fin 2) ℝ :=
  C 12 * X 0 ^ 6 - C 60 * X 0 ^ 4 * X 1 ^ 2 - C 60 * X 0 ^ 2 * X 1 ^ 4 + C 12 * X 1 ^ 6

/-- Definitional expansion of `example1Form`. -/
theorem example1Form_def :
    example1Form =
      C 12 * X 0 ^ 6 - C 60 * X 0 ^ 4 * X 1 ^ 2 - C 60 * X 0 ^ 2 * X 1 ^ 4 + C 12 * X 1 ^ 6 := by
  rw [example1Form]

/-- `example1Form` is homogeneous of degree `6`, biharmonic, nonzero, has `a = 0` and `b = 1`,
and satisfies `waringRank example1Form 6 = 4` and `borderRank example1Form 6 = 4`. -/
theorem example1Form_ranks :
    example1Form.IsHomogeneous 6 ∧ IsBiharmonic example1Form ∧ example1Form ≠ 0 ∧
      biharmonicCoeffA 6 example1Form = 0 ∧ biharmonicCoeffB 6 example1Form = 1 ∧
      waringRank example1Form 6 = 4 ∧ borderRank example1Form 6 = 4 := by
  have hhom : example1Form.IsHomogeneous 6 := by
    rw [example1Form_def]
    have h1 : (C 12 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 6).IsHomogeneous 6 := by
      simpa only [pow_zero, mul_one, add_zero] using isHomogeneous_C_mul_X0_pow_mul_X1_pow 12 6 0
    have h2 : (C 60 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 2).IsHomogeneous 6 :=
      isHomogeneous_C_mul_X0_pow_mul_X1_pow 60 4 2
    have h3 : (C 60 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 4).IsHomogeneous 6 :=
      isHomogeneous_C_mul_X0_pow_mul_X1_pow 60 2 4
    have h4 : (C 12 * (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 6).IsHomogeneous 6 := by
      simpa only [pow_zero, mul_one, zero_add] using
        isHomogeneous_C_mul_X0_pow_mul_X1_pow 12 0 6
    exact ((h1.sub h2).sub h3).add h4
  have hmap : example1Form.map (algebraMap ℝ ℂ) = biharmonicComplexForm 6 0 1 := by
    rw [example1Form_def, biharmonicComplexForm_def, zVar_def, zBarVar_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_X, map_ofNat, map_zero, star_zero,
      star_one, mul_one, Nat.cast_ofNat]
    ring_nf
    simp only [C_I_sq, C_I_pow_four, C_I_pow_six]
    ring
  have hb := isBiharmonic_of_map_eq_biharmonicComplexForm hmap
  obtain ⟨ha_eq, hb_eq⟩ := coeffs_of_map_eq_biharmonicComplexForm (by omega) hhom hmap
  have hb0 : biharmonicCoeffB 6 example1Form ≠ 0 := by rw [hb_eq]; exact one_ne_zero
  have hf0 : example1Form ≠ 0 := ne_zero_of_coeffB_ne_zero hb0
  have hη' : Complex.exp (Complex.I * (Real.pi / 4)) ^ (6 - 2) =
      -biharmonicCoeffB 6 example1Form / star (biharmonicCoeffB 6 example1Form) := by
    rw [show 6 - 2 = 4 by omega, ← Complex.exp_nat_mul]
    have harg : ((4 : ℕ) : ℂ) * (Complex.I * (Real.pi / 4)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I, hb_eq, star_one, div_one]
  obtain ⟨_, _, hw, hbr⟩ := example1_rank_eq_sub_two_of_coeffA_zero (by omega) hhom hb ha_eq hb0 hη'
  exact ⟨hhom, hb, hf0, ha_eq, hb_eq, hw, hbr⟩

end ExampleOne

/-! ### 3. Example 2 (`\label{example:biharmform-1}`, `f₁` of Degree `7`, `T = -5`) -/

section ExampleTwo

/-- The degree-`7` biharmonic form of Section 4.2, Example 2 (`\label{example:biharmform-1}`):
`f₁(x, y) = -140 x^6 y + 420 x^4 y^3 - 84 x^2 y^5 - 4 y^7`. -/
noncomputable def example2Form : MvPolynomial (Fin 2) ℝ :=
  C (-140) * X 0 ^ 6 * X 1 + C 420 * X 0 ^ 4 * X 1 ^ 3 -
    C 84 * X 0 ^ 2 * X 1 ^ 5 - C 4 * X 1 ^ 7

/-- Definitional expansion of `example2Form`. -/
theorem example2Form_def :
    example2Form =
      C (-140) * X 0 ^ 6 * X 1 + C 420 * X 0 ^ 4 * X 1 ^ 3 -
        C 84 * X 0 ^ 2 * X 1 ^ 5 - C 4 * X 1 ^ 7 := by
  rw [example2Form]

/-- `example2Form` is homogeneous of degree `7`. -/
theorem example2Form_isHomogeneous : example2Form.IsHomogeneous 7 := by
  rw [example2Form_def]
  have h1 : (C (-140) * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 6 * X 1).IsHomogeneous 7 := by
    simpa only [pow_one] using isHomogeneous_C_mul_X0_pow_mul_X1_pow (-140) 6 1
  have h2 :
      (C 420 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 3).IsHomogeneous 7 :=
    isHomogeneous_C_mul_X0_pow_mul_X1_pow 420 4 3
  have h3 : (C 84 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 5).IsHomogeneous 7 :=
    isHomogeneous_C_mul_X0_pow_mul_X1_pow 84 2 5
  have h4 : (C 4 * (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 7).IsHomogeneous 7 := by
    simpa only [pow_zero, mul_one, zero_add] using isHomogeneous_C_mul_X0_pow_mul_X1_pow 4 0 7
  exact ((h1.add h2).sub h3).sub h4

/-- Complex coordinate normal form of `example2Form`:
`f₁ = 5 i z^7 - 5 i z̄^7 + 7 i z^6 z̄ - 7 i z z̄^6`. -/
theorem example2Form_map_eq :
    example2Form.map (algebraMap ℝ ℂ) = biharmonicComplexForm 7 (5 * Complex.I) Complex.I := by
  rw [example2Form_def, biharmonicComplexForm_def, zVar_def, zBarVar_def]
  have hs1 : star (5 * Complex.I) = -5 * Complex.I := by simp
  have hs2 : star Complex.I = -Complex.I := by simp
  rw [hs1, hs2]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_X, map_ofNat, Nat.cast_ofNat]
  ring_nf
  simp only [C_I_sq, C_I_pow_four, C_I_pow_six, C_I_pow_eight]
  ring

/-- `example2Form` is biharmonic. -/
theorem example2Form_isBiharmonic : IsBiharmonic example2Form :=
  isBiharmonic_of_map_eq_biharmonicComplexForm example2Form_map_eq

/-- Complex coefficients `(a, b) = (5 i, i)` of `example2Form`. -/
theorem example2Form_coeffs :
    biharmonicCoeffA 7 example2Form = 5 * Complex.I ∧
      biharmonicCoeffB 7 example2Form = Complex.I :=
  coeffs_of_map_eq_biharmonicComplexForm (by omega) example2Form_isHomogeneous example2Form_map_eq

/-- `example2Form` is nonzero. -/
theorem example2Form_ne_zero : example2Form ≠ 0 := by
  apply ne_zero_of_coeffB_ne_zero (d := 7)
  rw [example2Form_coeffs.2]
  exact Complex.I_ne_zero

/-- Root choice `η = 1` and parameter `T_{f₁} = -5` in Section 4.2, Example 2. -/
theorem example2_paramT :
    (1 : ℂ) ^ (7 - 2) =
        -biharmonicCoeffB 7 example2Form / star (biharmonicCoeffB 7 example2Form) ∧
      biharmonicParamT (biharmonicCoeffA 7 example2Form) (biharmonicCoeffB 7 example2Form) 1 =
        -5 := by
  rw [example2Form_coeffs.1, example2Form_coeffs.2]
  have hstar : star Complex.I = -Complex.I := by simp
  constructor
  · rw [hstar, neg_div_neg_eq, div_self Complex.I_ne_zero, one_pow]
  · simp only [biharmonicParamT_apply, mul_one]
    field_simp [Complex.I_ne_zero]

private noncomputable def pEx2 : ℤ[X] :=
  Polynomial.X ^ 6 - 6 * Polynomial.X - 5

private noncomputable def pSharpEx2 : ℤ[X] :=
  -5 * Polynomial.X ^ 6 - 6 * Polynomial.X ^ 5 + 1

private noncomputable def r5Ex2 : ℤ[X] :=
  Polynomial.X ^ 5 + 5 * Polynomial.X + 4

private noncomputable def qEx2 : ℤ[X] :=
  4 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 4 + 1

private noncomputable def r4Ex2 : ℤ[X] :=
  Polynomial.X ^ 4 - 4 * Polynomial.X - 3

private lemma resultant_X_add_one_sq {g : ℤ[X]} {n : ℕ} (hg : g.natDegree ≤ n) :
    ((Polynomial.X + 1 : ℤ[X]) ^ 2).resultant g 2 n = g.eval (-1) ^ 2 := by
  have h1 : (Polynomial.X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  rw [sq]
  conv_lhs =>
    rw [show (2 : ℕ) = (Polynomial.X + 1 : ℤ[X]).natDegree +
        (Polynomial.X + 1 : ℤ[X]).natDegree by rw [h1],
      Polynomial.resultant_mul_left (Polynomial.X + 1) (Polynomial.X + 1) g n hg, h1,
      show (Polynomial.X + 1 : ℤ[X]) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.resultant_X_add_C_left g n 1 hg]
  rw [← sq]

private lemma r5Ex2_deg : r5Ex2.natDegree ≤ 5 := by
  dsimp only [r5Ex2]; compute_degree!

private lemma r4Ex2_deg : r4Ex2.natDegree ≤ 4 := by
  dsimp only [r4Ex2]; compute_degree!

private lemma pEx2_deg : pEx2.natDegree ≤ 6 := by
  dsimp only [pEx2]; compute_degree!

private lemma X_add_one_sq_deg : ((Polynomial.X + 1 : ℤ[X]) ^ 2).natDegree ≤ 2 := by
  compute_degree!

private lemma X_deg_le_one : (Polynomial.X : ℤ[X]).natDegree ≤ 1 := by
  compute_degree!

private lemma resultant_pEx2 :
    pEx2.resultant pSharpEx2 6 6 = -583200000 := by
  have hsplit1 : pSharpEx2 = Polynomial.C (-6) * r5Ex2 + pEx2 * Polynomial.C (-5) := by
    dsimp only [pSharpEx2, r5Ex2, pEx2]
    simp only [map_neg, map_ofNat]
    ring
  have hsplit2 : pEx2 = Polynomial.C (-5) * (Polynomial.X + 1) ^ 2 + r5Ex2 * Polynomial.X := by
    dsimp only [pEx2, r5Ex2]
    simp only [map_neg, map_ofNat]
    ring
  have hp6 : pEx2.coeff 6 = 1 := by
    dsimp only [pEx2]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hr5 : r5Ex2.coeff 5 = 1 := by
    dsimp only [r5Ex2]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have heval : r5Ex2.eval (-1) = -2 := by
    dsimp only [r5Ex2]
    norm_num
  have hdeg0 : (Polynomial.C (-5 : ℤ)).natDegree + 6 ≤ 6 := by simp
  have hdegX : (Polynomial.X : ℤ[X]).natDegree + 5 ≤ 6 := by
    have := X_deg_le_one; omega
  calc pEx2.resultant pSharpEx2 6 6
      = pEx2.resultant (Polynomial.C (-6) * r5Ex2) 6 6 := by
          rw [hsplit1, Polynomial.resultant_add_mul_right _ _ _ _ _ hdeg0 pEx2_deg]
    _ = (-6) ^ 6 * pEx2.resultant r5Ex2 6 6 := Polynomial.resultant_C_mul_right _ _ _ _ _
    _ = (-6) ^ 6 * pEx2.resultant r5Ex2 6 5 := by
          rw [show (6 : ℕ) = 5 + 1 by rfl,
            Polynomial.resultant_add_right_deg pEx2 r5Ex2 6 5 1 r5Ex2_deg, hp6, one_pow, one_mul]
    _ = (-6) ^ 6 * (Polynomial.C (-5) * (Polynomial.X + 1) ^ 2).resultant r5Ex2 6 5 := by
          conv_lhs => rw [hsplit2]
          rw [Polynomial.resultant_add_mul_left _ _ _ _ _ hdegX r5Ex2_deg]
    _ = (-6) ^ 6 * ((-5) ^ 5 * ((Polynomial.X + 1) ^ 2).resultant r5Ex2 6 5) := by
          rw [Polynomial.resultant_C_mul_left]
    _ = (-6) ^ 6 * ((-5) ^ 5 * ((Polynomial.X + 1) ^ 2).resultant r5Ex2 2 5) := by
          rw [show (6 : ℕ) = 2 + 4 by rfl,
            Polynomial.resultant_add_left_deg _ _ _ _ _ X_add_one_sq_deg, hr5, one_pow, mul_one,
            show (-1 : ℤ) ^ (5 * 4) = 1 by norm_num, one_mul]
    _ = (-6) ^ 6 * ((-5) ^ 5 * (r5Ex2.eval (-1)) ^ 2) := by
          rw [resultant_X_add_one_sq r5Ex2_deg]
    _ = -583200000 := by rw [heval]; norm_num

private lemma resultant_qEx2 :
    qEx2.resultant r5Ex2 5 5 = -3200000 := by
  have hsplit1 : qEx2 = Polynomial.C 5 * r4Ex2 + r5Ex2 * Polynomial.C 4 := by
    dsimp only [qEx2, r4Ex2, r5Ex2]
    simp only [map_ofNat]
    ring
  have hsplit2 : r5Ex2 = Polynomial.C 4 * (Polynomial.X + 1) ^ 2 + r4Ex2 * Polynomial.X := by
    dsimp only [r5Ex2, r4Ex2]
    simp only [map_ofNat]
    ring
  have hr5 : r5Ex2.coeff 5 = 1 := by
    dsimp only [r5Ex2]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hr4 : r4Ex2.coeff 4 = 1 := by
    dsimp only [r4Ex2]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have heval : r4Ex2.eval (-1) = 2 := by
    dsimp only [r4Ex2]
    norm_num
  have hdeg0 : (Polynomial.C (4 : ℤ)).natDegree + 5 ≤ 5 := by simp
  have hdegX : (Polynomial.X : ℤ[X]).natDegree + 4 ≤ 5 := by
    have := X_deg_le_one; omega
  calc qEx2.resultant r5Ex2 5 5
      = (Polynomial.C 5 * r4Ex2).resultant r5Ex2 5 5 := by
          rw [hsplit1, Polynomial.resultant_add_mul_left _ _ _ _ _ hdeg0 r5Ex2_deg]
    _ = 5 ^ 5 * r4Ex2.resultant r5Ex2 5 5 := Polynomial.resultant_C_mul_left _ _ _ _ _
    _ = 5 ^ 5 * (-1 * r4Ex2.resultant r5Ex2 4 5) := by
          rw [show (5 : ℕ) = 4 + 1 by rfl,
            Polynomial.resultant_add_left_deg _ _ _ _ _ r4Ex2_deg, hr5, one_pow, mul_one,
            show (-1 : ℤ) ^ (5 * 1) = -1 by norm_num]
    _ = 5 ^ 5 * (-1 * r4Ex2.resultant (Polynomial.C 4 * (Polynomial.X + 1) ^ 2) 4 5) := by
          conv_lhs => rw [hsplit2]
          rw [Polynomial.resultant_add_mul_right _ _ _ _ _ hdegX r4Ex2_deg]
    _ = 5 ^ 5 * (-1 * (4 ^ 4 * r4Ex2.resultant ((Polynomial.X + 1) ^ 2) 4 5)) := by
          rw [Polynomial.resultant_C_mul_right]
    _ = 5 ^ 5 * (-1 * (4 ^ 4 * r4Ex2.resultant ((Polynomial.X + 1) ^ 2) 4 2)) := by
          rw [show (5 : ℕ) = 2 + 3 by rfl,
            Polynomial.resultant_add_right_deg r4Ex2 ((Polynomial.X + 1) ^ 2) 4 2 3
              X_add_one_sq_deg,
            hr4, one_pow, one_mul]
    _ = 5 ^ 5 * (-1 * (4 ^ 4 * ((Polynomial.X + 1) ^ 2).resultant r4Ex2 2 4)) := by
          rw [Polynomial.resultant_comm, show (-1 : ℤ) ^ (4 * 2) = 1 by norm_num, one_mul]
    _ = 5 ^ 5 * (-1 * (4 ^ 4 * (r4Ex2.eval (-1)) ^ 2)) := by
          rw [resultant_X_add_one_sq r4Ex2_deg]
    _ = -3200000 := by rw [heval]; norm_num

/-- Exact resultant value `polyResP 5 (-5) = -583200000`, giving
`(-1) ^ 5 * polyResP 5 (-5) = 583200000 > 0` in Section 4.2, Example 2. -/
theorem polyResP_five_neg_five :
    polyResP 5 (-5) = -583200000 ∧ (-1 : ℝ) ^ 5 * polyResP 5 (-5) = 583200000 := by
  have hp_map : pEx2.map (Int.castRingHom ℂ) = polyP 5 (-5) := by
    dsimp only [pEx2]
    rw [polyP_def]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_ofNat]
    norm_num
    simp only [map_ofNat]
    ring
  have hps_map : pSharpEx2.map (Int.castRingHom ℂ) = conjRecipP 5 (-5) := by
    dsimp only [pSharpEx2]
    rw [conjRecipP_eq (by omega)]
    have hstar : star (-5 : ℂ) = -5 := by simp
    rw [hstar]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
    norm_num
    simp only [map_ofNat]
  have hres : (polyP 5 (-5)).resultant (conjRecipP 5 (-5)) (5 + 1) (5 + 1) = (-583200000 : ℂ) := by
    rw [← hp_map, ← hps_map, show (5 + 1 : ℕ) = 6 by rfl, Polynomial.resultant_map_map,
      resultant_pEx2]
    norm_num
  have hval : polyResP 5 (-5) = -583200000 := by
    rw [polyResP_def, hres]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Exact resultant value `polyResQ 5 (-5) = -3200000 < 0` in Section 4.2, Example 2. -/
theorem polyResQ_five_neg_five : polyResQ 5 (-5) = -3200000 := by
  have hq_map : qEx2.map (Int.castRingHom ℂ) = polyQ 5 (-5) := by
    dsimp only [qEx2]
    rw [polyQ_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one]
    norm_num
    simp only [map_ofNat]
  have hqs_map : r5Ex2.map (Int.castRingHom ℂ) = conjRecipQ 5 (-5) := by
    dsimp only [r5Ex2]
    rw [conjRecipQ_eq (by omega)]
    have hstar : star (-5 : ℂ) = -5 := by simp
    rw [hstar]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_ofNat]
    norm_num
    simp only [map_ofNat]
  have hres : (polyQ 5 (-5)).resultant (conjRecipQ 5 (-5)) 5 5 = (-3200000 : ℂ) := by
    rw [← hq_map, ← hqs_map, Polynomial.resultant_map_map, resultant_qEx2]
    norm_num
  rw [polyResQ_def, hres]
  norm_num

/-- **Section 4.2, Example 2 (`\label{example:biharmform-1}`)**:
`waringRank example2Form 7 = 6`, `borderRank example2Form 7 = 6`, and `example2Form` is not
real-rooted. -/
theorem example2_ranks :
    waringRank example2Form 7 = 6 ∧ borderRank example2Form 7 = 6 ∧
      ¬ IsRealRooted example2Form 7 := by
  obtain ⟨hη, hT⟩ := example2_paramT
  have hmain := (mainTheorem_dge4 (by omega : 4 ≤ 7) example2Form_isHomogeneous
    example2Form_ne_zero example2Form_isBiharmonic).2.2 (by omega)
    (by rw [example2Form_coeffs.2]; exact Complex.I_ne_zero) hη
  have hcorr := corollary_realRooted_biharmonic (by omega : 4 ≤ 7) example2Form_isHomogeneous
    example2Form_ne_zero example2Form_isBiharmonic (fun _ ↦ hη)
  dsimp only at hmain hcorr
  rw [hT, show (7 - 2 : ℕ) = 5 by omega, polyResP_five_neg_five.2] at hmain hcorr
  rw [show (7 - 1 : ℕ) = 6 by omega, polyResQ_five_neg_five] at hmain
  refine ⟨hmain.1.2.1.mpr ⟨by norm_num, by norm_num⟩,
    hmain.2.2.1.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hcorr, example2Form_coeffs.2]
  rintro (h | ⟨_, hle⟩)
  · exact Complex.I_ne_zero h
  · linarith

end ExampleTwo

/-! ### 4. Example 3 (`\label{example:biharmform-2}`, `f₂` of Degree `8`, Common Cusp `T = 6`) -/

section ExampleThree

/-- The degree-`8` biharmonic form of Section 4.2, Example 3 (`\label{example:biharmform-2}`):
`f₂(x, y) = -448 x^5 y^3 + 896 x^3 y^5 - 192 x y^7`. -/
noncomputable def example3Form : MvPolynomial (Fin 2) ℝ :=
  C (-448) * X 0 ^ 5 * X 1 ^ 3 + C 896 * X 0 ^ 3 * X 1 ^ 5 - C 192 * X 0 * X 1 ^ 7

/-- Definitional expansion of `example3Form`. -/
theorem example3Form_def :
    example3Form =
      C (-448) * X 0 ^ 5 * X 1 ^ 3 + C 896 * X 0 ^ 3 * X 1 ^ 5 - C 192 * X 0 * X 1 ^ 7 := by
  rw [example3Form]

/-- `example3Form` is homogeneous of degree `8`. -/
theorem example3Form_isHomogeneous : example3Form.IsHomogeneous 8 := by
  rw [example3Form_def]
  have h1 : (C (-448) * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 5 * X 1 ^ 3).IsHomogeneous 8 :=
    isHomogeneous_C_mul_X0_pow_mul_X1_pow (-448) 5 3
  have h2 : (C 896 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3 * X 1 ^ 5).IsHomogeneous 8 :=
    isHomogeneous_C_mul_X0_pow_mul_X1_pow 896 3 5
  have h3 : (C 192 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) * X 1 ^ 7).IsHomogeneous 8 := by
    simpa only [pow_one] using isHomogeneous_C_mul_X0_pow_mul_X1_pow 192 1 7
  exact (h1.add h2).sub h3

/-- Complex coordinate normal form of `example3Form`:
`f₂ = -6 i z^8 + 6 i z̄^8 + 8 i z^7 z̄ - 8 i z z̄^7`. -/
theorem example3Form_map_eq :
    example3Form.map (algebraMap ℝ ℂ) = biharmonicComplexForm 8 (-6 * Complex.I) Complex.I := by
  rw [example3Form_def, biharmonicComplexForm_def, zVar_def, zBarVar_def]
  have hs1 : star (-6 * Complex.I) = 6 * Complex.I := by simp
  have hs2 : star Complex.I = -Complex.I := by simp
  rw [hs1, hs2]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_X, map_ofNat, Nat.cast_ofNat]
  ring_nf
  simp only [C_I_pow_four, C_I_pow_six, C_I_pow_eight]
  ring

/-- `example3Form` is biharmonic. -/
theorem example3Form_isBiharmonic : IsBiharmonic example3Form :=
  isBiharmonic_of_map_eq_biharmonicComplexForm example3Form_map_eq

/-- Complex coefficients `(a, b) = (-6 i, i)` of `example3Form`. -/
theorem example3Form_coeffs :
    biharmonicCoeffA 8 example3Form = -6 * Complex.I ∧
      biharmonicCoeffB 8 example3Form = Complex.I :=
  coeffs_of_map_eq_biharmonicComplexForm (by omega) example3Form_isHomogeneous example3Form_map_eq

/-- `example3Form` is nonzero. -/
theorem example3Form_ne_zero : example3Form ≠ 0 := by
  apply ne_zero_of_coeffB_ne_zero (d := 8)
  rw [example3Form_coeffs.2]
  exact Complex.I_ne_zero

/-- Root choice `η = 1` and parameter `T_{f₂} = 6` in Section 4.2, Example 3. -/
theorem example3_paramT :
    (1 : ℂ) ^ (8 - 2) =
        -biharmonicCoeffB 8 example3Form / star (biharmonicCoeffB 8 example3Form) ∧
      biharmonicParamT (biharmonicCoeffA 8 example3Form) (biharmonicCoeffB 8 example3Form) 1 =
        6 := by
  rw [example3Form_coeffs.1, example3Form_coeffs.2]
  have hstar : star Complex.I = -Complex.I := by simp
  constructor
  · rw [hstar, neg_div_neg_eq, div_self Complex.I_ne_zero, one_pow]
  · simp only [biharmonicParamT_apply, mul_one]
    field_simp [Complex.I_ne_zero]

private lemma hasDerivAt_exp_const_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (c * x)) (Complex.exp (c * t) * c) t :=
  (Complex.hasDerivAt_exp (c * t)).comp t <| by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      (hasDerivAt_id t).ofReal_comp.const_mul c

/-- `6` is a common cusp of `epicycloidCurve 6` and `hypocycloidCurve 6` (realized at parameter
`t = 0`, where both parametrizations take value `6` with vanishing derivative). -/
theorem six_mem_epicycloid_and_hypocycloid_cusp :
    epicycloidParam 6 0 = 6 ∧ hypocycloidParam 6 0 = 6 ∧
      HasDerivAt (epicycloidParam 6) 0 0 ∧ HasDerivAt (hypocycloidParam 6) 0 0 ∧
      (6 : ℂ) ∈ epicycloidCurve 6 ∧ (6 : ℂ) ∈ hypocycloidCurve 6 := by
  have hevalE : epicycloidParam 6 0 = 6 := by
    rw [epicycloidParam_apply]; norm_num
  have hevalH : hypocycloidParam 6 0 = 6 := by
    rw [hypocycloidParam_apply]; norm_num
  have hE_deriv : HasDerivAt (epicycloidParam 6) 0 0 := by
    have h1 := ((hasDerivAt_exp_const_mul_ofReal Complex.I 0).const_mul ((6 : ℂ) + 1)).fun_sub
      (hasDerivAt_exp_const_mul_ofReal (Complex.I * ((6 : ℂ) + 1)) 0)
    have hfun : (fun t : ℝ ↦ ((6 : ℂ) + 1) * Complex.exp (Complex.I * t) -
        Complex.exp (Complex.I * ((6 : ℂ) + 1) * t)) = epicycloidParam 6 := by
      ext t; rw [epicycloidParam_apply]; push_cast; ring
    have hval : ((6 : ℂ) + 1) * (Complex.exp (Complex.I * ↑(0 : ℝ)) * Complex.I) -
        Complex.exp (Complex.I * ((6 : ℂ) + 1) * ↑(0 : ℝ)) * (Complex.I * ((6 : ℂ) + 1)) = 0 := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; ring
    rw [hfun] at h1
    simpa only [hval] using h1
  have hH_deriv : HasDerivAt (hypocycloidParam 6) 0 0 := by
    have h1 := ((hasDerivAt_exp_const_mul_ofReal Complex.I 0).const_mul ((6 : ℂ) - 1)).fun_add
      (hasDerivAt_exp_const_mul_ofReal (-(Complex.I * ((6 - 1 : ℕ) : ℂ))) 0)
    have hfun : (fun t : ℝ ↦ ((6 : ℂ) - 1) * Complex.exp (Complex.I * t) +
        Complex.exp (-(Complex.I * ((6 - 1 : ℕ) : ℂ)) * t)) = hypocycloidParam 6 := by
      ext t; rw [hypocycloidParam_apply]; push_cast; ring_nf
    have hval : ((6 : ℂ) - 1) * (Complex.exp (Complex.I * ↑(0 : ℝ)) * Complex.I) +
        Complex.exp (-(Complex.I * ((6 - 1 : ℕ) : ℂ)) * ↑(0 : ℝ)) *
          -(Complex.I * ((6 - 1 : ℕ) : ℂ)) = 0 := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; norm_num; ring
    rw [hfun] at h1
    simpa only [hval] using h1
  exact ⟨hevalE, hevalH, hE_deriv, hH_deriv,
    epicycloidCurve_def 6 ▸ ⟨0, hevalE⟩, hypocycloidCurve_def 6 ▸ ⟨0, hevalH⟩⟩

/-- Both resultants vanish at the common cusp `T = 6`: `polyResP 6 6 = 0`. -/
theorem polyResP_six_six : polyResP 6 6 = 0 :=
  (polyResP_eq_zero_iff_mem_epicycloidCurve (by omega) 6).mpr
    six_mem_epicycloid_and_hypocycloid_cusp.2.2.2.2.1

/-- Both resultants vanish at the common cusp `T = 6`: `polyResQ 6 6 = 0`. -/
theorem polyResQ_six_six : polyResQ 6 6 = 0 :=
  (polyResQ_eq_zero_iff_mem_hypocycloidCurve (by omega) 6).mpr
    six_mem_epicycloid_and_hypocycloid_cusp.2.2.2.2.2

/-- **Section 4.2, Example 3 (`\label{example:biharmform-2}`)**:
`waringRank example3Form 8 = 8`, `borderRank example3Form 8 = 6`, and `example3Form` is
real-rooted. -/
theorem example3_ranks :
    waringRank example3Form 8 = 8 ∧ borderRank example3Form 8 = 6 ∧
      IsRealRooted example3Form 8 := by
  obtain ⟨hη, hT⟩ := example3_paramT
  have hmain := (mainTheorem_dge4 (by omega : 4 ≤ 8) example3Form_isHomogeneous
    example3Form_ne_zero example3Form_isBiharmonic).2.2 (by omega)
    (by rw [example3Form_coeffs.2]; exact Complex.I_ne_zero) hη
  have hcorr := corollary_realRooted_biharmonic (by omega : 4 ≤ 8) example3Form_isHomogeneous
    example3Form_ne_zero example3Form_isBiharmonic (fun _ ↦ hη)
  dsimp only at hmain hcorr
  rw [hT, show (8 - 2 : ℕ) = 6 by omega, polyResP_six_six] at hmain hcorr
  rw [polyResQ_six_six] at hmain
  refine ⟨hmain.1.2.2.mpr (by norm_num), hmain.2.1.mpr (by norm_num), ?_⟩
  rw [hcorr]
  exact Or.inr ⟨by rw [example3Form_coeffs.2]; exact Complex.I_ne_zero, by norm_num⟩

end ExampleThree

/-! ### 5. Degree-4 Joint Non-Vacuity Witnesses -/

section QuarticWitnesses

/-- Degree-`4` harmonic binary form `x^4 - 6 x^2 y^2 + y^4 = (z^4 + z̄^4) / 2` (`a = 1/2`, `b = 0`).
-/
noncomputable def quarticHarmonicForm : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 - C 6 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4

/-- Definitional expansion of `quarticHarmonicForm`. -/
theorem quarticHarmonicForm_def :
    quarticHarmonicForm = X 0 ^ 4 - C 6 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 := by
  rw [quarticHarmonicForm]

/-- `quarticHarmonicForm` exercises the `b = 0` branch of `mainTheorem_dge4` and
`corollary_realRooted_biharmonic`: `waringRank = 4`, `borderRank = 4`, and `IsRealRooted`. -/
theorem quarticHarmonicForm_ranks_and_realRooted :
    quarticHarmonicForm.IsHomogeneous 4 ∧ IsBiharmonic quarticHarmonicForm ∧
      quarticHarmonicForm ≠ 0 ∧ biharmonicCoeffA 4 quarticHarmonicForm = 1 / 2 ∧
      biharmonicCoeffB 4 quarticHarmonicForm = 0 ∧
      waringRank quarticHarmonicForm 4 = 4 ∧ borderRank quarticHarmonicForm 4 = 4 ∧
      IsRealRooted quarticHarmonicForm 4 := by
  have hhom : quarticHarmonicForm.IsHomogeneous 4 := by
    rw [quarticHarmonicForm_def]
    have h1 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4).IsHomogeneous 4 := by
      simpa only [map_one, one_mul, pow_zero, mul_one, add_zero] using
        isHomogeneous_C_mul_X0_pow_mul_X1_pow 1 4 0
    have h2 : (C 6 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 2).IsHomogeneous 4 :=
      isHomogeneous_C_mul_X0_pow_mul_X1_pow 6 2 2
    have h3 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4).IsHomogeneous 4 := by
      simpa only [map_one, one_mul, pow_zero, mul_one, zero_add] using
        isHomogeneous_C_mul_X0_pow_mul_X1_pow 1 0 4
    exact (h1.sub h2).add h3
  have hmap : quarticHarmonicForm.map (algebraMap ℝ ℂ) = biharmonicComplexForm 4 (1 / 2 : ℂ) 0 := by
    rw [quarticHarmonicForm_def, biharmonicComplexForm_def, zVar_def, zBarVar_def]
    have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hs]
    have hc : (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    simp only [map_add, map_sub, map_mul, map_pow, map_X, map_ofNat, star_zero, mul_zero,
      zero_mul, map_zero, add_zero]
    ring_nf
    simp only [C_I_sq, C_I_pow_four]
    linear_combination (6 * X 0 ^ 2 * X 1 ^ 2 - X 0 ^ 4 - X 1 ^ 4) * hc
  have hb := isBiharmonic_of_map_eq_biharmonicComplexForm hmap
  obtain ⟨ha_eq, hb_eq⟩ := coeffs_of_map_eq_biharmonicComplexForm (by omega) hhom hmap
  have ha0 : biharmonicCoeffA 4 quarticHarmonicForm ≠ 0 := by rw [ha_eq]; norm_num
  have hf0 : quarticHarmonicForm ≠ 0 := ne_zero_of_coeffA_ne_zero ha0
  have hmain := (mainTheorem_dge4 (by omega : 4 ≤ 4) hhom hf0 hb).1 hb_eq
  have hcorr := (corollary_realRooted_biharmonic (by omega : 4 ≤ 4) hhom hf0 hb (η := (1 : ℂ))
    (fun h ↦ absurd hb_eq h)).mpr (Or.inl hb_eq)
  exact ⟨hhom, hb, hf0, ha_eq, hb_eq, hmain.1, hmain.2, hcorr⟩

/-- Degree-`4` non-harmonic biharmonic form `8 x^4 - 8 y^4 = 4 z^3 z̄ + 4 z z̄^3`
(`a = 0`, `b = 1`, `T_f = 0 ∈ (-2, 2)`). -/
noncomputable def quarticNonHarmonicForm : MvPolynomial (Fin 2) ℝ :=
  C 8 * X 0 ^ 4 - C 8 * X 1 ^ 4

/-- Definitional expansion of `quarticNonHarmonicForm`. -/
theorem quarticNonHarmonicForm_def :
    quarticNonHarmonicForm = C 8 * X 0 ^ 4 - C 8 * X 1 ^ 4 := by
  rw [quarticNonHarmonicForm]

/-- `quarticNonHarmonicForm` exercises the `d = 4, b ≠ 0` branch of `mainTheorem_dge4`:
`T_f = 0 ∈ (-2, 2)`, `waringRank = 2`, `borderRank = 2`, and `¬ IsRealRooted`. -/
theorem quarticNonHarmonicForm_ranks :
    quarticNonHarmonicForm.IsHomogeneous 4 ∧ IsBiharmonic quarticNonHarmonicForm ∧
      quarticNonHarmonicForm ≠ 0 ∧ biharmonicCoeffA 4 quarticNonHarmonicForm = 0 ∧
      biharmonicCoeffB 4 quarticNonHarmonicForm = 1 ∧
      waringRank quarticNonHarmonicForm 4 = 2 ∧ borderRank quarticNonHarmonicForm 4 = 2 ∧
      ¬ IsRealRooted quarticNonHarmonicForm 4 := by
  have hhom : quarticNonHarmonicForm.IsHomogeneous 4 := by
    rw [quarticNonHarmonicForm_def]
    have h1 : (C 8 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4).IsHomogeneous 4 := by
      simpa only [pow_zero, mul_one, add_zero] using isHomogeneous_C_mul_X0_pow_mul_X1_pow 8 4 0
    have h2 : (C 8 * (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4).IsHomogeneous 4 := by
      simpa only [pow_zero, mul_one, zero_add] using isHomogeneous_C_mul_X0_pow_mul_X1_pow 8 0 4
    exact h1.sub h2
  have hmap : quarticNonHarmonicForm.map (algebraMap ℝ ℂ) = biharmonicComplexForm 4 0 1 := by
    rw [quarticNonHarmonicForm_def, biharmonicComplexForm_def, zVar_def, zBarVar_def]
    simp only [map_sub, map_mul, map_pow, map_X, map_ofNat, map_zero, star_zero, star_one, mul_one,
      Nat.cast_ofNat]
    ring_nf
    simp only [C_I_pow_four]
    ring
  have hb := isBiharmonic_of_map_eq_biharmonicComplexForm hmap
  obtain ⟨ha_eq, hb_eq⟩ := coeffs_of_map_eq_biharmonicComplexForm (by omega) hhom hmap
  have hb0 : biharmonicCoeffB 4 quarticNonHarmonicForm ≠ 0 := by rw [hb_eq]; exact one_ne_zero
  have hf0 : quarticNonHarmonicForm ≠ 0 := ne_zero_of_coeffB_ne_zero hb0
  have hη : Complex.I ^ 2 =
      -biharmonicCoeffB 4 quarticNonHarmonicForm /
        star (biharmonicCoeffB 4 quarticNonHarmonicForm) := by
    rw [hb_eq, star_one, div_one, Complex.I_sq]
  have hT0 : biharmonicParamT (biharmonicCoeffA 4 quarticNonHarmonicForm)
      (biharmonicCoeffB 4 quarticNonHarmonicForm) Complex.I = 0 := by
    simp [biharmonicParamT_apply, ha_eq]
  have hmain := (mainTheorem_dge4 (by omega : 4 ≤ 4) hhom hf0 hb).2.1 rfl hb0 hη
  dsimp only at hmain
  rw [hT0] at hmain
  have hmem_Ioo : (0 : ℂ) ∈ Complex.ofReal '' Ioo (-2 : ℝ) 2 :=
    ⟨0, ⟨by norm_num, by norm_num⟩, Complex.ofReal_zero⟩
  have hmem_Icc : (0 : ℂ) ∈ Complex.ofReal '' Icc (-2 : ℝ) 2 :=
    ⟨0, ⟨by norm_num, by norm_num⟩, Complex.ofReal_zero⟩
  have hnot_real : ¬ IsRealRooted quarticNonHarmonicForm 4 := by
    rw [corollary_realRooted_biharmonic (by omega : 4 ≤ 4) hhom hf0 hb (fun _ ↦ hη), hT0, hb_eq]
    rintro (h | ⟨_, hle⟩)
    · exact one_ne_zero h
    · have hpos := polyResP_pos_of_mem_jordanInside (by omega : 2 ≤ 2)
        (zero_mem_jordanInside_epicycloidCurve (by omega))
      rw [show ((-1 : ℝ) ^ (4 - 2 : ℕ) : ℝ) = 1 by norm_num, one_mul] at hpos
      rw [show (4 - 2 : ℕ) = 2 by omega] at hle
      linarith
  exact ⟨hhom, hb, hf0, ha_eq, hb_eq, hmain.1.1.mpr hmem_Ioo, hmain.2.1.mpr hmem_Icc, hnot_real⟩

end QuarticWitnesses

end Papers.arxiv_2610_17565

end
