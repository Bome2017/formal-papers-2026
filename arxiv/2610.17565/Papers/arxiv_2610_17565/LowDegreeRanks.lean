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

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2610_17565.BiharmonicForms

import Mathlib.Tactic.FinCases

/-!
# Low-Degree Rank Classifications and Low-Rank Exclusions for Biharmonic Forms

Formalizes the low-degree (`d = 1, 2, 3`) real Waring and border rank classifications and the
`d = 4, 5` low-rank exclusions from Section 2.2 of *On the Real Waring Rank of a Biharmonic Form*
(`arXiv:2610.17565`, `documents/section-02.tex`) under standard
Lean axioms (`d = 3` proved directly via the Sylvester `2 × 3` catalecticant).

## Main declarations

- Degree `1` & rank `1`: `waringRank_eq_one_of_isHomogeneous_one`,
  `borderRank_eq_one_of_isHomogeneous_one`, `borderRank_eq_one_iff_exists_linearForm_pow`,
  `waringRank_eq_one_iff_exists_linearForm_pow`.
- Degree `2`: `binaryQuadDiscr`, `discr_quadratic_eq_binaryQuadDiscr`,
  `binaryQuadDiscr_eq_discr_dehomog`, `borderRank_eq_one_iff_binaryQuadDiscr_eq_zero`,
  `waringRank_eq_one_iff_binaryQuadDiscr_eq_zero`,
  `borderRank_eq_two_iff_binaryQuadDiscr_ne_zero`,
  `waringRank_eq_two_iff_binaryQuadDiscr_ne_zero`, `waringRank_of_isHomogeneous_two`,
  `borderRank_of_isHomogeneous_two`.
- Degree `3`: `IsCubeOfLinearForm`, `binaryCubicDiscr`, `discr_cubic_eq_binaryCubicDiscr`,
  `binaryCubicDiscr_eq_discr_dehomog`, `waringRank_eq_one_iff_isCubeOfLinearForm`,
  `borderRank_eq_one_iff_isCubeOfLinearForm`, `waringRank_eq_two_iff_binaryCubicDiscr_lt_zero`,
  `borderRank_eq_two_iff_binaryCubicDiscr_le_zero`, `waringRank_eq_three_iff`,
  `borderRank_eq_three_iff`, `waringRank_of_isHomogeneous_three`,
  `borderRank_of_isHomogeneous_three`.
- Vacuous biharmonicity (`d ≤ 3`) & `d = 4, 5` exclusions:
  `isBiharmonic_and_ranks_of_isHomogeneous_le_three`, `biharmonic_borderRank_ne_one`,
  `biharmonic_waringRank_ne_one`, `biharmonic_quartic_borderRank_mem`,
  `biharmonic_quartic_waringRank_mem`, `biharmonic_quintic_borderRank_mem`,
  `biharmonic_quintic_waringRank_mem`, `biharmonic_quintic_borderRank_ne_two`,
  `biharmonic_quintic_not_borderRank_le_two`, `biharmonic_quintic_waringRank_ne_two`.

## Source correspondence

`documents/section-02.tex`: lines 136-171.
-/

public section

namespace Papers.arxiv_2610_17565

open MvPolynomial

/-! ### 1. Monomial Helpers and Rank-1 Characterization -/

section Helpers

private lemma fin2_single_add_eq_iff (a b a' b' : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 a' + Finsupp.single 1 b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

private lemma cmx_eq_monomial (r : ℝ) (a b : ℕ) :
    C r * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ b =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) r := by
  rw [X, X, monomial_pow, monomial_pow, mul_assoc, monomial_mul_monomial, C_mul_monomial]
  simp only [one_pow, mul_one, Finsupp.smul_single, smul_eq_mul]

private lemma coeff_quad (a b c : ℝ) (i j : ℕ) :
    (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff
        (Finsupp.single 0 i + Finsupp.single 1 j) =
      (if 2 = i ∧ 0 = j then a else 0) + (if 1 = i ∧ 1 = j then b else 0) +
        (if 0 = i ∧ 2 = j then c else 0) := by
  have h1 := cmx_eq_monomial a 2 0; have h2 := cmx_eq_monomial b 1 1
  have h3 := cmx_eq_monomial c 0 2; simp only [pow_zero, mul_one, pow_one] at h1 h2 h3
  rw [h1, h2, h3, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply, coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [fin2_single_add_eq_iff]

private lemma coeff_cubic (a b c e : ℝ) (i j : ℕ) :
    (C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 +
        C e * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ).coeff
        (Finsupp.single 0 i + Finsupp.single 1 j) =
      (if 3 = i ∧ 0 = j then a else 0) + (if 2 = i ∧ 1 = j then b else 0) +
        (if 1 = i ∧ 2 = j then c else 0) + (if 0 = i ∧ 3 = j then e else 0) := by
  have h1 := cmx_eq_monomial a 3 0; have h2 := cmx_eq_monomial b 2 1
  have h3 := cmx_eq_monomial c 1 2; have h4 := cmx_eq_monomial e 0 3
  simp only [pow_zero, mul_one, pow_one] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [fin2_single_add_eq_iff]

private lemma quad_c20 (a b c : ℝ) :
    (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff
      (Finsupp.single 0 2) = a := by simpa [coeff_quad] using coeff_quad a b c 2 0

private lemma quad_c11 (a b c : ℝ) :
    (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff
      (Finsupp.single 0 1 + Finsupp.single 1 1) = b := by
  simpa [coeff_quad] using coeff_quad a b c 1 1

private lemma quad_c02 (a b c : ℝ) :
    (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff
      (Finsupp.single 1 2) = c := by simpa [coeff_quad] using coeff_quad a b c 0 2

private lemma cubic_c30 (a b c e : ℝ) :
    (C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 +
      C e * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 3) = a := by
  simpa [coeff_cubic] using coeff_cubic a b c e 3 0

private lemma cubic_c21 (a b c e : ℝ) :
    (C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 +
      C e * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) =
      b := by simpa [coeff_cubic] using coeff_cubic a b c e 2 1

private lemma cubic_c12 (a b c e : ℝ) :
    (C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 +
      C e * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) =
      c := by simpa [coeff_cubic] using coeff_cubic a b c e 1 2

private lemma cubic_c03 (a b c e : ℝ) :
    (C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 +
      C e * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 1 3) = e := by
  simpa [coeff_cubic] using coeff_cubic a b c e 0 3

private lemma linearForm_sq (v : Fin 2 → ℝ) :
    linearForm v ^ 2 =
      C (v 0 ^ 2) * X 0 ^ 2 + C (2 * v 0 * v 1) * X 0 * X 1 + C (v 1 ^ 2) * X 1 ^ 2 := by
  rw [linearForm_def, Fin.sum_univ_two]; simp only [map_mul, map_pow, map_ofNat]; ring

private lemma linearForm_cube (v : Fin 2 → ℝ) :
    linearForm v ^ 3 =
      C (v 0 ^ 3) * X 0 ^ 3 + C (3 * v 0 ^ 2 * v 1) * X 0 ^ 2 * X 1 +
        C (3 * v 0 * v 1 ^ 2) * X 0 * X 1 ^ 2 + C (v 1 ^ 3) * X 1 ^ 3 := by
  rw [linearForm_def, Fin.sum_univ_two]; simp only [map_mul, map_pow, map_ofNat]; ring

private lemma linearForm_mul_linearForm (u v : Fin 2 → ℝ) :
    linearForm u * linearForm v =
      C (u 0 * v 0) * X 0 ^ 2 + C (u 0 * v 1 + u 1 * v 0) * X 0 * X 1 +
        C (u 1 * v 1) * X 1 ^ 2 := by
  simp_rw [linearForm_def, Fin.sum_univ_two]; simp only [map_add, map_mul]; ring

end Helpers

section DegreeOneAndRankOne

/-- Every nonzero homogeneous real binary form of degree `1` has real Waring rank `1`. -/
theorem waringRank_eq_one_of_isHomogeneous_one {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 1) (hf0 : f ≠ 0) : waringRank f 1 = 1 :=
  le_antisymm (waringRank_le_deg_of_isHomogeneous le_rfl hf)
    ((one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf))

/-- Every nonzero homogeneous real binary form of degree `1` has real border rank `1`. -/
theorem borderRank_eq_one_of_isHomogeneous_one {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 1) (hf0 : f ≠ 0) : borderRank f 1 = 1 :=
  le_antisymm (borderRank_le_deg_of_isHomogeneous le_rfl hf) (one_le_borderRank_of_ne_zero hf hf0)

private lemma exists_linearForm_pow_of_borderRank_le_one {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hbr : borderRank f d ≤ 1) :
    ∃ (c : ℝ) (v : Fin 2 → ℝ), c ≠ 0 ∧ v ≠ 0 ∧ f = C c * linearForm v ^ d := by
  obtain ⟨φ, hφ_mem, _, _, k, u, hk, hu0, hφ_eq⟩ :=
    (borderRank_le_iff_exists_isRealRooted hf).mp hbr
  rw [Fin.prod_univ_one] at hφ_eq
  let v : Fin 2 → ℝ := ![-u 0 1, u 0 0]
  have hv0 : v ≠ 0 := fun h ↦ hu0 0 (funext fun i ↦ by
    fin_cases i
    · simpa [v] using congrFun h 1
    · simpa [v] using neg_eq_zero.mp (congrFun h 0))
  have hlin_mem : dualBinaryForm v ∈ apolarAnnihilator f := by
    have hdl : dualBinaryForm v = linearForm (u 0) := by
      rw [dualBinaryForm_eq_linearForm]; congr 1; ext i; fin_cases i <;> simp [v]
    rw [hdl, show linearForm (u 0) = C k⁻¹ * φ by
      rw [hφ_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]]
    exact Ideal.mul_mem_left _ _ hφ_mem
  have hprod_mem : (∏ i : Fin 1, dualBinaryForm ((fun _ : Fin 1 ↦ v) i) ^ 1) ∈
      apolarAnnihilator f := by simpa using hlin_mem
  obtain ⟨g, hg, hf_eq⟩ :=
    (mem_apolarAnnihilator_prod_dualBinaryForm_pow_iff hf (fun _ : Fin 1 ↦ v)
      (fun _ ↦ hv0) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ 1)
      (fun _ ↦ le_rfl) (by simpa using hd)).mp hprod_mem
  have hgC : g 0 = C ((g 0).coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr (by simpa using hg 0))
  have hf_eq' : f = C ((g 0).coeff 0) * linearForm v ^ d := by
    simpa [Nat.sub_add_cancel hd, ← hgC] using hf_eq
  exact ⟨(g 0).coeff 0, v, fun h0 ↦ hf0 (by rw [hf_eq', h0, map_zero, zero_mul]), hv0, hf_eq'⟩

/-- A nonzero degree-`d` (`d ≥ 1`) real binary form has border rank `1` iff it is a nonzero scalar
multiple of the `d`-th power of a nonzero real linear form. -/
theorem borderRank_eq_one_iff_exists_linearForm_pow {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    borderRank f d = 1 ↔ ∃ (c : ℝ) (v : Fin 2 → ℝ), c ≠ 0 ∧ v ≠ 0 ∧ f = C c * linearForm v ^ d :=
  ⟨fun h ↦ exists_linearForm_pow_of_borderRank_le_one hd hf hf0 h.le,
    fun ⟨c, v, _, hv0, hfeq⟩ ↦ le_antisymm
      ((borderRank_le_waringRank hf).trans (waringRank_le_of_hasWaringDecomp
        ⟨fun _ ↦ c, fun _ ↦ v, fun _ ↦ hv0, by simpa using hfeq⟩))
      (one_le_borderRank_of_ne_zero hf hf0)⟩

/-- A nonzero degree-`d` (`d ≥ 1`) real binary form has Waring rank `1` iff it is a nonzero scalar
multiple of the `d`-th power of a nonzero real linear form. -/
theorem waringRank_eq_one_iff_exists_linearForm_pow {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    waringRank f d = 1 ↔ ∃ (c : ℝ) (v : Fin 2 → ℝ), c ≠ 0 ∧ v ≠ 0 ∧ f = C c * linearForm v ^ d :=
  ⟨fun h ↦ exists_linearForm_pow_of_borderRank_le_one hd hf hf0
      ((borderRank_le_waringRank hf).trans_eq h),
    fun ⟨c, v, _, hv0, hfeq⟩ ↦ le_antisymm
      (waringRank_le_of_hasWaringDecomp
        ⟨fun _ ↦ c, fun _ ↦ v, fun _ ↦ hv0, by simpa using hfeq⟩)
      ((one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf))⟩

end DegreeOneAndRankOne

/-! ### 2. Degree `d = 2` Discriminant Classification -/

section DegreeTwo

/-- Discriminant `b^2 - 4 a c` of a binary quadratic form `a X₀^2 + b X₀ X₁ + c X₁^2`. -/
noncomputable def binaryQuadDiscr (f : MvPolynomial (Fin 2) ℝ) : ℝ :=
  let a := f.coeff (Finsupp.single 0 2)
  let b := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c := f.coeff (Finsupp.single 1 2)
  b ^ 2 - 4 * a * c

/-- Definitional expansion of `binaryQuadDiscr`. -/
theorem binaryQuadDiscr_def (f : MvPolynomial (Fin 2) ℝ) :
    binaryQuadDiscr f =
      f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 -
        4 * f.coeff (Finsupp.single 0 2) * f.coeff (Finsupp.single 1 2) := by
  rw [binaryQuadDiscr]

/-- The discriminant of the zero polynomial is `0`. -/
@[simp, grind =]
theorem binaryQuadDiscr_zero : binaryQuadDiscr 0 = 0 := by simp [binaryQuadDiscr_def]

/-- Scaling homogeneity of `binaryQuadDiscr`. -/
theorem binaryQuadDiscr_smul (r : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    binaryQuadDiscr (r • f) = r ^ 2 * binaryQuadDiscr f := by
  simp only [binaryQuadDiscr_def, MvPolynomial.coeff_smul, smul_eq_mul]; ring

/-- Evaluation of `binaryQuadDiscr` on an explicit binary quadratic form. -/
@[simp]
theorem binaryQuadDiscr_quadratic (a b c : ℝ) :
    binaryQuadDiscr (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) = b ^ 2 - 4 * a * c := by
  rw [binaryQuadDiscr_def, quad_c20, quad_c11, quad_c02]

/-- Bridge between univariate `Polynomial.discr` and `binaryQuadDiscr` when `a ≠ 0`. -/
theorem discr_quadratic_eq_binaryQuadDiscr (a b c : ℝ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).discr =
      binaryQuadDiscr (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) := by
  have h0 : (Polynomial.C a * Polynomial.X ^ 2).degree = ((2 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow 2 ha
  have h1 : (Polynomial.C b * Polynomial.X).degree < ((2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_C_mul_X_le b).trans_lt (by norm_cast)
  have h2 : (Polynomial.C c).degree < ((2 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (by norm_cast)
  have h01 : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X).degree =
      ((2 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_add_eq_left_of_degree_lt, h0]; rwa [h0]
  have hdeg : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).degree = ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt, h01]; rwa [h01]
  rw [Polynomial.discr_of_degree_eq_two hdeg, binaryQuadDiscr_quadratic]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_zero, Polynomial.coeff_C_succ]; norm_num; ring

private lemma eq_quadratic_of_isHomogeneous_two {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) :
    f = C (f.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
      C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
      C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
  conv_lhs => rw [eq_sum_binaryMonomialEquiv hf, Fin.sum_univ_three]
  simp only [binaryMonomialEquiv_apply, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one,
    Fin.val_one, Nat.reduceSub, pow_one, Fin.val_two, Nat.sub_self, Finsupp.single_zero,
    add_zero, zero_add]

/-- Bridge between the dehomogenized univariate polynomial discriminant and `binaryQuadDiscr`. -/
theorem binaryQuadDiscr_eq_discr_dehomog {f : MvPolynomial (Fin 2) ℝ} (hf : f.IsHomogeneous 2)
    (ha : f.coeff (Finsupp.single 0 2) ≠ 0) :
    (aeval ![Polynomial.X, (1 : Polynomial ℝ)] f).discr = binaryQuadDiscr f := by
  conv_lhs => rw [eq_quadratic_of_isHomogeneous_two hf]
  conv_rhs => rw [eq_quadratic_of_isHomogeneous_two hf]
  have hev : aeval ![Polynomial.X, (1 : Polynomial ℝ)]
      (C (f.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
        C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
        C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2) =
      Polynomial.C (f.coeff (Finsupp.single 0 2)) * Polynomial.X ^ 2 +
        Polynomial.C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * Polynomial.X +
        Polynomial.C (f.coeff (Finsupp.single 1 2)) := by simp [Polynomial.algebraMap_eq]
  rw [hev]; exact discr_quadratic_eq_binaryQuadDiscr _ _ _ ha

private lemma quad_eq_square_of_discr_eq_zero {A B C_ : ℝ}
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ C_ ≠ 0) (hΔ : B ^ 2 - 4 * A * C_ = 0) :
    ∃ (c : ℝ) (w : Fin 2 → ℝ), c ≠ 0 ∧ w ≠ 0 ∧
      (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        C c * linearForm w ^ 2 := by
  by_cases hA : A ≠ 0
  · have h2A : (2 * A) ≠ 0 := mul_ne_zero two_ne_zero hA
    have h1 : A * (2 * (B / (2 * A))) = B := by
      calc A * (2 * (B / (2 * A))) = B * (2 * A) / (2 * A) := by ring
        _ = B := mul_div_cancel_right₀ _ h2A
    have h2 : A * (B / (2 * A)) ^ 2 = C_ := by
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 h2A)]; linear_combination A * hΔ
    refine ⟨A, ![1, B / (2 * A)], hA, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    rw [linearForm_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      mul_add, ← mul_assoc, ← map_mul, h1, h2]
  · push Not at hA
    have hB : B = 0 := by rw [hA] at hΔ; nlinarith [sq_nonneg B, hΔ]
    have hC : C_ ≠ 0 := by rcases hne with h | h | h <;> simp_all
    refine ⟨C_, ![0, 1], hC, fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
    rw [linearForm_sq]; simp [hA, hB]

private lemma isRealRooted_quad_of_discr_eq_zero {A B C_ : ℝ}
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ C_ ≠ 0) (hΔ : B ^ 2 - 4 * A * C_ = 0) :
    IsRealRooted (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2) 2 := by
  obtain ⟨c, w, hc, hw, heq⟩ := quad_eq_square_of_discr_eq_zero hne hΔ
  have hhom : (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 := by
    rw [heq]; simpa only [zero_add, one_mul] using
      (isHomogeneous_C (Fin 2) c).mul ((isHomogeneous_linearForm w).pow 2)
  have hne0 : (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    rw [heq]; exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 2 (mt linearForm_eq_zero_iff.mp hw))
  exact ⟨hne0, hhom, c, fun _ ↦ w, hc, fun _ ↦ hw, by rw [heq, Fin.prod_univ_two, sq]⟩

private lemma quad_eq_square_of_binaryQuadDiscr_eq_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hf0 : f ≠ 0) (hΔ : binaryQuadDiscr f = 0) : waringRank f 2 ≤ 1 := by
  have hf_eq := eq_quadratic_of_isHomogeneous_two hf
  rw [hf_eq, binaryQuadDiscr_quadratic] at hΔ
  have hne : f.coeff (Finsupp.single 0 2) ≠ 0 ∨
      f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 ∨
      f.coeff (Finsupp.single 1 2) ≠ 0 := by
    by_contra! h0; exact hf0 (by rw [hf_eq, h0.1, h0.2.1, h0.2.2]; simp)
  obtain ⟨k, w, _, hw, heq⟩ := quad_eq_square_of_discr_eq_zero hne hΔ
  exact waringRank_le_of_hasWaringDecomp
    ⟨fun _ ↦ k, fun _ ↦ w, fun _ ↦ hw, by rw [Fin.sum_univ_one, ← heq, ← hf_eq]⟩

private lemma binaryQuadDiscr_eq_zero_of_borderRank_le_one {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hbr : borderRank f 2 ≤ 1) : binaryQuadDiscr f = 0 := by
  obtain ⟨φ, hφ_mem, _, _, k, v, hk, hv0, hφ_eq⟩ :=
    (borderRank_le_iff_exists_isRealRooted hf).mp hbr
  rw [Fin.prod_univ_one] at hφ_eq
  have hlin_mem : linearForm (v 0) ∈ apolarAnnihilator f := by
    rw [show linearForm (v 0) = C k⁻¹ * φ by
      rw [hφ_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]]
    exact Ideal.mul_mem_left _ _ hφ_mem
  have hker := (mem_apolarAnnihilator_iff_mulVec_eq_zero hf (by omega : 1 ≤ 2)
    ⟨linearForm (v 0), (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_linearForm _)⟩).mp hlin_mem
  have h0 := congrFun hker 0; have h1 := congrFun hker 1
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, catalecticantMatrix_apply,
    binaryNormalizedCoeff_def, binaryMonomialEquiv_apply] at h0 h1
  rw [Fin.sum_univ_two] at h0 h1
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
    Nat.choose_zero_right, show Nat.choose 2 1 = 2 by decide, show Nat.choose 2 2 = 1 by decide,
    Nat.cast_one, Nat.cast_ofNat, div_one, Finsupp.single_zero, add_zero, zero_add] at h0 h1
  have hc0 : (linearForm (v 0)).coeff (Finsupp.single 0 1) = v 0 0 := by
    rw [linearForm_def, Fin.sum_univ_two]; simp
  have hc1 : (linearForm (v 0)).coeff (Finsupp.single 1 1) = v 0 1 := by
    rw [linearForm_def, Fin.sum_univ_two]; simp
  rw [hc0, hc1] at h0 h1
  set a := f.coeff (Finsupp.single 0 2)
  set b := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c := f.coeff (Finsupp.single 1 2)
  have hsys1 : 2 * a * v 0 0 + b * v 0 1 = 0 := by linear_combination 2 * h0
  have hsys2 : b * v 0 0 + 2 * c * v 0 1 = 0 := by linear_combination 2 * h1
  rw [binaryQuadDiscr_def]
  by_cases hv00 : v 0 0 ≠ 0
  · exact (mul_eq_zero.mp (by linear_combination b * hsys2 - 2 * c * hsys1 :
      (b ^ 2 - 4 * a * c) * v 0 0 = 0)).resolve_right hv00
  · have hv01 : v 0 1 ≠ 0 := fun h ↦ hv0 0 (funext fun i ↦ by fin_cases i <;> simp_all)
    exact (mul_eq_zero.mp (by linear_combination b * hsys1 - 2 * a * hsys2 :
      (b ^ 2 - 4 * a * c) * v 0 1 = 0)).resolve_right hv01

/-- A nonzero real binary quadratic form has border rank `1` iff its discriminant vanishes. -/
theorem borderRank_eq_one_iff_binaryQuadDiscr_eq_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hf0 : f ≠ 0) : borderRank f 2 = 1 ↔ binaryQuadDiscr f = 0 :=
  ⟨fun h ↦ binaryQuadDiscr_eq_zero_of_borderRank_le_one hf h.le,
    fun hΔ ↦ le_antisymm
      ((borderRank_le_waringRank hf).trans (quad_eq_square_of_binaryQuadDiscr_eq_zero hf hf0 hΔ))
      (one_le_borderRank_of_ne_zero hf hf0)⟩

/-- A nonzero real binary quadratic form has Waring rank `1` iff its discriminant vanishes. -/
theorem waringRank_eq_one_iff_binaryQuadDiscr_eq_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hf0 : f ≠ 0) : waringRank f 2 = 1 ↔ binaryQuadDiscr f = 0 :=
  ⟨fun h ↦ binaryQuadDiscr_eq_zero_of_borderRank_le_one hf
      ((borderRank_le_waringRank hf).trans_eq h),
    fun hΔ ↦ le_antisymm (quad_eq_square_of_binaryQuadDiscr_eq_zero hf hf0 hΔ)
      ((one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf))⟩

/-- A nonzero real binary quadratic form has border rank `2` iff its discriminant is nonzero. -/
theorem borderRank_eq_two_iff_binaryQuadDiscr_ne_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hf0 : f ≠ 0) : borderRank f 2 = 2 ↔ binaryQuadDiscr f ≠ 0 := by
  have hge := one_le_borderRank_of_ne_zero hf hf0
  have hle := borderRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 2) hf
  rw [ne_eq, ← borderRank_eq_one_iff_binaryQuadDiscr_eq_zero hf hf0]; omega

/-- A nonzero real binary quadratic form has Waring rank `2` iff its discriminant is nonzero. -/
theorem waringRank_eq_two_iff_binaryQuadDiscr_ne_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hf0 : f ≠ 0) : waringRank f 2 = 2 ↔ binaryQuadDiscr f ≠ 0 := by
  have hge := (one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf)
  have hle := waringRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 2) hf
  rw [ne_eq, ← waringRank_eq_one_iff_binaryQuadDiscr_eq_zero hf hf0]; omega

/-- Complete classification of the real Waring rank of a nonzero binary quadratic form. -/
theorem waringRank_of_isHomogeneous_two {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hf0 : f ≠ 0) :
    waringRank f 2 = if binaryQuadDiscr f = 0 then 1 else 2 := by
  have hge := (one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf)
  have hle := waringRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 2) hf
  split_ifs with hΔ
  · exact (waringRank_eq_one_iff_binaryQuadDiscr_eq_zero hf hf0).mpr hΔ
  · have hne : waringRank f 2 ≠ 1 := fun h1 ↦
      hΔ ((waringRank_eq_one_iff_binaryQuadDiscr_eq_zero hf hf0).mp h1)
    omega

/-- Complete classification of the real border rank of a nonzero binary quadratic form. -/
theorem borderRank_of_isHomogeneous_two {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hf0 : f ≠ 0) :
    borderRank f 2 = if binaryQuadDiscr f = 0 then 1 else 2 := by
  have hge := one_le_borderRank_of_ne_zero hf hf0
  have hle := borderRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 2) hf
  split_ifs with hΔ
  · exact (borderRank_eq_one_iff_binaryQuadDiscr_eq_zero hf hf0).mpr hΔ
  · have hne : borderRank f 2 ≠ 1 := fun h1 ↦
      hΔ ((borderRank_eq_one_iff_binaryQuadDiscr_eq_zero hf hf0).mp h1)
    omega

end DegreeTwo

/-! ### 3. Degree `d = 3` Classification via the Sylvester `2 × 3` Catalecticant -/

section DegreeThree

/-- Predicate holding when `f : MvPolynomial (Fin 2) ℝ` is a nonzero scalar multiple of the cube
of a nonzero real linear form. -/
def IsCubeOfLinearForm (f : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ (c : ℝ) (v : Fin 2 → ℝ), c ≠ 0 ∧ v ≠ 0 ∧ f = C c * linearForm v ^ 3

/-- Definitional expansion of `IsCubeOfLinearForm`. -/
theorem isCubeOfLinearForm_def (f : MvPolynomial (Fin 2) ℝ) :
    IsCubeOfLinearForm f =
      (∃ (c : ℝ) (v : Fin 2 → ℝ), c ≠ 0 ∧ v ≠ 0 ∧ f = C c * linearForm v ^ 3) := by
  rw [IsCubeOfLinearForm]

/-- Characterization of `IsCubeOfLinearForm`. -/
@[simp, grind =]
theorem isCubeOfLinearForm_iff {f : MvPolynomial (Fin 2) ℝ} :
    IsCubeOfLinearForm f ↔
      ∃ (c : ℝ) (v : Fin 2 → ℝ), c ≠ 0 ∧ v ≠ 0 ∧ f = C c * linearForm v ^ 3 := by
  rw [isCubeOfLinearForm_def]

/-- Classical decidability of `IsCubeOfLinearForm`. -/
noncomputable instance instDecidableIsCubeOfLinearForm (f : MvPolynomial (Fin 2) ℝ) :
    Decidable (IsCubeOfLinearForm f) :=
  Classical.propDecidable _

/-- Discriminant of a binary cubic form `a X₀^3 + b X₀^2 X₁ + c X₀ X₁^2 + e X₁^3`. -/
noncomputable def binaryCubicDiscr (f : MvPolynomial (Fin 2) ℝ) : ℝ :=
  let a := f.coeff (Finsupp.single 0 3)
  let b := f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
  let c := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
  let e := f.coeff (Finsupp.single 1 3)
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * e - 27 * a ^ 2 * e ^ 2 + 18 * a * b * c * e

/-- Definitional expansion of `binaryCubicDiscr`. -/
theorem binaryCubicDiscr_def (f : MvPolynomial (Fin 2) ℝ) :
    binaryCubicDiscr f =
      let a := f.coeff (Finsupp.single 0 3)
      let b := f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
      let c := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
      let e := f.coeff (Finsupp.single 1 3)
      b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * e - 27 * a ^ 2 * e ^ 2 +
        18 * a * b * c * e := by
  rw [binaryCubicDiscr]

/-- The cubic discriminant of `0` is `0`. -/
@[simp, grind =]
theorem binaryCubicDiscr_zero : binaryCubicDiscr 0 = 0 := by simp [binaryCubicDiscr_def]

/-- Scaling homogeneity of `binaryCubicDiscr`. -/
theorem binaryCubicDiscr_smul (r : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    binaryCubicDiscr (r • f) = r ^ 4 * binaryCubicDiscr f := by
  simp only [binaryCubicDiscr_def, MvPolynomial.coeff_smul, smul_eq_mul]; ring

/-- Evaluation of `binaryCubicDiscr` on an explicit binary cubic form. -/
@[simp]
theorem binaryCubicDiscr_cubic (a b c e : ℝ) :
    binaryCubicDiscr
        (C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C e * X 1 ^ 3) =
      b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * e - 27 * a ^ 2 * e ^ 2 +
        18 * a * b * c * e := by
  rw [binaryCubicDiscr_def]; dsimp only; rw [cubic_c30, cubic_c21, cubic_c12, cubic_c03]

/-- Bridge between univariate `Polynomial.discr` and `binaryCubicDiscr` when `a ≠ 0`. -/
theorem discr_cubic_eq_binaryCubicDiscr (a b c e : ℝ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C c * Polynomial.X + Polynomial.C e).discr =
      binaryCubicDiscr
        (C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C e * X 1 ^ 3) := by
  have h0 : (Polynomial.C a * Polynomial.X ^ 3).degree = ((3 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow 3 ha
  have h1 : (Polynomial.C b * Polynomial.X ^ 2).degree < ((3 : ℕ) : WithBot ℕ) := by
    by_cases hb : b = 0
    · rw [hb, map_zero, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 3
    · rw [Polynomial.degree_C_mul_X_pow 2 hb]; norm_cast
  have h2 : (Polynomial.C c * Polynomial.X).degree < ((3 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_C_mul_X_le c).trans_lt (by norm_cast)
  have h3 : (Polynomial.C e).degree < ((3 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (by norm_cast)
  have h01 : (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2).degree =
      ((3 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_add_eq_left_of_degree_lt, h0]; rwa [h0]
  have h012 : (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X).degree = ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt, h01]; rwa [h01]
  have hdeg : (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C e).degree = ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt, h012]; rwa [h012]
  rw [Polynomial.discr_of_degree_eq_three hdeg, binaryCubicDiscr_cubic]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_zero, Polynomial.coeff_C_succ]; norm_num

private lemma eq_cubic_of_isHomogeneous_three {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) :
    f = C (f.coeff (Finsupp.single 0 3)) * X 0 ^ 3 +
      C (f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) * X 0 ^ 2 * X 1 +
      C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) * X 0 * X 1 ^ 2 +
      C (f.coeff (Finsupp.single 1 3)) * X 1 ^ 3 := by
  conv_lhs => rw [eq_sum_binaryMonomialEquiv hf, Fin.sum_univ_four]
  simp only [binaryMonomialEquiv_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, pow_zero, pow_one,
    mul_one, Finsupp.single_zero, add_zero, zero_add]

/-- Bridge between the dehomogenized univariate cubic discriminant and `binaryCubicDiscr`. -/
theorem binaryCubicDiscr_eq_discr_dehomog {f : MvPolynomial (Fin 2) ℝ} (hf : f.IsHomogeneous 3)
    (ha : f.coeff (Finsupp.single 0 3) ≠ 0) :
    (aeval ![Polynomial.X, (1 : Polynomial ℝ)] f).discr = binaryCubicDiscr f := by
  conv_lhs => rw [eq_cubic_of_isHomogeneous_three hf]
  conv_rhs => rw [eq_cubic_of_isHomogeneous_three hf]
  have hev : aeval ![Polynomial.X, (1 : Polynomial ℝ)]
      (C (f.coeff (Finsupp.single 0 3)) * X 0 ^ 3 +
        C (f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) * X 0 ^ 2 * X 1 +
        C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) * X 0 * X 1 ^ 2 +
        C (f.coeff (Finsupp.single 1 3)) * X 1 ^ 3) =
      Polynomial.C (f.coeff (Finsupp.single 0 3)) * Polynomial.X ^ 3 +
        Polynomial.C (f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) * Polynomial.X ^ 2 +
        Polynomial.C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) * Polynomial.X +
        Polynomial.C (f.coeff (Finsupp.single 1 3)) := by simp [Polynomial.algebraMap_eq]
  rw [hev]; exact discr_cubic_eq_binaryCubicDiscr _ _ _ _ ha

/-- Any cube of a real linear form has zero cubic discriminant. -/
theorem binaryCubicDiscr_eq_zero_of_isCubeOfLinearForm {f : MvPolynomial (Fin 2) ℝ}
    (h : IsCubeOfLinearForm f) : binaryCubicDiscr f = 0 := by
  obtain ⟨c, v, _, _, rfl⟩ := h; rw [linearForm_cube]
  simp only [mul_add, ← mul_assoc, ← map_mul]; rw [binaryCubicDiscr_cubic]; ring

/-- A nonzero binary cubic form has real Waring rank `1` iff it is the cube of a linear form. -/
theorem waringRank_eq_one_iff_isCubeOfLinearForm {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) : waringRank f 3 = 1 ↔ IsCubeOfLinearForm f := by
  rw [waringRank_eq_one_iff_exists_linearForm_pow (by omega) hf hf0, isCubeOfLinearForm_iff]

/-- A nonzero binary cubic form has real border rank `1` iff it is the cube of a linear form. -/
theorem borderRank_eq_one_iff_isCubeOfLinearForm {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) : borderRank f 3 = 1 ↔ IsCubeOfLinearForm f := by
  rw [borderRank_eq_one_iff_exists_linearForm_pow (by omega) hf hf0, isCubeOfLinearForm_iff]

private lemma quad_discr_eq_of_eq_mul {A B C_ k : ℝ} {u v : Fin 2 → ℝ}
    (h : (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
      C k * (linearForm u * linearForm v)) :
    B ^ 2 - 4 * A * C_ = (k * (u 0 * v 1 - u 1 * v 0)) ^ 2 := by
  rw [linearForm_mul_linearForm] at h; simp only [mul_add, ← mul_assoc, ← map_mul] at h
  have hc (i j : ℕ) := congrArg (fun q : MvPolynomial (Fin 2) ℝ ↦
    q.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) h
  have hA : A = k * u 0 * v 0 := by
    have := hc 2 0; rw [coeff_quad, coeff_quad] at this; simpa using this
  have hB : B = k * u 0 * v 1 + k * u 1 * v 0 := by
    have := hc 1 1; rw [coeff_quad, coeff_quad] at this; simpa using this
  have hC : C_ = k * u 1 * v 1 := by
    have := hc 0 2; rw [coeff_quad, coeff_quad] at this; simpa using this
  rw [hA, hB, hC]; ring

private lemma isSquarefreeRealRooted_quad_of_discr_pos {A B C_ : ℝ}
    (hΔ : 0 < B ^ 2 - 4 * A * C_) :
    IsSquarefreeRealRooted (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2) 2 := by
  have hform : ∃ (k : ℝ) (u v : Fin 2 → ℝ), k ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ AreNonProportional u v ∧
      (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        C k * (linearForm u * linearForm v) := by
    by_cases hA : A ≠ 0
    · set δ := Real.sqrt (B ^ 2 - 4 * A * C_)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hΔ
      have hδ_sq : δ ^ 2 = B ^ 2 - 4 * A * C_ := Real.sq_sqrt hΔ.le
      have h2A : (2 * A) ≠ 0 := mul_ne_zero two_ne_zero hA
      have h1 : A * ((B - δ) / (2 * A) + (B + δ) / (2 * A)) = B := by
        rw [← add_div, ← mul_div_assoc, show (B - δ) + (B + δ) = 2 * B by ring,
          show A * (2 * B) = B * (2 * A) by ring, mul_div_cancel_right₀ _ h2A]
      have h2 : A * ((B + δ) / (2 * A) * ((B - δ) / (2 * A))) = C_ := by
        rw [div_mul_div_comm, ← mul_div_assoc, div_eq_iff (mul_ne_zero h2A h2A)]
        linear_combination -A * hδ_sq
      refine ⟨A, ![1, (B + δ) / (2 * A)], ![1, (B - δ) / (2 * A)], hA,
        fun h ↦ one_ne_zero (congrFun h 0), fun h ↦ one_ne_zero (congrFun h 0), ?_, ?_⟩
      · rw [areNonProportional_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show 1 * ((B - δ) / (2 * A)) - (B + δ) / (2 * A) * 1 = -δ / A by
          rw [one_mul, mul_one, ← sub_div, show B - δ - (B + δ) = 2 * -δ by ring,
            mul_div_mul_left _ _ two_ne_zero]]
        exact div_ne_zero (neg_ne_zero.mpr hδ_pos.ne') hA
      · rw [linearForm_mul_linearForm]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul, mul_add,
          ← mul_assoc, ← map_mul, h1, h2]
    · push Not at hA
      have hB : B ≠ 0 := fun h0 ↦ by rw [hA, h0] at hΔ; norm_num at hΔ
      refine ⟨1, ![0, 1], ![B, C_], one_ne_zero, fun h ↦ one_ne_zero (congrFun h 1),
        fun h ↦ hB (congrFun h 0), ?_, ?_⟩
      · rw [areNonProportional_iff]; simpa using neg_ne_zero.mpr hB
      · rw [linearForm_mul_linearForm]; simp [hA]
  obtain ⟨k, u, v, hk, hu0, hv0, huv, heq⟩ := hform
  have hhom : (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 := by
    rw [heq]; simpa only [zero_add] using (isHomogeneous_C (Fin 2) k).mul
      ((isHomogeneous_linearForm u).mul (isHomogeneous_linearForm v))
  have hne0 : (C A * X 0 ^ 2 + C B * X 0 * X 1 + C C_ * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    rw [heq]; exact mul_ne_zero (C_ne_zero.mpr hk)
      (mul_ne_zero (mt linearForm_eq_zero_iff.mp hu0) (mt linearForm_eq_zero_iff.mp hv0))
  refine ⟨hne0, hhom, k, ![u, v], hk, fun i ↦ by fin_cases i <;> assumption, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact huv
    · exact huv.symm
    · exact absurd rfl hij
  · rw [heq, Fin.prod_univ_two]; rfl

private lemma cubic_catalecticant_iff {f φ : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hφ : φ.IsHomogeneous 2) :
    let a := f.coeff (Finsupp.single 0 3)
    let b := f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
    let c := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
    let e := f.coeff (Finsupp.single 1 3)
    let u := φ.coeff (Finsupp.single 0 2)
    let v := φ.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    let w := φ.coeff (Finsupp.single 1 2)
    φ ∈ apolarAnnihilator f ↔
      a * u + b / 3 * v + c / 3 * w = 0 ∧ b / 3 * u + c / 3 * v + e * w = 0 := by
  intro a b c e u v w
  have hm := mem_apolarAnnihilator_iff_mulVec_eq_zero hf (by omega : 2 ≤ 3)
    ⟨φ, (mem_homogeneousSubmodule 2 φ).mpr hφ⟩
  rw [hm, funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, catalecticantMatrix_apply,
    binaryNormalizedCoeff_def, binaryMonomialEquiv_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
    Nat.choose_zero_right, show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide,
    show Nat.choose 3 3 = 1 by decide, Nat.cast_one, Nat.cast_ofNat, div_one,
    Finsupp.single_zero, add_zero, zero_add]
  rfl

private lemma cubic_catalecticant_minors_mem {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) :
    let a := f.coeff (Finsupp.single 0 3)
    let b := f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
    let c := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
    let e := f.coeff (Finsupp.single 1 3)
    let p₀ := (3 * b * e - c ^ 2) / 9
    let q₀ := (b * c - 9 * a * e) / 9
    let s₀ := (3 * a * c - b ^ 2) / 9
    (C p₀ * X 0 ^ 2 + C q₀ * X 0 * X 1 + C s₀ * X 1 ^ 2) ∈ apolarAnnihilator f ∧
      q₀ ^ 2 - 4 * p₀ * s₀ = -(binaryCubicDiscr f) / 27 := by
  intro a b c e p₀ q₀ s₀
  let ψ : MvPolynomial (Fin 2) ℝ := C p₀ * X 0 ^ 2 + C q₀ * X 0 * X 1 + C s₀ * X 1 ^ 2
  have hψ_hom : ψ.IsHomogeneous 2 :=
    (((isHomogeneous_C (Fin 2) p₀).mul (isHomogeneous_X_pow 0 2)).add
      (((isHomogeneous_C (Fin 2) q₀).mul (isHomogeneous_X ℝ 0)).mul (isHomogeneous_X ℝ 1))).add
      ((isHomogeneous_C (Fin 2) s₀).mul (isHomogeneous_X_pow 1 2))
  refine ⟨(cubic_catalecticant_iff hf hψ_hom).mpr ?_, ?_⟩
  · dsimp only [ψ]; rw [quad_c20, quad_c11, quad_c02]
    dsimp only [p₀, q₀, s₀, a, b, c, e]; exact ⟨by ring, by ring⟩
  · rw [binaryCubicDiscr_def]; dsimp only [p₀, q₀, s₀, a, b, c, e]; ring

private lemma cubic_minors_zero_iff_isCubeOfLinearForm {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) :
    let a := f.coeff (Finsupp.single 0 3)
    let b := f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
    let c := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
    let e := f.coeff (Finsupp.single 1 3)
    ((3 * b * e - c ^ 2) / 9 = 0 ∧ (b * c - 9 * a * e) / 9 = 0 ∧
      (3 * a * c - b ^ 2) / 9 = 0) ↔ IsCubeOfLinearForm f := by
  intro a b c e
  constructor
  · rintro ⟨hp₀, hq₀, hs₀⟩
    have hf_eq : f = C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 +
        C e * X 1 ^ 3 := eq_cubic_of_isHomogeneous_three hf
    by_cases ha : a ≠ 0
    · have h3a : (3 * a) ≠ 0 := mul_ne_zero three_ne_zero ha
      have h1 : a * (3 * (b / (3 * a))) = b := by
        rw [← mul_assoc, mul_comm a 3, mul_div_cancel₀ _ h3a]
      have h2 : a * (3 * (b / (3 * a)) ^ 2) = c := by
        rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 h3a)]
        linear_combination -27 * a * hs₀
      have h3 : a * (b / (3 * a)) ^ 3 = e := by
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 3 h3a)]
        linear_combination 27 * a ^ 2 * hq₀ - 9 * a * b * hs₀
      refine ⟨a, ![1, b / (3 * a)], ha, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      rw [linearForm_cube, hf_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, mul_add,
        ← mul_assoc, ← map_mul, h1, h2, h3]
    · push Not at ha
      have hb : b = 0 := by rw [ha] at hs₀; nlinarith [sq_nonneg b, hs₀]
      have hc : c = 0 := by rw [hb] at hp₀; nlinarith [sq_nonneg c, hp₀]
      have he : e ≠ 0 := fun h0 ↦ hf0 (by rw [hf_eq, ha, hb, hc, h0]; simp)
      refine ⟨e, ![0, 1], he, fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
      rw [linearForm_cube, hf_eq]; simp [ha, hb, hc]
  · rintro ⟨k, v, _, _, hfeq⟩
    dsimp only [a, b, c, e]; rw [hfeq, linearForm_cube]
    simp only [mul_add, ← mul_assoc, ← map_mul, cubic_c30, cubic_c21, cubic_c12, cubic_c03]
    refine ⟨by ring, by ring, by ring⟩

private lemma cubic_deg2_apolar_eq_smul_minor {f φ : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hφ : φ.IsHomogeneous 2) (hmem : φ ∈ apolarAnnihilator f) :
    let a := f.coeff (Finsupp.single 0 3)
    let b := f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
    let c := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
    let e := f.coeff (Finsupp.single 1 3)
    let p₀ := (3 * b * e - c ^ 2) / 9
    let q₀ := (b * c - 9 * a * e) / 9
    let s₀ := (3 * a * c - b ^ 2) / 9
    (p₀ ≠ 0 ∨ q₀ ≠ 0 ∨ s₀ ≠ 0) →
    ∃ t : ℝ, φ = C t * (C p₀ * X 0 ^ 2 + C q₀ * X 0 * X 1 + C s₀ * X 1 ^ 2) := by
  intro a b c e p₀ q₀ s₀ hne
  obtain ⟨h0, h1⟩ := (cubic_catalecticant_iff hf hφ).mp hmem
  set u := φ.coeff (Finsupp.single 0 2)
  set v := φ.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set w := φ.coeff (Finsupp.single 1 2)
  have heq1 : p₀ * v = q₀ * u := by linear_combination e * h0 - (c / 3) * h1
  have heq2 : p₀ * w = s₀ * u := by linear_combination (b / 3) * h1 - (c / 3) * h0
  have heq3 : q₀ * w = s₀ * v := by linear_combination (b / 3) * h0 - a * h1
  have hex : ∃ t : ℝ, u = t * p₀ ∧ v = t * q₀ ∧ w = t * s₀ := by
    rcases hne with hp | hq | hs
    · exact ⟨u / p₀, by field_simp, by field_simp; linear_combination heq1,
        by field_simp; linear_combination heq2⟩
    · exact ⟨v / q₀, by field_simp; linear_combination -heq1, by field_simp,
        by field_simp; linear_combination heq3⟩
    · exact ⟨w / s₀, by field_simp; linear_combination -heq2,
        by field_simp; linear_combination -heq3, by field_simp⟩
  obtain ⟨t, hu, hv, hw⟩ := hex
  refine ⟨t, ?_⟩; rw [eq_quadratic_of_isHomogeneous_two hφ]
  change C u * X 0 ^ 2 + C v * X 0 * X 1 + C w * X 1 ^ 2 = _
  rw [hu, hv, hw]; simp only [map_mul]; ring

private lemma cubic_minor_quad_spec {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) (hncube : ¬ IsCubeOfLinearForm f) :
    ∃ p₀ q₀ s₀ : ℝ,
      (C p₀ * X 0 ^ 2 + C q₀ * X 0 * X 1 + C s₀ * X 1 ^ 2) ∈ apolarAnnihilator f ∧
      q₀ ^ 2 - 4 * p₀ * s₀ = -(binaryCubicDiscr f) / 27 ∧
      (p₀ ≠ 0 ∨ q₀ ≠ 0 ∨ s₀ ≠ 0) ∧
      ∀ φ : MvPolynomial (Fin 2) ℝ, φ.IsHomogeneous 2 → φ ∈ apolarAnnihilator f →
        ∃ t : ℝ, φ = C t * (C p₀ * X 0 ^ 2 + C q₀ * X 0 * X 1 + C s₀ * X 1 ^ 2) := by
  set a := f.coeff (Finsupp.single 0 3)
  set b := f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
  set c := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
  set e := f.coeff (Finsupp.single 1 3)
  set p₀ := (3 * b * e - c ^ 2) / 9
  set q₀ := (b * c - 9 * a * e) / 9
  set s₀ := (3 * a * c - b ^ 2) / 9
  have hne : p₀ ≠ 0 ∨ q₀ ≠ 0 ∨ s₀ ≠ 0 := by
    by_contra! h0
    exact hncube ((cubic_minors_zero_iff_isCubeOfLinearForm hf hf0).mp ⟨h0.1, h0.2.1, h0.2.2⟩)
  obtain ⟨hmem, hΔ⟩ := cubic_catalecticant_minors_mem hf
  exact ⟨p₀, q₀, s₀, hmem, hΔ, hne,
    fun φ hφ hφ_mem ↦ cubic_deg2_apolar_eq_smul_minor hf hφ hφ_mem hne⟩

private lemma cubic_apolar_discr_eq {f φ : MvPolynomial (Fin 2) ℝ} (hf : f.IsHomogeneous 3)
    (hf0 : f ≠ 0) (hncube : ¬ IsCubeOfLinearForm f) (hmem : φ ∈ apolarAnnihilator f)
    {k : ℝ} {u v : Fin 2 → ℝ} (hφ0 : φ ≠ 0) (hφ_hom : φ.IsHomogeneous 2)
    (hφ_prod : φ = C k * (linearForm u * linearForm v)) :
    ∃ t : ℝ, t ≠ 0 ∧ t ^ 2 * binaryCubicDiscr f = -27 * (k * (u 0 * v 1 - u 1 * v 0)) ^ 2 := by
  obtain ⟨p₀, q₀, s₀, _, hΔ', _, huniq⟩ := cubic_minor_quad_spec hf hf0 hncube
  obtain ⟨t, hφ_eq⟩ := huniq φ hφ_hom hmem
  have ht : t ≠ 0 := fun h0 ↦ hφ0 (by rw [hφ_eq, h0, map_zero, zero_mul])
  have hmul : (C (t * p₀) * X 0 ^ 2 + C (t * q₀) * X 0 * X 1 + C (t * s₀) * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ) = C k * (linearForm u * linearForm v) := by
    rw [← hφ_prod, hφ_eq]; simp only [mul_add, ← mul_assoc, ← map_mul]
  have hdiscr := quad_discr_eq_of_eq_mul hmul
  exact ⟨t, ht, by linear_combination 27 * t ^ 2 * hΔ' - 27 * hdiscr⟩

/-- A nonzero real binary cubic form has real Waring rank `2` iff its discriminant is strictly
negative. -/
theorem waringRank_eq_two_iff_binaryCubicDiscr_lt_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) : waringRank f 3 = 2 ↔ binaryCubicDiscr f < 0 := by
  constructor
  · intro hrk2
    have hncube : ¬ IsCubeOfLinearForm f := by
      rw [← waringRank_eq_one_iff_isCubeOfLinearForm hf hf0]; omega
    obtain ⟨φ, hφ_mem, hsq⟩ := (waringRank_le_iff_exists_isSquarefreeRealRooted hf).mp hrk2.le
    obtain ⟨hφ0, hφ_hom, k, v, hk, _, hv_pair, hφ_prod⟩ := hsq
    rw [Fin.prod_univ_two] at hφ_prod
    obtain ⟨t, _, hid⟩ := cubic_apolar_discr_eq hf hf0 hncube hφ_mem hφ0 hφ_hom hφ_prod
    have hnp : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := by
      simpa [Function.onFun, areNonProportional_iff] using hv_pair (by decide : (0 : Fin 2) ≠ 1)
    have hneg : t ^ 2 * binaryCubicDiscr f < 0 := by
      rw [hid]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero hk hnp)]
    exact neg_of_mul_neg_right hneg (sq_nonneg t)
  · intro hlt
    have hncube : ¬ IsCubeOfLinearForm f := fun hcube ↦ by
      linarith [binaryCubicDiscr_eq_zero_of_isCubeOfLinearForm hcube]
    have hge2 : 2 ≤ waringRank f 3 := by
      have hge1 := (one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf)
      have hne1 : waringRank f 3 ≠ 1 := by
        rwa [ne_eq, waringRank_eq_one_iff_isCubeOfLinearForm hf hf0]
      omega
    obtain ⟨p₀, q₀, s₀, hψ_mem, hΔ', _, _⟩ := cubic_minor_quad_spec hf hf0 hncube
    have hle2 : waringRank f 3 ≤ 2 :=
      (waringRank_le_iff_exists_isSquarefreeRealRooted hf).mpr
        ⟨_, hψ_mem, isSquarefreeRealRooted_quad_of_discr_pos (by linarith)⟩
    omega

/-- A nonzero real binary cubic form has real border rank `2` iff its discriminant is nonpositive
and it is not the cube of a linear form. -/
theorem borderRank_eq_two_iff_binaryCubicDiscr_le_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) :
    borderRank f 3 = 2 ↔ binaryCubicDiscr f ≤ 0 ∧ ¬ IsCubeOfLinearForm f := by
  constructor
  · intro hbr2
    have hncube : ¬ IsCubeOfLinearForm f := by
      rw [← borderRank_eq_one_iff_isCubeOfLinearForm hf hf0]; omega
    obtain ⟨φ, hφ_mem, hreal⟩ := (borderRank_le_iff_exists_isRealRooted hf).mp hbr2.le
    obtain ⟨hφ0, hφ_hom, k, v, _, _, hφ_prod⟩ := hreal
    rw [Fin.prod_univ_two] at hφ_prod
    obtain ⟨t, ht, hid⟩ := cubic_apolar_discr_eq hf hf0 hncube hφ_mem hφ0 hφ_hom hφ_prod
    have hnp : t ^ 2 * binaryCubicDiscr f ≤ 0 := by
      rw [hid]; nlinarith [sq_nonneg (k * (v 0 0 * v 1 1 - v 0 1 * v 1 0))]
    exact ⟨nonpos_of_mul_nonpos_right hnp (sq_pos_of_ne_zero ht), hncube⟩
  · rintro ⟨hle0, hncube⟩
    have hge2 : 2 ≤ borderRank f 3 := by
      have hge1 := one_le_borderRank_of_ne_zero hf hf0
      have hne1 : borderRank f 3 ≠ 1 := by
        rwa [ne_eq, borderRank_eq_one_iff_isCubeOfLinearForm hf hf0]
      omega
    obtain ⟨p₀, q₀, s₀, hψ_mem, hΔ', hne, _⟩ := cubic_minor_quad_spec hf hf0 hncube
    have hmin_nn : 0 ≤ q₀ ^ 2 - 4 * p₀ * s₀ := by linarith
    have hreal : IsRealRooted (C p₀ * X 0 ^ 2 + C q₀ * X 0 * X 1 + C s₀ * X 1 ^ 2) 2 := by
      rcases hmin_nn.lt_or_eq with hpos | heq
      · exact (isSquarefreeRealRooted_quad_of_discr_pos hpos).isRealRooted
      · exact isRealRooted_quad_of_discr_eq_zero hne heq.symm
    have hle2 : borderRank f 3 ≤ 2 :=
      (borderRank_le_iff_exists_isRealRooted hf).mpr ⟨_, hψ_mem, hreal⟩
    omega

/-- A nonzero real binary cubic form has real Waring rank `3` iff it is not the cube of a
linear form and has nonnegative discriminant. -/
theorem waringRank_eq_three_iff {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) :
    waringRank f 3 = 3 ↔ ¬ IsCubeOfLinearForm f ∧ 0 ≤ binaryCubicDiscr f := by
  have hge := (one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf)
  have hle := waringRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 3) hf
  have h1 := waringRank_eq_one_iff_isCubeOfLinearForm hf hf0
  have h2 := waringRank_eq_two_iff_binaryCubicDiscr_lt_zero hf hf0
  constructor
  · intro h3
    refine ⟨fun hc ↦ by have := h1.mpr hc; omega, ?_⟩
    by_contra! hlt; have := h2.mpr hlt; omega
  · rintro ⟨hnc, hnn⟩
    have hne1 : waringRank f 3 ≠ 1 := mt h1.mp hnc
    have hne2 : waringRank f 3 ≠ 2 := fun h2' ↦ by linarith [h2.mp h2']
    omega

/-- A nonzero real binary cubic form has real border rank `3` iff its discriminant is strictly
positive. -/
theorem borderRank_eq_three_iff {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) :
    borderRank f 3 = 3 ↔ 0 < binaryCubicDiscr f := by
  have hge := one_le_borderRank_of_ne_zero hf hf0
  have hle := borderRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 3) hf
  have h1 := borderRank_eq_one_iff_isCubeOfLinearForm hf hf0
  have h2 := borderRank_eq_two_iff_binaryCubicDiscr_le_zero hf hf0
  constructor
  · intro h3
    by_contra! hle0
    have hnc : ¬ IsCubeOfLinearForm f := fun hc ↦ by have := h1.mpr hc; omega
    have := h2.mpr ⟨hle0, hnc⟩; omega
  · intro hpos
    have hne1 : borderRank f 3 ≠ 1 := fun h1' ↦ by
      linarith [binaryCubicDiscr_eq_zero_of_isCubeOfLinearForm (h1.mp h1')]
    have hne2 : borderRank f 3 ≠ 2 := fun h2' ↦ by linarith [(h2.mp h2').1]
    omega

/-- Complete classification of the real Waring rank of a nonzero binary cubic form. -/
theorem waringRank_of_isHomogeneous_three {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) :
    waringRank f 3 =
      if IsCubeOfLinearForm f then 1 else if binaryCubicDiscr f < 0 then 2 else 3 := by
  have hge := (one_le_borderRank_of_ne_zero hf hf0).trans (borderRank_le_waringRank hf)
  have hle := waringRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 3) hf
  split_ifs with hcube hlt
  · exact (waringRank_eq_one_iff_isCubeOfLinearForm hf hf0).mpr hcube
  · exact (waringRank_eq_two_iff_binaryCubicDiscr_lt_zero hf hf0).mpr hlt
  · have hne1 : waringRank f 3 ≠ 1 := fun h1 ↦
      hcube ((waringRank_eq_one_iff_isCubeOfLinearForm hf hf0).mp h1)
    have hne2 : waringRank f 3 ≠ 2 := fun h2 ↦
      hlt ((waringRank_eq_two_iff_binaryCubicDiscr_lt_zero hf hf0).mp h2)
    omega

/-- Complete classification of the real border rank of a nonzero binary cubic form. -/
theorem borderRank_of_isHomogeneous_three {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) :
    borderRank f 3 =
      if IsCubeOfLinearForm f then 1 else if binaryCubicDiscr f ≤ 0 then 2 else 3 := by
  have hge := one_le_borderRank_of_ne_zero hf hf0
  have hle := borderRank_le_deg_of_isHomogeneous (by omega : 1 ≤ 3) hf
  split_ifs with hcube hle0
  · exact (borderRank_eq_one_iff_isCubeOfLinearForm hf hf0).mpr hcube
  · exact (borderRank_eq_two_iff_binaryCubicDiscr_le_zero hf hf0).mpr ⟨hle0, hcube⟩
  · have hne1 : borderRank f 3 ≠ 1 := fun h1 ↦
      hcube ((borderRank_eq_one_iff_isCubeOfLinearForm hf hf0).mp h1)
    have hne2 : borderRank f 3 ≠ 2 := fun h2 ↦
      hle0 ((borderRank_eq_two_iff_binaryCubicDiscr_le_zero hf hf0).mp h2).1
    omega

end DegreeThree

/-! ### 4. Vacuous Biharmonicity (`d ≤ 3`) and `d = 4, 5` Low-Rank Exclusions -/

section LowRankExclusions

/-- For `1 ≤ d ≤ 3`, every nonzero homogeneous real binary form is automatically biharmonic
and satisfies `1 ≤ borderRank f d ≤ waringRank f d ≤ d`. -/
theorem isBiharmonic_and_ranks_of_isHomogeneous_le_three {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    IsBiharmonic f ∧ 1 ≤ borderRank f d ∧ borderRank f d ≤ waringRank f d ∧
      waringRank f d ≤ d :=
  ⟨isBiharmonic_of_isHomogeneous_le_three hf hd3, one_le_borderRank_of_ne_zero hf hf0,
    borderRank_le_waringRank hf, waringRank_le_deg_of_isHomogeneous hd1 hf⟩

/-- For `d ≥ 4`, no nonzero biharmonic real binary form has real border rank `1`, because no
nonzero `d`-th power of a real linear form is biharmonic. -/
theorem biharmonic_borderRank_ne_one {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f) : borderRank f d ≠ 1 := by
  intro h1
  obtain ⟨c, v, hc, hv0, rfl⟩ :=
    (borderRank_eq_one_iff_exists_linearForm_pow (by omega) hf hf0).mp h1
  exact not_isBiharmonic_linearForm_pow hd hc hv0 hb

/-- For `d ≥ 4`, no nonzero biharmonic real binary form has real Waring rank `1`. -/
theorem biharmonic_waringRank_ne_one {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f) : waringRank f d ≠ 1 := by
  intro h1
  obtain ⟨c, v, hc, hv0, rfl⟩ :=
    (waringRank_eq_one_iff_exists_linearForm_pow (by omega) hf hf0).mp h1
  exact not_isBiharmonic_linearForm_pow hd hc hv0 hb

/-- Every nonzero biharmonic binary quartic has real border rank in `{2, 3, 4}`. -/
theorem biharmonic_quartic_borderRank_mem {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 4) (hf0 : f ≠ 0) (hb : IsBiharmonic f) :
    borderRank f 4 ∈ ({2, 3, 4} : Set ℕ) :=
  biharmonic_borderRank_mem (by omega) hf hf0 hb

/-- Every nonzero biharmonic binary quartic has real Waring rank in `{2, 3, 4}`. -/
theorem biharmonic_quartic_waringRank_mem {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 4) (hf0 : f ≠ 0) (hb : IsBiharmonic f) :
    waringRank f 4 ∈ ({2, 3, 4} : Set ℕ) :=
  biharmonic_waringRank_mem (by omega) hf hf0 hb

/-- Every nonzero biharmonic binary quintic has real border rank in `{3, 4, 5}`. -/
theorem biharmonic_quintic_borderRank_mem {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 5) (hf0 : f ≠ 0) (hb : IsBiharmonic f) :
    borderRank f 5 ∈ ({3, 4, 5} : Set ℕ) :=
  biharmonic_borderRank_mem (by omega) hf hf0 hb

/-- Every nonzero biharmonic binary quintic has real Waring rank in `{3, 4, 5}`. -/
theorem biharmonic_quintic_waringRank_mem {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 5) (hf0 : f ≠ 0) (hb : IsBiharmonic f) :
    waringRank f 5 ∈ ({3, 4, 5} : Set ℕ) :=
  biharmonic_waringRank_mem (by omega) hf hf0 hb

/-- No nonzero biharmonic binary quintic has real border rank `2`. -/
theorem biharmonic_quintic_borderRank_ne_two {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 5) (hf0 : f ≠ 0) (hb : IsBiharmonic f) : borderRank f 5 ≠ 2 := by
  have hmem := biharmonic_quintic_borderRank_mem hf hf0 hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

/-- No nonzero biharmonic binary quintic has real border rank at most `2`. -/
theorem biharmonic_quintic_not_borderRank_le_two {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 5) (hf0 : f ≠ 0) (hb : IsBiharmonic f) : ¬ borderRank f 5 ≤ 2 := by
  have hmem := biharmonic_quintic_borderRank_mem hf hf0 hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

/-- No nonzero biharmonic binary quintic has real Waring rank `2`. -/
theorem biharmonic_quintic_waringRank_ne_two {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.IsHomogeneous 5) (hf0 : f ≠ 0) (hb : IsBiharmonic f) : waringRank f 5 ≠ 2 := by
  have hmem := biharmonic_quintic_waringRank_mem hf hf0 hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

end LowRankExclusions

end Papers.arxiv_2610_17565
