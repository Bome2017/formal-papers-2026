module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30078.Defs
public import Papers.arxiv_2608_30078.BinomialPoly
public import Papers.arxiv_2608_30078.HeisenbergNilmanifolds
public import Papers.arxiv_2608_30078.APPartition

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bracket Polynomial Equidistribution and G₁/G₂ Bounds

Uniform dichotomy exponents, Mal'cev coordinate sequences on $G_1/\Gamma_1$, $G_2/\Gamma_2$, and
$G_3/\Gamma_3$, Section 7.1 equidistribution and binomial major-arc approximation on $G_1/\Gamma_1$,
and Section 7.2 total equidistribution bounds on $G_2/\Gamma_2$ from Khalid Younis, *Sets whose
differences avoid a bracket quadratic* (`arXiv:2608.30078`).

## Main declarations

* Uniform exponents & admissibility (`main.tex:678-679`): `bracketExp1`, `bracketExp2`,
  `bracketExp3`, `one_le_bracketExp1`, `one_le_bracketExp2`, `one_le_bracketExp3`,
  `IsBracketKappa`, `isBracketKappa_def`, `isBracketKappa_iff`, `exists_isBracketKappa`.
* Mal'cev coordinate sequences (`main.tex:682, 698-721, 817, 887`): `g1TildeSeq`,
  `g1TildeSeq_def`, `F1Coord_g1TildeSeq`, `isCoordPolySeq_g1TildeSeq`, `g2TildeSeq`,
  `g2TildeSeq_def`, `isCoordPolySeq_g2TildeSeq`, `g1TildeSeq_factor_g2`, `g3TildeSeq`,
  `g3TildeSeq_def`, `isCoordPolySeq_g3TildeSeq`.
* Section 7.1 (`main.tex:682-694`): `expSum_bracket_le_of_equidG1`,
  `exists_binom_approx_of_not_equidG1`.
* Section 7.2 (`main.tex:724-765`): `expSum_bracket_le_of_totalequidG2_even`.
-/

public section

open Filter Polynomial
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Degree-Dependent Uniform Exponents and Admissible `(κ₁, κ₂, κ₃)` -/

/-- Uniform coordinate dichotomy exponent on $G_1/\Gamma_1$ at degree `2 * max 1 (max U V)`. -/
noncomputable def bracketExp1 (U V : ℕ) : ℕ :=
  Classical.choose
    (QuotientGroup.coord_malcev_total_dichotomy (2 * max 1 (max U V)) 3 (by omega) (by omega))

/-- Uniform coordinate dichotomy exponent on $G_2/\Gamma_2$ at degree `2 * max 1 (max U V)`. -/
noncomputable def bracketExp2 (U V : ℕ) : ℕ :=
  Classical.choose
    (QuotientGroup.coord_malcev_total_dichotomy (2 * max 1 (max U V)) 2 (by omega) (by omega))

/-- Uniform coordinate dichotomy exponent on $G_3/\Gamma_3$ at degree `max 1 V`. -/
noncomputable def bracketExp3 (V : ℕ) : ℕ :=
  Classical.choose
    (QuotientGroup.coord_malcev_total_dichotomy (max 1 V) 1 (by omega) (by omega))

/-- Definitional unfolding of `bracketExp1`. -/
lemma bracketExp1_def (U V : ℕ) :
    bracketExp1 U V = Classical.choose
      (QuotientGroup.coord_malcev_total_dichotomy
        (2 * max 1 (max U V)) 3 (by omega) (by omega)) := by
  unfold bracketExp1
  rfl

/-- Definitional unfolding of `bracketExp2`. -/
lemma bracketExp2_def (U V : ℕ) :
    bracketExp2 U V = Classical.choose
      (QuotientGroup.coord_malcev_total_dichotomy
        (2 * max 1 (max U V)) 2 (by omega) (by omega)) := by
  unfold bracketExp2
  rfl

/-- Definitional unfolding of `bracketExp3`. -/
lemma bracketExp3_def (V : ℕ) :
    bracketExp3 V = Classical.choose
      (QuotientGroup.coord_malcev_total_dichotomy (max 1 V) 1 (by omega) (by omega)) := by
  unfold bracketExp3
  rfl

/-- The $G_1/\Gamma_1$ dichotomy exponent is at least `1`. -/
theorem one_le_bracketExp1 (U V : ℕ) : 1 ≤ bracketExp1 U V :=
  (Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy (2 * max 1 (max U V)) 3 (by omega) (by omega))).1

/-- The $G_2/\Gamma_2$ dichotomy exponent is at least `1`. -/
theorem one_le_bracketExp2 (U V : ℕ) : 1 ≤ bracketExp2 U V :=
  (Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy (2 * max 1 (max U V)) 2 (by omega) (by omega))).1

/-- The $G_3/\Gamma_3$ dichotomy exponent is at least `1`. -/
theorem one_le_bracketExp3 (V : ℕ) : 1 ≤ bracketExp3 V :=
  (Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy (max 1 V) 1 (by omega) (by omega))).1

/-- Admissibility conditions on $(\kappa_1, \kappa_2, \kappa_3)$ in Section 7 (`main.tex:678-679`),
ensuring all equidistribution, major-arc, and positivity estimates in Sections 7.1–7.4 hold. -/
def IsBracketKappa (U V : ℕ) (κ₁ κ₂ κ₃ : ℝ) : Prop :=
  0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ κ₃ < 1 / 4 ∧
  2 * (bracketExp1 U V : ℝ) * κ₁ < 1 ∧
  (6 * (bracketExp1 U V : ℝ) + 6) * κ₁ < κ₂ ∧
  4 * (bracketExp1 U V : ℝ) * κ₁ + 6 * (bracketExp2 U V : ℝ) * κ₂ < 1 ∧
  (bracketExp1 U V : ℝ) * κ₁ + 2 * (bracketExp3 V : ℝ) * κ₃ < 1 ∧
  (6 * (bracketExp1 U V : ℝ) + 6) * κ₁ + (6 * (bracketExp2 U V : ℝ) + 6) * κ₂ < κ₃

/-- Definitional unfolding of `IsBracketKappa`. -/
lemma isBracketKappa_def (U V : ℕ) (κ₁ κ₂ κ₃ : ℝ) :
    IsBracketKappa U V κ₁ κ₂ κ₃ =
      (0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ κ₃ < 1 / 4 ∧
      2 * (bracketExp1 U V : ℝ) * κ₁ < 1 ∧
      (6 * (bracketExp1 U V : ℝ) + 6) * κ₁ < κ₂ ∧
      4 * (bracketExp1 U V : ℝ) * κ₁ + 6 * (bracketExp2 U V : ℝ) * κ₂ < 1 ∧
      (bracketExp1 U V : ℝ) * κ₁ + 2 * (bracketExp3 V : ℝ) * κ₃ < 1 ∧
      (6 * (bracketExp1 U V : ℝ) + 6) * κ₁ + (6 * (bracketExp2 U V : ℝ) + 6) * κ₂ < κ₃) := by
  rfl

/-- Characterization lemma for `IsBracketKappa`. -/
@[simp, grind =]
theorem isBracketKappa_iff (U V : ℕ) (κ₁ κ₂ κ₃ : ℝ) :
    IsBracketKappa U V κ₁ κ₂ κ₃ ↔
      0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ κ₃ < 1 / 4 ∧
      2 * (bracketExp1 U V : ℝ) * κ₁ < 1 ∧
      (6 * (bracketExp1 U V : ℝ) + 6) * κ₁ < κ₂ ∧
      4 * (bracketExp1 U V : ℝ) * κ₁ + 6 * (bracketExp2 U V : ℝ) * κ₂ < 1 ∧
      (bracketExp1 U V : ℝ) * κ₁ + 2 * (bracketExp3 V : ℝ) * κ₃ < 1 ∧
      (6 * (bracketExp1 U V : ℝ) + 6) * κ₁ + (6 * (bracketExp2 U V : ℝ) + 6) * κ₂ < κ₃ := by
  exact Iff.rfl

/-- Existence of an admissible triple `(κ₁, κ₂, κ₃)` for arbitrary degree parameters `U, V`. -/
theorem exists_isBracketKappa (U V : ℕ) :
    ∃ κ₁ κ₂ κ₃ : ℝ, IsBracketKappa U V κ₁ κ₂ κ₃ := by
  set E₁ : ℝ := (bracketExp1 U V : ℝ); set E₂ : ℝ := (bracketExp2 U V : ℝ)
  set E₃ : ℝ := (bracketExp3 V : ℝ)
  have hE₁ : 1 ≤ E₁ := Nat.one_le_cast.mpr (one_le_bracketExp1 U V)
  have hE₂ : 1 ≤ E₂ := Nat.one_le_cast.mpr (one_le_bracketExp2 U V)
  have hE₃ : 1 ≤ E₃ := Nat.one_le_cast.mpr (one_le_bracketExp3 V)
  set κ₃ : ℝ := 1 / (4 * E₃ + 4); set κ₂ : ℝ := κ₃ / (12 * E₂ + 12)
  set κ₁ : ℝ := κ₂ / (12 * E₁ + 12)
  have hκ₃ : 0 < κ₃ := by positivity
  have hκ₂ : 0 < κ₂ := by positivity
  have hκ₁ : 0 < κ₁ := by positivity
  have h6E₁ : (6 * E₁ + 6) * κ₁ = κ₂ / 2 := by dsimp only [κ₁]; field_simp; ring
  have h6E₂ : (6 * E₂ + 6) * κ₂ = κ₃ / 2 := by dsimp only [κ₂]; field_simp; ring
  have hκ₃_lt : κ₃ < 1 / 4 := by
    dsimp only [κ₃]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2E₃ : 2 * E₃ * κ₃ < 1 / 2 := by
    dsimp only [κ₃]; rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨κ₁, κ₂, κ₃, hκ₁, hκ₂, hκ₃, hκ₃_lt, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### Section 2: Mal'cev Coordinate Sequences `g1TildeSeq`, `g2TildeSeq`, `g3TildeSeq` -/

/-- Mal'cev coordinate sequence $\widetilde{g_1}(n)$ on $G_1/\Gamma_1$ (`main.tex:682`). -/
noncomputable def g1TildeSeq (θ : ℝ) (P Q : Polynomial ℚ) (R : Polynomial ℝ) (n : ℤ) :
    Fin 3 → ℝ :=
  heisToMalcev ⟨θ * (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ), R.eval (n : ℝ),
    θ * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)⟩

/-- Definitional unfolding of `g1TildeSeq`. -/
lemma g1TildeSeq_def (θ : ℝ) (P Q : Polynomial ℚ) (R : Polynomial ℝ) (n : ℤ) :
    g1TildeSeq θ P Q R n =
      heisToMalcev ⟨θ * (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ), R.eval (n : ℝ),
        θ * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)⟩ := by rfl

/-- Evaluating the Heisenberg bracket observable `F1Coord` along `g1TildeSeq`. -/
theorem F1Coord_g1TildeSeq (θ : ℝ) (P Q : Polynomial ℚ) (R : Polynomial ℝ) (n : ℤ) :
    F1Coord (g1TildeSeq θ P Q R n) =
      e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
        (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) := by
  rw [g1TildeSeq_def, F1Coord_def, malcevToHeis_heisToMalcev, F1Heis_def]; congr 1; ring

/-- `g1TildeSeq` is a coordinate polynomial sequence on $G_1/\Gamma_1$ with weighted degrees
`heisDeg (max U V)`. -/
theorem isCoordPolySeq_g1TildeSeq {U V : ℕ} {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hP : P.natDegree ≤ U) (hQ : Q.natDegree ≤ U) (hR : R.natDegree ≤ V) (θ : ℝ) :
    QuotientGroup.IsCoordPolySeq (heisDeg (max U V)) heisStructConst (g1TildeSeq θ P Q R) := by
  let PR := P.map (algebraMap ℚ ℝ); let QR := Q.map (algebraMap ℚ ℝ)
  have hPR : PR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hP
  have hQR : QR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hQ
  refine ⟨![Polynomial.C θ * QR, R, Polynomial.C θ * PR - Polynomial.C θ * QR * R],
    fun r ↦ ⟨fun h ↦ by omega, ?_⟩,
    fun n ↦ by ext r; rw [g1TildeSeq_def, heisToMalcev_def]; fin_cases r <;> simp [PR, QR]⟩
  fin_cases r
  · simpa using (Polynomial.natDegree_C_mul_le θ QR).trans (hQR.trans (le_max_left U V))
  · simpa using hR.trans (le_max_right U V)
  · have := (Polynomial.natDegree_C_mul_le θ QR).trans hQR
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp; omega))
      (Polynomial.natDegree_mul_le.trans (by simp; omega)))

/-- Mal'cev coordinate sequence $\widetilde{g_2}(n)$ on the abelian subnilmanifold $G_2/\Gamma_2$
(`main.tex:713`). -/
noncomputable def g2TildeSeq (k₁ k₂ : ℤ) (P : Polynomial ℚ) (R T : Polynomial ℝ)
    (rU qU : ℝ) (n : ℤ) : Fin 2 → ℝ :=
  ![R.eval (n : ℝ) / (k₁ : ℝ),
    (-(k₂ : ℝ) * rU / ((k₁ : ℝ) * qU)) * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
      T.eval (n : ℝ) * R.eval (n : ℝ) +
      ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * (R.eval (n : ℝ)) ^ 2]

/-- Definitional unfolding of `g2TildeSeq`. -/
lemma g2TildeSeq_def (k₁ k₂ : ℤ) (P : Polynomial ℚ) (R T : Polynomial ℝ)
    (rU qU : ℝ) (n : ℤ) :
    g2TildeSeq k₁ k₂ P R T rU qU n =
      ![R.eval (n : ℝ) / (k₁ : ℝ),
        (-(k₂ : ℝ) * rU / ((k₁ : ℝ) * qU)) * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
          T.eval (n : ℝ) * R.eval (n : ℝ) +
          ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * (R.eval (n : ℝ)) ^ 2] := by rfl

/-- `g2TildeSeq` is a coordinate polynomial sequence on $G_2/\Gamma_2$ with weighted degrees
`![V, 2 * max U V]`. -/
theorem isCoordPolySeq_g2TildeSeq {U V : ℕ} {P : Polynomial ℚ} {R T : Polynomial ℝ}
    (hP : P.natDegree ≤ U) (hT : T.natDegree ≤ max U V) (hR : R.natDegree ≤ V)
    (k₁ k₂ : ℤ) (rU qU : ℝ) :
    QuotientGroup.IsCoordPolySeq ![V, 2 * max U V] (zeroStructConst 2)
      (g2TildeSeq k₁ k₂ P R T rU qU) := by
  let PR := P.map (algebraMap ℚ ℝ)
  have hPR : PR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hP
  refine ⟨![Polynomial.C ((k₁ : ℝ)⁻¹) * R,
    Polynomial.C (-(k₂ : ℝ) * rU / ((k₁ : ℝ) * qU)) * PR - T * R +
      Polynomial.C ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * R ^ 2],
    fun r ↦ ⟨fun h ↦ by omega, ?_⟩, fun n ↦ by
      ext r; rw [g2TildeSeq_def]; fin_cases r <;> simp [PR, div_eq_inv_mul]⟩
  fin_cases r
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hR
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp; omega))
        (Polynomial.natDegree_mul_le.trans (by simp; omega))))
      ((Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_pow_le.trans (by simp; omega))))

/-- Exact Heisenberg matrix factorization $\widetilde{g_1}(n) = \widetilde{\varepsilon_2}(n)
\widetilde{g_2}(n)\widetilde{\gamma_2}(n)$ (`main.tex:698-721`). -/
theorem g1TildeSeq_factor_g2 {k₁ k₂ aU : ℤ} {θ rU qU tU' : ℝ}
    {P Q : Polynomial ℚ} {R A T : Polynomial ℝ}
    (hk₁ : k₁ ≠ 0) (hqU : qU ≠ 0)
    (hθU : θ * qU = ((aU : ℝ) - (k₂ : ℝ) * rU) / (k₁ : ℝ) + tU')
    (hθQ : ∀ n : ℤ, θ * (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) +
      ((k₂ : ℝ) / (k₁ : ℝ)) * R.eval (n : ℝ) = A.eval (n : ℝ) / (k₁ : ℝ) + T.eval (n : ℝ))
    (n : ℤ) :
    (⟨θ * (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ), R.eval (n : ℝ),
        θ * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)⟩ : TauCeti.HeisenbergGroup ℝ) =
      ⟨T.eval (n : ℝ), 0, (tU' / qU) * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)⟩ *
        g2Map (-k₂) k₁ (g2TildeSeq k₁ k₂ P R T rU qU n) *
        ⟨A.eval (n : ℝ) / (k₁ : ℝ), 0,
          ((aU : ℝ) / ((k₁ : ℝ) * qU)) * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)⟩ := by
  have hk₁R : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₁
  have hQ := hθQ n
  ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, g2Map_x, g2Map_y, g2Map_z, g2TildeSeq_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, mul_zero, add_zero, zero_add]
  · field_simp [hk₁R] at hQ ⊢; linarith
  · field_simp [hk₁R]
  · rw [eq_div_of_mul_eq hqU hθU]; field_simp [hk₁R, hqU]; ring

/-- Mal'cev coordinate sequence $\widetilde{g_3}(n)$ on $G_3/\Gamma_3$ (`main.tex:817, 887`). -/
noncomputable def g3TildeSeq (q : ℤ) (R : Polynomial ℝ) (n : ℤ) : Fin 1 → ℝ :=
  ![R.eval (n : ℝ) / (q : ℝ)]

/-- Definitional unfolding of `g3TildeSeq`. -/
lemma g3TildeSeq_def (q : ℤ) (R : Polynomial ℝ) (n : ℤ) :
    g3TildeSeq q R n = ![R.eval (n : ℝ) / (q : ℝ)] := by rfl

/-- `g3TildeSeq` is a coordinate polynomial sequence on $G_3/\Gamma_3$ of degree `![V]`. -/
theorem isCoordPolySeq_g3TildeSeq {V : ℕ} {R : Polynomial ℝ}
    (hR : R.natDegree ≤ V) (q : ℤ) :
    QuotientGroup.IsCoordPolySeq ![V] (zeroStructConst 1) (g3TildeSeq q R) :=
  ⟨![Polynomial.C ((q : ℝ)⁻¹) * R],
    fun r ↦ ⟨fun h ↦ by omega, by fin_cases r; exact (Polynomial.natDegree_C_mul_le _ _).trans hR⟩,
    fun n ↦ by ext r; fin_cases r; simp [g3TildeSeq_def, div_eq_inv_mul]⟩

/-! ### Section 3: Shared Utilities and Section 7.1 (`G₁/Γ₁` Equidistribution) -/

private lemma exists_nat_rpow_gt {C α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C < (X : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1) ^ (1 / α))
  refine ⟨max N 1, le_max_right _ _, fun X hX ↦ lt_of_le_of_lt (le_max_left C 1) ?_⟩
  have hr := Real.rpow_lt_rpow (by positivity)
    (lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hX : (N : ℝ) ≤ X)) hα
  rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hr

private lemma mul_rpow_lt_of_rpow_gt {C c α : ℝ} {X : ℕ}
    (hX : 1 ≤ X) (hc : 0 < c) (hgt : C / c < (X : ℝ) ^ (-α)) : C * (X : ℝ) ^ α < c := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [div_lt_iff₀ hc, Real.rpow_neg hXpos.le] at hgt
  have h1 := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hXpos α)
  rwa [mul_comm _ c, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hXpos α).ne', mul_one] at h1

private lemma rpow_mul_rpow_lt {X : ℕ} (hX1 : 1 ≤ X) {A B c a b : ℝ} (hc : 0 < c)
    (hgt : A * B / c < (X : ℝ) ^ (-(a + b))) : (A * (X : ℝ) ^ a) * (B * (X : ℝ) ^ b) < c := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [show (A * (X : ℝ) ^ a) * (B * (X : ℝ) ^ b) = (A * B) * (X : ℝ) ^ (a + b) by
    rw [Real.rpow_add hXpos]; ring]
  exact mul_rpow_lt_of_rpow_gt hX1 hc hgt

private lemma rpow_sq_mul_lt {X : ℕ} (hX1 : 1 ≤ X) {K B c a b : ℝ} (hc : 0 < c)
    (hgt : K ^ 2 * B / c < (X : ℝ) ^ (-(2 * a + b))) :
    (K * (X : ℝ) ^ a) ^ ((3 : ℝ) - 1) * (B * (X : ℝ) ^ b) < c := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow,
    ← Real.rpow_natCast ((X : ℝ) ^ a) 2, ← Real.rpow_mul hXpos.le, Nat.cast_ofNat, mul_comm a 2]
  exact rpow_mul_rpow_lt hX1 hc hgt

private lemma rpow_div_delta_eq {X : ℕ} (hX : 1 ≤ X) {A κ μ' : ℝ} (E : ℕ) :
    (A / (X : ℝ) ^ (-κ / μ')) ^ E = A ^ E * (X : ℝ) ^ ((E : ℝ) * κ / μ') := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [neg_div, Real.rpow_neg hXpos.le, div_inv_eq_mul, mul_pow,
    ← Real.rpow_natCast ((X : ℝ) ^ (κ / μ')) E, ← Real.rpow_mul hXpos.le]; congr 2; ring

private lemma rpow_div_delta_rpow {X : ℕ} (hX1 : 1 ≤ X) {A κ μ' p : ℝ} (E : ℕ) (hA : 0 ≤ A) :
    ((A / (X : ℝ) ^ (-κ / μ')) ^ E) ^ p = (A ^ (E : ℝ)) ^ p * (X : ℝ) ^ ((E : ℝ) * κ / μ' * p) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [rpow_div_delta_eq hX1 E, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast A E, ← Real.rpow_mul hXpos.le]

private lemma rpow_delta_pos_le_one {X : ℕ} (hX1 : 1 ≤ X) (κ μ' : ℝ) (hκ : 0 < κ) (hμ' : 0 < μ') :
    0 < (X : ℝ) ^ (-κ / μ') ∧ (X : ℝ) ^ (-κ / μ') ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < X)) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hX1)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ'.le)⟩

private lemma t'_le_div_X {X i : ℕ} {B x : ℝ} (hX1 : 1 ≤ X) (hi : 1 ≤ i) (hB : 0 ≤ B)
    (hx : x ≤ B / (X : ℝ) ^ i) : x ≤ B / (X : ℝ) :=
  hx.trans (div_le_div_of_nonneg_left hB (by exact_mod_cast (by omega : 0 < X))
    (by simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast hX1 : (1 : ℝ) ≤ X) hi))

private lemma norm_le_div_X_of_mul {X i : ℕ} {B x : ℝ} (hX1 : 1 ≤ X) (hi : 1 ≤ i) (hB : 0 ≤ B)
    (h : (X : ℝ) ^ i * x ≤ B) : x ≤ B / (X : ℝ) :=
  t'_le_div_X hX1 hi hB ((le_div_iff₀ (pow_pos (by exact_mod_cast (by omega : 0 < X)) i)).mpr
    (by linarith only [h]))

private lemma rpow_mul_lt_half {X : ℕ} (hX1 : 1 ≤ X) {C e : ℝ}
    (hgt : 2 * C < (X : ℝ) ^ (1 - e)) : C * (X : ℝ) ^ e / (X : ℝ) < 1 / 2 := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1 := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hXpos e)
  rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one] at h1
  rw [div_lt_div_iff₀ hXpos zero_lt_two]; linarith

private lemma abs_sub_mul_le {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (hd : |d| ≤ D) : |a * b - c * d| ≤ A * B + C * D := by
  have h1 := abs_sub (a * b) (c * d); rw [abs_mul, abs_mul] at h1
  linarith [mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha),
    mul_le_mul hc hd (abs_nonneg _) (le_trans (abs_nonneg _) hc)]

private lemma int_eq_zero_of_addCircle_norm_le {β c M K_bd B_bd : ℝ} {k : ℤ}
    (hM : 1 ≤ M) (hB_nn : 0 ≤ B_bd)
    (hc : ∀ m : ℤ, m ≠ 0 → c / |(m : ℝ)| ^ (M - 1) ≤ ‖(((m : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖)
    (hk : |(k : ℝ)| ≤ K_bd) (hnorm : ‖(((k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤ B_bd)
    (hlt : K_bd ^ (M - 1) * B_bd < c) : k = 0 := by
  by_contra hk0
  have h1 := ((div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk0)) (M - 1))
    ).mp ((hc k hk0).trans hnorm)).trans_eq (mul_comm _ _)
  have h2 := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hk (by linarith : 0 ≤ M - 1)) hB_nn
  linarith

private lemma norm_addCircle_add_int (x : ℝ) (m : ℤ) :
    ‖((x + (m : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ = ‖(x : AddCircle (1 : ℝ))‖ := by
  congr 1; rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]; exact ⟨m, by simp⟩

private lemma exists_int_realFwdDiff' {f : ℤ → ℝ} (hf : ∀ n : ℤ, ∃ m : ℤ, f n = (m : ℝ)) :
    ∀ (i : ℕ) (n : ℤ), ∃ m : ℤ, QuotientGroup.realFwdDiff i f n = (m : ℝ)
  | 0, n => hf n
  | i + 1, n => by
    obtain ⟨m₁, hm₁⟩ := exists_int_realFwdDiff' hf i (n + 1)
    obtain ⟨m₂, hm₂⟩ := exists_int_realFwdDiff' hf i n
    exact ⟨m₁ - m₂, by rw [QuotientGroup.realFwdDiff_succ, hm₁, hm₂, Int.cast_sub]⟩

private lemma exists_top_binomCoeff_int_sign {Q : Polynomial ℚ} {U : ℕ}
    (hU : U = Q.natDegree) (hU1 : 1 ≤ U) (hQint : IsIntValuedPoly Q) :
    let qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
    qU ≠ 0 ∧ 1 ≤ |qU| ∧ ∃ (qU_Z sgn_q : ℤ), qU = (qU_Z : ℝ) ∧ qU_Z ≠ 0 ∧
      1 ≤ qU_Z.natAbs ∧ qU = (sgn_q : ℝ) * (qU_Z.natAbs : ℝ) ∧
      (sgn_q : ℝ) * (sgn_q : ℝ) = 1 ∧ (sgn_q : ℝ) ≠ 0 := by
  dsimp only; set qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hU; omega
  have hqU_ne : qU ≠ 0 := by
    have hdeg : (Q.map (algebraMap ℚ ℝ)).natDegree = U :=
      (Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) Q).trans hU.symm
    dsimp only [qU]; rw [← hdeg, binomCoeff_natDegree_eq]
    exact mul_ne_zero (by positivity)
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hQ_ne))
  obtain ⟨qU_Z, hqU_Z⟩ : ∃ m : ℤ, qU = (m : ℝ) := by
    rw [show qU = QuotientGroup.realFwdDiff U _ 0 from binomCoeff_def _ _]
    exact exists_int_realFwdDiff'
      (fun n ↦ ⟨intValPoly Q hQint n, (intValPoly_cast_real hQint n).symm⟩) U 0
  have hqUZ_ne : qU_Z ≠ 0 := fun h0 ↦ hqU_ne (by rw [hqU_Z, h0]; simp)
  let sgn_q : ℤ := if 0 ≤ qU_Z then 1 else -1
  have hqU_sgn : qU = (sgn_q : ℝ) * (qU_Z.natAbs : ℝ) := by
    rw [hqU_Z]; dsimp only [sgn_q]; split_ifs with h0
    · rw [Int.cast_one, one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← Int.cast_natCast,
        Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0), Int.cast_neg, neg_neg]
  have hsgn_sq : (sgn_q : ℝ) * (sgn_q : ℝ) = 1 := by dsimp only [sgn_q]; split_ifs <;> norm_num
  refine ⟨hqU_ne, ?_, qU_Z, sgn_q, hqU_Z, hqUZ_ne, Int.natAbs_pos.mpr hqUZ_ne, hqU_sgn, hsgn_sq,
    fun h0 ↦ by rw [h0, mul_zero] at hsgn_sq; norm_num at hsgn_sq⟩
  rw [hqU_Z, ← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast Int.natAbs_pos.mpr hqUZ_ne

private lemma theta_eq_of_top_binom {θ qU β tU' : ℝ} {k₁ qU_abs : ℕ} {aU k₂ sgn_q : ℤ}
    (hk₁ : 1 ≤ k₁) (hqU_abs : 1 ≤ qU_abs) (hqU_ne : qU ≠ 0)
    (hqU_sgn : qU = (sgn_q : ℝ) * (qU_abs : ℝ)) (hsgn_sq : (sgn_q : ℝ) * (sgn_q : ℝ) = 1)
    (hsgn_ne : (sgn_q : ℝ) ≠ 0)
    (hθ : qU * θ = ((aU : ℝ) - (k₂ : ℝ) * (β * qU)) / (k₁ : ℝ) + tU') :
    θ = (((sgn_q * aU : ℤ) : ℝ) + ((-(k₂ * (qU_abs : ℤ)) : ℤ) : ℝ) * β) /
        ((k₁ * qU_abs : ℕ) : ℝ) + tU' / qU := by
  have hk₁R : (k₁ : ℝ) ≠ 0 := by positivity
  have hqR : (qU_abs : ℝ) ≠ 0 := by positivity
  have h1 : θ = ((aU : ℝ) - (k₂ : ℝ) * (β * qU)) / ((k₁ : ℝ) * qU) + tU' / qU := by
    have h0 := eq_div_of_mul_eq hqU_ne (mul_comm θ qU ▸ hθ); rw [h0]; ring
  rw [h1, hqU_sgn]; push_cast; congr 1; field_simp [hk₁R, hqR, hsgn_ne]
  linear_combination -(aU : ℝ) * hsgn_sq

private lemma int_eq_zero_of_div_norm_le_rpow {β c μ' κ₁ κ₂ C_B : ℝ}
    {E₁ E₂ i₀ : ℕ} (Xval : ℕ) (hX1 : 1 ≤ Xval) (hμ'1 : 1 ≤ μ') (hc0 : 0 < c)
    (hc : ∀ m : ℤ, m ≠ 0 → c / |(m : ℝ)| ^ (μ' + 1 - 1) ≤ ‖(((m : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖)
    (hi₀1 : 1 ≤ i₀) (qval : ℕ) (hq1 : 1 ≤ qval)
    (hq_bd : (qval : ℝ) ≤ C_B * (3 / (Xval : ℝ) ^ (-κ₁ / μ')) ^ E₁)
    {kval : ℤ} (hk_bd : |(kval : ℝ)| ≤ (2 / (Xval : ℝ) ^ (-κ₂ / μ')) ^ E₂)
    (hsm : (Xval : ℝ) ^ i₀ *
      ‖(((kval : ℝ) * β / (qval : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (2 / (Xval : ℝ) ^ (-κ₂ / μ')) ^ E₂)
    (hX_gt : C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ * ((2 : ℝ) ^ (E₂ : ℝ)) ^ μ' / c <
      (Xval : ℝ) ^ (1 - ((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - (E₂ : ℝ) * κ₂)) : kval = 0 := by
  have hXpos : (0 : ℝ) < Xval := by exact_mod_cast (by omega : 0 < Xval)
  have hnorm : ‖(((kval : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (qval : ℝ) * ((2 / (Xval : ℝ) ^ (-κ₂ / μ')) ^ E₂ / Xval) :=
    ((div_le_iff₀ (by positivity : (0 : ℝ) < qval)).mp ((norm_addCircle_div_ge hq1 _).trans
      (norm_le_div_X_of_mul hX1 hi₀1 (by positivity) hsm))).trans_eq (mul_comm _ _)
  refine int_eq_zero_of_addCircle_norm_le (by linarith) (by positivity) hc hk_bd hnorm ?_
  rw [add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq_bd (by positivity)) (by positivity)).trans_lt ?_
  rw [rpow_div_delta_rpow hX1 E₂ zero_le_two, rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂,
    show (E₂ : ℝ) * κ₂ / μ' * μ' = (E₂ : ℝ) * κ₂ by field_simp [(by linarith : μ' ≠ 0)],
    show ((2 : ℝ) ^ (E₂ : ℝ)) ^ μ' * (Xval : ℝ) ^ ((E₂ : ℝ) * κ₂) *
      (C_B * ((3 : ℝ) ^ E₁ * (Xval : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) *
        ((2 : ℝ) ^ E₂ * (Xval : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (Xval : ℝ))) =
      (((2 : ℝ) ^ (E₂ : ℝ)) ^ μ' * (Xval : ℝ) ^ ((E₂ : ℝ) * κ₂)) *
        ((C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) *
          (Xval : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1)) by
        rw [Real.rpow_sub hXpos, Real.rpow_one, add_div, Real.rpow_add hXpos]; ring]
  exact rpow_mul_rpow_lt hX1 hc0 (by convert hX_gt using 2 <;> ring)

private lemma rpow_drop_tstar_le {X E₁ E₂ : ℕ} (hX1 : 1 ≤ X) {κ₁ κ₂ μ' C_B C_mul : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hμ' : 0 < μ') (hCB : 0 ≤ C_B) :
    let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
    (C_B * (3 / δ₁) ^ E₁) * ((2 / δ₂) ^ E₂ / (X : ℝ) +
      (2 / δ₂) ^ E₂ * (C_mul * (C_B * (3 / δ₁) ^ E₁ / (X : ℝ)))) ≤
      (C_B * (3 : ℝ) ^ E₁ * ((2 : ℝ) ^ E₂ + C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂)) *
        (X : ℝ) ^ ((2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1) := by
  dsimp only; have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1 : (2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (X : ℝ) ≤
      (2 : ℝ) ^ E₂ * ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / X) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by exact_mod_cast hX1)
        (by positivity))) hXpos.le) (by positivity)
  rw [rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂]
  refine (mul_le_mul_of_nonneg_left (by linarith only [h1,
    show (2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') *
      (C_mul * (C_B * ((3 : ℝ) ^ E₁ * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) / (X : ℝ))) =
    (C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) *
      ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (X : ℝ)) by ring] :
    _ ≤ ((2 : ℝ) ^ E₂ + C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) *
      ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (X : ℝ)))
    (by positivity)).trans_eq ?_
  rw [show (2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1 =
      (E₁ : ℝ) * κ₁ / μ' + ((E₁ : ℝ) * κ₁ / μ' + (E₂ : ℝ) * κ₂ / μ') - 1 by ring,
    Real.rpow_sub hXpos, Real.rpow_one, Real.rpow_add hXpos, Real.rpow_add hXpos]; ring

private lemma poly_eq_C_mul_of_binomCoeff {A B : Polynomial ℝ} {D : ℕ} {c : ℝ}
    (hA0 : A.eval 0 = 0) (hB0 : B.eval 0 = 0) (hA_deg : A.natDegree ≤ D) (hB_deg : B.natDegree ≤ D)
    (hbi : ∀ i ∈ Finset.Icc 1 D, binomCoeff A i = c * binomCoeff B i) : A = Polynomial.C c * B := by
  rw [poly_eq_sum_binomCoeff A D hA_deg, poly_eq_sum_binomCoeff B D hB_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0; simp [hA0, hB0]
  · rw [hbi i (Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩),
      Polynomial.C_mul, mul_assoc]

private lemma exists_ratPoly_binom_den (P : Polynomial ℚ) (D : ℕ) :
    ∃ (M : ℕ) (z : ℕ → ℤ), 1 ≤ M ∧
      ∀ i ∈ Finset.Icc 1 D, (M : ℝ) * binomCoeff (P.map (algebraMap ℚ ℝ)) i = (z i : ℝ) := by
  choose r hr using fun i ↦ binomCoeff_ratPoly (Q := P) i
  let M : ℕ := ∏ i ∈ Finset.Icc 1 D, (r i).den
  have hmem (i : ℕ) : ∃ z : ℤ, i ∈ Finset.Icc 1 D → (M : ℚ) * r i = (z : ℚ) := by
    by_cases hi : i ∈ Finset.Icc 1 D
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (r j).den) hi
      exact ⟨(k : ℤ) * (r i).num, fun _ ↦ by
        dsimp only [M]; rw [hk, Nat.cast_mul, mul_comm ((r i).den : ℚ), mul_assoc,
          Rat.den_mul_eq_num]; push_cast; ring⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose z hz using hmem
  exact ⟨M, z, Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (r i).pos.ne'),
    fun i hi ↦ by rw [hr i]; exact_mod_cast hz i hi⟩

private noncomputable def mkBinomPoly (D : ℕ) (f : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.Icc 1 D, Polynomial.C (f i) * QuotientGroup.choosePoly i

private lemma mkBinomPoly_props (D : ℕ) (f : ℕ → ℝ) :
    (mkBinomPoly D f).eval 0 = 0 ∧ (mkBinomPoly D f).natDegree ≤ D ∧
    (∀ n : ℤ, (mkBinomPoly D f).eval (n : ℝ) =
      ∑ i ∈ Finset.Icc 1 D, ((Ring.choose n i : ℤ) : ℝ) * f i) ∧
    (∀ i ∈ Finset.Icc 1 D, binomCoeff (mkBinomPoly D f) i = f i) := by
  have hF_eval (n : ℤ) : (mkBinomPoly D f).eval (n : ℝ) =
      ∑ i ∈ Finset.Icc 1 D, ((Ring.choose n i : ℤ) : ℝ) * f i := by
    dsimp only [mkBinomPoly]; rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        QuotientGroup.choosePoly_eval_int, mul_comm]
  have hF0 : (mkBinomPoly D f).eval 0 = 0 := by
    have h0 := hF_eval 0
    rw [Int.cast_zero] at h0
    rw [h0]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0; simp
  have hFdeg : (mkBinomPoly D f).natDegree ≤ D := (Polynomial.natDegree_sum_le _ _).trans
    (Finset.sup_le fun i hi ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      ((QuotientGroup.natDegree_choosePoly_le i).trans (Finset.mem_Icc.mp hi).2))
  refine ⟨hF0, hFdeg, hF_eval, fun i hi ↦ ?_⟩
  have hrec := (binomCoeff_choosePoly (P := mkBinomPoly D f) (D := D)
    (a := fun j ↦ if j = 0 then 0 else f j) fun n ↦ by
      rw [hF_eval n, show Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]; simp only [↓reduceIte, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega, ↓reduceIte]).1 i
    (Finset.mem_Icc.mp hi).2
  simpa only [show i ≠ 0 by have := (Finset.mem_Icc.mp hi).1; omega, ↓reduceIte] using hrec

private theorem abelian_dichotomy {s d X : ℕ} {δ : ℝ} {deg : Fin d → ℕ} {g : ℤ → Fin d → ℝ}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hd2 : (d : ℝ) ≤ 2)
    (hdeg : ∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) (hmono : Monotone deg)
    (hg : QuotientGroup.IsCoordPolySeq deg (zeroStructConst d) g)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX1 : 1 ≤ X) :
    let E := Classical.choose (QuotientGroup.coord_malcev_total_dichotomy s d hs hd)
    QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst d) δ X g ∨
      ∃ k : Fin d → ℤ, k ≠ 0 ∧ (∀ r : Fin d, |(k r : ℝ)| ≤ (2 / δ) ^ E) ∧
        AddCircle.smoothnessNorm s X
          (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤ (2 / δ) ^ E := by
  have h := (Classical.choose_spec (QuotientGroup.coord_malcev_total_dichotomy s d hs hd)).2
    deg hdeg hmono (max 2 (d : ℝ)) δ X (zeroStructConst d) g
    (isCoordMalcev_zeroStructConst hs hd deg hdeg hmono) (isCoordLattice_zeroStructConst d)
    hg hδ0 hδ1 hX1
  rw [max_eq_left hd2] at h
  exact h.imp_right fun ⟨k, hk_ne, _, hk_bd, hk_sm⟩ ↦ ⟨k, hk_ne, hk_bd, hk_sm⟩

/-- **Section 7.1 $G_1/\Gamma_1$ equidistribution bound** (`main.tex:682-686`): if
`g1TildeSeq θ P Q R` is coordinate $\delta_1$-equidistributed on $G_1/\Gamma_1$, then the
normalized bracket exponential sum has modulus at most $25\sqrt{\delta_1}$. -/
theorem expSum_bracket_le_of_equidG1 {θ δ₁ : ℝ} {X : ℕ} {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hδ₁0 : 0 < δ₁) (hδ₁10 : δ₁ ≤ 1 / 10)
    (hEq : QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1TildeSeq θ P Q R)) :
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
          (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
      25 * Real.sqrt δ₁ := by
  simpa only [F1Coord_g1TildeSeq, Int.cast_natCast] using equidG1_bound hδ₁0 hδ₁10 hEq

private theorem heis_dichotomy {U V X : ℕ} {δ : ℝ} {g : ℤ → Fin 3 → ℝ} (hU1 : 1 ≤ U)
    (hg : QuotientGroup.IsCoordPolySeq (heisDeg (max U V)) heisStructConst g)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX1 : 1 ≤ X) :
    QuotientGroup.IsCoordTotallyEquidistributed heisStructConst δ X g ∨
      ∃ k : Fin 3 → ℤ, k ≠ 0 ∧ QuotientGroup.IsCoordHorizChar heisStructConst k ∧
        (∀ r : Fin 3, |(k r : ℝ)| ≤ (3 / δ) ^ bracketExp1 U V) ∧
        AddCircle.smoothnessNorm (2 * max U V) X
          (fun n ↦ ((∑ r : Fin 3, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
          (3 / δ) ^ bracketExp1 U V := by
  have hD1 : 1 ≤ max U V := le_trans hU1 (le_max_left U V)
  have hs : 2 * max 1 (max U V) = 2 * max U V := by rw [max_eq_right hD1]
  have h := (Classical.choose_spec
      (QuotientGroup.coord_malcev_total_dichotomy (2 * max 1 (max U V)) 3 (by omega) (by omega))).2
    (heisDeg (max U V)) (fun r ↦ by fin_cases r <;> simp <;> omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> omega) 3 δ X heisStructConst g
    (by rw [hs]; exact isCoordMalcev_heisStructConst hD1) isCoordLattice_heisStructConst hg hδ0 hδ1
    hX1
  change _ ∨ ∃ k : Fin 3 → ℤ, k ≠ 0 ∧ QuotientGroup.IsCoordHorizChar heisStructConst k ∧
      (∀ r : Fin 3, |(k r : ℝ)| ≤ (3 / δ) ^ bracketExp1 U V) ∧
      AddCircle.smoothnessNorm (2 * max 1 (max U V)) X _ ≤ (3 / δ) ^ bracketExp1 U V at h
  rwa [hs] at h

/-- **Section 7.1 binomial major-arc approximation** (`main.tex:687-694`): if `g1TildeSeq θ P Q R`
fails to be $\delta_1$-equidistributed on $G_1/\Gamma_1$, then `θ` admits simultaneous binomial
approximations `q_i θ = (a_i - k_2 r_i) / k_1 + t'_i` for all `1 ≤ i ≤ max U V`, together with
an integer-valued polynomial `A` and small error polynomial `T`. -/
theorem exists_binom_approx_of_not_equidG1
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hR_not_rat : NotRatPoly R) (hμ'1 : 1 ≤ μ')
    (hμ' : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ₁0 : 0 < κ₁) (hκ₁ : 2 * (bracketExp1 U V : ℝ) * κ₁ < 1) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
      ¬ QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1TildeSeq θ P Q R) →
      ∃ (k₁ : ℕ) (k₂ : ℤ) (a : ℕ → ℤ) (t' : ℕ → ℝ) (A T : Polynomial ℝ),
        1 ≤ k₁ ∧ (k₁ : ℝ) ≤ (3 / δ₁) ^ bracketExp1 U V ∧
        |(k₂ : ℝ)| ≤ (3 / δ₁) ^ bracketExp1 U V ∧
        (∀ i ∈ Finset.Icc 1 (max U V), |t' i| ≤ (3 / δ₁) ^ bracketExp1 U V / (X : ℝ) ^ i) ∧
        (∀ i ∈ Finset.Icc 1 (max U V),
          binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
            ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) ∧
        A.eval 0 = 0 ∧ A.natDegree ≤ max U V ∧
        (∀ n : ℤ, ∃ m : ℤ, A.eval (n : ℝ) = (m : ℝ)) ∧
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff A i = (a i : ℝ)) ∧
        T.eval 0 = 0 ∧ T.natDegree ≤ max U V ∧
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff T i = t' i) ∧
        (∀ n : ℤ, θ * (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) +
          ((k₂ : ℝ) / (k₁ : ℝ)) * R.eval (n : ℝ) = A.eval (n : ℝ) / (k₁ : ℝ) + T.eval (n : ℝ)) := by
  set D : ℕ := max U V; set E₁ : ℕ := bracketExp1 U V
  obtain ⟨i₀, hi₀1, hi₀V, hi₀_irr, hi₀_exp, _⟩ :=
    exists_max_irrational_binomCoeff_with_exponent hR0 hR_not_rat hμ'
  obtain ⟨c, hc0, hc⟩ :=
    exists_addCircle_norm_ge_of_irrationalityExponent_le hi₀_irr hi₀_exp (by linarith : μ' < 2 * μ')
  obtain ⟨X₁, hX₁1, hX₁⟩ := exists_nat_rpow_gt (C := (3 : ℝ) ^ (2 * μ' * (E₁ : ℝ)) / c)
    (α := 1 - 2 * (E₁ : ℝ) * κ₁) (by linarith)
  refine ⟨X₁, hX₁1, fun X hX θ ↦ ?_⟩; dsimp only; intro hnotEq
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); have hX1 : 1 ≤ X := le_trans hX₁1 hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  obtain ⟨hδ₁0, hδ₁1⟩ := rpow_delta_pos_le_one hX1 κ₁ μ' hκ₁0 (by positivity)
  obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ := (heis_dichotomy hU1
    (isCoordPolySeq_g1TildeSeq (V := V) hPdeg hU.symm.le hV.symm.le θ) hδ₁0 hδ₁1 hX1).resolve_left
    fun htot ↦ hnotEq (htot.isCoordEquidistributed hδ₁1 hX1)
  have hk2 : k 2 = 0 := (isCoordHorizChar_heisStructConst_iff k).mp hk_char
  let QR := Q.map (algebraMap ℚ ℝ)
  let H := Polynomial.C ((k 0 : ℝ) * θ) * QR + Polynomial.C (k 1 : ℝ) * R
  have hfun : (fun n : ℤ ↦ ((∑ r : Fin 3, (k r : ℝ) * g1TildeSeq θ P Q R n r : ℝ) :
      AddCircle (1 : ℝ))) = fun n : ℤ ↦ ((H.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
    funext fun n ↦ congrArg _ (by
      rw [Fin.sum_univ_three, g1TildeSeq_def, heisToMalcev_zero, heisToMalcev_one, hk2]
      simp only [Int.cast_zero, zero_mul, add_zero, H, QR, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C]; ring)
  rw [hfun] at hk_sm; have hH_sm := (smoothnessNorm_poly_le_iff (by positivity)).mp hk_sm
  have hk0_ne : k 0 ≠ 0 := fun hk0 ↦ by
    have hbd := hH_sm i₀ (Finset.mem_Icc.mpr ⟨hi₀1, by have := le_max_right U V; omega⟩)
    rw [show binomCoeff H i₀ = (k 1 : ℝ) * binomCoeff R i₀ by
      dsimp only [H]; rw [binomCoeff_add, binomCoeff_C_mul, binomCoeff_C_mul, hk0]; simp] at hbd
    have hlt : ((3 / δ₁) ^ E₁) ^ (2 * μ' - 1) * ((3 / δ₁) ^ E₁ / X) < c := by
      rw [mul_div_assoc', ← Real.rpow_add_one (by positivity), sub_add_cancel,
        rpow_div_delta_rpow hX1 E₁ (by norm_num), ← Real.rpow_mul (by norm_num),
        show (E₁ : ℝ) * κ₁ / μ' * (2 * μ') = 2 * (E₁ : ℝ) * κ₁ by
          field_simp [(by linarith : μ' ≠ 0)],
        mul_div_assoc, ← Real.rpow_sub_one hXpos.ne',
        show (E₁ : ℝ) * (2 * μ') = 2 * μ' * (E₁ : ℝ) by ring]
      exact mul_rpow_lt_of_rpow_gt hX1 hc0 (by convert hX₁ X hX using 2; ring)
    have hk1_zero := int_eq_zero_of_addCircle_norm_le (by linarith) (by positivity) hc (hk_bd 1)
      (norm_le_div_X_of_mul hX1 hi₀1 (by positivity) hbd) hlt
    exact hk_ne (funext fun r ↦ by fin_cases r <;> simp [hk0, hk1_zero, hk2])
  let sgn : ℤ := if 0 < k 0 then 1 else -1; let k₁ : ℕ := (k 0).natAbs; let k₂ : ℤ := sgn * k 1
  have hk₁1 : 1 ≤ k₁ := Int.natAbs_pos.mpr hk0_ne
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
  have hsgn_mul : (sgn : ℝ) * (k 0 : ℝ) = (k₁ : ℝ) := by
    dsimp only [sgn, k₁]; split_ifs with hpos
    · rw [Int.cast_one, one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← Int.cast_natCast,
        Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos), Int.cast_neg]
  have hsgn_abs : |(sgn : ℝ)| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  let a : ℕ → ℤ := fun i ↦ round ((k₁ : ℝ) * (binomCoeff QR i * θ) + (k₂ : ℝ) * binomCoeff R i)
  let t' : ℕ → ℝ := fun i ↦
    binomCoeff QR i * θ - ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ)
  have ht'_bd (i : ℕ) (hi : i ∈ Finset.Icc 1 D) : |t' i| ≤ (3 / δ₁) ^ E₁ / (X : ℝ) ^ i := by
    have hbd := hH_sm i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      by have := (Finset.mem_Icc.mp hi).2; omega⟩)
    set v : ℝ := (k₁ : ℝ) * (binomCoeff QR i * θ) + (k₂ : ℝ) * binomCoeff R i
    have hv_eq : v = (sgn : ℝ) * binomCoeff H i := by
      dsimp only [v, H, k₂]; rw [binomCoeff_add, binomCoeff_C_mul, binomCoeff_C_mul, Int.cast_mul,
        ← hsgn_mul]; ring
    have hnorm : ‖(v : AddCircle (1 : ℝ))‖ ≤ (3 / δ₁) ^ E₁ / (X : ℝ) ^ i := by
      rw [hv_eq]; have h1 := norm_addCircle_int_mul_le sgn (binomCoeff H i)
      rw [hsgn_abs, one_mul] at h1
      exact h1.trans ((le_div_iff₀ (pow_pos hXpos i)).mpr (by linarith))
    rw [show t' i = (v - (a i : ℝ)) / (k₁ : ℝ) by dsimp only [t', v]; field_simp [hk₁pos.ne']; ring,
      abs_div, abs_of_pos hk₁pos, show |v - (a i : ℝ)| = ‖(v : AddCircle (1 : ℝ))‖ by
        dsimp only [a, v]; rw [AddCircle.norm_eq]; simp]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast hk₁1)).trans hnorm
  obtain ⟨hA0, hA_deg, hA_eval, hA_binom⟩ := mkBinomPoly_props D (fun i ↦ (a i : ℝ))
  obtain ⟨hT0, hT_deg, hT_eval, hT_binom⟩ := mkBinomPoly_props D t'
  refine ⟨k₁, k₂, a, t', mkBinomPoly D (fun i ↦ (a i : ℝ)), mkBinomPoly D t', hk₁1,
    (show |(k 0 : ℝ)| = (k₁ : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl) ▸ hk_bd 0,
    by dsimp only [k₂]; rw [Int.cast_mul, abs_mul, hsgn_abs, one_mul]; exact hk_bd 1,
    ht'_bd, fun i _ ↦ by dsimp only [t']; ring, hA0, hA_deg,
    fun n ↦ ⟨∑ i ∈ Finset.Icc 1 D, Ring.choose n i * a i, by rw [hA_eval n]; push_cast; rfl⟩,
    hA_binom, hT0, hT_deg, hT_binom, fun n ↦ ?_⟩
  rw [eval_eq_sum_Icc_binomCoeff (by rw [Polynomial.eval_zero_map, hQ0, map_zero])
      (Polynomial.natDegree_map_le.trans (hU.symm.le.trans (le_max_left U V))) n,
    eval_eq_sum_Icc_binomCoeff hR0 (hV.symm.le.trans (le_max_right U V)) n,
    hA_eval n, hT_eval n, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [t']; field_simp [hk₁pos.ne']; ring

/-! ### Section 4: Section 7.2 — `G₂/Γ₂` Total Equidistribution & Major-Arc Reductions -/

private lemma ring_choose_natCast : ∀ (n k : ℕ), Ring.choose (n : ℤ) k = (Nat.choose n k : ℤ)
  | 0, 0 => rfl | 0, k + 1 => by simp [Ring.choose_zero_succ] | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [Nat.cast_succ, Ring.choose_succ_succ, Nat.choose_succ_succ,
      ring_choose_natCast n k, ring_choose_natCast n (k + 1), Nat.cast_add, add_comm]

private lemma abs_ring_choose_sub_le {n₁ n₂ X i : ℕ} (hi : 1 ≤ i) (h1 : n₁ ≤ n₂) (h2 : n₂ ≤ X) :
    |((Ring.choose (n₂ : ℤ) i : ℤ) : ℝ) - ((Ring.choose (n₁ : ℤ) i : ℤ) : ℝ)| ≤
      ((n₂ - n₁ : ℕ) : ℝ) * (X : ℝ) ^ (i - 1) := by
  have haux : ∀ (d j : ℕ), n₁ + d ≤ X →
      (Nat.choose (n₁ + d) (j + 1) : ℝ) - (Nat.choose n₁ (j + 1) : ℝ) ≤ (d : ℝ) * (X : ℝ) ^ j := by
    intro d; induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hX
      have hbd : (Nat.choose (n₁ + d) j : ℝ) ≤ (X : ℝ) ^ j := by
        exact_mod_cast ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans
          ((Nat.descFactorial_eq_factorial_mul_choose _ j).symm.trans_le
            (Nat.descFactorial_le_pow _ j))).trans (Nat.pow_le_pow_left (by omega) j)
      rw [← add_assoc, Nat.choose_succ_succ' (n₁ + d) j, Nat.cast_add, Nat.cast_succ, add_one_mul]
      linarith [ih j (by omega)]
  rw [ring_choose_natCast, ring_choose_natCast, Int.cast_natCast, Int.cast_natCast,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose i h1))]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
  conv_lhs => lhs; rw [show n₂ = n₁ + (n₂ - n₁) by omega]
  simpa using haux (n₂ - n₁) j (by omega)

private lemma dvd_ring_choose_sub {D k₁ i : ℕ} {z₁ z₂ : ℤ} (hi : i ≤ D)
    (hdvd : ((D.factorial * k₁ : ℕ) : ℤ) ∣ z₂ - z₁) :
    (k₁ : ℤ) ∣ Ring.choose z₂ i - Ring.choose z₁ i := by
  let P (z : ℤ) (m : ℕ) : ℤ := ∏ j ∈ Finset.range m, (z - (j : ℤ))
  have hsub : ∀ m : ℕ, z₂ - z₁ ∣ P z₂ m - P z₁ m := by
    intro m; induction m with
    | zero => simp [P]
    | succ m ih =>
      dsimp only [P]; rw [Finset.prod_range_succ, Finset.prod_range_succ,
        show P z₂ m * (z₂ - m) - P z₁ m * (z₁ - m) =
          (P z₂ m - P z₁ m) * (z₂ - m) + P z₁ m * (z₂ - z₁) by ring]
      exact dvd_add (ih.mul_right _) (dvd_mul_left _ _)
  have hsmeval : ∀ (m : ℕ) (z : ℤ), (descPochhammer ℤ m).smeval z = P z m := by
    intro m; induction m with
    | zero => intro z; simp [P, descPochhammer_zero]
    | succ m ih =>
      intro z; dsimp only [P]
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
      simp [P]
  have hpoch (z : ℤ) : (i.factorial : ℤ) * Ring.choose z i = P z i := by
    have h1 := (Ring.descPochhammer_eq_factorial_smul_choose z i).symm
    rwa [nsmul_eq_mul, hsmeval] at h1
  obtain ⟨u, hu⟩ := Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hi)
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero i))).mp
    (by rw [mul_sub, hpoch z₂, hpoch z₁]
        have hdvd1 : (i.factorial : ℤ) * (k₁ : ℤ) ∣ ((D.factorial * k₁ : ℕ) : ℤ) :=
          ⟨u, by push_cast; rw [hu]; ring⟩
        exact hdvd1.trans (hdvd.trans (hsub i)))

private lemma norm_F1Heis_left_pert_le (g : TauCeti.HeisenbergGroup ℝ) (x₀' z₀' x₀ z₀ x₁ z₁ : ℝ) :
    ‖F1Heis (⟨x₀', 0, z₀'⟩ * g * ⟨x₁, 0, z₁⟩) - F1Heis (⟨x₀, 0, z₀⟩ * g * ⟨x₁, 0, z₁⟩)‖ ≤
      2 * Real.pi * (|z₀' - z₀| + |x₀' - x₀|) := by
  rw [F1Heis_def, F1Heis_def]
  simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, mul_zero, add_zero, zero_add]
  refine (norm_e_sub_e_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show (z₀' + g.z + x₀' * g.y + z₁ - (x₀' + g.x + x₁) * (⌊g.y⌋ : ℝ)) -
      (z₀ + g.z + x₀ * g.y + z₁ - (x₀ + g.x + x₁) * (⌊g.y⌋ : ℝ)) =
      (z₀' - z₀) + (x₀' - x₀) * Int.fract g.y by rw [Int.fract]; ring]
  exact (abs_add_le _ _).trans (add_le_add_right (by
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg g.y)]
    exact (mul_le_mul_of_nonneg_left (Int.fract_lt_one g.y).le (abs_nonneg _)).trans_eq (mul_one _))
    _)

private lemma exists_int_poly_sub_div {D k₁ : ℕ} {A : Polynomial ℝ} {a : ℕ → ℤ} {z₁ z₂ : ℤ}
    (hk₁ : 1 ≤ k₁) (hA0 : A.eval 0 = 0) (hA_deg : A.natDegree ≤ D)
    (hA_binom : ∀ i ∈ Finset.Icc 1 D, binomCoeff A i = (a i : ℝ))
    (hdvd : ((D.factorial * k₁ : ℕ) : ℤ) ∣ z₂ - z₁) :
    ∃ m : ℤ, (A.eval (z₂ : ℝ) - A.eval (z₁ : ℝ)) / (k₁ : ℝ) = (m : ℝ) := by
  have hk₁R : (k₁ : ℝ) ≠ 0 := by positivity
  let d : ℕ → ℤ := fun i ↦ if hi : i ≤ D then Classical.choose (dvd_ring_choose_sub hi hdvd) else 0
  refine ⟨∑ i ∈ Finset.Icc 1 D, d i * a i, ?_⟩
  rw [eval_eq_sum_Icc_binomCoeff hA0 hA_deg, eval_eq_sum_Icc_binomCoeff hA0 hA_deg,
    ← Finset.sum_sub_distrib, Finset.sum_div, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdi : ((Ring.choose z₂ i : ℤ) : ℝ) - ((Ring.choose z₁ i : ℤ) : ℝ) = (k₁ : ℝ) * (d i : ℝ) :=
    by exact_mod_cast (by simpa only [d, (Finset.mem_Icc.mp hi).2, ↓reduceDIte] using
      Classical.choose_spec (dvd_ring_choose_sub (Finset.mem_Icc.mp hi).2 hdvd))
  rw [hA_binom i hi, ← sub_mul, hdi, Int.cast_mul]; field_simp [hk₁R]

private lemma exists_int_ratPoly_sub_mul {hP_den k₁ qU_abs : ℕ} {P : Polynomial ℚ}
    {qU : ℝ} {aU sgn_q : ℤ} (hhP : HasIntClearingDen hP_den P) (hk₁ : 1 ≤ k₁)
    (hqU_abs1 : 1 ≤ qU_abs) (hqU_sgn : qU = (sgn_q : ℝ) * (qU_abs : ℝ))
    (hsgn_sq : (sgn_q : ℝ) * (sgn_q : ℝ) = 1) (hsgn_ne : (sgn_q : ℝ) ≠ 0) (n₁ : ℤ) (s : ℕ) :
    ∃ m : ℤ, ((aU : ℝ) / ((k₁ : ℝ) * qU)) *
      ((P.map (algebraMap ℚ ℝ)).eval ((n₁ + ((s * (hP_den * (qU_abs * k₁)) : ℕ) : ℤ) : ℤ) : ℝ) -
        (P.map (algebraMap ℚ ℝ)).eval (n₁ : ℝ)) = (m : ℝ) := by
  have hstep : ∀ t : ℕ, ∃ d : ℤ,
      ((P.map (algebraMap ℚ ℝ)).eval ((n₁ + ((t * (hP_den * (qU_abs * k₁)) : ℕ) : ℤ) : ℤ) : ℝ) -
        (P.map (algebraMap ℚ ℝ)).eval (n₁ : ℝ)) / ((qU_abs * k₁ : ℕ) : ℝ) = (d : ℝ) := by
    intro t; induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨m₁, hm₁⟩ := ih
      obtain ⟨m₂, hm₂⟩ := exists_int_sub_div_of_hasIntClearingDen hhP (Nat.mul_pos hqU_abs1 hk₁)
        (n₁ + ((t * (hP_den * (qU_abs * k₁)) : ℕ) : ℤ))
      exact ⟨m₂ + m₁, by
        rw [show (n₁ + (((t + 1) * (hP_den * (qU_abs * k₁)) : ℕ) : ℤ) : ℤ) =
            (n₁ + ((t * (hP_den * (qU_abs * k₁)) : ℕ) : ℤ)) +
              ((hP_den * (qU_abs * k₁) : ℕ) : ℤ) by push_cast; ring,
          Int.cast_add m₂ m₁, ← hm₂, ← hm₁]; ring⟩
  obtain ⟨d, hd⟩ := hstep s
  have hqR : (qU_abs : ℝ) ≠ 0 := by positivity
  have hkR : (k₁ : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul qU_abs k₁] at hd
  refine ⟨aU * sgn_q * d, ?_⟩
  rw [(div_eq_iff (mul_ne_zero hqR hkR)).mp hd, hqU_sgn]; push_cast
  field_simp [hkR, hqR, hsgn_ne]; linear_combination (aU : ℝ) * (d : ℝ) * hsgn_sq.symm

private lemma abs_poly_eval_sub_le {D n₁ n₂ X : ℕ} {P : Polynomial ℝ} (h12 : n₁ ≤ n₂) (h2X : n₂ ≤ X)
    (hP0 : P.eval 0 = 0) (hP_deg : P.natDegree ≤ D) :
    |P.eval (n₂ : ℝ) - P.eval (n₁ : ℝ)| ≤
      ∑ i ∈ Finset.Icc 1 D, ((n₂ - n₁ : ℕ) : ℝ) * (X : ℝ) ^ (i - 1) * |binomCoeff P i| := by
  rw [show (n₂ : ℝ) = ((n₂ : ℤ) : ℝ) by simp, show (n₁ : ℝ) = ((n₁ : ℤ) : ℝ) by simp,
    eval_eq_sum_Icc_binomCoeff hP0 hP_deg, eval_eq_sum_Icc_binomCoeff hP0 hP_deg,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_ring_choose_sub_le (Finset.mem_Icc.mp hi).1 h12 h2X)
    (abs_nonneg _)

/-- **Section 7.2 $G_2/\Gamma_2$ total equidistribution bound** (`main.tex:724-765`): for even
`k₁ * k₂`, total $\delta_2$-equidistribution of `g2TildeSeq` on $G_2/\Gamma_2$ yields
$O_{P,Q,R}(\delta_1^{-2 E_1} \delta_2^{1/2})$ cancellation for the bracket polynomial exponential
sum. -/
theorem expSum_bracket_le_of_totalequidG2_even
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ C_B : ℝ}
    (hU : U = Q.natDegree) (_hV : V = R.natDegree) (hU1 : 1 ≤ U) (_hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (hP0 : P.eval 0 = 0) (_hQ0 : Q.eval 0 = 0) (_hR0 : R.eval 0 = 0)
    (_hPint : IsIntValuedPoly P) (hQint : IsIntValuedPoly Q)
    (hμ'1 : 1 ≤ μ') (hκ₁0 : 0 < κ₁) (hκ₂0 : 0 < κ₂) (hκ₂_lt : κ₂ < 1 / 4)
    (hκ₁₂ : (bracketExp1 U V : ℝ) * κ₁ < κ₂) (hCB : 1 ≤ C_B) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (θ : ℝ) (k₁ : ℕ) (k₂ : ℤ) (a : ℕ → ℤ) (t' : ℕ → ℝ) (A T : Polynomial ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        1 ≤ k₁ → Even ((k₁ : ℤ) * k₂) →
        (k₁ : ℝ) ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
        |(k₂ : ℝ)| ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
        (∀ i ∈ Finset.Icc 1 (max U V),
          |t' i| ≤ C_B * (3 / δ₁) ^ bracketExp1 U V / (X : ℝ) ^ i) →
        (∀ i ∈ Finset.Icc 1 (max U V),
          binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
            ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) →
        A.eval 0 = 0 → A.natDegree ≤ max U V →
        (∀ n : ℤ, ∃ m : ℤ, A.eval (n : ℝ) = (m : ℝ)) →
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff A i = (a i : ℝ)) →
        T.eval 0 = 0 → T.natDegree ≤ max U V →
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff T i = t' i) →
        (∀ n : ℤ, θ * (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) +
          ((k₂ : ℝ) / (k₁ : ℝ)) * R.eval (n : ℝ) = A.eval (n : ℝ) / (k₁ : ℝ) + T.eval (n : ℝ)) →
        QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
          (g2TildeSeq (k₁ : ℤ) k₂ P R T (binomCoeff R U)
            (binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) →
        ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
              (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
          C * δ₁ ^ (-2 * (bracketExp1 U V : ℝ)) * Real.sqrt δ₂ := by
  let PR := P.map (algebraMap ℚ ℝ); let QR := Q.map (algebraMap ℚ ℝ)
  set D : ℕ := max U V; set E₁ : ℕ := bracketExp1 U V
  set rU : ℝ := binomCoeff R U; set qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
  obtain ⟨hqU_ne, hqU_ge1, qU_Z, sgn_q, _, _, hqU_abs1, hqU_sgn, hsgn_sq, hsgn_ne⟩ :=
    exists_top_binomCoeff_int_sign hU hU1 hQint
  set qU_abs : ℕ := qU_Z.natAbs; obtain ⟨hP_den, hhP⟩ := exists_hasIntClearingDen P
  set M_per : ℕ := D.factorial * hP_den * qU_abs
  have hM_per1 : 1 ≤ M_per := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos D)
    ((hasIntClearingDen_iff hP_den P).mp hhP).1) hqU_abs1
  set C_P : ℝ := ∑ i ∈ Finset.Icc 1 U, |binomCoeff PR i|
  have hCP_nn : 0 ≤ C_P := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set K_coeff : ℝ := 30 * ((D : ℝ) + 3) + 32 * ((C_P + (D : ℝ)) * (M_per : ℝ))
  obtain ⟨X₁, hX₁1, hX₁⟩ := exists_nat_rpow_gt (C := 10) (α := κ₂ / μ') (by positivity)
  obtain ⟨X₂, _, hX₂⟩ := exists_nat_rpow_gt (C := 1) (α := 1 - κ₂ / μ')
    (by linarith [(div_lt_one (by positivity : 0 < μ')).mpr (by linarith : κ₂ < μ')])
  obtain ⟨X₃, _, hX₃⟩ := exists_nat_rpow_gt (C := 2 * (M_per : ℝ) * C_B * (3 : ℝ) ^ E₁)
    (α := (κ₂ - (E₁ : ℝ) * κ₁) / μ') (div_pos (by linarith) (by positivity))
  refine ⟨K_coeff * C_B ^ 2 * (3 : ℝ) ^ (2 * E₁), by dsimp only [K_coeff]; positivity,
    max X₁ (max X₂ X₃), le_trans hX₁1 (le_max_left _ _), fun X hX θ k₁ k₂ a t' A T ↦ ?_⟩; dsimp only
  intro hk₁1 heven hk₁_bd hk₂_bd ht'_bd hθ_binom hA0 hA_deg hA_int hA_binom hT0 hT_deg
    hT_binom hθQ hEq
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
  set B₁ : ℝ := C_B * (3 / δ₁) ^ E₁
  have hX1 : 1 ≤ X := le_trans hX₁1 (le_trans (le_max_left _ _) hX)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  obtain ⟨hδ₁0, hδ₁1⟩ := rpow_delta_pos_le_one hX1 κ₁ μ' hκ₁0 (by positivity)
  obtain ⟨hδ₂0, _⟩ := rpow_delta_pos_le_one hX1 κ₂ μ' hκ₂0 (by positivity)
  have hδ₂10 : δ₂ ≤ 1 / 10 := by
    dsimp only [δ₂]; rw [neg_div, Real.rpow_neg hXpos.le, one_div]
    exact inv_anti₀ (by norm_num) (hX₁ X (le_trans (le_max_left _ _) hX)).le
  have hB₁1 : 1 ≤ B₁ := le_trans (one_le_pow₀ (by rw [le_div_iff₀ hδ₁0]; linarith only [hδ₁1]))
    (le_mul_of_one_le_left (by positivity) hCB)
  have hδ₂X_gt1 : 1 < δ₂ * X := by
    have hgt := hX₂ X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
    rwa [show δ₂ * X = (X : ℝ) ^ (1 - κ₂ / μ') by
      dsimp only [δ₂]; rw [Real.rpow_sub hXpos, Real.rpow_one, neg_div, Real.rpow_neg hXpos.le,
        div_eq_mul_inv, mul_comm]; rfl]
  set L : ℕ := Nat.ceil (δ₂ * X)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have := Nat.le_ceil (δ₂ * X); rw [show (L : ℝ) = 0 by exact_mod_cast h0] at this; linarith
  have hL_lt : (L : ℝ) < 2 * δ₂ * X := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ δ₂ * X), hδ₂X_gt1]
  set q_star : ℕ := M_per * k₁
  have hqL_le : q_star * L ≤ X := by
    have hgt := hX₃ X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
    have hprod : ((q_star * L : ℕ) : ℝ) < X := by
      rw [Nat.cast_mul, show (q_star : ℝ) = (M_per : ℝ) * k₁ by dsimp [q_star]; push_cast; rfl]
      refine ((mul_le_mul (mul_le_mul_of_nonneg_left hk₁_bd (by positivity)) hL_lt.le
        (by positivity) (by positivity)).trans_eq (by
          dsimp only [B₁, δ₁]; rw [rpow_div_delta_eq hX1 E₁]; ring)).trans_lt
        ((mul_lt_mul_of_pos_right hgt
          (show (0 : ℝ) < (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') * δ₂ * X by positivity)).trans_eq ?_)
      dsimp only [δ₂]; rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos,
        show (κ₂ - (E₁ : ℝ) * κ₁) / μ' + (E₁ : ℝ) * κ₁ / μ' + -κ₂ / μ' = 0 by ring,
        Real.rpow_zero, one_mul]
    exact_mod_cast hprod.le
  have hk₁R_ne : (k₁ : ℝ) ≠ 0 := by positivity
  have hθU : θ * qU = ((a U : ℝ) - (k₂ : ℝ) * rU) / (k₁ : ℝ) + t' U := by
    linarith only [hθ_binom U (Finset.mem_Icc.mpr ⟨hU1, le_max_left U V⟩)]
  have hPR0 : PR.eval 0 = 0 := by dsimp only [PR]; rw [Polynomial.eval_zero_map, hP0, map_zero]
  have hPR_deg : PR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hPdeg
  have hT_sub {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (h2X : n₂ ≤ X) :
      |T.eval (n₂ : ℝ) - T.eval (n₁ : ℝ)| ≤ (D : ℝ) * B₁ * (((n₂ - n₁ : ℕ) : ℝ) / (X : ℝ)) := by
    refine (abs_poly_eval_sub_le h12 h2X hT0 hT_deg).trans
      ((Finset.sum_le_sum (g := fun _ ↦ B₁ * (((n₂ - n₁ : ℕ) : ℝ) / X)) fun i hi ↦ ?_).trans_eq
        (by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring))
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact (mul_le_mul_of_nonneg_left (hT_binom i hi ▸ ht'_bd i hi) (by positivity)).trans_eq (by
      rw [show (X : ℝ) ^ i = (X : ℝ) ^ (i - 1) * X by rw [← pow_succ, show i - 1 + 1 = i by omega]]
      field_simp [(pow_pos hXpos (i - 1)).ne', hXpos.ne'])
  let f_sum (n : ℤ) : ℂ := e (θ * (PR.eval (n : ℝ) - QR.eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))
  have hmain_bound : ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, f_sum (n : ℤ)‖ ≤
      K_coeff * B₁ ^ 2 * Real.sqrt δ₂ := by
    refine avg_Icc_le_max_ap_block (Nat.mul_pos hM_per1 hk₁1) hL1 hqL_le f_sum
      (by dsimp only [K_coeff]; positivity) fun n₀ L' hLL' hL'2 hmem ↦ ?_
    have hL'1 : 1 ≤ L' := le_trans hL1 hLL'
    set n_rep : ℤ := n₀ + (q_star : ℤ)
    have hn_rep_mem : (1 : ℤ) ≤ n_rep ∧ n_rep ≤ (X : ℤ) := by
      dsimp only [n_rep, q_star]; simpa using hmem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL'1⟩)
    lift n_rep to ℕ using (by omega : 0 ≤ n_rep) with n_repN hn_repN
    set x₀ : ℝ := T.eval (n_repN : ℝ); set z₀ : ℝ := (t' U / qU) * PR.eval (n_repN : ℝ)
    set x₁ : ℝ := A.eval (n_repN : ℝ) / (k₁ : ℝ)
    set z₁ : ℝ := ((a U : ℝ) / ((k₁ : ℝ) * qU)) * PR.eval (n_repN : ℝ)
    let f_g2 (n : ℤ) : ℂ := F2Coord (-k₂) (k₁ : ℤ) x₀ z₀ x₁ z₁
      (g2TildeSeq (k₁ : ℤ) k₂ P R T rU qU n)
    have hx₀_bd : |x₀| ≤ (D : ℝ) * B₁ := by
      have h0 := hT_sub (Nat.zero_le n_repN) (by omega : n_repN ≤ X)
      rw [Nat.cast_zero, hT0, sub_zero, Nat.sub_zero] at h0
      exact h0.trans ((mul_le_mul_of_nonneg_left ((div_le_one hXpos).mpr
        (by exact_mod_cast (by omega : n_repN ≤ X))) (by positivity)).trans_eq (mul_one _))
    have hprog_bd : ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f_g2 (n₀ + (m : ℤ) * (q_star : ℤ))‖ ≤
        30 * ((k₁ : ℝ) + |(k₂ : ℝ)| + |x₀| * (k₁ : ℝ) + 1) * Real.sqrt δ₂ := by
      obtain ⟨m, hm⟩ := hA_int (n_repN : ℤ)
      have hx₁_int : ∃ m : ℤ, ((k₁ : ℤ) : ℝ) * x₁ = (m : ℝ) :=
        ⟨m, by dsimp only [x₁]; push_cast at hm ⊢; rw [mul_div_cancel₀ _ hk₁R_ne, hm]⟩
      have hEq_p := (QuotientGroup.isCoordTotallyEquidistributed_iff _ _ _ _).mp hEq n₀ q_star L'
        (Nat.mul_pos hM_per1 hk₁1) hL'1 ((Nat.le_ceil _).trans (by exact_mod_cast hLL')) hmem
      simpa only [Int.cast_natCast, Int.cast_neg, abs_neg, f_g2] using
        equidG2_prog_bound (b := -k₂) (q := (k₁ : ℤ)) (x₀ := x₀) (z₀ := z₀) (x₁ := x₁) (z₁ := z₁)
          (by omega) (by rw [neg_mul, mul_comm]; exact Even.neg heven) hx₁_int hδ₂0 hδ₂10 hEq_p
    have hpt (m : ℕ) (hm : m ∈ Finset.Icc 1 L') :
        ‖f_sum (n₀ + (m : ℤ) * (q_star : ℤ)) - f_g2 (n₀ + (m : ℤ) * (q_star : ℤ))‖ ≤
          8 * Real.pi * ((C_P + (D : ℝ)) * (M_per : ℝ)) * B₁ ^ 2 * δ₂ := by
      set n : ℤ := n₀ + (m : ℤ) * (q_star : ℤ)
      have hn_mem : (1 : ℤ) ≤ n ∧ n ≤ (X : ℤ) := hmem m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmL'⟩
      lift n to ℕ using (by omega : 0 ≤ n) with nN hnN
      have hn_eq_nat : nN = n_repN + (m - 1) * q_star := by
        have : (nN : ℤ) = ((n_repN + (m - 1) * q_star : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hm1]; dsimp only [n] at hnN; linarith only [hnN, hn_repN]
        exact_mod_cast this
      have hn_ge : n_repN ≤ nN := by omega
      have hn_le : nN ≤ X := by omega
      obtain ⟨mA, hmA⟩ := exists_int_poly_sub_div hk₁1 hA0 hA_deg hA_binom
        (z₁ := (n_repN : ℤ)) (z₂ := (nN : ℤ)) ⟨((m - 1 : ℕ) : ℤ) * ((hP_den * qU_abs : ℕ) : ℤ), by
          rw [hn_eq_nat]; dsimp only [q_star, M_per]; push_cast; ring⟩
      obtain ⟨mP, hmP⟩ := exists_int_ratPoly_sub_mul (aU := a U) hhP hk₁1 hqU_abs1 hqU_sgn hsgn_sq
        hsgn_ne (n_repN : ℤ) ((m - 1) * D.factorial)
      rw [show (n_repN : ℤ) + ((((m - 1) * D.factorial) * (hP_den * (qU_abs * k₁)) : ℕ) : ℤ) =
        (nN : ℤ) by rw [hn_eq_nat]; dsimp only [q_star, M_per]; push_cast; ring] at hmP
      simp only [Int.cast_natCast] at hmA hmP
      have hfac := g1TildeSeq_factor_g2 (P := P) (Q := Q) (R := R) (A := A) (T := T)
        (by omega : (k₁ : ℤ) ≠ 0) hqU_ne hθU (fun z ↦ by simpa using hθQ z) (nN : ℤ)
      simp only [Int.cast_natCast] at hfac
      have hF1_rep : f_sum (nN : ℤ) = F1Heis (⟨T.eval (nN : ℝ), 0, (t' U / qU) * PR.eval (nN : ℝ)⟩ *
          g2Map (-k₂) (k₁ : ℤ) (g2TildeSeq (k₁ : ℤ) k₂ P R T rU qU (nN : ℤ)) * ⟨x₁, 0, z₁⟩) := by
        rw [show f_sum (nN : ℤ) =
            F1Heis ⟨θ * QR.eval (nN : ℝ), R.eval (nN : ℝ), θ * PR.eval (nN : ℝ)⟩
          by dsimp only [f_sum]; rw [F1Heis_def, Int.cast_natCast]; congr 1; ring, hfac,
          show (⟨A.eval (nN : ℝ) / (k₁ : ℝ), 0, ((a U : ℝ) / ((k₁ : ℝ) * qU)) * PR.eval (nN : ℝ)⟩ :
            TauCeti.HeisenbergGroup ℝ) = ⟨x₁, 0, z₁⟩ * ⟨(mA : ℝ), 0, (mP : ℝ)⟩ by
              ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
                TauCeti.HeisenbergGroup.mul_z, mul_zero, add_zero]
              · dsimp only [x₁]; rw [sub_div] at hmA; linarith only [hmA]
              · dsimp only [z₁]; rw [mul_sub] at hmP; linarith only [hmP], ← mul_assoc]
        exact F1Heis_mul_int _ (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr
          ⟨mA, 0, mP, by ext <;> simp⟩)
      rw [hF1_rep, show f_g2 (nN : ℤ) = F1Heis (⟨x₀, 0, z₀⟩ *
        g2Map (-k₂) (k₁ : ℤ) (g2TildeSeq (k₁ : ℤ) k₂ P R T rU qU (nN : ℤ)) * ⟨x₁, 0, z₁⟩) from
        F2Coord_def _ _ _ _ _ _ _]
      refine (norm_F1Heis_left_pert_le _ _ _ _ _ _ _).trans ?_
      have hdivX : ((nN - n_repN : ℕ) : ℝ) / X ≤ 4 * (M_per : ℝ) * B₁ * δ₂ := by
        rw [div_le_iff₀ hXpos, show nN - n_repN = (m - 1) * q_star by omega, Nat.cast_mul,
          show (q_star : ℝ) = (M_per : ℝ) * k₁ by dsimp [q_star]; push_cast; rfl]
        have hm_lt : ((m - 1 : ℕ) : ℝ) ≤ 2 * (2 * δ₂ * X) :=
          (by exact_mod_cast (by omega : m - 1 ≤ 2 * L) : ((m - 1 : ℕ) : ℝ) ≤ 2 * L).trans
            (mul_le_mul_of_nonneg_left hL_lt.le (by positivity))
        exact (mul_le_mul hm_lt (mul_le_mul_of_nonneg_left hk₁_bd (by positivity))
          (by positivity) (by positivity)).trans_eq (by ring)
      have hPR_diff : |PR.eval (nN : ℝ) - PR.eval (n_repN : ℝ)| ≤
          C_P * ((nN - n_repN : ℕ) : ℝ) * (X : ℝ) ^ (U - 1) := by
        refine (abs_poly_eval_sub_le hn_ge hn_le hPR0 hPR_deg).trans
          ((Finset.sum_le_sum (g := fun i ↦
            |binomCoeff PR i| * (((nN - n_repN : ℕ) : ℝ) * (X : ℝ) ^ (U - 1))) fun i hi ↦
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hX1)
                (by have := (Finset.mem_Icc.mp hi).2; omega : i - 1 ≤ U - 1)) (by positivity))
              (abs_nonneg _)).trans_eq (by ring)).trans_eq
            (by dsimp only [C_P]; rw [← Finset.sum_mul, mul_assoc]))
      have hP_diff : |(t' U / qU) * PR.eval (nN : ℝ) - z₀| ≤
          C_P * B₁ * (((nN - n_repN : ℕ) : ℝ) / X) := by
        dsimp only [z₀]; rw [← mul_sub, abs_mul, abs_div]
        exact (mul_le_mul ((div_le_self (abs_nonneg _) hqU_ge1).trans
          (ht'_bd U (Finset.mem_Icc.mpr ⟨hU1, le_max_left U V⟩))) hPR_diff (abs_nonneg _)
          (by positivity)).trans_eq (by
            rw [show (X : ℝ) ^ U = (X : ℝ) ^ (U - 1) * X by
              rw [← pow_succ, show U - 1 + 1 = U by omega]]
            field_simp [(pow_pos hXpos (U - 1)).ne', hXpos.ne'])
      exact (mul_le_mul_of_nonneg_left ((by linarith only [hP_diff, hT_sub hn_ge hn_le,
        show (C_P + (D : ℝ)) * B₁ * (((nN - n_repN : ℕ) : ℝ) / X) =
          C_P * B₁ * (((nN - n_repN : ℕ) : ℝ) / X) +
          (D : ℝ) * B₁ * (((nN - n_repN : ℕ) : ℝ) / X) by ring] :
        _ ≤ (C_P + (D : ℝ)) * B₁ * (((nN - n_repN : ℕ) : ℝ) / X)).trans
        (mul_le_mul_of_nonneg_left hdivX (by positivity)))
        (by positivity)).trans_eq (by ring)
    have herr : ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f_sum (n₀ + (m : ℤ) * (q_star : ℤ)) -
        (L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f_g2 (n₀ + (m : ℤ) * (q_star : ℤ))‖ ≤
        8 * Real.pi * ((C_P + (D : ℝ)) * (M_per : ℝ)) * B₁ ^ 2 * δ₂ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (inv_mul_cancel_left₀ (by positivity : (L' : ℝ) ≠ 0) _)
    have htri := (norm_add_le _ _).trans (add_le_add herr hprog_bd); rw [sub_add_cancel] at htri
    have hB₁_sq : B₁ ≤ B₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hB₁1
    have hK_le : (k₁ : ℝ) + |(k₂ : ℝ)| + |x₀| * (k₁ : ℝ) + 1 ≤ ((D : ℝ) + 3) * B₁ ^ 2 := by
      have hx₀k₁ : |x₀| * (k₁ : ℝ) ≤ (D : ℝ) * B₁ ^ 2 :=
        (mul_le_mul hx₀_bd hk₁_bd (Nat.cast_nonneg k₁) (by positivity)).trans_eq (by ring)
      linarith only [hx₀k₁, hk₁_bd, hk₂_bd, hB₁_sq, le_trans hB₁1 hB₁_sq,
        show ((D : ℝ) + 3) * B₁ ^ 2 = (D : ℝ) * B₁ ^ 2 + 3 * B₁ ^ 2 by ring]
    have hδs : δ₂ ≤ Real.sqrt δ₂ := (Real.mul_self_sqrt hδ₂0.le).symm.trans_le
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by linarith only [hδ₂10]))
        (Real.sqrt_nonneg _)).trans_eq (mul_one _))
    have hpi_le := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four] :
      8 * Real.pi ≤ 32) (by positivity : 0 ≤ ((C_P + (D : ℝ)) * (M_per : ℝ)) * B₁ ^ 2))
      hδs hδ₂0.le (by positivity)
    have h30 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num :
      (0 : ℝ) ≤ 30)) (Real.sqrt_nonneg δ₂)
    refine htri.trans ?_; dsimp only [K_coeff]; nlinarith only [hpi_le, h30]
  refine (by simpa only [f_sum, Int.cast_natCast] using hmain_bound :
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
      (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
    K_coeff * B₁ ^ 2 * Real.sqrt δ₂).trans_eq ?_
  have hpow : ((3 / δ₁) ^ E₁) ^ 2 = (3 : ℝ) ^ (2 * E₁) * δ₁ ^ (-2 * (E₁ : ℝ)) := by
    rw [← pow_mul, mul_comm E₁ 2, div_pow, div_eq_mul_inv, ← Real.rpow_natCast δ₁ (2 * E₁),
      ← Real.rpow_neg hδ₁0.le]; congr 2; push_cast; ring
  dsimp only [B₁]; rw [mul_pow, hpow]; ring


end Papers.arxiv_2608_30078
