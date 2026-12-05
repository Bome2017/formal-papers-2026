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

public import Papers.arxiv_2608_30078.APPartition
public import Papers.arxiv_2608_30078.BinomialPoly
public import Papers.arxiv_2608_30078.Defs
public import Papers.arxiv_2608_30078.HeisenbergNilmanifolds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Nilmanifold Equidistribution: Lemmas 3.1, 3.2, 4.1, 4.2, and 5.1

Quantitative equidistribution and Diophantine major-arc reductions on $G_1/\Gamma_1$,
$G_2/\Gamma_2$, and $G_3/\Gamma_3$ for $\mathbb{E}_{n \in [X]} e(-\theta n \lfloor \beta n \rfloor)$
in Sections 3, 4, and 5.1 of Khalid Younis, *Sets whose differences avoid a bracket quadratic*
(`arXiv:2608.30078`), proved under standard Lean axioms.

## Main declarations

* `quadExp1`, `quadExp2`, `quadExp3`, `one_le_quadExp1`, `one_le_quadExp2`, `one_le_quadExp3`,
  `quad_dichotomy_G1`, `quad_dichotomy_G2`, `quad_dichotomy_G3`: uniform dichotomy exponents and
  coordinate total-equidistribution dichotomies for $G_1/\Gamma_1$, $G_2/\Gamma_2$, $G_3/\Gamma_3$.
* `IsQuadKappa`, `isQuadKappa_def`, `isQuadKappa_iff`, `exists_isQuadKappa`: admissible exponent
  triples $(\kappa_1, \kappa_2, \kappa_3)$.
* `g1Seq`, `g1Seq_def`, `F1Coord_g1Seq`, `isCoordPolySeq_g1Seq`, `g2Seq`, `g2Seq_def`,
  `g1Seq_factor_g2`, `isCoordPolySeq_g2Seq`, `g3Seq`, `g3Seq_def`, `isCoordPolySeq_g3Seq`:
  Mal'cev coordinate polynomial sequences and the $G_2$ factorization of $g_1$.
* `expSum_quad_le_of_equidG1` (Lemma 3.1), `exists_approx_of_not_equidG1` (Lemma 3.2),
  `expSum_quad_le_of_totalequidG2_even` & `expSum_quad_le_of_totalequidG2` (Lemma 4.1),
  `eq_zero_and_small_t_of_not_totalequidG2` & `small_t_of_not_totalequidG2_sq_rat` (Lemma 4.2 and
  its $\beta^2 \in \mathbb{Q}$ companion), and `totalequidG3_of_small_q` (Lemma 5.1).

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Sec. 3 (lines 240–282): Lemma 3.1 (`equidG1`), `IsQuadKappa`, Lemma 3.2 (`delta1equid`).
  - Sec. 4 (lines 283–461): `g2Seq`, `g1Seq_factor_g2`, Lemma 4.1 (`totalequidg2`), Lemma 4.2
    (`delta2equid`).
  - Sec. 5 (lines 504–517, 617–626): `g3Seq`, Lemma 5.1 (`equidg3`), and the `β² ∈ ℚ` companion
    of Lemma 4.2 (`small_t_of_not_totalequidG2_sq_rat`).

## Formalization notes

None.
-/

public section

open Filter Polynomial
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Uniform Dichotomy Exponents, Admissible `κ`-Triples, and Sequences -/

/-- Uniform dichotomy exponent for the $3$-dimensional step-$2$ Heisenberg nilmanifold
$G_1/\Gamma_1$. -/
noncomputable def quadExp1 : ℕ :=
  Classical.choose (QuotientGroup.coord_malcev_total_dichotomy 2 3 (by norm_num) (by norm_num))

/-- Uniform dichotomy exponent for the $2$-dimensional abelian step-$2$ nilmanifold
$G_2/\Gamma_2$. -/
noncomputable def quadExp2 : ℕ :=
  Classical.choose (QuotientGroup.coord_malcev_total_dichotomy 2 2 (by norm_num) (by norm_num))

/-- Uniform dichotomy exponent for the $1$-dimensional step-$1$ torus $G_3/\Gamma_3$. -/
noncomputable def quadExp3 : ℕ :=
  Classical.choose (QuotientGroup.coord_malcev_total_dichotomy 1 1 (by norm_num) (by norm_num))

theorem one_le_quadExp1 : 1 ≤ quadExp1 :=
  (Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy 2 3 (by norm_num) (by norm_num))).1

theorem one_le_quadExp2 : 1 ≤ quadExp2 :=
  (Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy 2 2 (by norm_num) (by norm_num))).1

theorem one_le_quadExp3 : 1 ≤ quadExp3 :=
  (Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy 1 1 (by norm_num) (by norm_num))).1

/-- Coordinate total-equidistribution dichotomy on $G_1/\Gamma_1$ with exponent `quadExp1`. -/
theorem quad_dichotomy_G1 {δ : ℝ} {X : ℕ} {g : ℤ → Fin 3 → ℝ}
    (hg : QuotientGroup.IsCoordPolySeq (heisDeg 1) heisStructConst g)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : 1 ≤ X) :
    QuotientGroup.IsCoordTotallyEquidistributed heisStructConst δ X g ∨
      ∃ k : Fin 3 → ℤ, k ≠ 0 ∧ k 2 = 0 ∧
        (∀ r : Fin 3, |(k r : ℝ)| ≤ (3 / δ) ^ quadExp1) ∧
        AddCircle.smoothnessNorm 2 X
          (fun n ↦ ((∑ r : Fin 3, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
          (3 / δ) ^ quadExp1 :=
  ((Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy 2 3 (by norm_num) (by norm_num))).2 (heisDeg 1)
    (fun r ↦ by fin_cases r <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    3 δ X heisStructConst g (isCoordMalcev_heisStructConst le_rfl)
    isCoordLattice_heisStructConst hg hδ0 hδ1 hX).imp_right
    fun ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ ↦
      ⟨k, hk_ne, (isCoordHorizChar_heisStructConst_iff k).mp hk_char, hk_bd, hk_sm⟩

/-- Coordinate total-equidistribution dichotomy on $G_2/\Gamma_2$ with exponent `quadExp2`. -/
theorem quad_dichotomy_G2 {δ : ℝ} {X : ℕ} {g : ℤ → Fin 2 → ℝ}
    (hg : QuotientGroup.IsCoordPolySeq ![1, 2] (zeroStructConst 2) g)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : 1 ≤ X) :
    QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ X g ∨
      ∃ k : Fin 2 → ℤ, k ≠ 0 ∧ (∀ r : Fin 2, |(k r : ℝ)| ≤ (2 / δ) ^ quadExp2) ∧
        AddCircle.smoothnessNorm 2 X
          (fun n ↦ ((∑ r : Fin 2, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
          (2 / δ) ^ quadExp2 := by
  have hdeg : ∀ r : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) r ∧ (![1, 2] : Fin 2 → ℕ) r ≤ 2 :=
    fun r ↦ by fin_cases r <;> simp
  have hmono : Monotone (![1, 2] : Fin 2 → ℕ) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact ((Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy 2 2 (by norm_num) (by norm_num))).2 ![1, 2]
    hdeg hmono 2 δ X (zeroStructConst 2) g
    (by
      convert isCoordMalcev_zeroStructConst (s := 2) (d := 2) (by norm_num) (by norm_num)
        ![1, 2] hdeg hmono; norm_num)
    (isCoordLattice_zeroStructConst 2) hg hδ0 hδ1 hX).imp_right
    fun ⟨k, hk_ne, _, hk_bd, hk_sm⟩ ↦ ⟨k, hk_ne, hk_bd, hk_sm⟩

/-- Coordinate total-equidistribution dichotomy on $G_3/\Gamma_3$ with exponent `quadExp3`. -/
theorem quad_dichotomy_G3 {δ : ℝ} {X : ℕ} {g : ℤ → Fin 1 → ℝ}
    (hg : QuotientGroup.IsCoordPolySeq ![1] (zeroStructConst 1) g)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : 1 ≤ X) :
    QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 1) δ X g ∨
      ∃ k : Fin 1 → ℤ, k ≠ 0 ∧ (∀ r : Fin 1, |(k r : ℝ)| ≤ (2 / δ) ^ quadExp3) ∧
        AddCircle.smoothnessNorm 1 X
          (fun n ↦ ((∑ r : Fin 1, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
          (2 / δ) ^ quadExp3 := by
  have hdeg : ∀ r : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) r ∧ (![1] : Fin 1 → ℕ) r ≤ 1 :=
    fun r ↦ by fin_cases r; simp
  have hmono : Monotone (![1] : Fin 1 → ℕ) := fun i j _ ↦ by fin_cases i; fin_cases j; simp
  exact ((Classical.choose_spec
    (QuotientGroup.coord_malcev_total_dichotomy 1 1 (by norm_num) (by norm_num))).2 ![1]
    hdeg hmono 2 δ X (zeroStructConst 1) g
    (by
      convert isCoordMalcev_zeroStructConst (s := 1) (d := 1) le_rfl le_rfl ![1] hdeg hmono
      norm_num)
    (isCoordLattice_zeroStructConst 1) hg hδ0 hδ1 hX).imp_right
    fun ⟨k, hk_ne, _, hk_bd, hk_sm⟩ ↦ ⟨k, hk_ne, hk_bd, hk_sm⟩

/-- Admissible hierarchy of small exponents $(\kappa_1, \kappa_2, \kappa_3)$ for the quadratic
three-stage equidistribution argument (`main.tex:270`). -/
def IsQuadKappa (κ₁ κ₂ κ₃ : ℝ) : Prop :=
  0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ κ₃ < 1 / 4 ∧ 2 * (quadExp1 : ℝ) * κ₁ < 1 ∧
  (4 * (quadExp1 : ℝ) + 4) * κ₁ < κ₂ ∧ 3 * (quadExp1 : ℝ) * κ₁ + 3 * (quadExp2 : ℝ) * κ₂ < 1 ∧
  (quadExp1 : ℝ) * κ₁ + 2 * (quadExp3 : ℝ) * κ₃ < 1 ∧
  (4 * (quadExp1 : ℝ) + 4) * κ₁ + (4 * (quadExp2 : ℝ) + 4) * κ₂ < κ₃

/-- Definitional unfolding of `IsQuadKappa`. -/
lemma isQuadKappa_def (κ₁ κ₂ κ₃ : ℝ) :
    IsQuadKappa κ₁ κ₂ κ₃ =
      (0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ κ₃ < 1 / 4 ∧ 2 * (quadExp1 : ℝ) * κ₁ < 1 ∧
        (4 * (quadExp1 : ℝ) + 4) * κ₁ < κ₂ ∧
        3 * (quadExp1 : ℝ) * κ₁ + 3 * (quadExp2 : ℝ) * κ₂ < 1 ∧
        (quadExp1 : ℝ) * κ₁ + 2 * (quadExp3 : ℝ) * κ₃ < 1 ∧
        (4 * (quadExp1 : ℝ) + 4) * κ₁ + (4 * (quadExp2 : ℝ) + 4) * κ₂ < κ₃) := by rfl

@[simp, grind =]
theorem isQuadKappa_iff (κ₁ κ₂ κ₃ : ℝ) :
    IsQuadKappa κ₁ κ₂ κ₃ ↔
      0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ κ₃ < 1 / 4 ∧ 2 * (quadExp1 : ℝ) * κ₁ < 1 ∧
      (4 * (quadExp1 : ℝ) + 4) * κ₁ < κ₂ ∧
      3 * (quadExp1 : ℝ) * κ₁ + 3 * (quadExp2 : ℝ) * κ₂ < 1 ∧
      (quadExp1 : ℝ) * κ₁ + 2 * (quadExp3 : ℝ) * κ₃ < 1 ∧
      (4 * (quadExp1 : ℝ) + 4) * κ₁ + (4 * (quadExp2 : ℝ) + 4) * κ₂ < κ₃ := by exact Iff.rfl

/-- Existence of an admissible exponent triple $(\kappa_1, \kappa_2, \kappa_3)$. -/
theorem exists_isQuadKappa : ∃ κ₁ κ₂ κ₃ : ℝ, IsQuadKappa κ₁ κ₂ κ₃ := by
  have hE1 : (1 : ℝ) ≤ quadExp1 := by exact_mod_cast one_le_quadExp1
  have hE2 : (1 : ℝ) ≤ quadExp2 := by exact_mod_cast one_le_quadExp2
  have hE3 : (1 : ℝ) ≤ quadExp3 := by exact_mod_cast one_le_quadExp3
  set κ₃ : ℝ := 1 / (8 * (quadExp3 : ℝ)); set κ₂ : ℝ := κ₃ / (12 * (quadExp2 : ℝ) + 12)
  set κ₁ : ℝ := κ₂ / (12 * (quadExp1 : ℝ) + 12)
  have hκ₃ : 0 < κ₃ := by positivity
  have hκ₂ : 0 < κ₂ := by positivity
  have hκ₁ : 0 < κ₁ := by positivity
  have hκ₃_le : κ₃ ≤ 1 / 8 := by
    dsimp only [κ₃]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1eq : (4 * (quadExp1 : ℝ) + 4) * κ₁ = κ₂ / 3 := by
    dsimp only [κ₁]; field_simp [(by linarith : 12 * (quadExp1 : ℝ) + 12 ≠ 0)]; ring
  have h2eq : (4 * (quadExp2 : ℝ) + 4) * κ₂ = κ₃ / 3 := by
    dsimp only [κ₂]; field_simp [(by linarith : 12 * (quadExp2 : ℝ) + 12 ≠ 0)]; ring
  have h3eq : 2 * (quadExp3 : ℝ) * κ₃ = 1 / 4 := by
    dsimp only [κ₃]; field_simp [(by linarith : (quadExp3 : ℝ) ≠ 0)]; ring
  have hκ₂_lt : κ₂ < κ₃ := by dsimp only [κ₂]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨κ₁, κ₂, κ₃, hκ₁, hκ₂, hκ₃, by linarith, by nlinarith, by linarith, by nlinarith,
    by nlinarith, by linarith⟩

/-- Mal'cev coordinate sequence for $g_1(n) = \langle \theta n, \beta n, 0 \rangle$ in $G_1$. -/
def g1Seq (θ β : ℝ) (n : ℤ) : Fin 3 → ℝ := heisToMalcev ⟨θ * (n : ℝ), β * (n : ℝ), 0⟩

lemma g1Seq_def (θ β : ℝ) (n : ℤ) :
    g1Seq θ β n = heisToMalcev ⟨θ * (n : ℝ), β * (n : ℝ), 0⟩ := by rfl

theorem F1Coord_g1Seq (θ β : ℝ) (n : ℤ) :
    F1Coord (g1Seq θ β n) = e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) := by
  rw [g1Seq_def, F1Coord_def, malcevToHeis_heisToMalcev, F1Heis_def]; congr 1; ring

theorem isCoordPolySeq_g1Seq (θ β : ℝ) :
    QuotientGroup.IsCoordPolySeq (heisDeg 1) heisStructConst (g1Seq θ β) := by
  refine ⟨![Polynomial.C θ * Polynomial.X, Polynomial.C β * Polynomial.X,
      Polynomial.C (-θ * β) * Polynomial.X ^ 2],
    fun r ↦ ⟨fun h ↦ by omega, by fin_cases r <;> exact (natDegree_C_mul_le _ _).trans (by simp)⟩,
    fun n ↦ funext fun r ↦ by fin_cases r <;> simp [g1Seq_def]; ring⟩

/-- Mal'cev coordinate sequence for $g_2(n)$ in $G_2$ (`main.tex:320, 445`). -/
noncomputable def g2Seq (b q : ℤ) (β t : ℝ) (n : ℤ) : Fin 2 → ℝ :=
  ![β * (n : ℝ) / (q : ℝ),
    -β * t * (n : ℝ) ^ 2 - (b : ℝ) * β ^ 2 * (n : ℝ) ^ 2 / (2 * (q : ℝ))]

lemma g2Seq_def (b q : ℤ) (β t : ℝ) (n : ℤ) :
    g2Seq b q β t n = ![β * (n : ℝ) / (q : ℝ),
      -β * t * (n : ℝ) ^ 2 - (b : ℝ) * β ^ 2 * (n : ℝ) ^ 2 / (2 * (q : ℝ))] := by rfl

/-- Exact factorization $g_1(n) = \varepsilon_2(n) g_2(n) \gamma_2(n)$ (`main.tex:305-329`). -/
theorem g1Seq_factor_g2 {a b q : ℤ} {θ β t : ℝ} (hq : q ≠ 0)
    (hθ : θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) (n : ℤ) :
    (⟨θ * (n : ℝ), β * (n : ℝ), 0⟩ : TauCeti.HeisenbergGroup ℝ) =
      ⟨t * (n : ℝ), 0, 0⟩ * g2Map b q (g2Seq b q β t n) *
        ⟨(a : ℝ) * (n : ℝ) / (q : ℝ), 0, 0⟩ := by
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, g2Map_x, g2Map_y, g2Map_z, g2Seq_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, zero_add]
  · rw [hθ]; field_simp [hqR]; ring
  · field_simp [hqR]
  · field_simp [hqR]; ring

theorem isCoordPolySeq_g2Seq (b q : ℤ) (β t : ℝ) :
    QuotientGroup.IsCoordPolySeq ![1, 2] (zeroStructConst 2) (g2Seq b q β t) := by
  refine ⟨![Polynomial.C (β / (q : ℝ)) * Polynomial.X,
      Polynomial.C (-β * t - (b : ℝ) * β ^ 2 / (2 * (q : ℝ))) * Polynomial.X ^ 2],
    fun r ↦ ⟨fun h ↦ by omega, by fin_cases r <;> exact (natDegree_C_mul_le _ _).trans (by simp)⟩,
    fun n ↦ funext fun r ↦ by fin_cases r <;> simp [g2Seq_def] <;> ring⟩

/-- Mal'cev coordinate sequence for $g_3(n)$ in $G_3$ (`main.tex:492-512`). -/
noncomputable def g3Seq (q : ℤ) (β : ℝ) (n : ℤ) : Fin 1 → ℝ := ![β * (n : ℝ) / (q : ℝ)]

lemma g3Seq_def (q : ℤ) (β : ℝ) (n : ℤ) : g3Seq q β n = ![β * (n : ℝ) / (q : ℝ)] := by rfl

theorem isCoordPolySeq_g3Seq (q : ℤ) (β : ℝ) :
    QuotientGroup.IsCoordPolySeq ![1] (zeroStructConst 1) (g3Seq q β) := by
  refine ⟨![Polynomial.C (β / (q : ℝ)) * Polynomial.X],
    fun r ↦ ⟨fun h ↦ by omega, by fin_cases r; exact (natDegree_C_mul_le _ _).trans (by simp)⟩,
    fun n ↦ funext fun r ↦ by fin_cases r; simp [g3Seq_def]; ring⟩

/-! ### Private Real-Power & Diophantine Contradiction Helpers -/

private lemma exists_nat_rpow_gt {C α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C < (X : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1) ^ (1 / α))
  refine ⟨max N 1, le_max_right _ _, fun X hX ↦ ?_⟩
  have hXgt : (max C 1) ^ (1 / α) < (X : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hX)
  have hrpow := Real.rpow_lt_rpow (by positivity) hXgt hα
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hrpow
  exact lt_of_le_of_lt (le_max_left _ _) hrpow

private lemma div_rpow_neg_div (B : ℝ) {X : ℕ} (hX : 1 ≤ X) (E : ℕ) (κ μ : ℝ) :
    (B / (X : ℝ) ^ (-κ / μ)) ^ E = B ^ E * (X : ℝ) ^ ((E : ℝ) * (κ / μ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [neg_div, div_eq_mul_inv, ← Real.rpow_neg hXpos.le, neg_neg, mul_pow,
    ← Real.rpow_natCast ((X : ℝ) ^ (κ / μ)) E, ← Real.rpow_mul hXpos.le, mul_comm (κ / μ) (E : ℝ)]

private lemma rpow_sq_mul {B e : ℝ} {X E : ℕ} (hXpos : (0 : ℝ) < (X : ℝ)) :
    (B ^ E * (X : ℝ) ^ e) ^ 2 = B ^ (2 * E) * (X : ℝ) ^ (2 * e) := by
  rw [mul_pow, ← pow_mul, mul_comm E 2, ← Real.rpow_natCast (_ ^ _) 2,
    ← Real.rpow_mul hXpos.le]; push_cast; ring_nf

private lemma inv_le_rpow_neg_of_rpow_gt {C α : ℝ} {X : ℕ} (hX : 1 ≤ X)
    (hgt : C < (X : ℝ) ^ α) : C * (X : ℝ) ^ (-α) < 1 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rwa [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hXpos _)]

private lemma one_le_three_div_pow {X : ℕ} {κ μ : ℝ} (hX1 : 1 ≤ X)
    (hκ : 0 ≤ κ) (hμ0 : 0 < μ) (E : ℕ) : (1 : ℝ) ≤ (3 / (X : ℝ) ^ (-κ / μ)) ^ E := by
  rw [div_rpow_neg_div 3 hX1 E κ μ]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_rpow (by exact_mod_cast hX1) (by positivity))

private lemma rpow_neg_div_le_one {X : ℕ} {κ μ : ℝ} (hX1 : 1 ≤ X)
    (hκ : 0 ≤ κ) (hμ0 : 0 < μ) : (X : ℝ) ^ (-κ / μ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hX1)
    (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))

private lemma div_mu_comb_lt_one {μ p₁ q₁ p₂ q₂ A B : ℝ} (hμ1 : 1 ≤ μ)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : (p₁ + q₁) * A + (p₂ + q₂) * B < 1) :
    0 < 1 - ((p₁ + q₁ * μ) * (A / μ) + (p₂ + q₂ * μ) * (B / μ)) := by
  have hμ0 : 0 < μ := by linarith
  rw [show (p₁ + q₁ * μ) * (A / μ) + (p₂ + q₂ * μ) * (B / μ) =
    ((p₁ + q₁ * μ) * A + (p₂ + q₂ * μ) * B) / μ by ring, sub_pos, div_lt_one hμ0]
  nlinarith [mul_nonneg hp₁ hA, mul_nonneg hp₂ hB]

private lemma prod_rpow_le_half {A e₁ e₂ : ℝ} {X : ℕ} (hX1 : 1 ≤ X)
    (hgt : 2 * A < (X : ℝ) ^ (1 - (e₁ + e₂))) :
    A * (X : ℝ) ^ e₁ * (X : ℝ) ^ e₂ / (X : ℝ) ≤ 1 / 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlt := inv_le_rpow_neg_of_rpow_gt hX1 hgt
  have heq : A * (X : ℝ) ^ e₁ * (X : ℝ) ^ e₂ / (X : ℝ) = A * (X : ℝ) ^ (-(1 - (e₁ + e₂))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, mul_assoc, ← Real.rpow_add hXpos,
      ← Real.rpow_add hXpos]; congr 2; ring
  linarith

private lemma norm_int_mul_le_of_div {x B : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (h : ‖((x / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤ B) :
    ‖(x : AddCircle (1 : ℝ))‖ ≤ (q : ℝ) * B := by
  linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))).mp
    ((norm_addCircle_div_ge hq x).trans h)]

private lemma linear_sm_norm_le {c R : ℝ} {d X : ℕ} (hd : 1 ≤ d) (hX : 1 ≤ X) (hR : 0 ≤ R)
    (hsm : AddCircle.smoothnessNorm d X
      (fun n : ℤ ↦ ((c * (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) ≤ R) :
    ‖(c : AddCircle (1 : ℝ))‖ ≤ R / (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let P : Polynomial ℝ := Polynomial.C c * Polynomial.X
  have hsm_P : AddCircle.smoothnessNorm d X
      (fun n : ℤ ↦ ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) ≤ R := by simpa [P] using hsm
  have h1 := (smoothnessNorm_poly_le_iff hR).mp hsm_P 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  rw [pow_one, show binomCoeff P 1 = c by
    rw [binomCoeff_def, QuotientGroup.realFwdDiff_succ, QuotientGroup.realFwdDiff_zero,
      QuotientGroup.realFwdDiff_zero]; simp [P]] at h1
  exact (le_div_iff₀ hXpos).mpr (by linarith)

/-- Shared Diophantine contradiction for `c / |k|^μ ≤ ‖k β‖ ≤ Q * (B / δ_B)^E / X`. -/
private lemma false_of_dioph_linear_bound {β μ c C_Q e_Q B κ_B Q : ℝ} {E X : ℕ} {k : ℤ}
    (hμ0 : 0 < μ) (hc0 : 0 < c) (hCQ : 0 ≤ C_Q) (hB : 0 < B) (hX1 : 1 ≤ X) (hk_ne : k ≠ 0)
    (hQ_le : Q ≤ C_Q * (X : ℝ) ^ e_Q)
    (hk_bd : |(k : ℝ)| ≤ (B / (X : ℝ) ^ (-κ_B / μ)) ^ E)
    (hnorm : ‖(((k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤
      Q * ((B / (X : ℝ) ^ (-κ_B / μ)) ^ E / (X : ℝ)))
    (hlb : c / |(k : ℝ)| ^ μ ≤ ‖(((k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖)
    (hXgt : C_Q * (B ^ E) ^ (μ + 1) / c <
      (X : ℝ) ^ (1 - (e_Q + (E : ℝ) * (κ_B / μ) * (μ + 1)))) : False := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  set R : ℝ := (B / (X : ℝ) ^ (-κ_B / μ)) ^ E
  have hR_pos : 0 < R := pow_pos (div_pos hB (Real.rpow_pos_of_pos hXpos _)) E
  have hc_le : c ≤ C_Q * (X : ℝ) ^ e_Q * R ^ (μ + 1) / (X : ℝ) := by
    have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne))
      μ)).mp hlb
    have hexp : R * R ^ μ = R ^ (μ + 1) := by rw [Real.rpow_add hR_pos, Real.rpow_one, mul_comm]
    calc c ≤ (C_Q * (X : ℝ) ^ e_Q * (R / (X : ℝ))) * R ^ μ :=
          hmul.trans (mul_le_mul (hnorm.trans (mul_le_mul_of_nonneg_right hQ_le (by positivity)))
            (Real.rpow_le_rpow (abs_nonneg _) hk_bd hμ0.le) (by positivity) (by positivity))
      _ = C_Q * (X : ℝ) ^ e_Q * R ^ (μ + 1) / (X : ℝ) := by rw [← hexp]; ring
  have hrhs : C_Q * (X : ℝ) ^ e_Q * R ^ (μ + 1) / (X : ℝ) =
      C_Q * (B ^ E) ^ (μ + 1) * (X : ℝ) ^ (-(1 - (e_Q + (E : ℝ) * (κ_B / μ) * (μ + 1)))) := by
    rw [show R = B ^ E * (X : ℝ) ^ ((E : ℝ) * (κ_B / μ)) from div_rpow_neg_div B hX1 E κ_B μ,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le,
      div_eq_mul_inv, ← Real.rpow_neg_one]
    have hXcomb : (X : ℝ) ^ e_Q * (X : ℝ) ^ ((E : ℝ) * (κ_B / μ) * (μ + 1)) * (X : ℝ) ^ (-1 : ℝ) =
        (X : ℝ) ^ (-(1 - (e_Q + (E : ℝ) * (κ_B / μ) * (μ + 1)))) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
    rw [← hXcomb]; ring
  have hlt := inv_le_rpow_neg_of_rpow_gt hX1 hXgt
  rw [div_mul_eq_mul_div, div_lt_one hc0] at hlt; linarith

/-- Shared deduction of `|t| ≤ R / (2 |β| X^2)` from a scaled circle bound. -/
private lemma abs_t_le_of_scaled_circle_bound {M β t R : ℝ} {k₄ : ℤ} {X : ℕ}
    (hM : 0 < M) (hβ : 0 < |β|) (hX1 : 1 ≤ X) (hk₄ : k₄ ≠ 0)
    (hnorm : ‖(((-2 * M * (k₄ : ℝ) * β * t : ℝ)) : AddCircle (1 : ℝ))‖ ≤ M * (R / (X : ℝ) ^ 2))
    (hhalf : |-2 * M * (k₄ : ℝ) * β * t| ≤ 1 / 2) :
    |t| ≤ R / (2 * |β| * (X : ℝ) ^ 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [norm_addCircle_eq_abs_of_le_half hhalf,
    show |-2 * M * (k₄ : ℝ) * β * t| = M * (|(k₄ : ℝ)| * (2 * |β| * |t|)) by
      simp only [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hM]; ring]
    at hnorm
  have h2βt : 2 * |β| * |t| ≤ R / (X : ℝ) ^ 2 :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hk₄)).trans
      (le_of_mul_le_mul_left hnorm hM)
  rw [le_div_iff₀ (by positivity)]
  calc |t| * (2 * |β| * (X : ℝ) ^ 2) = (2 * |β| * |t|) * (X : ℝ) ^ 2 := by ring
    _ ≤ (R / (X : ℝ) ^ 2) * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2βt (by positivity)
    _ = R := div_mul_cancel₀ _ (by positivity)

/-! ### Section 2: Lemma 3.1 (`equidG1`) and Lemma 3.2 (`delta1equid`) -/

/-- **Lemma 3.1** (`equidG1`, `main.tex:240-269`): $\delta_1$-equidistribution of $g_1$ in
$G_1/\Gamma_1$ implies $O(\delta_1^{1/2})$ cancellation for the bracket quadratic exponential
sum. -/
theorem expSum_quad_le_of_equidG1 {θ β δ₁ : ℝ} {X : ℕ}
    (hδ₁0 : 0 < δ₁) (hδ₁10 : δ₁ < 1 / 10) (_hX : 1 ≤ X)
    (hEq : QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1Seq θ β)) :
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))‖ ≤
      25 * Real.sqrt δ₁ := by
  simpa only [F1Coord_g1Seq, Int.cast_natCast] using equidG1_bound hδ₁0 hδ₁10.le hEq

/-- **Lemma 3.2** (`delta1equid`, `main.tex:271-282`): lack of $\delta_1$-equidistribution of
$g_1$ in $G_1/\Gamma_1$ forces $\theta = (a + b\beta)/q + t$ with bounded $b, q$ and small $t$. -/
theorem exists_approx_of_not_equidG1 {β μ κ₁ : ℝ}
    (hβ : Irrational β) (hμ1 : 1 ≤ μ)
    (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hκ₁0 : 0 < κ₁) (hκ₁ : 2 * (quadExp1 : ℝ) * κ₁ < 1) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      ¬ QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1Seq θ β) →
      ∃ (a b : ℤ) (q : ℕ) (t : ℝ),
        1 ≤ q ∧ (q : ℝ) ≤ (3 / δ₁) ^ quadExp1 ∧ |(b : ℝ)| ≤ (3 / δ₁) ^ quadExp1 ∧
        |t| ≤ (3 / δ₁) ^ quadExp1 / (X : ℝ) ∧
        θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t := by
  have hμ0 : 0 < μ := by linarith
  obtain ⟨c, hc0, hc⟩ :=
    exists_addCircle_norm_ge_of_irrationalityExponent_le hβ hμ (by linarith : μ < μ + 1)
  have hα : 0 < 1 - (0 + (quadExp1 : ℝ) * (κ₁ / μ) * (μ + 1)) := by
    convert div_mu_comb_lt_one (p₁ := 0) (q₁ := 0) (p₂ := 1) (q₂ := 1) (A := 0)
      (B := (quadExp1 : ℝ) * κ₁) hμ1 le_rfl zero_le_one le_rfl (by positivity)
      (by linarith) using 1; ring
  obtain ⟨X₀, hX₀1, hX₀⟩ :=
    exists_nat_rpow_gt (C := 1 * ((3 : ℝ) ^ quadExp1) ^ (μ + 1) / c) hα
  refine ⟨X₀, hX₀1, fun X hX θ ↦ ?_⟩
  intro δ₁ hnot
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hδ₁0 : 0 < δ₁ := Real.rpow_pos_of_pos hXpos _
  have hδ₁1 : δ₁ ≤ 1 := rpow_neg_div_le_one hX1 hκ₁0.le hμ0
  rcases quad_dichotomy_G1 (isCoordPolySeq_g1Seq θ β) hδ₁0 hδ₁1 hX1 with
    htot | ⟨k, hk_ne, hk2, hk_bd, hk_sm⟩
  · exact absurd (htot.isCoordEquidistributed hδ₁1 hX1) hnot
  · have hnorm_lin : ‖((((k 0 : ℝ) * θ + (k 1 : ℝ) * β : ℝ)) : AddCircle (1 : ℝ))‖ ≤
        (3 / δ₁) ^ quadExp1 / (X : ℝ) :=
      linear_sm_norm_le (d := 2) (by norm_num) hX1 (by positivity) (by
        convert hk_sm using 2; ext n; congr 1; simp [Fin.sum_univ_three, g1Seq_def, hk2]; ring)
    have hk0_ne : k 0 ≠ 0 := by
      intro hk0
      have hk1_ne : k 1 ≠ 0 := fun hk1 ↦ hk_ne (funext fun r ↦ by fin_cases r <;> assumption)
      rw [hk0, Int.cast_zero, zero_mul, zero_add] at hnorm_lin
      have hlb := hc (k 1) hk1_ne; rw [add_sub_cancel_right] at hlb
      exact false_of_dioph_linear_bound (Q := 1) hμ0 hc0 zero_le_one (by norm_num : (0 : ℝ) < 3)
        hX1 hk1_ne (by simp) (hk_bd 1) (by simpa using hnorm_lin) hlb (hX₀ X hX)
    let s : ℤ := if 0 < k 0 then 1 else -1
    let q : ℕ := (k 0).natAbs
    let b : ℤ := -(s * k 1)
    have hq1 : 1 ≤ q := Int.natAbs_pos.mpr hk0_ne
    have hq_cast : (q : ℝ) = |(k 0 : ℝ)| := by
      dsimp only [q]; rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    have hnorm_qb : ‖((((q : ℝ) * θ - (b : ℝ) * β : ℝ)) : AddCircle (1 : ℝ))‖ ≤
        (3 / δ₁) ^ quadExp1 / (X : ℝ) := by
      have hsk0 : (s : ℝ) * (k 0 : ℝ) = (q : ℝ) := by
        rw [hq_cast]; dsimp only [s]; split_ifs with hpos
        · rw [Int.cast_one, one_mul, abs_of_pos (by exact_mod_cast hpos)]
        · rw [Int.cast_neg, Int.cast_one, neg_one_mul,
            abs_of_nonpos (by exact_mod_cast le_of_not_gt hpos)]
      rw [show (q : ℝ) * θ - (b : ℝ) * β = (s : ℝ) * ((k 0 : ℝ) * θ + (k 1 : ℝ) * β) by
        dsimp only [b]; push_cast; rw [← hsk0]; ring]
      dsimp only [s]; split_ifs
      · simpa using hnorm_lin
      · simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, QuotientAddGroup.mk_neg, norm_neg]
          using hnorm_lin
    obtain ⟨a, ha⟩ := exists_int_sub_abs_eq_norm_addCircle ((q : ℝ) * θ - (b : ℝ) * β)
    let t : ℝ := ((q : ℝ) * θ - (b : ℝ) * β - (a : ℝ)) / (q : ℝ)
    have hqR0 : (0 : ℝ) < (q : ℝ) := by positivity
    refine ⟨a, b, q, t, hq1, by rw [hq_cast]; exact hk_bd 0,
      by rw [show |(b : ℝ)| = |(k 1 : ℝ)| by dsimp only [b, s]; split_ifs <;> simp]; exact hk_bd 1,
      ?_, by dsimp only [t]; field_simp [hqR0.ne']; ring⟩
    dsimp only [t]; rw [abs_div, abs_of_pos hqR0, ha]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast hq1)).trans hnorm_qb

/-! ### Section 3: Lemma 4.1 Core (`expSum_quad_le_of_totalequidG2_even`) -/

/-- Even-`b*q` core of **Lemma 4.1** (`totalequidg2`, `main.tex:332-433`), valid for arbitrary
`β : ℝ` (also reused in the `β² ∈ ℚ` case of Lemma 5.3). -/
theorem expSum_quad_le_of_totalequidG2_even {θ β t δ₂ B₁ : ℝ} {a b : ℤ} {q X : ℕ}
    (hq : 1 ≤ q) (heven : Even (b * (q : ℤ)))
    (hθ : θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t)
    (hδ₂0 : 0 < δ₂) (hδ₂10 : δ₂ < 1 / 10) (hX : 1 ≤ X)
    (hqL : (q : ℝ) * ((Nat.ceil (δ₂ * (X : ℝ)) : ℕ) : ℝ) ≤ (X : ℝ))
    (hB₁ : 1 ≤ B₁) (hqB : (q : ℝ) ≤ B₁) (hbB : |(b : ℝ)| ≤ B₁) (htB : |t| ≤ B₁ / (X : ℝ))
    (hEq : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
      (g2Seq b (q : ℤ) β t)) :
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))‖ ≤
      200 * B₁ ^ 2 * Real.sqrt δ₂ := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hqZ1 : (1 : ℤ) ≤ (q : ℤ) := by omega
  have hqZ0 : (q : ℤ) ≠ 0 := by omega
  have hqR0 : (0 : ℝ) < (q : ℝ) := by positivity
  have h1_sq : 1 ≤ B₁ ^ 2 := by nlinarith
  have hB1_sq : B₁ ≤ B₁ ^ 2 := by nlinarith
  by_cases hsm : δ₂ * (X : ℝ) ≤ 1
  · have htriv : ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp))
        (by positivity)).trans_eq (inv_mul_cancel₀ hXpos.ne')
    have hbd1 := equidG2_prog_bound (b := b) (q := (q : ℤ)) (x₀ := 0) (z₀ := 0) (x₁ := 0)
      (z₁ := 0) hqZ1 heven ⟨0, by simp⟩ hδ₂0 hδ₂10.le
      ((QuotientGroup.isCoordTotallyEquidistributed_iff _ _ _ _).mp hEq
        0 1 1 le_rfl le_rfl (by simpa using hsm) fun m hm ↦ by
          have hm1 : m = 1 := by have := Finset.mem_Icc.mp hm; omega
          subst hm1; simp [hX])
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
      norm_F2Coord, abs_zero, zero_mul, add_zero, Int.cast_natCast] at hbd1
    exact htriv.trans (hbd1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
  · push Not at hsm; set L : ℕ := Nat.ceil (δ₂ * (X : ℝ))
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hle : δ₂ * (X : ℝ) ≤ (L : ℝ) := Nat.le_ceil _; rw [h0, Nat.cast_zero] at hle; linarith
    have hL_lt : (L : ℝ) < 2 * δ₂ * (X : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ δ₂ * (X : ℝ))]
    refine avg_Icc_le_max_ap_block hq hL1 (by exact_mod_cast hqL)
      (fun n ↦ e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))) (by positivity) fun n₀ L' hLL' hL'2 hmem ↦ ?_
    have hL'1 : 1 ≤ L' := le_trans hL1 hLL'; have hL'pos : (0 : ℝ) < (L' : ℝ) := by positivity
    set n_rep : ℤ := n₀ + (q : ℤ)
    have hn_rep_mem : (1 : ℤ) ≤ n_rep ∧ n_rep ≤ (X : ℤ) := by
      simpa [n_rep] using hmem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL'1⟩)
    set x₀ : ℝ := t * (n_rep : ℝ); set x₁ : ℝ := (a : ℝ) * (n_rep : ℝ) / (q : ℝ)
    have hx₀_bd : |x₀| ≤ B₁ := by
      have hn_nn : (0 : ℝ) ≤ (n_rep : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n_rep)
      dsimp only [x₀]; rw [abs_mul, abs_of_nonneg hn_nn]
      exact (mul_le_mul htB (by exact_mod_cast hn_rep_mem.2) hn_nn (by positivity)).trans_eq
        (div_mul_cancel₀ B₁ hXpos.ne')
    let f : ℕ → ℂ := fun m ↦ e (-θ * ((n₀ + (m : ℤ) * (q : ℤ) : ℤ) : ℝ) *
      (⌊β * ((n₀ + (m : ℤ) * (q : ℤ) : ℤ) : ℝ)⌋ : ℝ))
    let h : ℕ → ℂ := fun m ↦ F2Coord b (q : ℤ) x₀ 0 x₁ 0
      (g2Seq b (q : ℤ) β t (n₀ + (m : ℤ) * (q : ℤ)))
    have hmain : ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', h m‖ ≤
        30 * ((q : ℝ) + |(b : ℝ)| + |x₀| * (q : ℝ) + 1) * Real.sqrt δ₂ := by
      simpa only [Int.cast_natCast] using
        equidG2_prog_bound (b := b) (q := (q : ℤ)) (x₀ := x₀) (z₀ := 0) (x₁ := x₁) (z₁ := 0)
          hqZ1 heven ⟨a * n_rep, by dsimp only [x₁]; push_cast; field_simp [hqR0.ne']⟩
          hδ₂0 hδ₂10.le ((QuotientGroup.isCoordTotallyEquidistributed_iff _ _ _ _).mp hEq
            n₀ q L' hq hL'1 ((Nat.le_ceil _).trans (by exact_mod_cast hLL')) hmem)
    have hpt (m : ℕ) (hm : m ∈ Finset.Icc 1 L') : ‖f m - h m‖ ≤ 8 * Real.pi * B₁ ^ 2 * δ₂ := by
      dsimp only [f, h]; set n : ℤ := n₀ + (m : ℤ) * (q : ℤ)
      have hF1_eq : e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) =
          F1Heis (⟨t * (n : ℝ), 0, 0⟩ * g2Map b (q : ℤ) (g2Seq b (q : ℤ) β t n) * ⟨x₁, 0, 0⟩) := by
        rw [show e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) =
            F1Heis (⟨θ * (n : ℝ), β * (n : ℝ), 0⟩ : TauCeti.HeisenbergGroup ℝ) by
              rw [F1Heis_def]; congr 1; ring, g1Seq_factor_g2 hqZ0 (by simpa using hθ) n,
          show (⟨(a : ℝ) * (n : ℝ) / ((q : ℤ) : ℝ), 0, 0⟩ : TauCeti.HeisenbergGroup ℝ) =
            ⟨x₁, 0, 0⟩ * ⟨((a * ((m : ℤ) - 1) : ℤ) : ℝ), 0, 0⟩ by
              ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
                TauCeti.HeisenbergGroup.mul_z, mul_zero, add_zero]
              dsimp only [x₁, n, n_rep]; push_cast; field_simp [hqR0.ne']; ring, ← mul_assoc]
        exact F1Heis_mul_int _ (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr
          ⟨a * ((m : ℤ) - 1), 0, 0, by ext <;> simp⟩)
      rw [hF1_eq, F2Coord_def]
      simp only [F1Heis_def, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
        TauCeti.HeisenbergGroup.mul_z, g2Map_x, g2Map_y, g2Map_z, g2Seq_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, zero_add,
        show ((q : ℤ) : ℝ) * (β * (n : ℝ) / ((q : ℤ) : ℝ)) = β * (n : ℝ) by
          push_cast; field_simp [hqR0.ne']]
      refine (norm_e_sub_e_le _ _).trans ?_
      rw [show
          (((b : ℝ) * ((q : ℤ) : ℝ) * (β * (n : ℝ) / ((q : ℤ) : ℝ)) ^ 2 / 2 +
            (-β * t * (n : ℝ) ^ 2 - (b : ℝ) * β ^ 2 * (n : ℝ) ^ 2 / (2 * ((q : ℤ) : ℝ))) +
              t * (n : ℝ) * (β * (n : ℝ))) -
            (t * (n : ℝ) + (b : ℝ) * (β * (n : ℝ) / ((q : ℤ) : ℝ)) + x₁) *
              (⌊β * (n : ℝ)⌋ : ℝ)) -
          (((b : ℝ) * ((q : ℤ) : ℝ) * (β * (n : ℝ) / ((q : ℤ) : ℝ)) ^ 2 / 2 +
            (-β * t * (n : ℝ) ^ 2 - (b : ℝ) * β ^ 2 * (n : ℝ) ^ 2 / (2 * ((q : ℤ) : ℝ))) +
              x₀ * (β * (n : ℝ))) -
            (x₀ + (b : ℝ) * (β * (n : ℝ) / ((q : ℤ) : ℝ)) + x₁) * (⌊β * (n : ℝ)⌋ : ℝ)) =
          t * ((n : ℝ) - (n_rep : ℝ)) * Int.fract (β * (n : ℝ)) by
        dsimp only [x₀]; rw [Int.fract]; ring, abs_mul, abs_mul]
      have hdiff_le : |(n : ℝ) - (n_rep : ℝ)| ≤ 4 * δ₂ * (X : ℝ) * (q : ℝ) := by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmle : ((m - 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hm).2; omega : m - 1 ≤ 2 * L)
        rw [show (n : ℝ) - (n_rep : ℝ) = ((m - 1 : ℕ) : ℝ) * (q : ℝ) by
          dsimp only [n, n_rep]; rw [Nat.cast_sub hm1, Nat.cast_one]; push_cast; ring,
          abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (hmle.trans (by linarith : 2 * (L : ℝ) ≤ 4 * δ₂ * (X : ℝ))) hqR0.le
      have hmul1 : |t| * |(n : ℝ) - (n_rep : ℝ)| ≤ 4 * B₁ ^ 2 * δ₂ := by
        calc |t| * |(n : ℝ) - (n_rep : ℝ)|
          _ ≤ (B₁ / (X : ℝ)) * (4 * δ₂ * (X : ℝ) * (q : ℝ)) :=
              mul_le_mul htB hdiff_le (abs_nonneg _) (by positivity)
          _ = 4 * B₁ * (q : ℝ) * δ₂ := by field_simp [hXpos.ne']
          _ ≤ 4 * B₁ ^ 2 * δ₂ := by nlinarith [mul_nonneg (show 0 ≤ 4 * B₁ by positivity) hδ₂0.le]
      have hfr1 : |Int.fract (β * (n : ℝ))| ≤ 1 := by
        rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hmul1 hfr1 (abs_nonneg _) (by positivity))
        (by positivity)).trans_eq (by ring)
    have herr : ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f m -
        (L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', h m‖ ≤ 8 * Real.pi * B₁ ^ 2 * δ₂ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hL'pos.ne' _)
    have htri : ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f m‖ ≤
        ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f m - (L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', h m‖ +
          ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', h m‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        ((L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f m - (L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', h m)
        ((L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', h m)
    have hx₀q : |x₀| * (q : ℝ) ≤ B₁ ^ 2 :=
      (mul_le_mul hx₀_bd hqB hqR0.le (by positivity)).trans_eq (sq B₁).symm
    have hδ_le_s : δ₂ ≤ Real.sqrt δ₂ := (Real.mul_self_sqrt hδ₂0.le).symm.le.trans <|
      (mul_le_mul_of_nonneg_left (by simpa using Real.sqrt_le_sqrt (by linarith : δ₂ ≤ 1))
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    have hpi_bd : 8 * Real.pi * B₁ ^ 2 * δ₂ ≤ 32 * B₁ ^ 2 * Real.sqrt δ₂ :=
      (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_lt_four, h1_sq]) hδ₂0.le).trans
        (mul_le_mul_of_nonneg_left hδ_le_s (by positivity))
    have hmain_bd : 30 * ((q : ℝ) + |(b : ℝ)| + |x₀| * (q : ℝ) + 1) * Real.sqrt δ₂ ≤
        120 * B₁ ^ 2 * Real.sqrt δ₂ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    change ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f m‖ ≤ _
    linarith [mul_nonneg (sq_nonneg B₁) (Real.sqrt_nonneg δ₂)]

/-! ### Section 4: Lemma 4.2 (`delta2equid`), Full Lemma 4.1, and `β² ∈ ℚ` Companion -/

/-- Shared Stage-1 extraction from lack of total equidistribution on $G_2/\Gamma_2$: rules out
$k_4 = 0$ via Diophantine approximation to $\beta$ and returns the quadratic smoothness bound. -/
private lemma exists_quad_g2_obstruction {β μ κ₁ κ₂ C_B : ℝ}
    (hβ : Irrational β) (hμ1 : 1 ≤ μ)
    (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hκ₁0 : 0 < κ₁) (hκ₂0 : 0 < κ₂)
    (hκ : 3 * (quadExp1 : ℝ) * κ₁ + 3 * (quadExp2 : ℝ) * κ₂ < 1) (hCB : 1 ≤ C_B) :
    ∃ X₁ : ℕ, 1 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ (t : ℝ) (b : ℤ) (q : ℕ),
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
      1 ≤ q → (q : ℝ) ≤ C_B * (3 / δ₁) ^ quadExp1 →
      ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2Seq b (q : ℤ) β t) →
      ∃ k₄ : ℤ, k₄ ≠ 0 ∧ |(k₄ : ℝ)| ≤ (2 / δ₂) ^ quadExp2 ∧
        ‖(((-2 * (k₄ : ℝ) * β * t - (k₄ : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ)) : ℝ) :
            AddCircle (1 : ℝ))‖ ≤ (2 / δ₂) ^ quadExp2 / (X : ℝ) ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  obtain ⟨c, hc0, hc⟩ :=
    exists_addCircle_norm_ge_of_irrationalityExponent_le hβ hμ (by linarith : μ < μ + 1)
  have hα : 0 < 1 - ((quadExp1 : ℝ) * (κ₁ / μ) + (quadExp2 : ℝ) * (κ₂ / μ) * (μ + 1)) := by
    convert div_mu_comb_lt_one (p₁ := 1) (q₁ := 0) (p₂ := 1) (q₂ := 1)
      (A := (quadExp1 : ℝ) * κ₁) (B := (quadExp2 : ℝ) * κ₂)
      hμ1 zero_le_one zero_le_one (by positivity) (by positivity) (by nlinarith) using 1; ring
  obtain ⟨X₁, hX₁1, hX₁⟩ := exists_nat_rpow_gt
    (C := (C_B * (3 : ℝ) ^ quadExp1) * ((2 : ℝ) ^ quadExp2) ^ (μ + 1) / c) hα
  refine ⟨X₁, hX₁1, fun X hX t b q ↦ ?_⟩
  intro δ₁ δ₂ hq hqB hnot
  have hX1 : 1 ≤ X := le_trans hX₁1 hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rcases quad_dichotomy_G2 (isCoordPolySeq_g2Seq b (q : ℤ) β t) (Real.rpow_pos_of_pos hXpos _)
      (rpow_neg_div_le_one hX1 hκ₂0.le hμ0) hX1 with htot | hk
  · exact absurd htot hnot
  · rcases hk with ⟨k, hk_ne, hk_bd, hk_sm⟩
    let P : Polynomial ℝ :=
      Polynomial.C ((k 0 : ℝ) * β / (q : ℝ)) * Polynomial.X +
        Polynomial.C (-(k 1 : ℝ) * (β * t + (b : ℝ) * β ^ 2 / (2 * (q : ℝ)))) * Polynomial.X ^ 2
    have hsm_P : AddCircle.smoothnessNorm 2 X
        (fun n : ℤ ↦ ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) ≤ (2 / δ₂) ^ quadExp2 := by
      convert hk_sm using 2; ext n; congr 1; simp [P, Fin.sum_univ_two, g2Seq_def]; ring
    have hbin1 : binomCoeff P 1 =
        (k 0 : ℝ) * β / (q : ℝ) - (k 1 : ℝ) * (β * t + (b : ℝ) * β ^ 2 / (2 * (q : ℝ))) := by
      rw [binomCoeff_def, QuotientGroup.realFwdDiff_succ, QuotientGroup.realFwdDiff_zero,
        QuotientGroup.realFwdDiff_zero]; simp [P]; ring
    have hbin2 : binomCoeff P 2 =
        -2 * (k 1 : ℝ) * β * t - (k 1 : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ) := by
      rw [binomCoeff_def, QuotientGroup.realFwdDiff_succ, QuotientGroup.realFwdDiff_succ,
        QuotientGroup.realFwdDiff_succ, QuotientGroup.realFwdDiff_zero,
        QuotientGroup.realFwdDiff_zero, QuotientGroup.realFwdDiff_zero]; simp [P]; ring
    have hk1_ne : k 1 ≠ 0 := by
      intro hk1
      have hk0_ne : k 0 ≠ 0 := fun hk0 ↦ hk_ne (funext fun r ↦ by fin_cases r <;> assumption)
      have h1 := (smoothnessNorm_poly_le_iff (by positivity)).mp hsm_P 1 (by simp)
      rw [pow_one, hbin1, hk1, Int.cast_zero, zero_mul, sub_zero] at h1
      have hk0β : ‖(((k 0 : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤
          (q : ℝ) * ((2 / δ₂) ^ quadExp2 / (X : ℝ)) :=
        norm_int_mul_le_of_div hq ((le_div_iff₀ hXpos).mpr (by linarith))
      rw [div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ] at hqB
      have hlb := hc (k 0) hk0_ne; rw [add_sub_cancel_right] at hlb
      exact false_of_dioph_linear_bound hμ0 hc0 (by positivity) (by norm_num : (0 : ℝ) < 2) hX1
        hk0_ne (by linarith) (hk_bd 0) hk0β hlb (hX₁ X hX)
    have h2 := (smoothnessNorm_poly_le_iff (by positivity)).mp hsm_P 2 (by simp)
    refine ⟨k 1, hk1_ne, hk_bd 1, ?_⟩
    rw [← hbin2]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- **Lemma 4.2** (`delta2equid`, `main.tex:437-461`): when $\beta$ and $\beta^2$ are irrational
and non-Liouville, lack of total $\delta_2$-equidistribution of $g_2$ in $G_2/\Gamma_2$ forces
$b = 0$ and $|t| \le (2/\delta_2)^{\mathrm{quadExp2}} / (2 |\beta| X^2)$. -/
theorem eq_zero_and_small_t_of_not_totalequidG2 {β μ κ₁ κ₂ C_B : ℝ}
    (hβ : Irrational β) (hβ2 : Irrational (β ^ 2)) (hμ1 : 1 ≤ μ)
    (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hμ2 : TauCeti.irrationalityExponent (β ^ 2) ≤ ENNReal.ofReal μ)
    (hκ₁0 : 0 < κ₁) (hκ₂0 : 0 < κ₂)
    (hκ : 3 * (quadExp1 : ℝ) * κ₁ + 3 * (quadExp2 : ℝ) * κ₂ < 1) (hCB : 1 ≤ C_B) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ (θ t : ℝ) (a b : ℤ) (q : ℕ),
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
      1 ≤ q → (q : ℝ) ≤ C_B * (3 / δ₁) ^ quadExp1 → |(b : ℝ)| ≤ C_B * (3 / δ₁) ^ quadExp1 →
      |t| ≤ C_B * (3 / δ₁) ^ quadExp1 / (X : ℝ) →
      θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t →
      ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2Seq b (q : ℤ) β t) →
      b = 0 ∧ |t| ≤ (2 / δ₂) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2) := by
  have hμ0 : 0 < μ := by linarith
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ.ne_zero
  obtain ⟨X₁, hX₁1, hX₁⟩ := exists_quad_g2_obstruction hβ hμ1 hμ hκ₁0 hκ₂0 hκ hCB
  obtain ⟨c₂, hc₂0, hc₂⟩ :=
    exists_addCircle_norm_ge_of_irrationalityExponent_le hβ2 hμ2 (by linarith : μ < μ + 1)
  set e₁ : ℝ := (quadExp1 : ℝ) * (κ₁ / μ); set e₂ : ℝ := (quadExp2 : ℝ) * (κ₂ / μ)
  have hα_t : 0 < 1 - (e₁ + e₂) := by
    convert div_mu_comb_lt_one (p₁ := 1) (q₁ := 0) (p₂ := 1) (q₂ := 0)
      (A := (quadExp1 : ℝ) * κ₁) (B := (quadExp2 : ℝ) * κ₂)
      hμ1 zero_le_one zero_le_one (by positivity) (by positivity) (by nlinarith) using 1
    dsimp only [e₁, e₂]; ring
  set A_t : ℝ := 2 * |β| * C_B * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2
  obtain ⟨X₂, hX₂1, hX₂⟩ := exists_nat_rpow_gt (C := 2 * A_t) hα_t
  set α_b : ℝ := 1 - ((2 + μ) * e₁ + (1 + μ) * e₂)
  have hα_b : 0 < α_b := by
    convert div_mu_comb_lt_one (p₁ := 2) (q₁ := 1) (p₂ := 1) (q₂ := 1)
      (A := (quadExp1 : ℝ) * κ₁) (B := (quadExp2 : ℝ) * κ₂)
      hμ1 (by norm_num) zero_le_one (by positivity) (by positivity) (by nlinarith) using 1
    dsimp only [α_b, e₁, e₂]; ring
  set C_b : ℝ := ((1 + 2 * |β|) * C_B ^ 2 * (3 : ℝ) ^ (2 * quadExp1) * (2 : ℝ) ^ quadExp2) *
      (C_B * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2) ^ μ / c₂
  obtain ⟨X₃, hX₃1, hX₃⟩ := exists_nat_rpow_gt (C := C_b) hα_b
  refine ⟨max X₁ (max X₂ X₃), by omega, fun X hX θ t a b q ↦ ?_⟩
  intro δ₁ δ₂ hq hqB hbB htB _ hnot
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  obtain ⟨k₄, hk₄_ne, hk₄_bd, hnorm2⟩ := hX₁ X (by omega) t b q hq hqB hnot
  have h3δ := div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ; have h2δ := div_rpow_neg_div 2 hX1 quadExp2 κ₂ μ
  have h2k4βt : |2 * (k₄ : ℝ) * β * t| ≤
      2 * |β| * C_B * (3 / δ₁) ^ quadExp1 * (2 / δ₂) ^ quadExp2 / (X : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₄_bd two_pos.le)
      (abs_nonneg _)) htB (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hkb_ne : k₄ * b ≠ 0 := mul_ne_zero hk₄_ne hb_ne
    have htri : ‖((((k₄ : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ ≤
        (2 / δ₂) ^ quadExp2 / (X : ℝ) ^ 2 + |2 * (k₄ : ℝ) * β * t| := by
      rw [show (k₄ : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ) =
        -(-2 * (k₄ : ℝ) * β * t - (k₄ : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ)) -
          2 * (k₄ : ℝ) * β * t by ring]
      refine (norm_addCircle_sub_le _ _).trans ?_
      rw [QuotientAddGroup.mk_neg, norm_neg]; exact add_le_add hnorm2 (norm_addCircle_le_abs _)
    have hkb_norm : ‖((((k₄ * b : ℤ) : ℝ) * β ^ 2 : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (q : ℝ) * ((2 / δ₂) ^ quadExp2 / (X : ℝ) ^ 2 + |2 * (k₄ : ℝ) * β * t|) :=
      norm_int_mul_le_of_div hq (by simpa only [Int.cast_mul] using htri)
    have h3δ1 := one_le_three_div_pow hX1 hκ₁0.le hμ0 quadExp1
    have hterm_comb : (q : ℝ) * ((2 / δ₂) ^ quadExp2 / (X : ℝ) ^ 2 + |2 * (k₄ : ℝ) * β * t|) ≤
        (1 + 2 * |β|) * C_B ^ 2 * ((3 / δ₁) ^ quadExp1) ^ 2 * (2 / δ₂) ^ quadExp2 / (X : ℝ) := by
      have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
      have h1X2 : (2 / δ₂) ^ quadExp2 / (X : ℝ) ^ 2 ≤
          C_B * (3 / δ₁) ^ quadExp1 * (2 / δ₂) ^ quadExp2 / (X : ℝ) :=
        ((div_le_div_of_nonneg_left (by positivity : 0 ≤ (2 / δ₂) ^ quadExp2) hXpos
          (by nlinarith : (X : ℝ) ≤ (X : ℝ) ^ 2)).trans
          (le_mul_of_one_le_left (by positivity)
            (by nlinarith : (1 : ℝ) ≤ C_B * (3 / δ₁) ^ quadExp1))).trans_eq (by ring)
      exact (mul_le_mul hqB (add_le_add h1X2 h2k4βt) (by positivity)
        (by positivity)).trans_eq (by ring)
    have hkb_abs : |((k₄ * b : ℤ) : ℝ)| ≤ C_B * (3 / δ₁) ^ quadExp1 * (2 / δ₂) ^ quadExp2 := by
      rw [Int.cast_mul, abs_mul]
      exact (mul_le_mul hk₄_bd hbB (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hlb := hc₂ (k₄ * b) hkb_ne; rw [add_sub_cancel_right] at hlb
    have hc₂_le : c₂ ≤
        ((1 + 2 * |β|) * C_B ^ 2 * ((3 / δ₁) ^ quadExp1) ^ 2 * (2 / δ₂) ^ quadExp2 / (X : ℝ)) *
          (C_B * (3 / δ₁) ^ quadExp1 * (2 / δ₂) ^ quadExp2) ^ μ :=
      ((div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hkb_ne)) μ)).mp
        hlb).trans <| mul_le_mul (hkb_norm.trans hterm_comb)
          (Real.rpow_le_rpow (abs_nonneg _) hkb_abs hμ0.le) (by positivity) (by positivity)
    have hrhs :
        ((1 + 2 * |β|) * C_B ^ 2 * ((3 / δ₁) ^ quadExp1) ^ 2 * (2 / δ₂) ^ quadExp2 / (X : ℝ)) *
          (C_B * (3 / δ₁) ^ quadExp1 * (2 / δ₂) ^ quadExp2) ^ μ =
        ((1 + 2 * |β|) * C_B ^ 2 * (3 : ℝ) ^ (2 * quadExp1) * (2 : ℝ) ^ quadExp2) *
          (C_B * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2) ^ μ * (X : ℝ) ^ (-α_b) := by
      have hpowμ : (C_B * ((3 : ℝ) ^ quadExp1 * (X : ℝ) ^ e₁) *
            ((2 : ℝ) ^ quadExp2 * (X : ℝ) ^ e₂)) ^ μ =
          (C_B * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2) ^ μ * (X : ℝ) ^ ((e₁ + e₂) * μ) := by
        rw [show C_B * ((3 : ℝ) ^ quadExp1 * (X : ℝ) ^ e₁) * ((2 : ℝ) ^ quadExp2 * (X : ℝ) ^ e₂) =
            (C_B * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2) * (X : ℝ) ^ (e₁ + e₂) by
          rw [Real.rpow_add hXpos]; ring, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hXpos.le]
      dsimp only [δ₁, δ₂]; rw [h3δ, h2δ, rpow_sq_mul hXpos, hpowμ, div_eq_mul_inv,
        ← Real.rpow_neg_one]
      have hXcomb : (X : ℝ) ^ (2 * e₁) * (X : ℝ) ^ e₂ * (X : ℝ) ^ ((e₁ + e₂) * μ) *
          (X : ℝ) ^ (-1 : ℝ) = (X : ℝ) ^ (-α_b) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        congr 1; dsimp only [α_b, e₁, e₂]; ring
      rw [← hXcomb]; ring
    rw [hrhs] at hc₂_le
    have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hX₃ X (by omega))
    dsimp only [C_b] at hlt; rw [div_mul_eq_mul_div, div_lt_one hc₂0] at hlt; linarith
  refine ⟨hb0, ?_⟩
  rw [hb0, Int.cast_zero, mul_zero, zero_mul, zero_div, sub_zero] at hnorm2
  have hhalf : |-2 * 1 * (k₄ : ℝ) * β * t| ≤ 1 / 2 := by
    rw [mul_one, show -2 * (k₄ : ℝ) * β * t = -(2 * (k₄ : ℝ) * β * t) by ring, abs_neg]
    refine h2k4βt.trans ((le_of_eq ?_).trans (prod_rpow_le_half hX1 (hX₂ X (by omega))))
    dsimp only [δ₁, δ₂, A_t, e₁, e₂]; rw [h3δ, h2δ]; ring
  exact abs_t_le_of_scaled_circle_bound zero_lt_one hβ_pos hX1 hk₄_ne
    (by simpa only [mul_one, one_mul] using hnorm2) hhalf

/-- **Lemma 4.1** (`totalequidg2`, `main.tex:332-433`): total $\delta_2$-equidistribution of $g_2$
in $G_2/\Gamma_2$ implies $O(\delta_1^{-O(1)} \delta_2^{1/2})$ cancellation without requiring
$b q$ to be even (doubling $(a, b, q)$ when $b q$ is odd via Lemma 4.2). -/
theorem expSum_quad_le_of_totalequidG2 {β μ κ₁ κ₂ : ℝ}
    (hβ : Irrational β) (hβ2 : Irrational (β ^ 2)) (hμ1 : 1 ≤ μ)
    (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hμ2 : TauCeti.irrationalityExponent (β ^ 2) ≤ ENNReal.ofReal μ)
    (hκ₁0 : 0 < κ₁) (hκ₂0 : 0 < κ₂) (hκ12 : (4 * (quadExp1 : ℝ) + 4) * κ₁ < κ₂)
    (hκ : 3 * (quadExp1 : ℝ) * κ₁ + 3 * (quadExp2 : ℝ) * κ₂ < 1) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ (θ t : ℝ) (a b : ℤ) (q : ℕ),
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
      1 ≤ q → (q : ℝ) ≤ (3 / δ₁) ^ quadExp1 → |(b : ℝ)| ≤ (3 / δ₁) ^ quadExp1 →
      |t| ≤ (3 / δ₁) ^ quadExp1 / (X : ℝ) → θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t →
      QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2Seq b (q : ℤ) β t) →
      ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))‖ ≤
        800 * ((3 / δ₁) ^ quadExp1) ^ 2 * Real.sqrt δ₂ := by
  have hμ0 : 0 < μ := by linarith
  obtain ⟨X₁, hX₁1, hX₁⟩ := eq_zero_and_small_t_of_not_totalequidG2
    hβ hβ2 hμ1 hμ hμ2 hκ₁0 hκ₂0 hκ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨X₂, hX₂1, hX₂⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₂ / μ)
  obtain ⟨X₃, hX₃1, hX₃⟩ := exists_nat_rpow_gt (C := 2 * (2 * (3 : ℝ) ^ quadExp1))
    (div_pos (by nlinarith) hμ0 : 0 < (κ₂ - (quadExp1 : ℝ) * κ₁) / μ)
  have hE1_pos : 0 < 1 - ((quadExp1 : ℝ) * (κ₁ / μ) + 0) := by
    convert div_mu_comb_lt_one (p₁ := 1) (q₁ := 0) (p₂ := 0) (q₂ := 0)
      (A := (quadExp1 : ℝ) * κ₁) (B := 0) hμ1 zero_le_one le_rfl (by positivity) le_rfl
      (by nlinarith) using 1; ring
  obtain ⟨X₄, hX₄1, hX₄⟩ := exists_nat_rpow_gt (C := 2 * (2 * (3 : ℝ) ^ quadExp1)) hE1_pos
  refine ⟨max X₁ (max X₂ (max X₃ X₄)), by omega, fun X hX θ t a b q ↦ ?_⟩
  intro δ₁ δ₂ hq hqB hbB htB hθ hEq
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hδ₂0 : 0 < δ₂ := Real.rpow_pos_of_pos hXpos _
  have hδ₂10 : δ₂ < 1 / 10 := by
    dsimp only [δ₂]
    rw [neg_div, Real.rpow_neg hXpos.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hXpos _) (by norm_num)]
    simpa using hX₂ X (by omega)
  have h3δ := div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ
  have h3δ_ge1 := one_le_three_div_pow hX1 hκ₁0.le hμ0 quadExp1
  have h2qL : ((2 * q : ℕ) : ℝ) * ((Nat.ceil (δ₂ * (X : ℝ)) : ℕ) : ℝ) ≤ (X : ℝ) := by
    have hp1 : 2 * (3 / δ₁) ^ quadExp1 * δ₂ ≤ 1 / 2 := by
      have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hX₃ X (by omega))
      have hXcomb : (X : ℝ) ^ ((quadExp1 : ℝ) * (κ₁ / μ)) * (X : ℝ) ^ (-κ₂ / μ) =
          (X : ℝ) ^ (-((κ₂ - (quadExp1 : ℝ) * κ₁) / μ)) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      have heq : 2 * (3 / δ₁) ^ quadExp1 * δ₂ =
          (2 * (3 : ℝ) ^ quadExp1) * (X : ℝ) ^ (-((κ₂ - (quadExp1 : ℝ) * κ₁) / μ)) := by
        dsimp only [δ₁, δ₂]; rw [h3δ, ← hXcomb]; ring
      linarith
    have hp2 : 2 * (3 / δ₁) ^ quadExp1 ≤ (X : ℝ) / 2 := by
      have hdiv : (2 * (3 / δ₁) ^ quadExp1) / (X : ℝ) ≤ 1 / 2 := by
        refine (le_of_eq ?_).trans (prod_rpow_le_half hX1 (hX₄ X (by omega)))
        dsimp only [δ₁]; rw [h3δ, Real.rpow_zero, mul_one]; ring
      linarith [(div_le_iff₀ hXpos).mp hdiv]
    calc ((2 * q : ℕ) : ℝ) * ((Nat.ceil (δ₂ * (X : ℝ)) : ℕ) : ℝ)
      _ ≤ (2 * (3 / δ₁) ^ quadExp1) * (δ₂ * (X : ℝ) + 1) := by
          push_cast; exact mul_le_mul (by linarith)
            (Nat.ceil_lt_add_one (by positivity)).le (by positivity) (by positivity)
      _ = (2 * (3 / δ₁) ^ quadExp1 * δ₂) * (X : ℝ) + 2 * (3 / δ₁) ^ quadExp1 := by ring
      _ ≤ (1 / 2) * (X : ℝ) + (X : ℝ) / 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hp1 hXpos.le) hp2
      _ = (X : ℝ) := by ring
  by_cases heven : Even (b * (q : ℤ))
  · exact (expSum_quad_le_of_totalequidG2_even hq heven hθ hδ₂0 hδ₂10 hX1
      ((mul_le_mul_of_nonneg_right (by push_cast; linarith : (q : ℝ) ≤ ((2 * q : ℕ) : ℝ))
        (by positivity)).trans h2qL) h3δ_ge1 hqB hbB htB hEq).trans
      (by nlinarith [Real.sqrt_nonneg δ₂, sq_nonneg ((3 / δ₁) ^ quadExp1)])
  · have hb_ne : b ≠ 0 := fun hb0 ↦ heven (by simp [hb0])
    have hθ2 : θ = (((2 * a : ℤ) : ℝ) + ((2 * b : ℤ) : ℝ) * β) / ((2 * q : ℕ) : ℝ) + t := by
      rw [hθ]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]
    have htB2 : |t| ≤ 2 * (3 / δ₁) ^ quadExp1 / (X : ℝ) :=
      htB.trans (div_le_div_of_nonneg_right (by linarith) hXpos.le)
    have hEq2 : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2Seq (2 * b) ((2 * q : ℕ) : ℤ) β t) := by
      by_contra hnot2
      have hres := hX₁ X (by omega) θ t (2 * a) (2 * b) (2 * q) (by omega)
        (by push_cast; linarith)
        (by push_cast; rw [abs_mul, abs_of_pos two_pos]; linarith) htB2 hθ2 hnot2
      omega
    exact (expSum_quad_le_of_totalequidG2_even (q := 2 * q) (a := 2 * a) (b := 2 * b)
      (B₁ := 2 * (3 / δ₁) ^ quadExp1) (by omega) ⟨b * ((2 * q : ℕ) : ℤ), by ring⟩ hθ2
      hδ₂0 hδ₂10 hX1 h2qL (by linarith) (by push_cast; linarith)
      (by push_cast; rw [abs_mul, abs_of_pos two_pos]; linarith) htB2 hEq2).trans_eq (by ring)

/-- $\beta^2 \in \mathbb{Q}$ companion of **Lemma 4.2** (`main.tex:625`): when $\beta$ is
irrational with $\beta^2 = c/d \in \mathbb{Q}$, lack of total $\delta_2$-equidistribution of $g_2$
still forces $|t| \le (2/\delta_2)^{\mathrm{quadExp2}} / (2 |\beta| X^2)$ (without forcing
$b = 0$). -/
theorem small_t_of_not_totalequidG2_sq_rat {β μ κ₁ κ₂ C_B : ℝ} {c d : ℕ}
    (_hc : 1 ≤ c) (hd : 1 ≤ d) (hβ : Irrational β) (hβ2 : β ^ 2 = (c : ℝ) / (d : ℝ))
    (hμ1 : 1 ≤ μ) (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hκ₁0 : 0 < κ₁) (hκ₂0 : 0 < κ₂)
    (hκ : 3 * (quadExp1 : ℝ) * κ₁ + 3 * (quadExp2 : ℝ) * κ₂ < 1) (hCB : 1 ≤ C_B) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ (θ t : ℝ) (a b : ℤ) (q : ℕ),
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
      1 ≤ q → (q : ℝ) ≤ C_B * (3 / δ₁) ^ quadExp1 → |(b : ℝ)| ≤ C_B * (3 / δ₁) ^ quadExp1 →
      |t| ≤ C_B * (3 / δ₁) ^ quadExp1 / (X : ℝ) → θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t →
      ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2Seq b (q : ℤ) β t) →
      |t| ≤ (2 / δ₂) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ.ne_zero
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨X₁, hX₁1, hX₁⟩ := exists_quad_g2_obstruction hβ hμ1 hμ hκ₁0 hκ₂0 hκ hCB
  set e₁ : ℝ := (quadExp1 : ℝ) * (κ₁ / μ); set e₂ : ℝ := (quadExp2 : ℝ) * (κ₂ / μ)
  have hα : 0 < 1 - (2 * e₁ + e₂) := by
    convert div_mu_comb_lt_one (p₁ := 2) (q₁ := 0) (p₂ := 1) (q₂ := 0)
      (A := (quadExp1 : ℝ) * κ₁) (B := (quadExp2 : ℝ) * κ₂)
      hμ1 (by norm_num) zero_le_one (by positivity) (by positivity) (by nlinarith) using 1
    dsimp only [e₁, e₂]; ring
  set A_t : ℝ := 2 * (d : ℝ) * |β| * C_B ^ 2 * (3 : ℝ) ^ (2 * quadExp1) * (2 : ℝ) ^ quadExp2
  obtain ⟨X₂, hX₂1, hX₂⟩ := exists_nat_rpow_gt (C := 2 * A_t) hα
  refine ⟨max X₁ X₂, by omega, fun X hX θ t a b q ↦ ?_⟩
  intro δ₁ δ₂ hq hqB _ htB _ hnot
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  obtain ⟨k₄, hk₄_ne, hk₄_bd, hnorm2⟩ := hX₁ X (by omega) t b q hq hqB hnot
  have hnorm_scaled :
      ‖(((-2 * ((d : ℝ) * (q : ℝ)) * (k₄ : ℝ) * β * t : ℝ)) : AddCircle (1 : ℝ))‖ ≤
        ((d : ℝ) * (q : ℝ)) * ((2 / δ₂) ^ quadExp2 / (X : ℝ) ^ 2) := by
    rw [show (((-2 * ((d : ℝ) * (q : ℝ)) * (k₄ : ℝ) * β * t : ℝ)) : AddCircle (1 : ℝ)) =
        ((((d * q : ℤ) : ℝ) *
          (-2 * (k₄ : ℝ) * β * t - (k₄ : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ)) : ℝ) :
            AddCircle (1 : ℝ)) by
      rw [show ((d * q : ℤ) : ℝ) * (-2 * (k₄ : ℝ) * β * t - (k₄ : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ)) =
          -2 * ((d : ℝ) * (q : ℝ)) * (k₄ : ℝ) * β * t + ((-(k₄ * b * (c : ℤ)) : ℤ) : ℝ) by
        rw [hβ2]; push_cast; field_simp [hd_pos.ne', hqpos.ne']; ring, QuotientAddGroup.mk_add,
        show (((-(k₄ * b * (c : ℤ)) : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 by
          rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
          exact ⟨-(k₄ * b * (c : ℤ)), by simp⟩, add_zero]]
    have h1 := norm_addCircle_int_mul_le ((d : ℤ) * (q : ℤ))
      (-2 * (k₄ : ℝ) * β * t - (k₄ : ℝ) * (b : ℝ) * β ^ 2 / (q : ℝ))
    rw [show |(((d : ℤ) * (q : ℤ) : ℤ) : ℝ)| = (d : ℝ) * (q : ℝ) by
      push_cast; exact abs_of_pos (mul_pos hd_pos hqpos)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm2 (by positivity))
  have hhalf : |-2 * ((d : ℝ) * (q : ℝ)) * (k₄ : ℝ) * β * t| ≤ 1 / 2 := by
    have hbd : |-2 * ((d : ℝ) * (q : ℝ)) * (k₄ : ℝ) * β * t| ≤
        2 * (d : ℝ) * |β| * C_B ^ 2 * ((3 / δ₁) ^ quadExp1) ^ 2 *
          (2 / δ₂) ^ quadExp2 / (X : ℝ) := by
      rw [show |-2 * ((d : ℝ) * (q : ℝ)) * (k₄ : ℝ) * β * t| =
          2 * (d : ℝ) * (q : ℝ) * |(k₄ : ℝ)| * |β| * |t| by
        simp only [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hd_pos,
          abs_of_pos hqpos]; ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hqB (by positivity)) hk₄_bd
          (abs_nonneg _) (by positivity)) (abs_nonneg _)) htB (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    refine hbd.trans ((le_of_eq ?_).trans (prod_rpow_le_half hX1 (hX₂ X (by omega))))
    dsimp only [δ₁, δ₂, A_t, e₁, e₂]
    rw [div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ, div_rpow_neg_div 2 hX1 quadExp2 κ₂ μ,
      rpow_sq_mul hXpos]; ring
  exact abs_t_le_of_scaled_circle_bound (mul_pos hd_pos hqpos) hβ_pos hX1 hk₄_ne hnorm_scaled hhalf

/-! ### Section 5: Lemma 5.1 (`equidg3`) -/

/-- **Lemma 5.1** (`equidg3`, `main.tex:504-517`): for sufficiently large $X$, every sequence
$g_3(n) = \beta n / q$ with $1 \le q \le C_B (3/\delta_1)^{\mathrm{quadExp1}}$ is totally
$\delta_3$-equidistributed in $G_3/\Gamma_3$. -/
theorem totalequidG3_of_small_q {β μ κ₁ κ₃ C_B : ℝ}
    (hβ : Irrational β) (hμ1 : 1 ≤ μ)
    (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hκ₁0 : 0 < κ₁) (hκ₃0 : 0 < κ₃)
    (hκ : (quadExp1 : ℝ) * κ₁ + 2 * (quadExp3 : ℝ) * κ₃ < 1) (hCB : 1 ≤ C_B) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ q : ℕ,
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
      1 ≤ q → (q : ℝ) ≤ C_B * (3 / δ₁) ^ quadExp1 →
      QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 1) δ₃ X (g3Seq (q : ℤ) β) := by
  have hμ0 : 0 < μ := by linarith
  obtain ⟨c, hc0, hc⟩ :=
    exists_addCircle_norm_ge_of_irrationalityExponent_le hβ hμ (by linarith : μ < μ + 1)
  have hα : 0 < 1 - ((quadExp1 : ℝ) * (κ₁ / μ) + (quadExp3 : ℝ) * (κ₃ / μ) * (μ + 1)) := by
    convert div_mu_comb_lt_one (p₁ := 1) (q₁ := 0) (p₂ := 1) (q₂ := 1)
      (A := (quadExp1 : ℝ) * κ₁) (B := (quadExp3 : ℝ) * κ₃)
      hμ1 zero_le_one zero_le_one (by positivity) (by positivity) (by linarith) using 1; ring
  obtain ⟨X₀, hX₀1, hX₀⟩ := exists_nat_rpow_gt
    (C := (C_B * (3 : ℝ) ^ quadExp1) * ((2 : ℝ) ^ quadExp3) ^ (μ + 1) / c) hα
  refine ⟨X₀, hX₀1, fun X hX q ↦ ?_⟩; intro δ₁ δ₃ hq hqB
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rcases quad_dichotomy_G3 (isCoordPolySeq_g3Seq (q : ℤ) β) (Real.rpow_pos_of_pos hXpos _)
      (rpow_neg_div_le_one hX1 hκ₃0.le hμ0) hX1 with htot | ⟨k, hk_ne, hk_bd, hk_sm⟩
  · exact htot
  · exfalso
    have hk0_ne : k 0 ≠ 0 := fun hk0 ↦ hk_ne (funext fun r ↦ by fin_cases r; exact hk0)
    have hk0β : ‖(((k 0 : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (q : ℝ) * ((2 / δ₃) ^ quadExp3 / (X : ℝ)) :=
      norm_int_mul_le_of_div hq <| linear_sm_norm_le (d := 1) le_rfl hX1 (by positivity) (by
        convert hk_sm using 2; ext n; congr 1; simp [g3Seq_def]; ring)
    rw [div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ] at hqB
    have hlb := hc (k 0) hk0_ne; rw [add_sub_cancel_right] at hlb
    exact false_of_dioph_linear_bound hμ0 hc0 (by positivity) (by norm_num : (0 : ℝ) < 2) hX1
      hk0_ne (by linarith) (hk_bd 0) hk0β hlb (hX₀ X hX)

end Papers.arxiv_2608_30078
