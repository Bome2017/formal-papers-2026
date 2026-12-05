module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.TableTwoEnumeration

import Papers.arxiv_2610_09672.AllInflexionClassification

/-!
# Complete Curve-Type Classification Over `GL(3, F)`, the `q = 4` Dichotomy, and Witnesses

Complete classification of curve types `(N_q(C_A), I_q(C_A))` across all `A ∈ GL(3, F)` over a
finite field `F` of square cardinality `q`:

1. **Exhaustiveness**: every Hermitian-relative curve `C_A` has `curveType A ∈ eightCurveTypes F`,
   and the eight candidate pairs in `eightCurveTypes F` are pairwise distinct (`ncard = 8`) for
   every square prime power `q ≥ 4`.
2. **Sharp `q > 4` vs `q = 4` dichotomy (Final Theorem)**:
   * When `q > 4` (equivalently `3 ≤ sqrtCard F`), all eight types in `eightCurveTypes F` are
     realized (`Set.range (curveType (F := F)) = eightCurveTypes F` and `ncard = 8`).
   * When `q = 4` (`sqrtCard F = 2`), no `A ∈ GL(3, F)` has type `(q + 1, 2) = (5, 2)`, and the
     realized curve types form the exact seven-element set
     `{(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)}`, matching Section 1
     (`\eqref{eq:types}`).
3. **Concrete intended-domain witnesses**: `GaloisField 2 2` (`q = 4`, counterexample to literal
   eight-type existence at `q = 4`), `GaloisField 3 2` (`q = 9`, `√q ≡ 0 mod 3`),
   `GaloisField 2 4` (`q = 16`, `√q ≡ 1 mod 3`), and `GaloisField 5 2` (`q = 25`, `√q ≡ 2 mod 3`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2610.09672».eightCurveTypes`,
  `Papers.«arxiv-2610.09672».ncard_eightCurveTypes`,
  `Papers.«arxiv-2610.09672».curveType_mem_eightCurveTypes`
* `Papers.«arxiv-2610.09672».exists_curveType_eq_of_mem_eightCurveTypes`,
  `Papers.«arxiv-2610.09672».range_curveType_eq_eightCurveTypes`,
  `Papers.«arxiv-2610.09672».range_curveType_eq_eightCurveTypes_of_four_lt_card`
* `Papers.«arxiv-2610.09672».not_exists_curveType_eq_card_add_one_two_of_card_eq_four`,
  `Papers.«arxiv-2610.09672».range_curveType_of_card_eq_four`,
  `Papers.«arxiv-2610.09672».ncard_range_curveType_eq_eight_iff`
* `Papers.«arxiv-2610.09672».galoisField_two_two_seven_curveTypes`,
  `Papers.«arxiv-2610.09672».not_forall_range_curveType_eq_eightCurveTypes`,
  `Papers.«arxiv-2610.09672».galoisField_three_two_witness`,
  `Papers.«arxiv-2610.09672».galoisField_two_four_witness`,
  `Papers.«arxiv-2610.09672».galoisField_five_two_witness`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`):
  * Equation `\eqref{eq:types}` (line 95): seven realized curve types over `𝔽_4`
    (`range_curveType_of_card_eq_four`, `galoisField_two_two_seven_curveTypes`).
  * Final Theorem (lines 1321--1325): complete exhaustiveness and `q > 4` vs `q = 4` realization
    classification (`curveType_mem_eightCurveTypes`, `range_curveType_eq_eightCurveTypes`,
    `ncard_range_curveType_eq_eight_iff`, `not_forall_range_curveType_eq_eightCurveTypes`).

## Formalization Notes

* The Final Theorem (`Hom-Kim-arXiv.tex`, lines 1321--1325 of `arXiv:2610.09672v1`) states that
  curves of all eight types exist for every `q`. For `q = 4`, `(q + 1, 2) = (5, 2)` is absent
  (`not_exists_curveType_eq_card_add_one_two_of_card_eq_four`,
  `galoisField_two_two_seven_curveTypes`, and `not_forall_range_curveType_eq_eightCurveTypes`);
  exact eight-type existence holds if and only if `q > 4` (`ncard_range_curveType_eq_eight_iff`).
-/

public section

open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

/-! ### 1. Eight Candidate Curve Types and Universal Exhaustiveness Over `GL(3, F)` -/

section Exhaustiveness

/-- The eight candidate curve types `(N_q(C), I_q(C))` of Hermitian-relative curves over a finite
field `F` of square cardinality `q`: `(√q³ + 1, √q³ + 1)`, `(√q + 1, √q + 1)`, `(1, 1)`,
`(q - √q + 1, 0)`, `(q + 1, 1)`, `(q + 1, 2)`, `(q + √q + 1, 1)`, and `(q + 2√q + 1, 0)`. -/
def eightCurveTypes (F : Type*) [Fintype F] : Set (ℕ × ℕ) :=
  {(sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1),
   (sqrtCard F + 1, sqrtCard F + 1),
   (1, 1),
   (Fintype.card F - sqrtCard F + 1, 0),
   (Fintype.card F + 1, 1),
   (Fintype.card F + 1, 2),
   (Fintype.card F + sqrtCard F + 1, 1),
   (Fintype.card F + 2 * sqrtCard F + 1, 0)}

/-- Definitional unfolding of `eightCurveTypes`. -/
theorem eightCurveTypes_def (F : Type*) [Fintype F] :
    eightCurveTypes F =
      {(sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1),
       (sqrtCard F + 1, sqrtCard F + 1),
       (1, 1),
       (Fintype.card F - sqrtCard F + 1, 0),
       (Fintype.card F + 1, 1),
       (Fintype.card F + 1, 2),
       (Fintype.card F + sqrtCard F + 1, 1),
       (Fintype.card F + 2 * sqrtCard F + 1, 0)} := by rfl

/-- Membership characterization for `eightCurveTypes F`. -/
@[simp, grind =]
theorem mem_eightCurveTypes_iff {F : Type*} [Fintype F] {t : ℕ × ℕ} :
    t ∈ eightCurveTypes F ↔
      t = (sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1) ∨
      t = (sqrtCard F + 1, sqrtCard F + 1) ∨
      t = (1, 1) ∨
      t = (Fintype.card F - sqrtCard F + 1, 0) ∨
      t = (Fintype.card F + 1, 1) ∨
      t = (Fintype.card F + 1, 2) ∨
      t = (Fintype.card F + sqrtCard F + 1, 1) ∨
      t = (Fintype.card F + 2 * sqrtCard F + 1, 0) := by rfl

variable {F : Type*} [Field F] [Fintype F]

omit [Field F] in
/-- Arithmetic identity `q * √q + 1 = √q ^ 3 + 1` for finite fields of square cardinality `q`. -/
theorem card_mul_sqrtCard_add_one_eq (hq : IsSquare (Fintype.card F)) :
    Fintype.card F * sqrtCard F + 1 = sqrtCard F ^ 3 + 1 := by
  rw [← sqrtCard_sq hq]; ring

/-- The eight candidate curve types in `eightCurveTypes F` are pairwise distinct for every finite
field `F` of square cardinality `q`, so `(eightCurveTypes F).ncard = 8`. -/
theorem ncard_eightCurveTypes (hq : IsSquare (Fintype.card F)) :
    (eightCurveTypes F).ncard = 8 := by
  have h2 := two_le_sqrtCard hq
  have h4 := four_le_card hq
  have hsq := sqrtCard_sq hq
  have hlt : sqrtCard F + 1 < sqrtCard F ^ 3 + 1 := by
    rw [pow_succ, pow_two]; nlinarith
  have hle : sqrtCard F ≤ Fintype.card F := by nlinarith
  have hm1 : (sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1) ∉
      ({(sqrtCard F + 1, sqrtCard F + 1), (1, 1), (Fintype.card F - sqrtCard F + 1, 0),
        (Fintype.card F + 1, 1), (Fintype.card F + 1, 2),
        (Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  have hm2 : (sqrtCard F + 1, sqrtCard F + 1) ∉
      ({(1, 1), (Fintype.card F - sqrtCard F + 1, 0), (Fintype.card F + 1, 1),
        (Fintype.card F + 1, 2), (Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  have hm3 : (1, 1) ∉
      ({(Fintype.card F - sqrtCard F + 1, 0), (Fintype.card F + 1, 1),
        (Fintype.card F + 1, 2), (Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  have hm4 : (Fintype.card F - sqrtCard F + 1, 0) ∉
      ({(Fintype.card F + 1, 1), (Fintype.card F + 1, 2),
        (Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  have hm5 : (Fintype.card F + 1, 1) ∉
      ({(Fintype.card F + 1, 2), (Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  have hm6 : (Fintype.card F + 1, 2) ∉
      ({(Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  have hm7 : (Fintype.card F + sqrtCard F + 1, 1) ≠
      (Fintype.card F + 2 * sqrtCard F + 1, 0) := by
    simp only [ne_eq, Prod.mk.injEq]; omega
  rw [eightCurveTypes_def, Set.ncard_insert_of_notMem hm1, Set.ncard_insert_of_notMem hm2,
    Set.ncard_insert_of_notMem hm3, Set.ncard_insert_of_notMem hm4,
    Set.ncard_insert_of_notMem hm5, Set.ncard_insert_of_notMem hm6, Set.ncard_pair hm7]

/-- **Exhaustiveness across `GL(3, F)`**: over every finite field `F` of square cardinality `q`,
the curve type `(N_q(C_A), I_q(C_A))` of every `A ∈ GL(3, F)` belongs to `eightCurveTypes F`. -/
theorem curveType_mem_eightCurveTypes (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    curveType A ∈ eightCurveTypes F := by
  by_cases hall : ∀ P ∈ curveRatPoints A, IsRatInflexion A P
  · have hsame := (ratPointCount_eq_ratInflexionCount_iff_forall_isRatInflexion A).mpr hall
    have hmem := curveType_mem_of_ratPointCount_eq_ratInflexionCount hq hsame
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> simp [h]
  · push Not at hall
    obtain ⟨a, b, ha, hEq⟩ :=
      (exists_not_isRatInflexion_iff_areProjectivelyEquivalentCurve_cabMatrix hq A).mp hall
    by_cases hb : b = 0
    · subst hb
      rw [hEq.curveType_eq hq, ← ca0Matrix_def]
      classical
      obtain ⟨hc0, hc1, hc2⟩ := curveType_ca0Matrix hq ha
      rcases (by omega : sqrtCard F % 3 = 0 ∨ sqrtCard F % 3 = 1 ∨ sqrtCard F % 3 = 2) with
        hm0 | hm1 | hm2
      · rw [hc0 hm0]; simp
      · rw [hc1 hm1]; simp
      · rw [hc2 hm2]; split_ifs <;> simp
    · have hEqc := hEq.trans (areProjectivelyEquivalentCurve_cabMatrix_ccMatrix hq ha hb)
      rw [hEqc.curveType_eq hq]
      have hm := curveType_ccMatrix_mem hq
        (mul_ne_zero hb (pow_ne_zero (sqrtCard F - 1) (div_ne_zero ha hb)))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h | h | h | h <;> rw [h] <;> simp

/-- Range containment `Set.range (curveType (F := F)) ⊆ eightCurveTypes F` for every square
prime power `q`. -/
theorem range_curveType_subset_eightCurveTypes (hq : IsSquare (Fintype.card F)) :
    Set.range (curveType (F := F)) ⊆ eightCurveTypes F := by
  rintro _ ⟨A, rfl⟩
  exact curveType_mem_eightCurveTypes hq A

end Exhaustiveness

/-! ### 2. Realization of All Eight Types for `q > 4` (`3 ≤ √q`) -/

section LargeFieldRealization

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F` of square cardinality `q`, `4 < q` holds if and only if
`3 ≤ sqrtCard F`. -/
theorem four_lt_card_iff_three_le_sqrtCard (hq : IsSquare (Fintype.card F)) :
    4 < Fintype.card F ↔ 3 ≤ sqrtCard F := by
  have h2 := two_le_sqrtCard hq
  rw [← sqrtCard_sq hq]
  constructor <;> intro h
  · by_contra! hlt
    have hle : sqrtCard F = 2 := by omega
    rw [hle] at h; norm_num at h
  · nlinarith

/-- Over every finite field `F` of square cardinality `q`, there exists `A ∈ GL(3, F)` of type
`(q + 1, 1)`. -/
theorem exists_curveType_eq_card_add_one_one (hq : IsSquare (Fintype.card F)) :
    ∃ A : GeneralLinearGroup (Fin 3) F, curveType A = (Fintype.card F + 1, 1) := by
  by_cases hm : sqrtCard F % 3 = 0
  · classical
    exact ⟨ca0Matrix one_ne_zero, (curveType_ca0Matrix hq one_ne_zero).1 hm⟩
  · obtain ⟨c, hc⟩ := (ccParamSetOfType_caseII_nonempty_iff hq).mpr hm
    rw [mem_ccParamSetOfType_iff] at hc
    exact ⟨ccMatrix hc.1, hc.2⟩

/-- Over every finite field `F` of square cardinality `q`, there exists `A ∈ GL(3, F)` of type
`(q + √q + 1, 1)`. -/
theorem exists_curveType_eq_card_add_sqrtCard_add_one_one (hq : IsSquare (Fintype.card F)) :
    ∃ A : GeneralLinearGroup (Fin 3) F, curveType A = (Fintype.card F + sqrtCard F + 1, 1) := by
  obtain ⟨c, hc⟩ := ccParamSetOfType_caseIV_nonempty hq
  rw [mem_ccParamSetOfType_iff] at hc
  exact ⟨ccMatrix hc.1, hc.2⟩

/-- **Realizability for `q > 4` (`3 ≤ sqrtCard F`)**: every candidate type in `eightCurveTypes F`
is realized by some Hermitian-relative curve `A ∈ GL(3, F)`. -/
theorem exists_curveType_eq_of_mem_eightCurveTypes (hq : IsSquare (Fintype.card F))
    (hr : 3 ≤ sqrtCard F) {t : ℕ × ℕ} (ht : t ∈ eightCurveTypes F) :
    ∃ A : GeneralLinearGroup (Fin 3) F, curveType A = t := by
  obtain ⟨hH, hS, h1⟩ := exists_curveType_all_inflexions hq
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₃, hc₃⟩, ⟨c₅, hc₅⟩⟩ :=
    ccParamSetOfType_nonempty_of_three_le_sqrtCard hq hr
  rw [mem_ccParamSetOfType_iff] at hc₁ hc₃ hc₅
  rcases (mem_eightCurveTypes_iff).mp ht with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hH
  · exact hS
  · exact h1
  · exact ⟨ccMatrix hc₁.1, hc₁.2⟩
  · exact exists_curveType_eq_card_add_one_one hq
  · exact ⟨ccMatrix hc₃.1, hc₃.2⟩
  · exact exists_curveType_eq_card_add_sqrtCard_add_one_one hq
  · exact ⟨ccMatrix hc₅.1, hc₅.2⟩

/-- **Final Theorem (`q > 4`, `3 ≤ sqrtCard F`)**: the set of realized curve types
`Set.range (curveType (F := F))` equals `eightCurveTypes F` and has cardinality `8`. -/
theorem range_curveType_eq_eightCurveTypes (hq : IsSquare (Fintype.card F))
    (hr : 3 ≤ sqrtCard F) :
    Set.range (curveType (F := F)) = eightCurveTypes F ∧
      (Set.range (curveType (F := F))).ncard = 8 := by
  have heq : Set.range (curveType (F := F)) = eightCurveTypes F :=
    Set.Subset.antisymm (range_curveType_subset_eightCurveTypes hq)
      fun _ ht ↦ exists_curveType_eq_of_mem_eightCurveTypes hq hr ht
  exact ⟨heq, heq ▸ ncard_eightCurveTypes hq⟩

/-- **Final Theorem (`4 < Fintype.card F`)**: over every finite field `F` of square cardinality
`q > 4`, the realized curve types are precisely the eight types in `eightCurveTypes F`. -/
theorem range_curveType_eq_eightCurveTypes_of_four_lt_card (hq : IsSquare (Fintype.card F))
    (hgt : 4 < Fintype.card F) :
    Set.range (curveType (F := F)) = eightCurveTypes F ∧
      (Set.range (curveType (F := F))).ncard = 8 :=
  range_curveType_eq_eightCurveTypes hq ((four_lt_card_iff_three_le_sqrtCard hq).mp hgt)

end LargeFieldRealization

/-! ### 3. The `q = 4` Classification (`7` Types, `\eqref{eq:types}`), Impossibility of `(5, 2)`,
and Dichotomy -/

section CardFourClassification

variable {F : Type*} [Field F] [Fintype F]

omit [Field F] in
private lemma isSquare_of_card_eq_four (hcard : Fintype.card F = 4) :
    IsSquare (Fintype.card F) :=
  ⟨2, by omega⟩

omit [Field F] in
private lemma sqrtCard_eq_two_of_card_eq_four (hcard : Fintype.card F = 4) :
    sqrtCard F = 2 := by
  rw [sqrtCard_def, hcard, show (4 : ℕ) = 2 * 2 by decide, Nat.sqrt_eq]

/-- **Impossibility of type `(5, 2) = (q + 1, 2)` when `q = 4`**: over any field `F` of
cardinality `4`, no matrix `A ∈ GL(3, F)` defines a curve of type `(Fintype.card F + 1, 2)`. -/
theorem not_exists_curveType_eq_card_add_one_two_of_card_eq_four (hcard : Fintype.card F = 4) :
    ¬ ∃ A : GeneralLinearGroup (Fin 3) F, curveType A = (Fintype.card F + 1, 2) := by
  rintro ⟨A, hA⟩
  have hq : IsSquare (Fintype.card F) := isSquare_of_card_eq_four hcard
  have hr2 : sqrtCard F = 2 := sqrtCard_eq_two_of_card_eq_four hcard
  have hI2 : 2 ≤ ratInflexionCount A := by
    rw [curveType_def, Prod.mk.injEq] at hA; omega
  obtain ⟨η, hη, hEq⟩ :=
    (two_le_ratInflexionCount_iff_areProjectivelyEquivalentCurve_twoInflexionMatrix hq A).mp hI2
  have hη_pow : η ^ (sqrtCard F + 1) = 1 := by
    rw [hr2]
    have hpow := FiniteField.pow_card_sub_one_eq_one η hη
    rwa [hcard] at hpow
  have htype := (hEq.curveType_eq hq).symm.trans hA
  by_cases hη1 : η = 1
  · subst hη1
    rw [curveType_twoInflexionMatrix_of_eq_one hq, hr2, hcard, Prod.mk.injEq] at htype
    omega
  · rw [curveType_twoInflexionMatrix_of_pow_eq_one_ne_one hq hη hη_pow hη1,
      hr2, hcard, Prod.mk.injEq] at htype
    omega

/-- **Exact `q = 4` classification (`\eqref{eq:types}`)**: over any finite field `F` of
cardinality `4`, the realized curve types are precisely the seven types
`(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)`. -/
theorem range_curveType_of_card_eq_four (hcard : Fintype.card F = 4) :
    Set.range (curveType (F := F)) =
      {(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)} ∧
      (Set.range (curveType (F := F))).ncard = 7 := by
  have hq : IsSquare (Fintype.card F) := isSquare_of_card_eq_four hcard
  have hr2 : sqrtCard F = 2 := sqrtCard_eq_two_of_card_eq_four hcard
  have hno : ¬ ∃ A : GeneralLinearGroup (Fin 3) F, curveType A = (5, 2) := by
    simpa [hcard] using not_exists_curveType_eq_card_add_one_two_of_card_eq_four hcard
  have hsub : Set.range (curveType (F := F)) ⊆
      {(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)} := by
    rintro _ ⟨A, rfl⟩
    have hm := curveType_mem_eightCurveTypes hq A
    rw [mem_eightCurveTypes_iff, hcard, hr2] at hm
    rcases hm with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · exact absurd ⟨A, h⟩ hno
    · simp [h]
    · simp [h]
  have hsup : {(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)} ⊆
      Set.range (curveType (F := F)) := by
    obtain ⟨hH, hS, h1⟩ := exists_curveType_all_inflexions hq
    obtain ⟨A₅₁, hA₅₁⟩ := exists_curveType_eq_card_add_one_one hq
    obtain ⟨A₇₁, hA₇₁⟩ := exists_curveType_eq_card_add_sqrtCard_add_one_one hq
    have hm2 : sqrtCard F % 3 = 2 := by rw [hr2]
    classical
    have h90 : curveType (ca0Matrix (one_ne_zero : (1 : F) ≠ 0)) = (9, 0) := by
      have hct := (curveType_ca0Matrix hq (one_ne_zero : (1 : F) ≠ 0)).2.2 hm2
      simpa [hcard, hr2] using hct
    obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
    have hω_ne : (ω : F) ≠ 1 := fun h1' ↦ by
      have hord := orderOf_generator_units hω
      have hω1 : ω = 1 := Units.ext h1'
      rw [hcard, hω1, orderOf_one] at hord
      omega
    have h30 : curveType (ca0Matrix ω.ne_zero) = (3, 0) := by
      have hct := (curveType_ca0Matrix hq ω.ne_zero).2.2 hm2
      rw [hcard, hr2, show (4 - 1) / 3 = 1 by decide, pow_one] at hct
      simpa [hω_ne] using hct
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [hr2] using hH
    · simpa [hr2] using hS
    · exact h1
    · exact ⟨A₇₁, by simpa [hcard, hr2] using hA₇₁⟩
    · exact ⟨A₅₁, by simpa [hcard] using hA₅₁⟩
    · exact ⟨ca0Matrix one_ne_zero, h90⟩
    · exact ⟨ca0Matrix ω.ne_zero, h30⟩
  have heq : Set.range (curveType (F := F)) =
      {(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)} :=
    Set.Subset.antisymm hsub hsup
  refine ⟨heq, ?_⟩
  rw [heq, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- **Exact curve-type count dichotomy**: over a finite field `F` of square cardinality `q`,
all eight types in `eightCurveTypes F` are realized if and only if `q > 4`
(equivalently `3 ≤ sqrtCard F`). -/
theorem ncard_range_curveType_eq_eight_iff (hq : IsSquare (Fintype.card F)) :
    (Set.range (curveType (F := F))).ncard = 8 ↔ 4 < Fintype.card F := by
  have h4 := four_le_card hq
  refine ⟨fun h8 ↦ by_contra fun hlt ↦ ?_, fun hgt ↦
    (range_curveType_eq_eightCurveTypes_of_four_lt_card hq hgt).2⟩
  have hcard : Fintype.card F = 4 := by omega
  have h7 := (range_curveType_of_card_eq_four hcard).2
  omega

end CardFourClassification

/-! ### 4. Intended-Domain Witnesses and Counterexample on Explicit Galois Fields -/

section GaloisFieldWitnesses

/-- **Intended-domain `q = 4` witness & Final Theorem counterexample on `GaloisField 2 2`**:
over `𝔽_4 = GaloisField 2 2`, `curveType` never attains `(5, 2)` and its range is the exact
seven-element set `{(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)}` of cardinality `7`,
with Table 2 `C_c` polynomial counts `(0, 1, 0, 2, 0)` summing to `3`. -/
theorem galoisField_two_two_seven_curveTypes :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let hq : IsSquare (Fintype.card (GaloisField 2 2)) :=
      isSquare_card_galoisField_even 2 1 (by omega)
    Fintype.card (GaloisField 2 2) = 4 ∧
      sqrtCard (GaloisField 2 2) = 2 ∧
      (¬ ∃ A : GeneralLinearGroup (Fin 3) (GaloisField 2 2), curveType A = (5, 2)) ∧
      Set.range (curveType (F := GaloisField 2 2)) =
        {(9, 9), (3, 3), (1, 1), (7, 1), (5, 1), (9, 0), (3, 0)} ∧
      (Set.range (curveType (F := GaloisField 2 2))).ncard = 7 ∧
      (ccCharPolySetOfType hq (3, 0)).ncard = 0 ∧
      (ccCharPolySetOfType hq (5, 1)).ncard = 1 ∧
      (ccCharPolySetOfType hq (5, 2)).ncard = 0 ∧
      (ccCharPolySetOfType hq (7, 1)).ncard = 2 ∧
      (ccCharPolySetOfType hq (9, 0)).ncard = 0 := by
  let _inst : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let hq : IsSquare (Fintype.card (GaloisField 2 2)) :=
    isSquare_card_galoisField_even 2 1 (by omega)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by omega)]; decide
  have hsqrt : sqrtCard (GaloisField 2 2) = 2 := sqrtCard_eq_two_of_card_eq_four hcard
  have hno : ¬ ∃ A : GeneralLinearGroup (Fin 3) (GaloisField 2 2), curveType A = (5, 2) := by
    simpa [hcard] using not_exists_curveType_eq_card_add_one_two_of_card_eq_four hcard
  obtain ⟨hrange, h7⟩ := range_curveType_of_card_eq_four hcard
  obtain ⟨_, _, ht2⟩ := ccTable_complete_enumeration hq
  obtain ⟨cI, cII, cIII, cIV, cV⟩ := ht2 (by rw [hsqrt])
  rw [hcard] at cI cII cIII cIV cV
  rw [hsqrt] at cI cIII cIV cV
  rw [show (4 - 2 + 1 : ℕ) = 3 by decide, show (4 - 2 - 2) / 3 = 0 by decide] at cI
  rw [show (4 + 1 : ℕ) = 5 by decide] at cII
  rw [show (4 + 1 : ℕ) = 5 by decide, show (4 - 2 - 2) / 2 = 0 by decide] at cIII
  rw [show (4 + 2 + 1 : ℕ) = 7 by decide] at cIV
  rw [show (4 + 2 * 2 + 1 : ℕ) = 9 by decide, show (4 - 2 - 2) / 6 = 0 by decide] at cV
  exact ⟨hcard, hsqrt, hno, hrange, h7, cI, cII, cIII, cIV, cV⟩

/-- Universal negation of the unguarded Final Theorem (`Hom-Kim-arXiv.tex`, `arXiv:2610.09672v1`)
when `q > 4` is omitted: `Set.range (curveType (F := F)) = eightCurveTypes F` fails for
`F = GaloisField 2 2` (`q = 4`), where only `7` of the `8` types occur and `(5, 2)` is absent. -/
theorem not_forall_range_curveType_eq_eightCurveTypes :
    ¬ ∀ (F : Type) [Field F] [Fintype F],
      IsSquare (Fintype.card F) →
      Set.range (curveType (F := F)) = eightCurveTypes F := by
  intro hall
  let _inst : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let hq : IsSquare (Fintype.card (GaloisField 2 2)) :=
    isSquare_card_galoisField_even 2 1 (by omega)
  have heq := hall (GaloisField 2 2) hq
  obtain ⟨hcard, _, hno, _⟩ := galoisField_two_two_seven_curveTypes
  have hmem : (5, 2) ∈ Set.range (curveType (F := GaloisField 2 2)) := by
    rw [heq, mem_eightCurveTypes_iff, hcard]
    right; right; right; right; right; left; rfl
  exact hno (Set.mem_range.mp hmem)

/-- **Intended-domain witness on `GaloisField 3 2` (`q = 9`, `√q = 3 ≡ 0 mod 3`)**: all eight
curve types are realized (`ncard = 8`) and Table 2 `C_c` counts are `(2, 0, 2, 3, 1)` summing to
`8`. -/
theorem galoisField_three_two_witness :
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    let hq : IsSquare (Fintype.card (GaloisField 3 2)) :=
      isSquare_card_galoisField_even 3 1 (by omega)
    Fintype.card (GaloisField 3 2) = 9 ∧
      sqrtCard (GaloisField 3 2) = 3 ∧
      Set.range (curveType (F := GaloisField 3 2)) = eightCurveTypes (GaloisField 3 2) ∧
      (Set.range (curveType (F := GaloisField 3 2))).ncard = 8 ∧
      (ccCharPolySetOfType hq (7, 0)).ncard = 2 ∧
      (ccCharPolySetOfType hq (10, 1)).ncard = 0 ∧
      (ccCharPolySetOfType hq (10, 2)).ncard = 2 ∧
      (ccCharPolySetOfType hq (13, 1)).ncard = 3 ∧
      (ccCharPolySetOfType hq (16, 0)).ncard = 1 := by
  let _inst : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  let hq : IsSquare (Fintype.card (GaloisField 3 2)) :=
    isSquare_card_galoisField_even 3 1 (by omega)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by omega)]; decide
  have hsqrt : sqrtCard (GaloisField 3 2) = 3 := by
    simpa using sqrtCard_galoisField_even 3 1 (by omega)
  obtain ⟨hrange, h8⟩ := range_curveType_eq_eightCurveTypes hq (by rw [hsqrt])
  obtain ⟨ht0, _, _⟩ := ccTable_complete_enumeration hq
  obtain ⟨cI, cII, cIII, cIV, cV⟩ := ht0 (by rw [hsqrt])
  rw [hcard] at cI cII cIII cIV cV
  rw [hsqrt] at cI cIII cIV cV
  rw [show (9 - 3 + 1 : ℕ) = 7 by decide, show (9 - 3) / 3 = 2 by decide] at cI
  rw [show (9 + 1 : ℕ) = 10 by decide] at cII
  rw [show (9 + 1 : ℕ) = 10 by decide, show (9 - 3 - 2) / 2 = 2 by decide] at cIII
  rw [show (9 + 3 + 1 : ℕ) = 13 by decide] at cIV
  rw [show (9 + 2 * 3 + 1 : ℕ) = 16 by decide, show (9 - 3) / 6 = 1 by decide] at cV
  exact ⟨hcard, hsqrt, hrange, h8, cI, cII, cIII, cIV, cV⟩

/-- **Intended-domain witness on `GaloisField 2 4` (`q = 16`, `√q = 4 ≡ 1 mod 3`)**: all eight
curve types are realized (`ncard = 8`) and Table 2 `C_c` counts are `(4, 1, 4, 4, 2)` summing to
`15`. -/
theorem galoisField_two_four_witness :
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    let hq : IsSquare (Fintype.card (GaloisField 2 4)) :=
      isSquare_card_galoisField_even 2 2 (by omega)
    Fintype.card (GaloisField 2 4) = 16 ∧
      sqrtCard (GaloisField 2 4) = 4 ∧
      Set.range (curveType (F := GaloisField 2 4)) = eightCurveTypes (GaloisField 2 4) ∧
      (Set.range (curveType (F := GaloisField 2 4))).ncard = 8 ∧
      (ccCharPolySetOfType hq (13, 0)).ncard = 4 ∧
      (ccCharPolySetOfType hq (17, 1)).ncard = 1 ∧
      (ccCharPolySetOfType hq (17, 2)).ncard = 4 ∧
      (ccCharPolySetOfType hq (21, 1)).ncard = 4 ∧
      (ccCharPolySetOfType hq (25, 0)).ncard = 2 := by
  let _inst : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  let hq : IsSquare (Fintype.card (GaloisField 2 4)) :=
    isSquare_card_galoisField_even 2 2 (by omega)
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by omega)]; decide
  have hsqrt : sqrtCard (GaloisField 2 4) = 4 := by
    simpa using sqrtCard_galoisField_even 2 2 (by omega)
  obtain ⟨hrange, h8⟩ := range_curveType_eq_eightCurveTypes hq (by rw [hsqrt]; omega)
  obtain ⟨_, ht1, _⟩ := ccTable_complete_enumeration hq
  obtain ⟨cI, cII, cIII, cIV, cV⟩ := ht1 (by rw [hsqrt])
  rw [hcard] at cI cII cIII cIV cV
  rw [hsqrt] at cI cIII cIV cV
  rw [show (16 - 4 + 1 : ℕ) = 13 by decide, show (16 - 4) / 3 = 4 by decide] at cI
  rw [show (16 + 1 : ℕ) = 17 by decide] at cII
  rw [show (16 + 1 : ℕ) = 17 by decide, show (16 - 4 - 4) / 2 = 4 by decide] at cIII
  rw [show (16 + 4 + 1 : ℕ) = 21 by decide] at cIV
  rw [show (16 + 2 * 4 + 1 : ℕ) = 25 by decide, show (16 - 4) / 6 = 2 by decide] at cV
  exact ⟨hcard, hsqrt, hrange, h8, cI, cII, cIII, cIV, cV⟩

/-- **Intended-domain witness on `GaloisField 5 2` (`q = 25`, `√q = 5 ≡ 2 mod 3`)**: all eight
curve types are realized (`ncard = 8`) and Table 2 `C_c` counts are `(6, 1, 9, 5, 3)` summing to
`24`. -/
theorem galoisField_five_two_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fintype (GaloisField 5 2) := Fintype.ofFinite (GaloisField 5 2)
    let hq : IsSquare (Fintype.card (GaloisField 5 2)) :=
      isSquare_card_galoisField_even 5 1 (by omega)
    Fintype.card (GaloisField 5 2) = 25 ∧
      sqrtCard (GaloisField 5 2) = 5 ∧
      Set.range (curveType (F := GaloisField 5 2)) = eightCurveTypes (GaloisField 5 2) ∧
      (Set.range (curveType (F := GaloisField 5 2))).ncard = 8 ∧
      (ccCharPolySetOfType hq (21, 0)).ncard = 6 ∧
      (ccCharPolySetOfType hq (26, 1)).ncard = 1 ∧
      (ccCharPolySetOfType hq (26, 2)).ncard = 9 ∧
      (ccCharPolySetOfType hq (31, 1)).ncard = 5 ∧
      (ccCharPolySetOfType hq (36, 0)).ncard = 3 := by
  let _h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _inst : Fintype (GaloisField 5 2) := Fintype.ofFinite (GaloisField 5 2)
  let hq : IsSquare (Fintype.card (GaloisField 5 2)) :=
    isSquare_card_galoisField_even 5 1 (by omega)
  have hcard : Fintype.card (GaloisField 5 2) = 25 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 5 2 (by omega)]; decide
  have hsqrt : sqrtCard (GaloisField 5 2) = 5 := by
    simpa using sqrtCard_galoisField_even 5 1 (by omega)
  obtain ⟨hrange, h8⟩ := range_curveType_eq_eightCurveTypes hq (by rw [hsqrt]; omega)
  obtain ⟨_, _, ht2⟩ := ccTable_complete_enumeration hq
  obtain ⟨cI, cII, cIII, cIV, cV⟩ := ht2 (by rw [hsqrt])
  rw [hcard] at cI cII cIII cIV cV
  rw [hsqrt] at cI cIII cIV cV
  rw [show (25 - 5 + 1 : ℕ) = 21 by decide, show (25 - 5 - 2) / 3 = 6 by decide] at cI
  rw [show (25 + 1 : ℕ) = 26 by decide] at cII
  rw [show (25 + 1 : ℕ) = 26 by decide, show (25 - 5 - 2) / 2 = 9 by decide] at cIII
  rw [show (25 + 5 + 1 : ℕ) = 31 by decide] at cIV
  rw [show (25 + 2 * 5 + 1 : ℕ) = 36 by decide, show (25 - 5 - 2) / 6 = 3 by decide] at cV
  exact ⟨hcard, hsqrt, hrange, h8, cI, cII, cIII, cIV, cV⟩

end GaloisFieldWitnesses

end Papers.arxiv_2610_09672
