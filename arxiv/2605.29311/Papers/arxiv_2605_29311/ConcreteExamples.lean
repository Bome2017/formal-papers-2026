module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang, Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.ConcreteCurves
public import Papers.arxiv_2605_29311.SeparableDenominator

/-!
# Section 5 Concrete Examples and Source Discrepancy Witnesses

This module evaluates the Section 5 formulas of `arXiv:2605.29311` (`main_4_.tex:821–832, 901–920`)
on the concrete finite-field curves constructed in `ConcreteCurves.lean`, and proves concrete
discrepancy witnesses on genuine linearized function fields for the errata in Sections 2.2 and 5.

## Main declarations

- `Example52`: parametric calculations of `G(Q_l)`, `H(Q_l)`, `m_{H(Q_l)} = 8`, `F_{H(Q_l)} = 15`,
  `Γ(Q_1, Q_2)` (14 tuples), and `Γ(Q_1, Q_2, Q_3)` (7 tuples), instantiated on both
  `Example52AlgClosure` (`y^8 + y^4 + y^2 + y` over `AlgebraicClosure GF8`) and `Example52GF8`
  (`y^8 + y` over `GF8`).
- `Example56`: `G(Q_∞)`, `m_{H(Q_∞)} = 4`, `F_{H(Q_∞)} = 17`, `G(Q_l)`, `m_{H(Q_l)} = 4`,
  `F_{H(Q_l)} = 19`, `Γ(Q_1, Q_2)` (12 tuples), `Γ(Q_1, Q_2, Q_3)` (19 tuples, with `(1, 1, 5)`
  and `![5, 1, 5] ∉ Γ(Q_1, Q_2, Q_3)`), `Γ(Q_∞, Q_1, Q_2, Q_3)` (15 tuples, plus
  `![5, 6, 2, 2] ∉ Γ(Q_∞, Q_1, Q_2, Q_3)` refuting the `j_0 + i n_0` typo of `main_4_.tex:848`),
  and Section 2.2 boundary counterexamples on `![Q_1, Q_2]` (`isMinimalInFiber_zero_four_zero`,
  `not_isMinimalInFiber_one_four_zero`, `isMinimalInFiber_zero_tuple`,
  `dim_sub_ofPoint_eq_sub_two_zero_tuple`, `not_isGap_zero_place`,
  `zero_notMem_multipointGamma_two`) refuting the `ℕ_0^s` domain in `main_4_.tex:235, 237, 241`.
- `Prop53Counterexample`: `H(Q_∞) = ⟨3, 2⟩`, `Q₀.IsSymmetricWeierstrass` (Corollary 5.4),
  `Q₀.weierstrassGaps = {1}`, `Q₀.weierstrassFrobenius = 1`, `Q₀.weierstrassMultiplicity = 2`,
  and `Q₀.weierstrassMultiplicity ≠ 3 ^ 1` (refuting the `s = 0, n_0 < p^n` case of
  `main_4_.tex:844`).

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- Section 2.2 (`main_4_.tex:235, 237, 241`, `\label{minimal_for_all}`, `\label{discrepancy}`):
  `Example56.isMinimalInFiber_zero_four_zero`, `Example56.not_isMinimalInFiber_one_four_zero`,
  `Example56.isMinimalInFiber_zero_tuple`, `Example56.dim_sub_ofPoint_eq_sub_two_zero_tuple`,
  `Example56.not_isGap_zero_place`, `Example56.zero_notMem_multipointGamma_two`.
- Example 5.2 (`main_4_.tex:821–832`): `Example52.*`, `Example52AlgClosure.*`, `Example52GF8.*`.
- Proposition 5.3(iii) & Corollary 5.4 (`main_4_.tex:844, 873–875`): `Prop53Counterexample.*`.
- Proposition 5.3 multipoint typo (`main_4_.tex:848`):
  `Example56.not_mem_multipointGamma_infty_four_unscaled`.
- Example 5.6 (`main_4_.tex:901–920`): `Example56.*`, including
  `Example56.not_mem_multipointGamma_three_typo`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti
open _root_.Polynomial _root_.FunctionField.Weierstrass AlgebraicGeometry

private lemma ceil_rat_eq {a b : ℚ} {z : ℤ} (h1 : (z : ℚ) - 1 < a / b) (h2 : a / b ≤ z) :
    ⌈a / b⌉ = z :=
  Int.ceil_eq_iff.mpr ⟨h1, h2⟩

private lemma fin2_eq {a : Fin 2 → ℕ} {x₀ x₁ : ℕ} (h0 : a 0 = x₀) (h1 : a 1 = x₁) :
    a = ![x₀, x₁] := by
  funext r; fin_cases r <;> simp [h0, h1]

private lemma fin3_eq {a : Fin 3 → ℕ} {x₀ x₁ x₂ : ℕ}
    (h0 : a 0 = x₀) (h1 : a 1 = x₁) (h2 : a 2 = x₂) :
    a = ![x₀, x₁, x₂] := by
  funext r; fin_cases r <;> simp [h0, h1, h2]

private lemma fin4_eq {a : Fin 4 → ℕ} {x₀ x₁ x₂ x₃ : ℕ}
    (h0 : a 0 = x₀) (h1 : a 1 = x₁) (h2 : a 2 = x₂) (h3 : a 3 = x₃) :
    a = ![x₀, x₁, x₂, x₃] := by
  funext r; fin_cases r <;> simp [h0, h1, h2, h3]

/-! ### 1. Example 5.2 (`main_4_.tex:821–832`) -/

namespace Example52

private lemma placeDeg_eq_one {K : Type*} [Field K] [Algebra GF8 K] {i : ℕ}
    (hi : i ∈ Finset.Icc 1 3) : placeDeg (pPoly K) i = 1 := by
  rw [Finset.mem_Icc] at hi
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    rw [placeDeg_of_ne_zero _ (by decide)]
    exact natDegree_X_sub_C _

private lemma sum_Icc_placeDeg_eq_three {K : Type*} [Field K] [Algebra GF8 K] :
    ∑ k ∈ Finset.Icc 1 3, placeDeg (pPoly K) k = 3 := by
  rw [Finset.sum_congr rfl fun k hk ↦ placeDeg_eq_one hk]; decide

private lemma sum_Icc_placeDeg_int_eq_three {K : Type*} [Field K] [Algebra GF8 K] :
    ∑ k ∈ Finset.Icc 1 3, (placeDeg (pPoly K) k : ℤ) = 3 := by
  exact_mod_cast sum_Icc_placeDeg_eq_three (K := K)

/-- Canonical ramified rational place `Q_l` (`1 ≤ l ≤ 3`) of `Example52`. -/
def place {K : Type*} [Field K] [Algebra GF8 K] [CharP K 2] {L : K[X]}
    [IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp]
    (l : ℕ) (hl : l ∈ Finset.Icc 1 3) :
    Place K (Papers.arxiv_2605_29311.FunctionField K L 3 2 1 (pPoly K) (qPoly K) nExp mExp) :=
  ramifiedPlace (p := 2) (n := 3) l (mem_poleIndexSet_of_mem_Icc hl)

/-- Weierstrass gap set `G(Q_l) = {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15}`
for `1 ≤ l ≤ 3`. -/
theorem weierstrassGaps_place {K : Type*} [Field K] [Algebra GF8 K] [CharP K 2] {L : K[X]}
    [IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp]
    {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (place (L := L) l hl).weierstrassGaps =
      {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15} := by
  have hset := coe_weierstrassGaps_ramifiedPlace_separable_nonpos (K := K) (p := 2) (n := 3)
    (L := L) (s := 3) (r := 2) (α := 1) (pPoly := pPoly K) (qPoly := qPoly K) (nExp := nExp)
    (mExp := mExp) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) (by decide) hl (placeDeg_eq_one hl)
  rw [sum_Icc_placeDeg_eq_three] at hset
  ext a
  rw [← Finset.mem_coe, place, hset]
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, ⟨hi1, hi7⟩, j, hj, rfl⟩
    omega
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, 0, by omega, by omega⟩
    · exact ⟨2, by omega, 0, by omega, by omega⟩
    · exact ⟨3, by omega, 0, by omega, by omega⟩
    · exact ⟨4, by omega, 0, by omega, by omega⟩
    · exact ⟨5, by omega, 0, by omega, by omega⟩
    · exact ⟨6, by omega, 0, by omega, by omega⟩
    · exact ⟨7, by omega, 0, by omega, by omega⟩
    · exact ⟨1, by omega, 1, by omega, by omega⟩
    · exact ⟨2, by omega, 1, by omega, by omega⟩
    · exact ⟨3, by omega, 1, by omega, by omega⟩
    · exact ⟨4, by omega, 1, by omega, by omega⟩
    · exact ⟨5, by omega, 1, by omega, by omega⟩
    · exact ⟨6, by omega, 1, by omega, by omega⟩
    · exact ⟨7, by omega, 1, by omega, by omega⟩

/-- Weierstrass semigroup `H(Q_l) = {a ∈ ℕ | 16 ≤ a} ∪ {0, 8}` for `1 ≤ l ≤ 3`. -/
theorem weierstrassSemigroup_place {K : Type*} [Field K] [Algebra GF8 K] [CharP K 2] {L : K[X]}
    [IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp]
    {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    ((place (L := L) l hl).weierstrassSemigroup : Set ℕ) =
      {a : ℕ | 16 ≤ a} ∪ {0, 8} := by
  have hset := weierstrassSemigroup_ramifiedPlace_separable_nonpos (K := K) (p := 2) (n := 3)
    (L := L) (s := 3) (r := 2) (α := 1) (pPoly := pPoly K) (qPoly := qPoly K) (nExp := nExp)
    (mExp := mExp) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) (by decide) hl (placeDeg_eq_one hl)
  rw [sum_Icc_placeDeg_eq_three] at hset
  rw [place, hset]
  ext a
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨k, rfl⟩)
    · exact Or.inl (by omega)
    · rcases lt_or_ge k 2 with hk | hk
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact Or.inl (by omega)
  · rintro (h | rfl | rfl)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨0, by omega⟩
    · exact Or.inr ⟨1, by omega⟩

/-- Multiplicity `m_{H(Q_l)} = 8` for `1 ≤ l ≤ 3`. -/
theorem weierstrassMultiplicity_place {K : Type*} [Field K] [Algebra GF8 K] [CharP K 2]
    {L : K[X]} [IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp]
    {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (place (L := L) l hl).weierstrassMultiplicity = 8 := by
  simpa [place] using weierstrassMultiplicity_ramifiedPlace_separable_nonpos (K := K) (p := 2)
    (n := 3) (L := L) (s := 3) (r := 2) (α := 1) (pPoly := pPoly K) (qPoly := qPoly K)
    (nExp := nExp) (mExp := mExp) (by rw [nZero_eq]; decide) (by decide) hl (placeDeg_eq_one hl)

/-- Frobenius number `F_{H(Q_l)} = 15` for `1 ≤ l ≤ 3`. -/
theorem weierstrassFrobenius_place {K : Type*} [Field K] [Algebra GF8 K] [CharP K 2]
    {L : K[X]} [IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp]
    {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (place (L := L) l hl).weierstrassFrobenius = 15 := by
  have h := weierstrassFrobenius_ramifiedPlace_separable_nonpos (K := K) (p := 2) (n := 3)
    (L := L) (s := 3) (r := 2) (α := 1) (pPoly := pPoly K) (qPoly := qPoly K) (nExp := nExp)
    (mExp := mExp) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) hl (placeDeg_eq_one hl)
  rw [place, h, sum_Icc_placeDeg_int_eq_three]
  norm_num

private lemma mem_two_witness (i j₀ j₁ : ℕ) (hi1 : 1 ≤ i) (hi7 : i ≤ 7) (hjsum : j₀ + j₁ = 1) :
    (∀ r₀ : Fin 2, 0 < (![j₀ * 8 + i, j₁ * 8 + i] : Fin 2 → ℕ) r₀) ∧
    ∃ i' ∈ Finset.Icc 1 (2 ^ 3 - 1), ∃ j : Fin 2 → ℕ,
      (j 0 + j 1 = 1) ∧
      ∀ r₀ : Fin 2, (![j₀ * 8 + i, j₁ * 8 + i] : Fin 2 → ℕ) r₀ = j r₀ * 2 ^ 3 + i' :=
  ⟨fun r ↦ by fin_cases r <;> dsimp <;> omega, i, Finset.mem_Icc.mpr ⟨hi1, by omega⟩, ![j₀, j₁],
    hjsum, fun r ↦ by fin_cases r <;> rfl⟩

/-- Exact 14-tuple minimal generating set `Γ(Q_1, Q_2)` of `Example52`. -/
theorem multipointGamma_two {K : Type*} [Field K] [Algebra GF8 K] [CharP K 2] {L : K[X]}
    [IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp] :
    multipointGamma (isFunctionField (K := K) (p := 2) (n := 3) (L := L) (s := 3) (r := 2)
        (α := 1) (pPoly := pPoly K) (qPoly := qPoly K) (nExp := nExp) (mExp := mExp))
        (ramifiedPlaceTuple (K := K) (p := 2) (n := 3) (L := L) (α := 1)
          (finIccPoleEmb (K := K) (s := 3) (r := 2) (pPoly := pPoly K) (qPoly := qPoly K)
            (nExp := nExp) (mExp := mExp) (t := 2) (by decide))) =
      {![1, 9], ![9, 1], ![2, 10], ![10, 2], ![3, 11], ![11, 3], ![4, 12], ![12, 4],
       ![5, 13], ![13, 5], ![6, 14], ![14, 6], ![7, 15], ![15, 7]} := by
  rw [multipointGamma_separable_nonpos (K := K) (p := 2) (n := 3) (L := L) (s := 3) (r := 2)
    (α := 1) (pPoly := pPoly K) (qPoly := qPoly K) (nExp := nExp) (mExp := mExp)
    (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) (by decide) (by decide)
    (fun i hi ↦ placeDeg_eq_one (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
      have := (Finset.mem_Icc.mp hi).2; omega⟩))]
  have hsum : ∑ k ∈ Finset.Icc 3 3, placeDeg (pPoly K) k = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]; exact placeDeg_eq_one (by decide)
  rw [hsum]
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨_, i, hi, j, hjsum, ha⟩
    have hi_b := Finset.mem_Icc.mp hi
    have ha0 := ha 0; have ha1 := ha 1
    have hcase : (j 0 = 0 ∧ j 1 = 1) ∨ (j 0 = 1 ∧ j 1 = 0) := by omega
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcase with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
    all_goals
      simp only [hj0, hj1] at ha0 ha1
      first
      | exact Or.inl (fin2_eq (by omega) (by omega))
      | ((iterate 1 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 2 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 3 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 4 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 5 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 6 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 7 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 8 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 9 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 10 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 11 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 12 right); left; exact fin2_eq (by omega) (by omega))
      | ((iterate 13 right); exact fin2_eq (by omega) (by omega))
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_two_witness 1 0 1 (by omega) (by omega) rfl
    · exact mem_two_witness 1 1 0 (by omega) (by omega) rfl
    · exact mem_two_witness 2 0 1 (by omega) (by omega) rfl
    · exact mem_two_witness 2 1 0 (by omega) (by omega) rfl
    · exact mem_two_witness 3 0 1 (by omega) (by omega) rfl
    · exact mem_two_witness 3 1 0 (by omega) (by omega) rfl
    · exact mem_two_witness 4 0 1 (by omega) (by omega) rfl
    · exact mem_two_witness 4 1 0 (by omega) (by omega) rfl
    · exact mem_two_witness 5 0 1 (by omega) (by omega) rfl
    · exact mem_two_witness 5 1 0 (by omega) (by omega) rfl
    · exact mem_two_witness 6 0 1 (by omega) (by omega) rfl
    · exact mem_two_witness 6 1 0 (by omega) (by omega) rfl
    · exact mem_two_witness 7 0 1 (by omega) (by omega) rfl
    · exact mem_two_witness 7 1 0 (by omega) (by omega) rfl

/-- Exact 7-tuple minimal generating set `Γ(Q_1, Q_2, Q_3)` of `Example52`. -/
theorem multipointGamma_three {K : Type*} [Field K] [Algebra GF8 K] [CharP K 2] {L : K[X]}
    [IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp] :
    multipointGamma (isFunctionField (K := K) (p := 2) (n := 3) (L := L) (s := 3) (r := 2)
        (α := 1) (pPoly := pPoly K) (qPoly := qPoly K) (nExp := nExp) (mExp := mExp))
        (ramifiedPlaceTuple (K := K) (p := 2) (n := 3) (L := L) (α := 1)
          (finIccPoleEmb (K := K) (s := 3) (r := 2) (pPoly := pPoly K) (qPoly := qPoly K)
            (nExp := nExp) (mExp := mExp) (t := 3) le_rfl)) =
      {![1, 1, 1], ![2, 2, 2], ![3, 3, 3], ![4, 4, 4], ![5, 5, 5], ![6, 6, 6], ![7, 7, 7]} := by
  rw [multipointGamma_separable_nonpos (K := K) (p := 2) (n := 3) (L := L) (s := 3) (r := 2)
    (α := 1) (pPoly := pPoly K) (qPoly := qPoly K) (nExp := nExp) (mExp := mExp)
    (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) (by decide) le_rfl (fun _ hi ↦ placeDeg_eq_one hi)]
  have hsum : ∑ k ∈ Finset.Icc 4 3, placeDeg (pPoly K) k = 0 := by
    rw [show Finset.Icc 4 3 = ∅ by decide, Finset.sum_empty]
  rw [hsum]
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.sum_univ_three,
    Finset.mem_Icc]
  constructor
  · rintro ⟨_, i, ⟨hi1, hi7⟩, j, hjsum, ha⟩
    have hj0 : j 0 = 0 := by omega
    have hj1 : j 1 = 0 := by omega
    have hj2 : j 2 = 0 := by omega
    have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
    simp only [hj0, hj1, hj2, zero_mul, zero_add] at ha0 ha1 ha2
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (fin3_eq (by omega) (by omega) (by omega))
    · (iterate 1 right); left; exact fin3_eq (by omega) (by omega) (by omega)
    · (iterate 2 right); left; exact fin3_eq (by omega) (by omega) (by omega)
    · (iterate 3 right); left; exact fin3_eq (by omega) (by omega) (by omega)
    · (iterate 4 right); left; exact fin3_eq (by omega) (by omega) (by omega)
    · (iterate 5 right); left; exact fin3_eq (by omega) (by omega) (by omega)
    · (iterate 6 right); exact fin3_eq (by omega) (by omega) (by omega)
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun r ↦ by fin_cases r <;> decide, 1, by omega, ![0, 0, 0], rfl,
        fun r ↦ by fin_cases r <;> rfl⟩
    · exact ⟨fun r ↦ by fin_cases r <;> decide, 2, by omega, ![0, 0, 0], rfl,
        fun r ↦ by fin_cases r <;> rfl⟩
    · exact ⟨fun r ↦ by fin_cases r <;> decide, 3, by omega, ![0, 0, 0], rfl,
        fun r ↦ by fin_cases r <;> rfl⟩
    · exact ⟨fun r ↦ by fin_cases r <;> decide, 4, by omega, ![0, 0, 0], rfl,
        fun r ↦ by fin_cases r <;> rfl⟩
    · exact ⟨fun r ↦ by fin_cases r <;> decide, 5, by omega, ![0, 0, 0], rfl,
        fun r ↦ by fin_cases r <;> rfl⟩
    · exact ⟨fun r ↦ by fin_cases r <;> decide, 6, by omega, ![0, 0, 0], rfl,
        fun r ↦ by fin_cases r <;> rfl⟩
    · exact ⟨fun r ↦ by fin_cases r <;> decide, 7, by omega, ![0, 0, 0], rfl,
        fun r ↦ by fin_cases r <;> rfl⟩

end Example52

namespace Example52AlgClosure

/-- Weierstrass gap set `G(Q_l)` over `AlgebraicClosure GF8`. -/
theorem weierstrassGaps_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (Example52.place (K := BaseField) (L := L) l hl).weierstrassGaps =
      {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15} :=
  Example52.weierstrassGaps_place hl

/-- Weierstrass semigroup `H(Q_l) = {a | 16 ≤ a} ∪ {0, 8}` over `AlgebraicClosure GF8`. -/
theorem weierstrassSemigroup_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    ((Example52.place (K := BaseField) (L := L) l hl).weierstrassSemigroup : Set ℕ) =
      {a : ℕ | 16 ≤ a} ∪ {0, 8} :=
  Example52.weierstrassSemigroup_place hl

/-- Multiplicity `m_{H(Q_l)} = 8` over `AlgebraicClosure GF8`. -/
theorem weierstrassMultiplicity_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (Example52.place (K := BaseField) (L := L) l hl).weierstrassMultiplicity = 8 :=
  Example52.weierstrassMultiplicity_place hl

/-- Frobenius number `F_{H(Q_l)} = 15` over `AlgebraicClosure GF8`. -/
theorem weierstrassFrobenius_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (Example52.place (K := BaseField) (L := L) l hl).weierstrassFrobenius = 15 :=
  Example52.weierstrassFrobenius_place hl

/-- Minimal generating set `Γ(Q_1, Q_2)` over `AlgebraicClosure GF8`. -/
theorem multipointGamma_two :
    multipointGamma (isFunctionField (K := BaseField) (p := 2) (n := 3) (L := L) (s := 3)
        (r := 2) (α := 1) (pPoly := Example52.pPoly BaseField) (qPoly := Example52.qPoly BaseField)
        (nExp := Example52.nExp) (mExp := Example52.mExp))
        (ramifiedPlaceTuple (K := BaseField) (p := 2) (n := 3) (L := L) (α := 1)
          (finIccPoleEmb (K := BaseField) (s := 3) (r := 2) (pPoly := Example52.pPoly BaseField)
            (qPoly := Example52.qPoly BaseField) (nExp := Example52.nExp) (mExp := Example52.mExp)
            (t := 2) (by decide))) =
      {![1, 9], ![9, 1], ![2, 10], ![10, 2], ![3, 11], ![11, 3], ![4, 12], ![12, 4],
       ![5, 13], ![13, 5], ![6, 14], ![14, 6], ![7, 15], ![15, 7]} :=
  Example52.multipointGamma_two

/-- Minimal generating set `Γ(Q_1, Q_2, Q_3)` over `AlgebraicClosure GF8`. -/
theorem multipointGamma_three :
    multipointGamma (isFunctionField (K := BaseField) (p := 2) (n := 3) (L := L) (s := 3)
        (r := 2) (α := 1) (pPoly := Example52.pPoly BaseField) (qPoly := Example52.qPoly BaseField)
        (nExp := Example52.nExp) (mExp := Example52.mExp))
        (ramifiedPlaceTuple (K := BaseField) (p := 2) (n := 3) (L := L) (α := 1)
          (finIccPoleEmb (K := BaseField) (s := 3) (r := 2) (pPoly := Example52.pPoly BaseField)
            (qPoly := Example52.qPoly BaseField) (nExp := Example52.nExp) (mExp := Example52.mExp)
            (t := 3) le_rfl)) =
      {![1, 1, 1], ![2, 2, 2], ![3, 3, 3], ![4, 4, 4], ![5, 5, 5], ![6, 6, 6], ![7, 7, 7]} :=
  Example52.multipointGamma_three

end Example52AlgClosure

namespace Example52GF8

/-- Weierstrass gap set `G(Q_l)` on `y^8 + y = x(x + 1)/(x^3 + x + 1)` over `GF8`. -/
theorem weierstrassGaps_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (Example52.place (K := GF8) (L := L) l hl).weierstrassGaps =
      {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15} :=
  Example52.weierstrassGaps_place hl

/-- Weierstrass semigroup `H(Q_l) = {a | 16 ≤ a} ∪ {0, 8}` on `Example52GF8`. -/
theorem weierstrassSemigroup_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    ((Example52.place (K := GF8) (L := L) l hl).weierstrassSemigroup : Set ℕ) =
      {a : ℕ | 16 ≤ a} ∪ {0, 8} :=
  Example52.weierstrassSemigroup_place hl

/-- Multiplicity `m_{H(Q_l)} = 8` on `Example52GF8`. -/
theorem weierstrassMultiplicity_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (Example52.place (K := GF8) (L := L) l hl).weierstrassMultiplicity = 8 :=
  Example52.weierstrassMultiplicity_place hl

/-- Frobenius number `F_{H(Q_l)} = 15` on `Example52GF8`. -/
theorem weierstrassFrobenius_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (Example52.place (K := GF8) (L := L) l hl).weierstrassFrobenius = 15 :=
  Example52.weierstrassFrobenius_place hl

/-- Minimal generating set `Γ(Q_1, Q_2)` on `Example52GF8`. -/
theorem multipointGamma_two :
    multipointGamma (isFunctionField (K := GF8) (p := 2) (n := 3) (L := L) (s := 3) (r := 2)
        (α := 1) (pPoly := Example52.pPoly GF8) (qPoly := Example52.qPoly GF8)
        (nExp := Example52.nExp) (mExp := Example52.mExp))
        (ramifiedPlaceTuple (K := GF8) (p := 2) (n := 3) (L := L) (α := 1)
          (finIccPoleEmb (K := GF8) (s := 3) (r := 2) (pPoly := Example52.pPoly GF8)
            (qPoly := Example52.qPoly GF8) (nExp := Example52.nExp) (mExp := Example52.mExp)
            (t := 2) (by decide))) =
      {![1, 9], ![9, 1], ![2, 10], ![10, 2], ![3, 11], ![11, 3], ![4, 12], ![12, 4],
       ![5, 13], ![13, 5], ![6, 14], ![14, 6], ![7, 15], ![15, 7]} :=
  Example52.multipointGamma_two

/-- Minimal generating set `Γ(Q_1, Q_2, Q_3)` on `Example52GF8`. -/
theorem multipointGamma_three :
    multipointGamma (isFunctionField (K := GF8) (p := 2) (n := 3) (L := L) (s := 3) (r := 2)
        (α := 1) (pPoly := Example52.pPoly GF8) (qPoly := Example52.qPoly GF8)
        (nExp := Example52.nExp) (mExp := Example52.mExp))
        (ramifiedPlaceTuple (K := GF8) (p := 2) (n := 3) (L := L) (α := 1)
          (finIccPoleEmb (K := GF8) (s := 3) (r := 2) (pPoly := Example52.pPoly GF8)
            (qPoly := Example52.qPoly GF8) (nExp := Example52.nExp) (mExp := Example52.mExp)
            (t := 3) le_rfl)) =
      {![1, 1, 1], ![2, 2, 2], ![3, 3, 3], ![4, 4, 4], ![5, 5, 5], ![6, 6, 6], ![7, 7, 7]} :=
  Example52.multipointGamma_three

end Example52GF8

/-! ### 2. Example 5.6 (`main_4_.tex:901–920`) and Errata 4–5 Disproofs -/

namespace Example56

private lemma sum_Icc_placeDeg_int_eq_three :
    ∑ k ∈ Finset.Icc 1 3, (placeDeg pPoly k : ℤ) = 3 := by
  have h1 : ∀ k ∈ Finset.Icc 1 3, (placeDeg pPoly k : ℤ) = 1 := fun k hk ↦ by
    have hk' : k ∈ ({0, 1, 2, 3} : Finset ℕ) := by
      rw [Finset.mem_Icc] at hk; simp; omega
    rw [placeDeg_eq hk']; rfl
  rw [Finset.sum_congr rfl h1]; decide

private lemma ceil_neg_mul3_div4 (i : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    ⌈((-(i : ℤ) * 3 : ℤ) : ℚ) / ((2 ^ 2 : ℕ) : ℚ)⌉ = 1 - (i : ℤ) := by
  rcases hi with rfl | rfl | rfl <;> exact ceil_rat_eq (by norm_num) (by norm_num)

private lemma ceil_pos_mul3_div4 (i : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    ⌈(((i : ℤ) * 3 : ℤ) : ℚ) / ((2 ^ 2 : ℕ) : ℚ)⌉ = (i : ℤ) := by
  rcases hi with rfl | rfl | rfl <;> exact ceil_rat_eq (by norm_num) (by norm_num)

/-- Unique totally ramified infinite place `Q_∞` of `Example56`. -/
def Q_infty : Place GF8 FunctionField :=
  ramifiedPlace (p := 2) (n := 2) 0 (zero_mem_poleIndexSet_iff.mpr (by rw [nZero_eq]; decide))

/-- Unique totally ramified finite place `Q_l` (`1 ≤ l ≤ 3`) of `Example56`. -/
def place (l : ℕ) (hl : l ∈ Finset.Icc 1 3) : Place GF8 FunctionField :=
  ramifiedPlace (p := 2) (n := 2) l (mem_poleIndexSet_of_mem_Icc hl)

/-- Weierstrass gap set `G(Q_∞) = {1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 17}` of `Example56`. -/
theorem weierstrassGaps_infty :
    Q_infty.weierstrassGaps = {1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 17} := by
  have hset := coe_weierstrassGaps_infty_separable_pos (K := GF8) (p := 2) (n := 2) (L := L)
    (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide)
  dsimp only at hset
  ext a
  rw [← Finset.mem_coe, Q_infty, hset, nZero_eq, sum_Icc_placeDeg_int_eq_three]
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  have hc1 := ceil_neg_mul3_div4 1 (Or.inl rfl)
  have hc2 := ceil_neg_mul3_div4 2 (Or.inr (Or.inl rfl))
  have hc3 := ceil_neg_mul3_div4 3 (Or.inr (Or.inr rfl))
  constructor
  · rintro ⟨i, ⟨hi1, hi3⟩, j, hjlo, hjhi, ha⟩
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · rw [hc1] at hjlo; omega
    · rw [hc2] at hjlo; omega
    · rw [hc3] at hjlo; omega
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by omega, -2, by rw [hc3]; omega, by omega, by omega⟩
    · exact ⟨2, by omega, -1, by rw [hc2]; omega, by omega, by omega⟩
    · exact ⟨1, by omega, 0, by rw [hc1]; omega, by omega, by omega⟩
    · exact ⟨3, by omega, -1, by rw [hc3]; omega, by omega, by omega⟩
    · exact ⟨2, by omega, 0, by rw [hc2]; omega, by omega, by omega⟩
    · exact ⟨1, by omega, 1, by rw [hc1]; omega, by omega, by omega⟩
    · exact ⟨3, by omega, 0, by rw [hc3]; omega, by omega, by omega⟩
    · exact ⟨2, by omega, 1, by rw [hc2]; omega, by omega, by omega⟩
    · exact ⟨1, by omega, 2, by rw [hc1]; omega, by omega, by omega⟩
    · exact ⟨3, by omega, 1, by rw [hc3]; omega, by omega, by omega⟩
    · exact ⟨2, by omega, 2, by rw [hc2]; omega, by omega, by omega⟩
    · exact ⟨3, by omega, 2, by rw [hc3]; omega, by omega, by omega⟩

/-- Multiplicity `m_{H(Q_∞)} = 4` of `Example56`. -/
theorem weierstrassMultiplicity_infty : Q_infty.weierstrassMultiplicity = 4 := by
  simpa [Q_infty] using weierstrassMultiplicity_infty_separable_pos_of_pos (K := GF8) (p := 2)
    (n := 2) (L := L) (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
    (mExp := mExp) (by rw [nZero_eq]; decide) (by decide)

/-- Frobenius number `F_{H(Q_∞)} = 17` of `Example56`. -/
theorem weierstrassFrobenius_infty : Q_infty.weierstrassFrobenius = 17 := by
  have h := weierstrassFrobenius_infty_separable_pos (K := GF8) (p := 2) (n := 2) (L := L)
    (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide)
  dsimp only at h
  rw [Q_infty, h, nZero_eq, sum_Icc_placeDeg_int_eq_three]
  norm_num

/-- Weierstrass gap set `G(Q_l) = {1, 2, 3, 5, 6, 7, 9, 10, 11, 14, 15, 19}` for `1 ≤ l ≤ 3`. -/
theorem weierstrassGaps_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (place l hl).weierstrassGaps = {1, 2, 3, 5, 6, 7, 9, 10, 11, 14, 15, 19} := by
  have hdl : placeDeg pPoly l = 1 :=
    placeDeg_eq (by rw [Finset.mem_Icc] at hl; simp; omega)
  have hset := coe_weierstrassGaps_ramifiedPlace_separable_pos (K := GF8) (p := 2) (n := 2)
    (L := L) (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
    (mExp := mExp) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) hl hdl
  dsimp only at hset
  ext a
  rw [← Finset.mem_coe, place, hset, nZero_eq, sum_Icc_placeDeg_int_eq_three]
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  have hc1 := ceil_pos_mul3_div4 1 (Or.inl rfl)
  have hc2 := ceil_pos_mul3_div4 2 (Or.inr (Or.inl rfl))
  have hc3 := ceil_pos_mul3_div4 3 (Or.inr (Or.inr rfl))
  constructor
  · rintro ⟨i, ⟨hi1, hi3⟩, j, hjhi, rfl⟩
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · rw [hc1] at hjhi; omega
    · rw [hc2] at hjhi; omega
    · rw [hc3] at hjhi; omega
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, 0, by rw [hc1]; omega, rfl⟩
    · exact ⟨2, by omega, 0, by rw [hc2]; omega, rfl⟩
    · exact ⟨3, by omega, 0, by rw [hc3]; omega, rfl⟩
    · exact ⟨1, by omega, 1, by rw [hc1]; omega, rfl⟩
    · exact ⟨2, by omega, 1, by rw [hc2]; omega, rfl⟩
    · exact ⟨3, by omega, 1, by rw [hc3]; omega, rfl⟩
    · exact ⟨1, by omega, 2, by rw [hc1]; omega, rfl⟩
    · exact ⟨2, by omega, 2, by rw [hc2]; omega, rfl⟩
    · exact ⟨3, by omega, 2, by rw [hc3]; omega, rfl⟩
    · exact ⟨2, by omega, 3, by rw [hc2]; omega, rfl⟩
    · exact ⟨3, by omega, 3, by rw [hc3]; omega, rfl⟩
    · exact ⟨3, by omega, 4, by rw [hc3]; omega, rfl⟩

/-- Multiplicity `m_{H(Q_l)} = 4` for `1 ≤ l ≤ 3`. -/
theorem weierstrassMultiplicity_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (place l hl).weierstrassMultiplicity = 4 := by
  have hdl : placeDeg pPoly l = 1 :=
    placeDeg_eq (by rw [Finset.mem_Icc] at hl; simp; omega)
  simpa [place] using weierstrassMultiplicity_ramifiedPlace_separable_pos (K := GF8) (p := 2)
    (n := 2) (L := L) (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
    (mExp := mExp) (by rw [nZero_eq]; decide) hl hdl

/-- Frobenius number `F_{H(Q_l)} = 19` for `1 ≤ l ≤ 3`. -/
theorem weierstrassFrobenius_place {l : ℕ} (hl : l ∈ Finset.Icc 1 3) :
    (place l hl).weierstrassFrobenius = 19 := by
  have hdl : placeDeg pPoly l = 1 :=
    placeDeg_eq (by rw [Finset.mem_Icc] at hl; simp; omega)
  have h := weierstrassFrobenius_ramifiedPlace_separable_pos (K := GF8) (p := 2) (n := 2)
    (L := L) (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
    (mExp := mExp) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) hl hdl
  dsimp only at h
  have hfl : ⌊((3 : ℤ) : ℚ) / ((2 ^ 2 : ℕ) : ℚ)⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [place, h, nZero_eq, sum_Icc_placeDeg_int_eq_three, hfl]
  norm_num

private lemma mem_ex56_two (i j₀ j₁ : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) (hjsum : j₀ + j₁ = 1 + i) :
    (∀ r₀ : Fin 2, 0 < (![j₀ * 4 + i, j₁ * 4 + i] : Fin 2 → ℕ) r₀) ∧
    ∃ i' : ℕ, i' ∈ Finset.Icc 1 (2 ^ 2 - 1) ∧ ∃ j : Fin 2 → ℕ,
      (((j 0 + j 1 : ℕ) : ℤ) = 1 + ⌈(((i' : ℤ) * 3 : ℤ) : ℚ) / ((2 ^ 2 : ℕ) : ℚ)⌉) ∧
      ∀ r₀ : Fin 2, (![j₀ * 4 + i, j₁ * 4 + i] : Fin 2 → ℕ) r₀ = j r₀ * 2 ^ 2 + i' :=
  ⟨fun r ↦ by fin_cases r <;> dsimp <;> omega, i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    ![j₀, j₁],
    by rw [ceil_pos_mul3_div4 i hi]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega,
    fun r ↦ by fin_cases r <;> rfl⟩

/-- Exact 12-tuple minimal generating set `Γ(Q_1, Q_2)` of `Example56`. -/
theorem multipointGamma_two :
    multipointGamma (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3)
        (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
        (ramifiedPlaceTuple (K := GF8) (p := 2) (n := 2) (L := L) (α := 1)
          (finIccPoleEmb (K := GF8) (s := 3) (r := 3) (pPoly := pPoly) (qPoly := qPoly)
            (nExp := nExp) (mExp := mExp) (t := 2) (by decide))) =
      {![1, 9], ![9, 1], ![5, 5], ![2, 14], ![14, 2], ![6, 10], ![10, 6],
       ![3, 19], ![19, 3], ![7, 15], ![15, 7], ![11, 11]} := by
  have hEq := multipointGamma_ramifiedPlace_separable_pos (K := GF8) (p := 2) (n := 2) (L := L)
    (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (t := 2) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) (by decide) (by decide)
    (fun i hi ↦ placeDeg_eq (by rw [Finset.mem_Icc] at hi; simp; omega))
  dsimp only at hEq
  have hsum : ∑ k ∈ Finset.Icc 3 3, (placeDeg pPoly k : ℤ) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton, placeDeg_eq (by decide)]; rfl
  rw [hEq, nZero_eq, hsum]
  clear hEq hsum
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨_, i, hi, j, hjsum, ha⟩
    have hi_b := Finset.mem_Icc.mp hi
    have ha0 := ha 0; have ha1 := ha 1
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · rw [ceil_pos_mul3_div4 1 (Or.inl rfl)] at hjsum
      rcases (by omega : j 0 = 0 ∨ j 0 = 2 ∨ j 0 = 1) with h0 | h0 | h0
      · exact Or.inl (fin2_eq (by omega) (by omega))
      · (iterate 1 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 2 right); left; exact fin2_eq (by omega) (by omega)
    · rw [ceil_pos_mul3_div4 2 (Or.inr (Or.inl rfl))] at hjsum
      rcases (by omega : j 0 = 0 ∨ j 0 = 3 ∨ j 0 = 1 ∨ j 0 = 2) with h0 | h0 | h0 | h0
      · (iterate 3 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 4 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 5 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 6 right); left; exact fin2_eq (by omega) (by omega)
    · rw [ceil_pos_mul3_div4 3 (Or.inr (Or.inr rfl))] at hjsum
      rcases (by omega : j 0 = 0 ∨ j 0 = 4 ∨ j 0 = 1 ∨ j 0 = 3 ∨ j 0 = 2) with
        h0 | h0 | h0 | h0 | h0
      · (iterate 7 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 8 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 9 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 10 right); left; exact fin2_eq (by omega) (by omega)
      · (iterate 11 right); exact fin2_eq (by omega) (by omega)
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_ex56_two 1 0 2 (Or.inl rfl) rfl
    · exact mem_ex56_two 1 2 0 (Or.inl rfl) rfl
    · exact mem_ex56_two 1 1 1 (Or.inl rfl) rfl
    · exact mem_ex56_two 2 0 3 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_two 2 3 0 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_two 2 1 2 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_two 2 2 1 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_two 3 0 4 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_two 3 4 0 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_two 3 1 3 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_two 3 3 1 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_two 3 2 2 (Or.inr (Or.inr rfl)) rfl

private lemma mem_ex56_three (i j₀ j₁ j₂ : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3)
    (hjsum : j₀ + j₁ + j₂ = i) :
    (∀ r₀ : Fin 3, 0 < (![j₀ * 4 + i, j₁ * 4 + i, j₂ * 4 + i] : Fin 3 → ℕ) r₀) ∧
    ∃ i' : ℕ, i' ∈ Finset.Icc 1 (2 ^ 2 - 1) ∧ ∃ j : Fin 3 → ℕ,
      (((j 0 + j 1 + j 2 : ℕ) : ℤ) = ⌈(((i' : ℤ) * 3 : ℤ) : ℚ) / ((2 ^ 2 : ℕ) : ℚ)⌉) ∧
      ∀ r₀ : Fin 3, (![j₀ * 4 + i, j₁ * 4 + i, j₂ * 4 + i] : Fin 3 → ℕ) r₀ = j r₀ * 2 ^ 2 + i' :=
  ⟨fun r ↦ by fin_cases r <;> dsimp <;> omega, i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    ![j₀, j₁, j₂],
    by rw [ceil_pos_mul3_div4 i hi]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega,
    fun r ↦ by fin_cases r <;> rfl⟩

/-- Exact 19-tuple minimal generating set `Γ(Q_1, Q_2, Q_3)` of `Example56`. -/
theorem multipointGamma_three :
    multipointGamma (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3)
        (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
        (ramifiedPlaceTuple (K := GF8) (p := 2) (n := 2) (L := L) (α := 1)
          (finIccPoleEmb (K := GF8) (s := 3) (r := 3) (pPoly := pPoly) (qPoly := qPoly)
            (nExp := nExp) (mExp := mExp) (t := 3) le_rfl)) =
      {![5, 1, 1], ![1, 5, 1], ![1, 1, 5],
       ![10, 2, 2], ![2, 10, 2], ![2, 2, 10], ![6, 6, 2], ![6, 2, 6], ![2, 6, 6],
       ![15, 3, 3], ![3, 15, 3], ![3, 3, 15], ![11, 7, 3], ![11, 3, 7],
       ![7, 11, 3], ![7, 3, 11], ![3, 11, 7], ![3, 7, 11], ![7, 7, 7]} := by
  have hEq := multipointGamma_ramifiedPlace_separable_pos (K := GF8) (p := 2) (n := 2) (L := L)
    (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (t := 3) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) (by decide) le_rfl
    (fun i hi ↦ placeDeg_eq (by rw [Finset.mem_Icc] at hi; simp; omega))
  dsimp only at hEq
  have hsum : ∑ k ∈ Finset.Icc 4 3, (placeDeg pPoly k : ℤ) = 0 := by
    rw [show Finset.Icc 4 3 = ∅ by decide, Finset.sum_empty]
  rw [hEq, nZero_eq, hsum]
  clear hEq hsum
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.sum_univ_three,
    zero_add]
  constructor
  · rintro ⟨_, i, hi, j, hjsum, ha⟩
    have hi_b := Finset.mem_Icc.mp hi
    have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · rw [ceil_pos_mul3_div4 1 (Or.inl rfl)] at hjsum
      rcases (by omega : j 0 = 1 ∨ j 0 = 0) with h0 | h0
      · exact Or.inl (fin3_eq (by omega) (by omega) (by omega))
      · rcases (by omega : j 1 = 1 ∨ j 1 = 0) with h1 | h1
        · (iterate 1 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 2 right); left; exact fin3_eq (by omega) (by omega) (by omega)
    · rw [ceil_pos_mul3_div4 2 (Or.inr (Or.inl rfl))] at hjsum
      rcases (by omega : j 0 = 2 ∨ j 0 = 1 ∨ j 0 = 0) with h0 | h0 | h0
      · (iterate 3 right); left; exact fin3_eq (by omega) (by omega) (by omega)
      · rcases (by omega : j 1 = 1 ∨ j 1 = 0) with h1 | h1
        · (iterate 6 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 7 right); left; exact fin3_eq (by omega) (by omega) (by omega)
      · rcases (by omega : j 1 = 2 ∨ j 1 = 1 ∨ j 1 = 0) with h1 | h1 | h1
        · (iterate 4 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 8 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 5 right); left; exact fin3_eq (by omega) (by omega) (by omega)
    · rw [ceil_pos_mul3_div4 3 (Or.inr (Or.inr rfl))] at hjsum
      rcases (by omega : j 0 = 3 ∨ j 0 = 2 ∨ j 0 = 1 ∨ j 0 = 0) with h0 | h0 | h0 | h0
      · (iterate 9 right); left; exact fin3_eq (by omega) (by omega) (by omega)
      · rcases (by omega : j 1 = 1 ∨ j 1 = 0) with h1 | h1
        · (iterate 12 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 13 right); left; exact fin3_eq (by omega) (by omega) (by omega)
      · rcases (by omega : j 1 = 2 ∨ j 1 = 1 ∨ j 1 = 0) with h1 | h1 | h1
        · (iterate 14 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 18 right); exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 15 right); left; exact fin3_eq (by omega) (by omega) (by omega)
      · rcases (by omega : j 1 = 3 ∨ j 1 = 2 ∨ j 1 = 1 ∨ j 1 = 0) with h1 | h1 | h1 | h1
        · (iterate 10 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 16 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 17 right); left; exact fin3_eq (by omega) (by omega) (by omega)
        · (iterate 11 right); left; exact fin3_eq (by omega) (by omega) (by omega)
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_ex56_three 1 1 0 0 (Or.inl rfl) rfl
    · exact mem_ex56_three 1 0 1 0 (Or.inl rfl) rfl
    · exact mem_ex56_three 1 0 0 1 (Or.inl rfl) rfl
    · exact mem_ex56_three 2 2 0 0 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_three 2 0 2 0 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_three 2 0 0 2 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_three 2 1 1 0 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_three 2 1 0 1 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_three 2 0 1 1 (Or.inr (Or.inl rfl)) rfl
    · exact mem_ex56_three 3 3 0 0 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 0 3 0 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 0 0 3 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 2 1 0 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 2 0 1 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 1 2 0 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 1 0 2 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 0 2 1 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 0 1 2 (Or.inr (Or.inr rfl)) rfl
    · exact mem_ex56_three 3 1 1 1 (Or.inr (Or.inr rfl)) rfl

/-- The tuple `(5, 1, 5)` does not lie in `Γ(Q_1, Q_2, Q_3)` of `Example56`. -/
theorem not_mem_multipointGamma_three_typo :
    (![5, 1, 5] : Fin 3 → ℕ) ∉
      multipointGamma (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3)
          (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
        (ramifiedPlaceTuple (K := GF8) (p := 2) (n := 2) (L := L) (α := 1)
          (finIccPoleEmb (K := GF8) (s := 3) (r := 3) (pPoly := pPoly) (qPoly := qPoly)
            (nExp := nExp) (mExp := mExp) (t := 3) le_rfl)) := by
  rw [multipointGamma_three]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  all_goals
    first
    | exact absurd (congrFun h 0) (by decide)
    | exact absurd (congrFun h 2) (by decide)

private lemma mem_ex56_infty_four (a : Fin 4 → ℕ) (i : ℕ) (j₀ j₁ j₂ j₃ : ℤ)
    (hi : i = 1 ∨ i = 2 ∨ i = 3)
    (hj0 : 1 - (i : ℤ) ≤ j₀) (hj1 : 0 ≤ j₁) (hj2 : 0 ≤ j₂) (hj3 : 0 ≤ j₃)
    (hjsum : j₀ + j₁ + j₂ + j₃ = 0)
    (h0 : (a 0 : ℤ) = j₀ * 4 + (i : ℤ) * 3)
    (h1 : (a 1 : ℤ) = j₁ * 4 + (i : ℤ))
    (h2 : (a 2 : ℤ) = j₂ * 4 + (i : ℤ))
    (h3 : (a 3 : ℤ) = j₃ * 4 + (i : ℤ)) :
    (∀ r₀ : Fin 4, 0 < a r₀) ∧ ∃ i' : ℕ, i' ∈ Finset.Icc 1 (2 ^ 2 - 1) ∧ ∃ j : Fin 4 → ℤ,
      ⌈((-(i' : ℤ) * 3 : ℤ) : ℚ) / ((2 ^ 2 : ℕ) : ℚ)⌉ ≤ j 0 ∧
      (∀ r₀ : Fin 4, r₀ ≠ 0 → 0 ≤ j r₀) ∧
      (∑ r₀ : Fin 4, j r₀ = 0) ∧
      (a 0 : ℤ) = j 0 * ((2 ^ 2 : ℕ) : ℤ) + (i' : ℤ) * 3 ∧
      ∀ r₀ : Fin 4, r₀ ≠ 0 → (a r₀ : ℤ) = j r₀ * ((2 ^ 2 : ℕ) : ℤ) + (i' : ℤ) := by
  refine ⟨fun r ↦ by fin_cases r <;> dsimp <;> omega, i,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ![j₀, j₁, j₂, j₃], ?_, ?_, ?_, ?_, ?_⟩
  · rw [ceil_neg_mul3_div4 i hi]; exact hj0
  · intro r hr; fin_cases r
    · exact absurd rfl hr
    · exact hj1
    · exact hj2
    · exact hj3
  · rw [Fin.sum_univ_four]; exact hjsum
  · simpa using h0
  · intro r hr; fin_cases r
    · exact absurd rfl hr
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-- Exact 15-tuple minimal generating set `Γ(Q_∞, Q_1, Q_2, Q_3)` of `Example56`. -/
theorem multipointGamma_infty_four :
    multipointGamma (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3)
        (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
        (ramifiedPlaceTuple (K := GF8) (p := 2) (n := 2) (L := L) (α := 1)
          (finZeroIccPoleEmb (K := GF8) (s := 3) (r := 3) (pPoly := pPoly) (qPoly := qPoly)
            (nExp := nExp) (mExp := mExp) (t := 3) le_rfl (by rw [nZero_eq]; decide))) =
      {![3, 1, 1, 1], ![2, 6, 2, 2], ![2, 2, 6, 2], ![2, 2, 2, 6], ![6, 2, 2, 2],
       ![1, 11, 3, 3], ![1, 3, 11, 3], ![1, 3, 3, 11], ![1, 7, 7, 3], ![1, 7, 3, 7],
       ![1, 3, 7, 7], ![5, 7, 3, 3], ![5, 3, 7, 3], ![5, 3, 3, 7], ![9, 3, 3, 3]} := by
  have hEq := multipointGamma_infty_separable_pos (K := GF8) (p := 2) (n := 2) (L := L) (s := 3)
    (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (t := 3) (fun _ _ ↦ rfl) (by rw [nZero_eq]; decide) (by decide) le_rfl
    (fun i hi ↦ placeDeg_eq (by rw [Finset.mem_Icc] at hi; simp; omega))
  dsimp only at hEq
  have hsum : ∑ k ∈ Finset.Icc 4 3, (placeDeg pPoly k : ℤ) = 0 := by
    rw [show Finset.Icc 4 3 = ∅ by decide, Finset.sum_empty]
  rw [hEq, nZero_eq, hsum]
  clear hEq hsum
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, i, hi, j, hj0, hjpos, hjsum, ha0, harest⟩
    have hi_b := Finset.mem_Icc.mp hi
    have hjsum4 : j 0 + j 1 + j 2 + j 3 = 0 := by rwa [Fin.sum_univ_four] at hjsum
    have hj1 : 0 ≤ j 1 := hjpos 1 (by decide)
    have hj2 : 0 ≤ j 2 := hjpos 2 (by decide)
    have hj3 : 0 ≤ j 3 := hjpos 3 (by decide)
    have ha1 := harest 1 (by decide)
    have ha2 := harest 2 (by decide)
    have ha3 := harest 3 (by decide)
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · rw [ceil_neg_mul3_div4 1 (Or.inl rfl)] at hj0
      exact Or.inl (fin4_eq (by omega) (by omega) (by omega) (by omega))
    · rw [ceil_neg_mul3_div4 2 (Or.inr (Or.inl rfl))] at hj0
      rcases (by omega : j 0 = -1 ∨ j 0 = 0) with h0 | h0
      · rcases (by omega : j 1 = 1 ∨ j 1 = 0) with h1 | h1
        · (iterate 1 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
        · rcases (by omega : j 2 = 1 ∨ j 2 = 0) with h2 | h2
          · (iterate 2 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
          · (iterate 3 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
      · (iterate 4 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
    · rw [ceil_neg_mul3_div4 3 (Or.inr (Or.inr rfl))] at hj0
      rcases (by omega : j 0 = -2 ∨ j 0 = -1 ∨ j 0 = 0) with h0 | h0 | h0
      · rcases (by omega : j 1 = 2 ∨ j 1 = 1 ∨ j 1 = 0) with h1 | h1 | h1
        · (iterate 5 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
        · rcases (by omega : j 2 = 1 ∨ j 2 = 0) with h2 | h2
          · (iterate 8 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
          · (iterate 9 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
        · rcases (by omega : j 2 = 2 ∨ j 2 = 1 ∨ j 2 = 0) with h2 | h2 | h2
          · (iterate 6 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
          · (iterate 10 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
          · (iterate 7 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
      · rcases (by omega : j 1 = 1 ∨ j 1 = 0) with h1 | h1
        · (iterate 11 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
        · rcases (by omega : j 2 = 1 ∨ j 2 = 0) with h2 | h2
          · (iterate 12 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
          · (iterate 13 right); left; exact fin4_eq (by omega) (by omega) (by omega) (by omega)
      · (iterate 14 right); exact fin4_eq (by omega) (by omega) (by omega) (by omega)
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_ex56_infty_four _ 1 0 0 0 0 (Or.inl rfl) (by decide) (by decide) (by decide)
        (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 2 (-1) 1 0 0 (Or.inr (Or.inl rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 2 (-1) 0 1 0 (Or.inr (Or.inl rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 2 (-1) 0 0 1 (Or.inr (Or.inl rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 2 0 0 0 0 (Or.inr (Or.inl rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-2) 2 0 0 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-2) 0 2 0 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-2) 0 0 2 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-2) 1 1 0 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-2) 1 0 1 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-2) 0 1 1 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-1) 1 0 0 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-1) 0 1 0 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 (-1) 0 0 1 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl
    · exact mem_ex56_infty_four _ 3 0 0 0 0 (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by decide) (by decide) rfl rfl rfl rfl rfl

/-- The unscaled evaluation `(5, 6, 2, 2)` at `i = 2, j_0 = -1, j_1 = 1, j_2 = j_3 = 0`
does not lie in `Γ(Q_∞, Q_1, Q_2, Q_3)` of `Example56`. -/
theorem not_mem_multipointGamma_infty_four_unscaled :
    (![5, 6, 2, 2] : Fin 4 → ℕ) ∉
      multipointGamma (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3)
          (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
        (ramifiedPlaceTuple (K := GF8) (p := 2) (n := 2) (L := L) (α := 1)
          (finZeroIccPoleEmb (K := GF8) (s := 3) (r := 3) (pPoly := pPoly) (qPoly := qPoly)
            (nExp := nExp) (mExp := mExp) (t := 3) le_rfl (by rw [nZero_eq]; decide))) := by
  rw [multipointGamma_infty_four]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  all_goals
    first
    | exact absurd (congrFun h 0) (by decide)
    | exact absurd (congrFun h 1) (by decide)

private lemma four_zero_mem_semigroup_two :
    (![4, 0] : Fin 2 → ℕ) ∈
      multipointWeierstrassSemigroup (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L)
        (s := 3) (r := 3) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
        ![place 1 (by decide), place 2 (by decide)] := by
  let hF := isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3) (α := 1)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  have hmem4 : 4 ∈ (place 1 (by decide)).weierstrassSemigroup := by
    rw [← weierstrassMultiplicity_place (by decide : 1 ∈ Finset.Icc 1 3),
      Place.weierstrassMultiplicity_def]
    exact AddSubmonoid.numericalMultiplicity_mem
      ((place 1 (by decide)).isNumericalSemigroup_weierstrassSemigroup hF
        (isIntegrallyClosedIn (p := 2) (n := 2)))
  obtain ⟨z, hz⟩ := ((place 1 (by decide)).isPoleNumber_iff_exists_poles_eq hF 4).mp
    (Place.mem_weierstrassSemigroup_iff.mp hmem4)
  refine mem_multipointWeierstrassSemigroup_iff.mpr ⟨z, hz.trans ?_⟩
  rw [multipointWeierstrassDivisor_def, Fin.sum_univ_two]
  simp

/-- On `Example56`, `![4, 0]` is minimal in fiber `0` of `H(Q_1, Q_2)`. -/
theorem isMinimalInFiber_zero_four_zero :
    IsMinimalInFiber (multipointWeierstrassSemigroup
      (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3) (α := 1)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      ![place 1 (by decide), place 2 (by decide)]) 0 ![4, 0] := by
  refine isMinimalInFiber_iff.mpr ⟨four_zero_mem_semigroup_two, fun b _ hb0 hble ↦ ?_⟩
  have hb1 : b 1 = 0 := Nat.eq_zero_of_le_zero (hble 1)
  exact fin2_eq hb0 hb1

/-- On `Example56`, `![4, 0]` is not minimal in fiber `1` of `H(Q_1, Q_2)`, witnessing that
fiber-minimality equivalence across coordinates requires strictly positive tuples. -/
theorem not_isMinimalInFiber_one_four_zero :
    ¬ IsMinimalInFiber (multipointWeierstrassSemigroup
      (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3) (α := 1)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      ![place 1 (by decide), place 2 (by decide)]) 1 ![4, 0] := fun hmin ↦ by
  have hEq := (isMinimalInFiber_iff.mp hmin).2 0
    (zero_mem_multipointWeierstrassSemigroup _ _) rfl fun r ↦ by fin_cases r <;> decide
  exact absurd (congrFun hEq 0) (by decide)

/-- On `Example56`, the zero tuple `0 : Fin 2 → ℕ` is minimal in every fiber of `H(Q_1, Q_2)`. -/
theorem isMinimalInFiber_zero_tuple (i : Fin 2) :
    IsMinimalInFiber (multipointWeierstrassSemigroup
      (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3) (α := 1)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      ![place 1 (by decide), place 2 (by decide)]) i 0 :=
  isMinimalInFiber_iff.mpr ⟨zero_mem_multipointWeierstrassSemigroup _ _,
    fun _ _ _ hble ↦ le_antisymm hble (fun _ ↦ Nat.zero_le _)⟩

/-- On `Example56`, the zero tuple `0` satisfies the two-place Riemann–Roch dimension equations
`A.dim = (A - Q_i).dim + 1 = (A - Q_i - Q_j).dim + 1` for all `i ≠ j`. -/
theorem dim_sub_ofPoint_eq_sub_two_zero_tuple (i j : Fin 2) :
    let P : Fin 2 → Place GF8 FunctionField := ![place 1 (by decide), place 2 (by decide)]
    let A := multipointWeierstrassDivisor P 0
    A.dim = (A - WeilDivisor.ofPoint (P i)).dim + 1 ∧
      A.dim = (A - WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint (P j)).dim + 1 := by
  intro P A
  let hF := isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3) (α := 1)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  have hPdeg : ∀ r : Fin 2, (P r).degree = 1 := fun r ↦ by
    fin_cases r
    · exact (degree_ramifiedPlace 1 _).trans (placeDeg_eq (by decide))
    · exact (degree_ramifiedPlace 2 _).trans (placeDeg_eq (by decide))
  have hPinj : Function.Injective P := fun a b hEq ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (ramifiedPlace_injective (p := 2) (n := 2) _ _ hEq) (by decide)
    · exact absurd (ramifiedPlace_injective (p := 2) (n := 2) _ _ hEq) (by decide)
    · rfl
  have h1 : A.dim = (A - WeilDivisor.ofPoint (P i)).dim + 1 :=
    dim_multipointWeierstrassDivisor_eq_add_one_of_mem hF hPinj hPdeg
      (zero_mem_multipointWeierstrassSemigroup hF P) i
  have hdeg1 : (A - WeilDivisor.ofPoint (P i)).degree < 0 := by
    change (multipointWeierstrassDivisor P 0 - WeilDivisor.ofPoint (P i)).degree < 0
    rw [multipointWeierstrassDivisor_zero, Divisor.degree_sub, Divisor.degree_zero,
      Divisor.degree_ofPoint, hPdeg i]; omega
  have hdeg2 : (A - WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint (P j)).degree < 0 := by
    change (multipointWeierstrassDivisor P 0 - WeilDivisor.ofPoint (P i) -
      WeilDivisor.ofPoint (P j)).degree < 0
    rw [multipointWeierstrassDivisor_zero, Divisor.degree_sub, Divisor.degree_sub,
      Divisor.degree_zero, Divisor.degree_ofPoint, Divisor.degree_ofPoint, hPdeg i, hPdeg j]
    omega
  have hd1 : (A - WeilDivisor.ofPoint (P i)).dim = 0 :=
    (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF _).mpr
      (riemannRochSpace_eq_bot_of_degree_neg hF hdeg1)
  have hd2 : (A - WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint (P j)).dim = 0 :=
    (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF _).mpr
      (riemannRochSpace_eq_bot_of_degree_neg hF hdeg2)
  exact ⟨h1, by omega⟩

/-- `0` is not a Weierstrass gap at `Q_1` on `Example56`. -/
theorem not_isGap_zero_place : ¬ (place 1 (by decide)).IsGap 0 :=
  (place 1 (by decide)).not_isGap_zero

/-- The zero tuple `0 : Fin 2 → ℕ` does not belong to `multipointGamma` at `![Q_1, Q_2]` on
`Example56`. -/
theorem zero_notMem_multipointGamma_two :
    (0 : Fin 2 → ℕ) ∉ multipointGamma
      (isFunctionField (K := GF8) (p := 2) (n := 2) (L := L) (s := 3) (r := 3) (α := 1)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      ![place 1 (by decide), place 2 (by decide)] := fun hmem ↦
  Nat.lt_irrefl 0 (((mem_multipointGamma_iff_of_two_le _ (by decide)).mp hmem).1 0)

end Example56

/-! ### 3. Corollary 5.4 and Erratum 3 Disproof on `Prop53Counterexample` (`y^3 - y = x^2`) -/

namespace Prop53Counterexample

/-- On `y^3 - y = x^2` over `𝔽₃` (`s = 0`, `p^n = 3`, `n_0 = 2`), `H(Q_∞) = ⟨3, 2⟩`. -/
theorem weierstrassSemigroup_Q0 : Q₀.weierstrassSemigroup = AddSubmonoid.closure {3, 2} := by
  have h := weierstrassSemigroup_infty_of_s_eq_zero (K := ZMod 3) (p := 3) (n := 1) (L := L)
    (s := 0) (r := 1) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) rfl
  dsimp only at h
  rw [Q₀_def, h, nZero_eq]
  rfl

/-- `H(Q_∞)` is symmetric on `y^3 - y = x^2` over `𝔽₃`. -/
theorem isSymmetricWeierstrass_Q0 : Q₀.IsSymmetricWeierstrass :=
  isSymmetricWeierstrass_infty_of_s_eq_zero (K := ZMod 3) (p := 3) (n := 1) (L := L) (s := 0)
    (r := 1) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) rfl

/-- On `y^3 - y = x^2` over `𝔽₃` (`s = 0, n_0 = 2 < 3`), `m_{H(Q_∞)} = 2`. -/
theorem weierstrassMultiplicity_Q0 : Q₀.weierstrassMultiplicity = 2 := by
  have h := weierstrassMultiplicity_infty_separable_pos (K := ZMod 3) (p := 3) (n := 1) (L := L)
    (s := 0) (r := 1) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (by rw [nZero_eq]; decide)
  rw [Q₀_def, h, nZero_eq]
  decide

/-- On `y^3 - y = x^2` over `𝔽₃`, `m_{H(Q_∞)} ≠ 3 ^ 1`, showing that `m_{H(Q_∞)} = p^n` fails
when `s = 0` and `n_0 < p^n`. -/
theorem weierstrassMultiplicity_Q0_ne_pow : Q₀.weierstrassMultiplicity ≠ 3 ^ 1 := by
  rw [weierstrassMultiplicity_Q0]; decide

/-- Frobenius number of `H(Q_∞)` on `y^3 - y = x^2` over `𝔽₃`: `F_{H(Q_∞)} = 1`. -/
theorem weierstrassFrobenius_Q0 : Q₀.weierstrassFrobenius = 1 := by
  have h := weierstrassFrobenius_infty_separable_pos (K := ZMod 3) (p := 3) (n := 1) (L := L)
    (s := 0) (r := 1) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (fun _ hi ↦ by rw [Finset.mem_Icc] at hi; omega) (by rw [nZero_eq]; decide)
  dsimp only at h
  rw [Q₀_def, h, nZero_eq, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
  norm_num

/-- Gap set of `Q_∞` on `y^3 - y = x^2` over `𝔽₃`: `G(Q_∞) = {1}`. -/
theorem weierstrassGaps_Q0 : Q₀.weierstrassGaps = {1} := by
  have hset := coe_weierstrassGaps_infty_separable_pos (K := ZMod 3) (p := 3) (n := 1) (L := L)
    (s := 0) (r := 1) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    (fun _ hi ↦ by rw [Finset.mem_Icc] at hi; omega) (by rw [nZero_eq]; decide)
  dsimp only at hset
  have hc1 : ⌈((-((1 : ℕ) : ℤ) * 2 : ℤ) : ℚ) / ((3 ^ 1 : ℕ) : ℚ)⌉ = 0 :=
    ceil_rat_eq (by norm_num) (by norm_num)
  have hc2 : ⌈((-((2 : ℕ) : ℤ) * 2 : ℤ) : ℚ) / ((3 ^ 1 : ℕ) : ℚ)⌉ = -1 :=
    ceil_rat_eq (by norm_num) (by norm_num)
  ext a
  rw [← Finset.mem_coe, Q₀_def, hset, nZero_eq, show Finset.Icc 1 0 = ∅ by decide,
    Finset.sum_empty]
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, j, hjlo, hjhi, ha⟩
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [hc1] at hjlo; omega
    · rw [hc2] at hjlo; omega
  · rintro rfl
    exact ⟨2, by omega, -1, by rw [hc2], by omega, by omega⟩

end Prop53Counterexample

end Papers.arxiv_2605_29311

end
