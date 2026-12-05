module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_09943.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Multiplicative Cosets, Norm Fibers, and Square–Parity Intersections

This module formalizes the first part of Section 3.2 (*Intersection formulas and vanishing
polynomials*) of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of
finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard Lean axioms.

Over a quadratic finite field `K` of cardinality `Fintype.card K = q ^ 2`, we define and establish
the partition and intersection structure of multiplicative `𝔽_q*`-cosets and relative norm fibers:
* `cosetM K q δ = {x ∈ K | x ≠ 0 ∧ x ^ (q - 1) = δ}` (`M_δ`) for `δ ∈ unitNormSet K q`, together
  with the partition of `unitNormSet K q` into squares `unitNormEven K q` (`U_0`) and nonsquares
  `unitNormOdd K q` (`U_1`);
* `normFiberU K q ν = {x ∈ K | x ≠ 0 ∧ x ^ (q + 1) = ν}` (`𝒰_ν`) for `ν ∈ fqUnitSet K q`, together
  with the partition of `fqUnitSet K q` into squares `fqSquareUnits K q` and nonsquares
  `fqNonsquareUnits K q`;
* exact coset descriptions, cardinalities, pairwise intersection counts `|𝒰_ν ∩ M_δ| ∈ {0, 2}` both
  in intrinsic square/nonsquare form and in primitive-generator power form, and the square
  characterization `isSquare_of_mem_normFiberU_iff`.

## Main declarations

* `Papers.arxiv_2609_09943.cosetM`, `Papers.arxiv_2609_09943.normFiberU`,
  `Papers.arxiv_2609_09943.fqSquareUnits`, `Papers.arxiv_2609_09943.fqNonsquareUnits`,
  `Papers.arxiv_2609_09943.unitNormEven`, `Papers.arxiv_2609_09943.unitNormOdd`:
  multiplicative cosets `M_δ`, norm fibers `𝒰_ν`, square/nonsquare subsets of `𝔽_q*`, and even/odd
  power subsets `U_0, U_1` of `U`.
* `Papers.arxiv_2609_09943.self_ne_neg_of_ne_zero`,
  `Papers.arxiv_2609_09943.mul_half_sub_one_eq_of_odd`,
  `Papers.arxiv_2609_09943.neg_one_eq_pow_half_of_orderOf`: odd-characteristic negation
  separation, half-exponent arithmetic identities, and `((g : K) ^ (q - 1)) ^ ((q + 1) / 2) = -1`
  for primitive generators.
* `Papers.arxiv_2609_09943.cosetM_pow_sub_one_eq_image`,
  `Papers.arxiv_2609_09943.cosetM_zpow_sub_one_eq_image`,
  `Papers.arxiv_2609_09943.normFiberU_pow_add_one_eq_image`,
  `Papers.arxiv_2609_09943.normFiberU_zpow_add_one_eq_image`,
  `Papers.arxiv_2609_09943.card_cosetM`, `Papers.arxiv_2609_09943.card_normFiberU`,
  `Papers.arxiv_2609_09943.card_normFiberU_inter_cosetM_generator`,
  `Papers.arxiv_2609_09943.card_normFiberU_inter_cosetM_generator_int`,
  `Papers.arxiv_2609_09943.card_normFiberU_inter_cosetM_of_square_even`,
  `Papers.arxiv_2609_09943.card_normFiberU_inter_cosetM_of_nonsquare_odd`,
  `Papers.arxiv_2609_09943.normFiberU_inter_cosetM_of_square_odd`,
  `Papers.arxiv_2609_09943.normFiberU_inter_cosetM_of_nonsquare_even`,
  `Papers.arxiv_2609_09943.isSquare_of_mem_normFiberU_iff`,
  `Papers.arxiv_2609_09943.card_image_normFiberU_squares_and_nonsquares`:
  coset descriptions, partitions of `K \ {0}`, intersection cardinalities `|𝒰_ν ∩ M_δ| ∈ {0, 2}`,
  and square/nonsquare characterizations.

## Source correspondence

* `hu-ji-2026.tex`, Section 3.2 (lines 315–355) and Section 3.3
  (`U_0, U_1` definition, lines 465–470):
  Lemma 3.5 ↔
  `cosetM_pow_sub_one_eq_image`, `cosetM_zpow_sub_one_eq_image`, `disjoint_cosetM`,
  `biUnion_cosetM_unitNormSet`, `card_cosetM`, `normFiberU_pow_add_one_eq_image`,
  `normFiberU_zpow_add_one_eq_image`, `disjoint_normFiberU`, `biUnion_normFiberU_fqUnitSet`,
  `card_normFiberU`, `unitNormSet_inter_fqUnitSet`, `card_normFiberU_inter_cosetM_generator`,
  `card_normFiberU_inter_cosetM_generator_int`,
  `card_normFiberU_inter_cosetM_of_square_even`, `card_normFiberU_inter_cosetM_of_nonsquare_odd`,
  `normFiberU_inter_cosetM_of_square_odd`, `normFiberU_inter_cosetM_of_nonsquare_even`,
  `isSquare_of_mem_normFiberU_iff`, `card_fqSquareUnits`, `card_fqNonsquareUnits`,
  `card_image_normFiberU_squares_and_nonsquares`, `card_unitNormEven`, `card_unitNormOdd`.

## Formalization notes

None.
-/

public section
noncomputable section
open Polynomial
namespace Papers.arxiv_2609_09943

/-! ### Multiplicative cosets `cosetM`, norm fibers `normFiberU`, and square/nonsquare subsets -/

/-- The multiplicative `𝔽_q*`-coset `M_δ = {x ∈ K | x ≠ 0 ∧ x ^ (q - 1) = δ}` associated to `δ`. -/
def cosetM (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (δ : K) : Finset K :=
  Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ (q - 1) = δ
/-- Defining equation for `cosetM`. -/
theorem cosetM_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (δ : K) :
    cosetM K q δ = Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ (q - 1) = δ := (rfl)

/-- The relative norm fiber `𝒰_ν = {x ∈ K | x ≠ 0 ∧ x ^ (q + 1) = ν}` associated to `ν`. -/
def normFiberU (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ν : K) : Finset K :=
  Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ (q + 1) = ν
/-- Defining equation for `normFiberU`. -/
theorem normFiberU_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ν : K) :
    normFiberU K q ν = Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ (q + 1) = ν := (rfl)

/-- The subset of squares in `fqUnitSet K q = 𝔽_q*`. -/
def fqSquareUnits (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) : Finset K :=
  (fqUnitSet K q).filter fun ν : K ↦ ∃ y ∈ fqUnitSet K q, y ^ 2 = ν
/-- Defining equation for `fqSquareUnits`. -/
theorem fqSquareUnits_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    fqSquareUnits K q =
      (fqUnitSet K q).filter fun ν : K ↦ ∃ y ∈ fqUnitSet K q, y ^ 2 = ν := (rfl)

/-- The subset of nonsquares in `fqUnitSet K q = 𝔽_q*`. -/
def fqNonsquareUnits (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) : Finset K :=
  fqUnitSet K q \ fqSquareUnits K q
/-- Defining equation for `fqNonsquareUnits`. -/
theorem fqNonsquareUnits_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    fqNonsquareUnits K q = fqUnitSet K q \ fqSquareUnits K q := (rfl)

/-- The index-`2` subgroup `U_0 = {δ ∈ U | ∃ u ∈ U, u ^ 2 = δ}` of squares in `unitNormSet K q`. -/
def unitNormEven (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) : Finset K :=
  (unitNormSet K q).filter fun δ : K ↦ ∃ u ∈ unitNormSet K q, u ^ 2 = δ
/-- Defining equation for `unitNormEven`. -/
theorem unitNormEven_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    unitNormEven K q =
      (unitNormSet K q).filter fun δ : K ↦ ∃ u ∈ unitNormSet K q, u ^ 2 = δ := (rfl)

/-- The coset `U_1 = U \ U_0` of nonsquares in `unitNormSet K q`. -/
def unitNormOdd (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) : Finset K :=
  unitNormSet K q \ unitNormEven K q
/-- Defining equation for `unitNormOdd`. -/
theorem unitNormOdd_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    unitNormOdd K q = unitNormSet K q \ unitNormEven K q := (rfl)

section
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Membership in `cosetM K q δ` is equivalent to `x ≠ 0 ∧ x ^ (q - 1) = δ`. -/
@[simp, grind =] theorem mem_cosetM {δ x : K} : x ∈ cosetM K q δ ↔ x ≠ 0 ∧ x ^ (q - 1) = δ := by
  simp [cosetM]
/-- Every `cosetM K q δ` is contained in `Finset.univ.erase 0`. -/
theorem subset_univ_erase_zero_cosetM (δ : K) :
    cosetM K q δ ⊆ (Finset.univ : Finset K).erase 0 :=
  fun x hx ↦ Finset.mem_erase.mpr ⟨(mem_cosetM.mp hx).1, Finset.mem_univ x⟩
/-- Zero never belongs to `cosetM K q δ`. -/
theorem zero_notMem_cosetM (δ : K) : (0 : K) ∉ cosetM K q δ := by simp [mem_cosetM]

/-- Membership in `normFiberU K q ν` is equivalent to `x ≠ 0 ∧ x ^ (q + 1) = ν`. -/
@[simp, grind =] theorem mem_normFiberU {ν x : K} :
    x ∈ normFiberU K q ν ↔ x ≠ 0 ∧ x ^ (q + 1) = ν := by simp [normFiberU]
/-- Every `normFiberU K q ν` is contained in `Finset.univ.erase 0`. -/
theorem subset_univ_erase_zero_normFiberU (ν : K) :
    normFiberU K q ν ⊆ (Finset.univ : Finset K).erase 0 :=
  fun x hx ↦ Finset.mem_erase.mpr ⟨(mem_normFiberU.mp hx).1, Finset.mem_univ x⟩
/-- Zero never belongs to `normFiberU K q ν`. -/
theorem zero_notMem_normFiberU (ν : K) : (0 : K) ∉ normFiberU K q ν := by simp [mem_normFiberU]

/-- Membership in `fqSquareUnits K q` is equivalent to `ν ∈ fqUnitSet K q` and being a square in
`fqUnitSet K q`. -/
@[simp, grind =] theorem mem_fqSquareUnits {ν : K} :
    ν ∈ fqSquareUnits K q ↔ ν ∈ fqUnitSet K q ∧ ∃ y ∈ fqUnitSet K q, y ^ 2 = ν := by
  simp [fqSquareUnits]
/-- `fqSquareUnits K q` is a subset of `fqUnitSet K q`. -/
theorem fqSquareUnits_subset_fqUnitSet : fqSquareUnits K q ⊆ fqUnitSet K q :=
  Finset.filter_subset _ _
/-- Membership in `fqNonsquareUnits K q` is `ν ∈ fqUnitSet K q ∧ ν ∉ fqSquareUnits K q`. -/
@[simp, grind =] theorem mem_fqNonsquareUnits {ν : K} :
    ν ∈ fqNonsquareUnits K q ↔ ν ∈ fqUnitSet K q ∧ ν ∉ fqSquareUnits K q := by
  simp [fqNonsquareUnits]
/-- `fqNonsquareUnits K q` is a subset of `fqUnitSet K q`. -/
theorem fqNonsquareUnits_subset_fqUnitSet : fqNonsquareUnits K q ⊆ fqUnitSet K q :=
  Finset.sdiff_subset
/-- `fqSquareUnits K q` and `fqNonsquareUnits K q` are disjoint. -/
theorem disjoint_fqSquareUnits_fqNonsquareUnits :
    Disjoint (fqSquareUnits K q) (fqNonsquareUnits K q) := Finset.disjoint_sdiff

/-- Membership in `unitNormEven K q` is equivalent to `δ ∈ unitNormSet K q` and being a square in
`unitNormSet K q`. -/
@[simp, grind =] theorem mem_unitNormEven {δ : K} :
    δ ∈ unitNormEven K q ↔ δ ∈ unitNormSet K q ∧ ∃ u ∈ unitNormSet K q, u ^ 2 = δ := by
  simp [unitNormEven]
/-- `unitNormEven K q` is a subset of `unitNormSet K q`. -/
theorem unitNormEven_subset_unitNormSet : unitNormEven K q ⊆ unitNormSet K q :=
  Finset.filter_subset _ _
/-- Membership in `unitNormOdd K q` is `δ ∈ unitNormSet K q ∧ δ ∉ unitNormEven K q`. -/
@[simp, grind =] theorem mem_unitNormOdd {δ : K} :
    δ ∈ unitNormOdd K q ↔ δ ∈ unitNormSet K q ∧ δ ∉ unitNormEven K q := by simp [unitNormOdd]
/-- `unitNormOdd K q` is a subset of `unitNormSet K q`. -/
theorem unitNormOdd_subset_unitNormSet : unitNormOdd K q ⊆ unitNormSet K q := Finset.sdiff_subset
/-- `unitNormEven K q` and `unitNormOdd K q` are disjoint. -/
theorem disjoint_unitNormEven_unitNormOdd :
    Disjoint (unitNormEven K q) (unitNormOdd K q) := Finset.disjoint_sdiff

/-! ### Multiplicative cosets and norm fibers: partitions and intersections -/

/-- If `g ≠ 0`, `cosetM K q ((g ^ (q - 1)) ^ j)` equals `(fqUnitSet K q).image (g ^ j * ·)`. -/
theorem cosetM_pow_sub_one_eq_image (hK : Fintype.card K = q ^ 2) {g : K} (hg : g ≠ 0) (j : ℕ) :
    cosetM K q ((g ^ (q - 1)) ^ j) = (fqUnitSet K q).image (fun y ↦ g ^ j * y) := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hgj0 : g ^ j ≠ 0 := pow_ne_zero j hg
  ext x
  simp only [mem_cosetM, Finset.mem_image, mem_fqUnitSet_iff_pow_sub_one hK]
  constructor
  · rintro ⟨_, hxpow⟩
    refine ⟨x / g ^ j, ?_, mul_div_cancel₀ x hgj0⟩
    rw [div_pow, hxpow, ← pow_mul, mul_comm (q - 1) j, pow_mul,
      div_self (pow_ne_zero (q - 1) hgj0)]
  · rintro ⟨y, hypow, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hypow; exact zero_ne_one hypow
    exact ⟨mul_ne_zero hgj0 hy0, by rw [mul_pow, hypow, mul_one, ← pow_mul, mul_comm j, pow_mul]⟩

/-- Distinct parameters `δ₁ ≠ δ₂` give disjoint multiplicative cosets `cosetM K q δ₁` and
`cosetM K q δ₂`. -/
theorem disjoint_cosetM {δ₁ δ₂ : K} (h : δ₁ ≠ δ₂) :
    Disjoint (cosetM K q δ₁) (cosetM K q δ₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    h ((mem_cosetM.mp hx₁).2.symm.trans (mem_cosetM.mp hx₂).2)

/-- As `δ` ranges over `unitNormSet K q`, `cosetM K q δ` partitions `Finset.univ.erase 0`. -/
theorem biUnion_cosetM_unitNormSet (hK : Fintype.card K = q ^ 2) :
    (unitNormSet K q).biUnion (cosetM K q) = (Finset.univ : Finset K).erase 0 := by
  ext x
  simp only [Finset.mem_biUnion, mem_unitNormSet, mem_cosetM, Finset.mem_erase, Finset.mem_univ,
    and_true]
  exact ⟨fun ⟨_, _, hx0, _⟩ ↦ hx0,
    fun hx0 ↦ ⟨x ^ (q - 1), by rw [← pow_mul]; exact pow_q_sub_one_mul_q_add_one_eq_one hK hx0,
      hx0, rfl⟩⟩

/-- For every `δ ∈ unitNormSet K q`, `(cosetM K q δ).card = q - 1`. -/
theorem card_cosetM (hK : Fintype.card K = q ^ 2) {δ : K} (hδ : δ ∈ unitNormSet K q) :
    (cosetM K q δ).card = q - 1 := by
  obtain ⟨g, hg0, rfl⟩ := exists_pow_sub_one_eq_of_mem_unitNormSet hK hδ
  have h1 : cosetM K q (g ^ (q - 1)) = (fqUnitSet K q).image (fun y ↦ g ^ 1 * y) := by
    simpa using cosetM_pow_sub_one_eq_image hK hg0 1
  rw [h1, Finset.card_image_of_injective _ (mul_right_injective₀ (by simpa using hg0)),
    card_fqUnitSet hK]

/-- If `g ≠ 0`, `normFiberU K q ((g ^ (q + 1)) ^ i)` equals `(unitNormSet K q).image (g ^ i * ·)`.
-/
theorem normFiberU_pow_add_one_eq_image {g : K} (hg : g ≠ 0) (i : ℕ) :
    normFiberU K q ((g ^ (q + 1)) ^ i) = (unitNormSet K q).image (fun z ↦ g ^ i * z) := by
  have hgi0 : g ^ i ≠ 0 := pow_ne_zero i hg
  ext x
  simp only [mem_normFiberU, Finset.mem_image, mem_unitNormSet]
  constructor
  · rintro ⟨_, hxpow⟩
    refine ⟨x / g ^ i, ?_, mul_div_cancel₀ x hgi0⟩
    rw [div_pow, hxpow, ← pow_mul, mul_comm (q + 1) i, pow_mul,
      div_self (pow_ne_zero (q + 1) hgi0)]
  · rintro ⟨z, hzpow, rfl⟩
    have hz0 : z ≠ 0 := ne_zero_of_mem_unitNormSet (mem_unitNormSet.mpr hzpow)
    exact ⟨mul_ne_zero hgi0 hz0, by rw [mul_pow, hzpow, mul_one, ← pow_mul, mul_comm i, pow_mul]⟩

/-- Distinct parameters `ν₁ ≠ ν₂` give disjoint norm fibers `normFiberU K q ν₁` and
`normFiberU K q ν₂`. -/
theorem disjoint_normFiberU {ν₁ ν₂ : K} (h : ν₁ ≠ ν₂) :
    Disjoint (normFiberU K q ν₁) (normFiberU K q ν₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    h ((mem_normFiberU.mp hx₁).2.symm.trans (mem_normFiberU.mp hx₂).2)

/-- As `ν` ranges over `fqUnitSet K q`, `normFiberU K q ν` partitions `Finset.univ.erase 0`. -/
theorem biUnion_normFiberU_fqUnitSet (hK : Fintype.card K = q ^ 2) :
    (fqUnitSet K q).biUnion (normFiberU K q) = (Finset.univ : Finset K).erase 0 := by
  ext x
  simp only [Finset.mem_biUnion, mem_fqUnitSet_iff_pow_sub_one hK, mem_normFiberU,
    Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨_, _, hx0, _⟩ ↦ hx0,
    fun hx0 ↦ ⟨x ^ (q + 1),
      by rw [← pow_mul, mul_comm]; exact pow_q_sub_one_mul_q_add_one_eq_one hK hx0, hx0, rfl⟩⟩

/-- For every `ν ∈ fqUnitSet K q`, `(normFiberU K q ν).card = q + 1`. -/
theorem card_normFiberU (hK : Fintype.card K = q ^ 2) {ν : K} (hν : ν ∈ fqUnitSet K q) :
    (normFiberU K q ν).card = q + 1 := by
  have ⟨hν0, hνq⟩ := mem_fqUnitSet.mp hν
  obtain ⟨g, hg0, rfl⟩ := FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero
    (Nat.card_eq_fintype_card.trans hK) hνq hν0
  have h1 : normFiberU K q (g ^ (q + 1)) = (unitNormSet K q).image (fun z ↦ g ^ 1 * z) := by
    simpa using normFiberU_pow_add_one_eq_image hg0 1
  rw [h1, Finset.card_image_of_injective _ (mul_right_injective₀ (by simpa using hg0)),
    card_unitNormSet hK]

/-- For odd `q` on `K` of cardinality `q ^ 2`, `unitNormSet K q ∩ fqUnitSet K q = {1, -1}`. -/
theorem unitNormSet_inter_fqUnitSet (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    unitNormSet K q ∩ fqUnitSet K q = {1, -1} := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  ext x
  simp only [Finset.mem_inter, mem_unitNormSet, mem_fqUnitSet_iff_pow_sub_one hK,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← show q - 1 + 2 = q + 1 by omega, pow_add, h2, one_mul] at h1
    exact sq_eq_one_iff.mp h1
  · rintro (rfl | rfl)
    · exact ⟨one_pow _, one_pow _⟩
    · refine ⟨(hq.add_odd odd_one).neg_one_pow, ?_⟩
      obtain ⟨k, rfl⟩ := hq
      rw [show 2 * k + 1 - 1 = 2 * k by omega, pow_mul, neg_one_sq, one_pow]

private lemma card_filter_pow_eq_le_univ {n : ℕ} (hn : 0 < n) (b : K) :
    ({x ∈ (Finset.univ : Finset K) | x ^ n = b}).card ≤ n := by
  have hne : (X ^ n - C b : K[X]) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn b
  refine (Polynomial.card_le_degree_of_subset_roots (p := (X ^ n - C b : K[X]))
    fun x hx ↦ ?_).trans (by simp : (X ^ n - C b : K[X]).natDegree = n).le
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, (Finset.mem_filter.mp hx).2,
    sub_self]

omit [DecidableEq K] in
/-- For odd `q` on `K` of cardinality `q ^ 2`, every nonzero `x : K` satisfies `x ≠ -x`. -/
theorem self_ne_neg_of_ne_zero (hq : Odd q) (hK : Fintype.card K = q ^ 2) {x : K}
    (hx : x ≠ 0) : x ≠ -x := by
  intro h
  apply two_ne_zero_of_odd hq hK
  apply mul_right_cancel₀ hx
  rw [two_mul, zero_mul]; nth_rw 2 [h]; exact add_neg_cancel x

private lemma even_pow_roots_squares (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {m : ℕ} (hm : 0 < m) {G : Finset K}
    (hG : ∀ x : K, x ∈ G ↔ x ^ (2 * m) = 1) (hG_card : G.card = 2 * m) :
    (G.filter fun y : K ↦ ∃ x ∈ G, x ^ 2 = y).card = m ∧
    (G \ G.filter fun y : K ↦ ∃ x ∈ G, x ^ 2 = y).card = m ∧
    (∀ y : K, y ∈ G.filter (fun y : K ↦ ∃ x ∈ G, x ^ 2 = y) ↔ y ^ m = 1) ∧
    (∀ y : K, y ∈ G \ G.filter (fun y : K ↦ ∃ x ∈ G, x ^ 2 = y) ↔ y ^ m = -1) := by
  let S : Finset K := G.filter fun y : K ↦ ∃ x ∈ G, x ^ 2 = y
  have hS_img : G.image (fun x : K ↦ x ^ 2) = S := by
    ext y; simp only [S, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨(hG (x ^ 2)).mpr ?_, x, hx, rfl⟩,
      fun ⟨_, x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
    rw [← pow_mul, mul_comm 2 (2 * m), pow_mul, (hG x).mp hx, one_pow]
  have hfib : ∀ y ∈ S, ({z ∈ G | z ^ 2 = y}).card = 2 := by
    intro y hy
    obtain ⟨_, x, hxG, rfl⟩ := Finset.mem_filter.mp hy
    have hx_pow : x ^ (2 * m) = 1 := (hG x).mp hxG
    have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hx_pow; exact zero_ne_one hx_pow
    have hneg_xG : -x ∈ G := by rw [hG, pow_mul, neg_sq, ← pow_mul, hx_pow]
    have hset : {z ∈ G | z ^ 2 = x ^ 2} = ({x, -x} : Finset K) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        sq_eq_sq_iff_eq_or_eq_neg]
      exact ⟨fun h ↦ h.2, by rintro (rfl | rfl) <;> [exact ⟨hxG, Or.inl rfl⟩;
        exact ⟨hneg_xG, Or.inr rfl⟩]⟩
    rw [hset, Finset.card_pair (self_ne_neg_of_ne_zero hq hK hx0)]
  have hsum : G.card = ∑ y ∈ S, ({z ∈ G | z ^ 2 = y}).card := by
    rw [← hS_img]; exact Finset.card_eq_sum_card_image (f := fun x : K ↦ x ^ 2) G
  have hS_card : S.card = m := by
    rw [hG_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum; omega
  have hS_sub : S ⊆ {y ∈ (Finset.univ : Finset K) | y ^ m = 1} := fun y hy ↦ by
    obtain ⟨_, x, hxG, rfl⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← pow_mul, (hG x).mp hxG]⟩
  have hS_eq : S = {y ∈ (Finset.univ : Finset K) | y ^ m = 1} :=
    Finset.eq_of_subset_of_card_le hS_sub
      ((card_filter_pow_eq_le_univ hm 1).trans hS_card.symm.le)
  have hS_iff : ∀ y : K, y ∈ S ↔ y ^ m = 1 := fun y ↦ by rw [hS_eq, Finset.mem_filter]; simp
  have hG_sdiff_card : (G \ S).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hG_card, hS_card]; omega
  refine ⟨hS_card, hG_sdiff_card, hS_iff, fun y ↦ ?_⟩
  rw [Finset.mem_sdiff, hS_iff]
  have hne : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd hq hK
  refine ⟨fun ⟨hyG, hne1⟩ ↦ ?_, fun hm1 ↦
    ⟨(hG y).mpr (by rw [mul_comm, pow_mul, hm1, neg_one_sq]), by rw [hm1]; exact hne⟩⟩
  have hsq : (y ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m 2, (hG y).mp hyG]
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

private lemma fqUnitSet_squares_info (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    (fqSquareUnits K q).card = (q - 1) / 2 ∧
    (fqNonsquareUnits K q).card = (q - 1) / 2 ∧
    (∀ ν : K, ν ∈ fqSquareUnits K q ↔ ν ^ ((q - 1) / 2) = 1) ∧
    (∀ ν : K, ν ∈ fqNonsquareUnits K q ↔ ν ^ ((q - 1) / 2) = -1) := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  have ⟨k, hqk⟩ := hq
  have hm : 0 < (q - 1) / 2 := by omega
  have h2m : 2 * ((q - 1) / 2) = q - 1 := by omega
  exact even_pow_roots_squares hq hK hm
    (fun x ↦ by rw [h2m, mem_fqUnitSet_iff_pow_sub_one hK]) (by rw [h2m, card_fqUnitSet hK])

private lemma unitNormSet_squares_info (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    (unitNormEven K q).card = (q + 1) / 2 ∧
    (unitNormOdd K q).card = (q + 1) / 2 ∧
    (∀ δ : K, δ ∈ unitNormEven K q ↔ δ ^ ((q + 1) / 2) = 1) ∧
    (∀ δ : K, δ ∈ unitNormOdd K q ↔ δ ^ ((q + 1) / 2) = -1) := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  have ⟨k, hqk⟩ := hq
  have hm : 0 < (q + 1) / 2 := by omega
  have h2m : 2 * ((q + 1) / 2) = q + 1 := by omega
  exact even_pow_roots_squares hq hK hm
    (fun x ↦ by rw [h2m, mem_unitNormSet]) (by rw [h2m, card_unitNormSet hK])

/-- For odd `q` on `K` of cardinality `q ^ 2`, `ν ∈ fqSquareUnits K q ↔ ν ^ ((q - 1) / 2) = 1`. -/
theorem mem_fqSquareUnits_iff_pow (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ν : K} :
    ν ∈ fqSquareUnits K q ↔ ν ^ ((q - 1) / 2) = 1 := (fqUnitSet_squares_info hq hK).2.2.1 ν
/-- For odd `q` on `K` of cardinality `q ^ 2`, `ν ∈ fqNonsquareUnits K q ↔ ν ^ ((q - 1) / 2) = -1`.
-/
theorem mem_fqNonsquareUnits_iff_pow (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ν : K} :
    ν ∈ fqNonsquareUnits K q ↔ ν ^ ((q - 1) / 2) = -1 := (fqUnitSet_squares_info hq hK).2.2.2 ν
/-- For odd `q` on `K` of cardinality `q ^ 2`, `δ ∈ unitNormEven K q ↔ δ ^ ((q + 1) / 2) = 1`. -/
theorem mem_unitNormEven_iff_pow (hq : Odd q) (hK : Fintype.card K = q ^ 2) {δ : K} :
    δ ∈ unitNormEven K q ↔ δ ^ ((q + 1) / 2) = 1 := (unitNormSet_squares_info hq hK).2.2.1 δ
/-- For odd `q` on `K` of cardinality `q ^ 2`, `δ ∈ unitNormOdd K q ↔ δ ^ ((q + 1) / 2) = -1`. -/
theorem mem_unitNormOdd_iff_pow (hq : Odd q) (hK : Fintype.card K = q ^ 2) {δ : K} :
    δ ∈ unitNormOdd K q ↔ δ ^ ((q + 1) / 2) = -1 := (unitNormSet_squares_info hq hK).2.2.2 δ

/-- For odd `q` on `K` of cardinality `q ^ 2`, `(fqSquareUnits K q).card = (q - 1) / 2`. -/
theorem card_fqSquareUnits (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    (fqSquareUnits K q).card = (q - 1) / 2 := (fqUnitSet_squares_info hq hK).1
/-- For odd `q` on `K` of cardinality `q ^ 2`, `(fqNonsquareUnits K q).card = (q - 1) / 2`. -/
theorem card_fqNonsquareUnits (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    (fqNonsquareUnits K q).card = (q - 1) / 2 := (fqUnitSet_squares_info hq hK).2.1
/-- For odd `q` on `K` of cardinality `q ^ 2`, `(unitNormEven K q).card = (q + 1) / 2`. -/
theorem card_unitNormEven (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    (unitNormEven K q).card = (q + 1) / 2 := (unitNormSet_squares_info hq hK).1
/-- For odd `q` on `K` of cardinality `q ^ 2`, `(unitNormOdd K q).card = (q + 1) / 2`. -/
theorem card_unitNormOdd (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    (unitNormOdd K q).card = (q + 1) / 2 := (unitNormSet_squares_info hq hK).2.1

omit [Field K] [Fintype K] [DecidableEq K] in
/-- Half-exponent product identities for odd `q`:
`(q + 1) * ((q - 1) / 2) = (q - 1) * ((q + 1) / 2) = (q ^ 2 - 1) / 2` and
`2 * ((q ^ 2 - 1) / 2) = q ^ 2 - 1`. -/
theorem mul_half_sub_one_eq_of_odd (hq : Odd q) :
    (q + 1) * ((q - 1) / 2) = (q - 1) * ((q + 1) / 2) ∧
    (q + 1) * ((q - 1) / 2) = (q ^ 2 - 1) / 2 ∧
    2 * ((q ^ 2 - 1) / 2) = q ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hq
  have h0 : 2 * k + 1 - 1 = 2 * k := Nat.add_sub_cancel _ _
  have h1 : (2 * k) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h3 : (2 * k + 1) ^ 2 - 1 = 2 * ((2 * k + 2) * k) := by
    calc (2 * k + 1) ^ 2 - 1 = 2 * ((2 * k + 2) * k) + 1 - 1 := by congr 1; ring
      _ = 2 * ((2 * k + 2) * k) := Nat.add_sub_cancel _ _
  have h4 : ((2 * k + 1) ^ 2 - 1) / 2 = (2 * k + 2) * k := by
    rw [h3]; exact Nat.mul_div_right _ (by decide)
  rw [h0, h1, h2, h4, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma card_normFiberU_inter_cosetM_eq_two_of_mem (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ν δ x : K}
    (hx : x ∈ normFiberU K q ν ∩ cosetM K q δ) :
    (normFiberU K q ν ∩ cosetM K q δ).card = 2 := by
  obtain ⟨hx0, hxν⟩ := mem_normFiberU.mp (Finset.mem_inter.mp hx).1
  obtain ⟨_, hxδ⟩ := mem_cosetM.mp (Finset.mem_inter.mp hx).2
  have hset : normFiberU K q ν ∩ cosetM K q δ = ({x, -x} : Finset K) := by
    ext y
    simp only [Finset.mem_inter, mem_normFiberU, mem_cosetM, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hyν⟩, ⟨_, hyδ⟩⟩
      have hmem : y / x ∈ unitNormSet K q ∩ fqUnitSet K q := by
        rw [Finset.mem_inter, mem_unitNormSet, mem_fqUnitSet_iff_pow_sub_one hK, div_pow, div_pow,
          hyν, hxν, hyδ, hxδ, div_self (by rw [← hxν]; exact pow_ne_zero _ hx0),
          div_self (by rw [← hxδ]; exact pow_ne_zero _ hx0)]
        exact ⟨rfl, rfl⟩
      rwa [unitNormSet_inter_fqUnitSet hq hK, Finset.mem_insert, Finset.mem_singleton,
        div_eq_iff hx0, div_eq_iff hx0, one_mul, neg_one_mul] at hmem
    · have hneg1_add : (-1 : K) ^ (q + 1) = 1 := (hq.add_odd odd_one).neg_one_pow
      have hneg1_sub : (-1 : K) ^ (q - 1) = 1 := by
        have ⟨k, hqk⟩ := hq
        rw [show q - 1 = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
      rintro (rfl | rfl)
      · exact ⟨⟨hx0, hxν⟩, ⟨hx0, hxδ⟩⟩
      · exact ⟨⟨neg_ne_zero.mpr hx0, by rw [neg_eq_neg_one_mul, mul_pow, hneg1_add, one_mul, hxν]⟩,
          ⟨neg_ne_zero.mpr hx0, by rw [neg_eq_neg_one_mul, mul_pow, hneg1_sub, one_mul, hxδ]⟩⟩
  rw [hset, Finset.card_pair (self_ne_neg_of_ne_zero hq hK hx0)]

private lemma card_normFiberU_inter_cosetM_le_two (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    (ν δ : K) : (normFiberU K q ν ∩ cosetM K q δ).card ≤ 2 := by
  by_cases hne : (normFiberU K q ν ∩ cosetM K q δ).Nonempty
  · obtain ⟨x, hx⟩ := hne; rw [card_normFiberU_inter_cosetM_eq_two_of_mem hq hK hx]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- When `ν ∈ fqSquareUnits K q` and `δ ∈ unitNormOdd K q`,
`normFiberU K q ν ∩ cosetM K q δ = ∅`. -/
theorem normFiberU_inter_cosetM_of_square_odd (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ν δ : K} (hν : ν ∈ fqSquareUnits K q) (hδ : δ ∈ unitNormOdd K q) :
    normFiberU K q ν ∩ cosetM K q δ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxν : x ^ (q + 1) = ν := (mem_normFiberU.mp (Finset.mem_inter.mp hx).1).2
  have hxδ : x ^ (q - 1) = δ := (mem_cosetM.mp (Finset.mem_inter.mp hx).2).2
  have heq : ν ^ ((q - 1) / 2) = δ ^ ((q + 1) / 2) := by
    rw [← hxν, ← hxδ, ← pow_mul, ← pow_mul, (mul_half_sub_one_eq_of_odd hq).1]
  rw [(mem_fqSquareUnits_iff_pow hq hK).mp hν, (mem_unitNormOdd_iff_pow hq hK).mp hδ] at heq
  exact neg_one_ne_one_of_odd hq hK heq.symm

/-- When `ν ∈ fqNonsquareUnits K q` and `δ ∈ unitNormEven K q`,
`normFiberU K q ν ∩ cosetM K q δ = ∅`. -/
theorem normFiberU_inter_cosetM_of_nonsquare_even (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ν δ : K} (hν : ν ∈ fqNonsquareUnits K q) (hδ : δ ∈ unitNormEven K q) :
    normFiberU K q ν ∩ cosetM K q δ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxν : x ^ (q + 1) = ν := (mem_normFiberU.mp (Finset.mem_inter.mp hx).1).2
  have hxδ : x ^ (q - 1) = δ := (mem_cosetM.mp (Finset.mem_inter.mp hx).2).2
  have heq : ν ^ ((q - 1) / 2) = δ ^ ((q + 1) / 2) := by
    rw [← hxν, ← hxδ, ← pow_mul, ← pow_mul, (mul_half_sub_one_eq_of_odd hq).1]
  rw [(mem_fqNonsquareUnits_iff_pow hq hK).mp hν, (mem_unitNormEven_iff_pow hq hK).mp hδ] at heq
  exact neg_one_ne_one_of_odd hq hK heq

private lemma sum_card_normFiberU_inter_cosetM_unitNormSet (hK : Fintype.card K = q ^ 2)
    {ν : K} (hν : ν ∈ fqUnitSet K q) :
    ∑ δ ∈ unitNormSet K q, (normFiberU K q ν ∩ cosetM K q δ).card = q + 1 := by
  have hbi :
      (unitNormSet K q).biUnion (fun δ ↦ normFiberU K q ν ∩ cosetM K q δ) =
        normFiberU K q ν := by
    rw [← Finset.inter_biUnion, biUnion_cosetM_unitNormSet hK,
      Finset.inter_eq_left.mpr (subset_univ_erase_zero_normFiberU ν)]
  have hpw : Set.PairwiseDisjoint (unitNormSet K q : Set K)
      (fun δ ↦ normFiberU K q ν ∩ cosetM K q δ) :=
    fun _ _ _ _ hne ↦ (disjoint_cosetM hne).mono inf_le_right inf_le_right
  rw [← Finset.card_biUnion hpw, hbi, card_normFiberU hK hν]

omit [Field K] [Fintype K] [DecidableEq K] in
private lemma eq_two_of_sum_eq_card_mul_two {S : Finset K} {f : K → ℕ}
    (hle : ∀ x ∈ S, f x ≤ 2) (hsum : ∑ x ∈ S, f x = S.card * 2) {x : K} (hx : x ∈ S) :
    f x = 2 := by
  have hdiff_sum : ∑ y ∈ S, (2 - f y) = 0 := by
    have hadd : (∑ y ∈ S, (2 - f y)) + ∑ y ∈ S, f y = S.card * 2 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ y ∈ S, (2 - f y + f y)
          = ∑ _y ∈ S, 2 := Finset.sum_congr rfl fun y hy ↦ Nat.sub_add_cancel (hle y hy)
        _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hle0 : 2 - f x ≤ 0 :=
    hdiff_sum ▸ Finset.single_le_sum (f := fun y ↦ 2 - f y) (fun _ _ ↦ Nat.zero_le _) hx
  have hle2 := hle x hx
  omega

/-- When `ν ∈ fqSquareUnits K q` and `δ ∈ unitNormEven K q`,
`(normFiberU K q ν ∩ cosetM K q δ).card = 2`. -/
theorem card_normFiberU_inter_cosetM_of_square_even (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ν δ : K} (hν : ν ∈ fqSquareUnits K q) (hδ : δ ∈ unitNormEven K q) :
    (normFiberU K q ν ∩ cosetM K q δ).card = 2 := by
  have hsum_all :=
    sum_card_normFiberU_inter_cosetM_unitNormSet hK (fqSquareUnits_subset_fqUnitSet hν)
  have hunion : unitNormEven K q ∪ unitNormOdd K q = unitNormSet K q :=
    Finset.union_sdiff_of_subset unitNormEven_subset_unitNormSet
  rw [← hunion, Finset.sum_union disjoint_unitNormEven_unitNormOdd] at hsum_all
  have hodd_zero : ∑ δ' ∈ unitNormOdd K q, (normFiberU K q ν ∩ cosetM K q δ').card = 0 :=
    Finset.sum_eq_zero fun δ' hδ' ↦ by
      rw [normFiberU_inter_cosetM_of_square_odd hq hK hν hδ', Finset.card_empty]
  rw [hodd_zero, add_zero] at hsum_all
  have hcard_even : (unitNormEven K q).card * 2 = q + 1 := by
    rw [card_unitNormEven hq hK]; obtain ⟨k, rfl⟩ := hq; omega
  exact eq_two_of_sum_eq_card_mul_two
    (fun δ' _ ↦ card_normFiberU_inter_cosetM_le_two hq hK ν δ')
    (hsum_all.trans hcard_even.symm) hδ

/-- When `ν ∈ fqNonsquareUnits K q` and `δ ∈ unitNormOdd K q`,
`(normFiberU K q ν ∩ cosetM K q δ).card = 2`. -/
theorem card_normFiberU_inter_cosetM_of_nonsquare_odd (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ν δ : K} (hν : ν ∈ fqNonsquareUnits K q) (hδ : δ ∈ unitNormOdd K q) :
    (normFiberU K q ν ∩ cosetM K q δ).card = 2 := by
  have hsum_all :=
    sum_card_normFiberU_inter_cosetM_unitNormSet hK (fqNonsquareUnits_subset_fqUnitSet hν)
  have hunion : unitNormEven K q ∪ unitNormOdd K q = unitNormSet K q :=
    Finset.union_sdiff_of_subset unitNormEven_subset_unitNormSet
  rw [← hunion, Finset.sum_union disjoint_unitNormEven_unitNormOdd] at hsum_all
  have heven_zero : ∑ δ' ∈ unitNormEven K q, (normFiberU K q ν ∩ cosetM K q δ').card = 0 :=
    Finset.sum_eq_zero fun δ' hδ' ↦ by
      rw [normFiberU_inter_cosetM_of_nonsquare_even hq hK hν hδ', Finset.card_empty]
  rw [heven_zero, zero_add] at hsum_all
  have hcard_odd : (unitNormOdd K q).card * 2 = q + 1 := by
    rw [card_unitNormOdd hq hK]; obtain ⟨k, rfl⟩ := hq; omega
  exact eq_two_of_sum_eq_card_mul_two
    (fun δ' _ ↦ card_normFiberU_inter_cosetM_le_two hq hK ν δ')
    (hsum_all.trans hcard_odd.symm) hδ

omit [DecidableEq K] in
private lemma generator_pow_half_card_sub_one (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) :
    (g : K) ^ ((q ^ 2 - 1) / 2) = -1 := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  have h2m : 2 * ((q ^ 2 - 1) / 2) = q ^ 2 - 1 := (mul_half_sub_one_eq_of_odd hq).2.2
  have hm_pos : 0 < (q ^ 2 - 1) / 2 := by have : 9 ≤ q ^ 2 := by nlinarith
                                          omega
  have hsq : ((g : K) ^ ((q ^ 2 - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, h2m, ← hg, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
      Units.val_one]
  have hne1 : (g : K) ^ ((q ^ 2 - 1) / 2) ≠ 1 := by
    intro h1
    have hg1 : g ^ ((q ^ 2 - 1) / 2) = 1 := Units.ext (by simpa using h1)
    have hdvd : orderOf g ∣ (q ^ 2 - 1) / 2 := orderOf_dvd_iff_pow_eq_one.mpr hg1
    rw [hg] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

omit [DecidableEq K] in
private lemma generator_rho_pow_half (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (j : ℕ) :
    (((g : K) ^ (q - 1)) ^ j) ^ ((q + 1) / 2) = (-1 : K) ^ j := by
  calc (((g : K) ^ (q - 1)) ^ j) ^ ((q + 1) / 2)
      = ((g : K) ^ ((q - 1) * ((q + 1) / 2))) ^ j := by
          simp only [← pow_mul, mul_assoc, mul_comm]
    _ = ((g : K) ^ ((q ^ 2 - 1) / 2)) ^ j := by
          rw [← (mul_half_sub_one_eq_of_odd hq).1, (mul_half_sub_one_eq_of_odd hq).2.1]
    _ = (-1 : K) ^ j := by rw [generator_pow_half_card_sub_one hq hK hg]

omit [DecidableEq K] in
/-- For odd `q` and a primitive generator `g : Kˣ` of order `q ^ 2 - 1`, raising
`(g : K) ^ (q - 1)` to `(q + 1) / 2` yields `-1`. -/
theorem neg_one_eq_pow_half_of_orderOf (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) :
    ((g : K) ^ (q - 1)) ^ ((q + 1) / 2) = -1 := by
  simpa using generator_rho_pow_half hq hK hg 1

omit [DecidableEq K] in
private lemma generator_xi_pow_half (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (i : ℕ) :
    (((g : K) ^ (q + 1)) ^ i) ^ ((q - 1) / 2) = (-1 : K) ^ i := by
  calc (((g : K) ^ (q + 1)) ^ i) ^ ((q - 1) / 2)
      = ((g : K) ^ ((q + 1) * ((q - 1) / 2))) ^ i := by
          simp only [← pow_mul, mul_assoc, mul_comm]
    _ = ((g : K) ^ ((q ^ 2 - 1) / 2)) ^ i := by rw [(mul_half_sub_one_eq_of_odd hq).2.1]
    _ = (-1 : K) ^ i := by rw [generator_pow_half_card_sub_one hq hK hg]

/-- For `orderOf g = q ^ 2 - 1`, `((g : K) ^ (q - 1)) ^ j ∈ unitNormEven K q ↔ Even j`. -/
theorem pow_mem_unitNormEven_iff_even (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (j : ℕ) :
    ((g : K) ^ (q - 1)) ^ j ∈ unitNormEven K q ↔ Even j := by
  rw [mem_unitNormEven_iff_pow hq hK, generator_rho_pow_half hq hK hg j]
  rcases Nat.even_or_odd j with hj | hj
  · simp [hj, hj.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr hj, hj.neg_one_pow, neg_one_ne_one_of_odd hq hK]
/-- For `orderOf g = q ^ 2 - 1`, `((g : K) ^ (q - 1)) ^ j ∈ unitNormOdd K q ↔ Odd j`. -/
theorem pow_mem_unitNormOdd_iff_odd (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (j : ℕ) :
    ((g : K) ^ (q - 1)) ^ j ∈ unitNormOdd K q ↔ Odd j := by
  rw [mem_unitNormOdd_iff_pow hq hK, generator_rho_pow_half hq hK hg j]
  rcases Nat.even_or_odd j with hj | hj
  · simp [Nat.not_odd_iff_even.mpr hj, hj.neg_one_pow, (neg_one_ne_one_of_odd hq hK).symm]
  · simp [hj, hj.neg_one_pow]
/-- For `orderOf g = q ^ 2 - 1`, `((g : K) ^ (q + 1)) ^ i ∈ fqSquareUnits K q ↔ Even i`. -/
theorem pow_mem_fqSquareUnits_iff_even (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (i : ℕ) :
    ((g : K) ^ (q + 1)) ^ i ∈ fqSquareUnits K q ↔ Even i := by
  rw [mem_fqSquareUnits_iff_pow hq hK, generator_xi_pow_half hq hK hg i]
  rcases Nat.even_or_odd i with hi | hi
  · simp [hi, hi.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr hi, hi.neg_one_pow, neg_one_ne_one_of_odd hq hK]
/-- For `orderOf g = q ^ 2 - 1`, `((g : K) ^ (q + 1)) ^ i ∈ fqNonsquareUnits K q ↔ Odd i`. -/
theorem pow_mem_fqNonsquareUnits_iff_odd (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (i : ℕ) :
    ((g : K) ^ (q + 1)) ^ i ∈ fqNonsquareUnits K q ↔ Odd i := by
  rw [mem_fqNonsquareUnits_iff_pow hq hK, generator_xi_pow_half hq hK hg i]
  rcases Nat.even_or_odd i with hi | hi
  · simp [Nat.not_odd_iff_even.mpr hi, hi.neg_one_pow, (neg_one_ne_one_of_odd hq hK).symm]
  · simp [hi, hi.neg_one_pow]

/-- For `orderOf g = q ^ 2 - 1`, `|𝒰_{ξ^i} ∩ M_{ρ^j}|` equals `2` when `i % 2 = j % 2` and `0`
otherwise. -/
theorem card_normFiberU_inter_cosetM_generator (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (i j : ℕ) :
    (normFiberU K q (((g : K) ^ (q + 1)) ^ i) ∩
      cosetM K q (((g : K) ^ (q - 1)) ^ j)).card =
      if i % 2 = j % 2 then 2 else 0 := by
  rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj
  · have hmod : i % 2 = j % 2 := by rw [Nat.even_iff.mp hi, Nat.even_iff.mp hj]
    simp only [hmod, ↓reduceIte]
    exact card_normFiberU_inter_cosetM_of_square_even hq hK
      ((pow_mem_fqSquareUnits_iff_even hq hK hg i).mpr hi)
      ((pow_mem_unitNormEven_iff_even hq hK hg j).mpr hj)
  · have hmod : i % 2 ≠ j % 2 := by rw [Nat.even_iff.mp hi, Nat.odd_iff.mp hj]; decide
    simp only [hmod, ↓reduceIte]
    rw [normFiberU_inter_cosetM_of_square_odd hq hK
      ((pow_mem_fqSquareUnits_iff_even hq hK hg i).mpr hi)
      ((pow_mem_unitNormOdd_iff_odd hq hK hg j).mpr hj), Finset.card_empty]
  · have hmod : i % 2 ≠ j % 2 := by rw [Nat.odd_iff.mp hi, Nat.even_iff.mp hj]; decide
    simp only [hmod, ↓reduceIte]
    rw [normFiberU_inter_cosetM_of_nonsquare_even hq hK
      ((pow_mem_fqNonsquareUnits_iff_odd hq hK hg i).mpr hi)
      ((pow_mem_unitNormEven_iff_even hq hK hg j).mpr hj), Finset.card_empty]
  · have hmod : i % 2 = j % 2 := by rw [Nat.odd_iff.mp hi, Nat.odd_iff.mp hj]
    simp only [hmod, ↓reduceIte]
    exact card_normFiberU_inter_cosetM_of_nonsquare_odd hq hK
      ((pow_mem_fqNonsquareUnits_iff_odd hq hK hg i).mpr hi)
      ((pow_mem_unitNormOdd_iff_odd hq hK hg j).mpr hj)

/-- For odd `q` and any `x ∈ normFiberU K q ν`, `IsSquare x ↔ ν ∈ fqSquareUnits K q`. -/
theorem isSquare_of_mem_normFiberU_iff (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ν x : K} (hx : x ∈ normFiberU K q ν) :
    IsSquare x ↔ ν ∈ fqSquareUnits K q := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  have h2m : 2 * ((q ^ 2 - 1) / 2) = q ^ 2 - 1 := (mul_half_sub_one_eq_of_odd hq).2.2
  have hm : 0 < (q ^ 2 - 1) / 2 := by
    have : 9 ≤ q ^ 2 := by nlinarith
    omega
  let G : Finset K := (Finset.univ : Finset K).erase 0
  have hG : ∀ z : K, z ∈ G ↔ z ^ (2 * ((q ^ 2 - 1) / 2)) = 1 := fun z ↦ by
    rw [Finset.mem_erase, and_iff_left (Finset.mem_univ z), h2m, ← hK]
    refine ⟨FiniteField.pow_card_sub_one_eq_one z, ?_⟩
    rintro hpow rfl; rw [zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  have hcard : G.card = 2 * ((q ^ 2 - 1) / 2) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hK, h2m]
  have hS_iff := (even_pow_roots_squares hq hK hm hG hcard).2.2.1 x
  obtain ⟨hx0, hxν⟩ := mem_normFiberU.mp hx
  have hsq_iff : IsSquare x ↔ x ∈ G.filter (fun y : K ↦ ∃ z ∈ G, z ^ 2 = y) := by
    rw [Finset.mem_filter, Finset.mem_erase, IsSquare]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨_, r, _, hr⟩ ↦ ⟨r, by rw [← hr, sq]⟩⟩
    subst hr
    exact ⟨⟨hx0, Finset.mem_univ _⟩, r,
      Finset.mem_erase.mpr ⟨left_ne_zero_of_mul hx0, Finset.mem_univ _⟩, sq r⟩
  rw [hsq_iff, hS_iff, mem_fqSquareUnits_iff_pow hq hK,
    ← (mul_half_sub_one_eq_of_odd hq).2.1, pow_mul, hxν]

/-- If `g ≠ 0` and `j : ℤ`, `cosetM K q ((g ^ (q - 1)) ^ j)` equals
`(fqUnitSet K q).image (g ^ j * ·)`. -/
theorem cosetM_zpow_sub_one_eq_image (hK : Fintype.card K = q ^ 2) {g : K} (hg : g ≠ 0) (j : ℤ) :
    cosetM K q ((g ^ (q - 1)) ^ j) = (fqUnitSet K q).image (fun y ↦ g ^ j * y) := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hgj0 : g ^ j ≠ 0 := zpow_ne_zero j hg
  ext x
  simp only [mem_cosetM, Finset.mem_image, mem_fqUnitSet_iff_pow_sub_one hK]
  constructor
  · rintro ⟨_, hxpow⟩
    refine ⟨x / g ^ j, ?_, mul_div_cancel₀ x hgj0⟩
    rw [div_pow, hxpow, ← zpow_natCast (g ^ j), ← zpow_mul, mul_comm j ((q - 1 : ℕ) : ℤ),
      zpow_mul, zpow_natCast, div_self (zpow_ne_zero j (pow_ne_zero (q - 1) hg))]
  · rintro ⟨y, hypow, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hypow; exact zero_ne_one hypow
    refine ⟨mul_ne_zero hgj0 hy0, ?_⟩
    rw [mul_pow, hypow, mul_one, ← zpow_natCast (g ^ j), ← zpow_mul, mul_comm j,
      zpow_mul, zpow_natCast]

/-- If `g ≠ 0` and `i : ℤ`, `normFiberU K q ((g ^ (q + 1)) ^ i)` equals
`(unitNormSet K q).image (g ^ i * ·)`. -/
theorem normFiberU_zpow_add_one_eq_image {g : K} (hg : g ≠ 0) (i : ℤ) :
    normFiberU K q ((g ^ (q + 1)) ^ i) = (unitNormSet K q).image (fun z ↦ g ^ i * z) := by
  have hgi0 : g ^ i ≠ 0 := zpow_ne_zero i hg
  ext x
  simp only [mem_normFiberU, Finset.mem_image, mem_unitNormSet]
  constructor
  · rintro ⟨_, hxpow⟩
    refine ⟨x / g ^ i, ?_, mul_div_cancel₀ x hgi0⟩
    rw [div_pow, hxpow, ← zpow_natCast (g ^ i), ← zpow_mul, mul_comm i ((q + 1 : ℕ) : ℤ),
      zpow_mul, zpow_natCast, div_self (zpow_ne_zero i (pow_ne_zero (q + 1) hg))]
  · rintro ⟨z, hzpow, rfl⟩
    have hz0 : z ≠ 0 := ne_zero_of_mem_unitNormSet (mem_unitNormSet.mpr hzpow)
    refine ⟨mul_ne_zero hgi0 hz0, ?_⟩
    rw [mul_pow, hzpow, mul_one, ← zpow_natCast (g ^ i), ← zpow_mul, mul_comm i,
      zpow_mul, zpow_natCast]

/-- For `orderOf g = q ^ 2 - 1` and any integers `i, j : ℤ`, `|𝒰_{ξ^i} ∩ M_{ρ^j}|` equals `2`
when `i % 2 = j % 2` and `0` otherwise. -/
theorem card_normFiberU_inter_cosetM_generator_int (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) (i j : ℤ) :
    (normFiberU K q (((g : K) ^ (q + 1)) ^ i) ∩
      cosetM K q (((g : K) ^ (q - 1)) ^ j)).card =
      if i % 2 = j % 2 then 2 else 0 := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  obtain ⟨k, hqk⟩ := id hq
  let m₁ : ℕ := q - 1
  let m₂ : ℕ := q + 1
  have hm₁_pos : (0 : ℤ) < (m₁ : ℤ) := by dsimp [m₁]; omega
  have hm₂_pos : (0 : ℤ) < (m₂ : ℤ) := by dsimp [m₂]; omega
  let i₀ : ℕ := (i % (m₁ : ℤ)).toNat
  let j₀ : ℕ := (j % (m₂ : ℤ)).toNat
  have hi₀_cast : (i₀ : ℤ) = i % (m₁ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg i hm₁_pos.ne')
  have hj₀_cast : (j₀ : ℤ) = j % (m₂ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hm₂_pos.ne')
  have hξ_pow : ((g : K) ^ (q + 1)) ^ m₁ = 1 := by
    rw [← pow_mul, mul_comm, pow_q_sub_one_mul_q_add_one_eq_one hK (Units.ne_zero g)]
  have hρ_pow : ((g : K) ^ (q - 1)) ^ m₂ = 1 := by
    rw [← pow_mul, pow_q_sub_one_mul_q_add_one_eq_one hK (Units.ne_zero g)]
  have hξ_eq : ((g : K) ^ (q + 1)) ^ i = ((g : K) ^ (q + 1)) ^ i₀ := by
    rw [← zpow_natCast ((g : K) ^ (q + 1)) i₀, hi₀_cast]
    conv_lhs => rw [← Int.emod_add_mul_ediv i (m₁ : ℤ)]
    rw [zpow_add₀ (pow_ne_zero _ (Units.ne_zero g)), zpow_mul, zpow_natCast, hξ_pow,
      one_zpow, mul_one]
  have hρ_eq : ((g : K) ^ (q - 1)) ^ j = ((g : K) ^ (q - 1)) ^ j₀ := by
    rw [← zpow_natCast ((g : K) ^ (q - 1)) j₀, hj₀_cast]
    conv_lhs => rw [← Int.emod_add_mul_ediv j (m₂ : ℤ)]
    rw [zpow_add₀ (pow_ne_zero _ (Units.ne_zero g)), zpow_mul, zpow_natCast, hρ_pow,
      one_zpow, mul_one]
  have hm₁_dvd : (2 : ℤ) ∣ (m₁ : ℤ) := ⟨k, by dsimp [m₁]; omega⟩
  have hm₂_dvd : (2 : ℤ) ∣ (m₂ : ℤ) := ⟨k + 1, by dsimp [m₂]; omega⟩
  have hi_mod : ((i₀ % 2 : ℕ) : ℤ) = i % 2 := by
    rw [Int.natCast_emod, hi₀_cast]; exact Int.emod_emod_of_dvd i hm₁_dvd
  have hj_mod : ((j₀ % 2 : ℕ) : ℤ) = j % 2 := by
    rw [Int.natCast_emod, hj₀_cast]; exact Int.emod_emod_of_dvd j hm₂_dvd
  have hcond : (i % 2 = j % 2) ↔ (i₀ % 2 = j₀ % 2) := by omega
  rw [hξ_eq, hρ_eq, card_normFiberU_inter_cosetM_generator hq hK hg i₀ j₀]
  simp only [hcond]

/-- Distinct norm values in `fqUnitSet K q` determine distinct nonempty norm fibers:
`((fqSquareUnits K q).image (normFiberU K q)).card = (q - 1) / 2` and
`((fqNonsquareUnits K q).image (normFiberU K q)).card = (q - 1) / 2`. -/
theorem card_image_normFiberU_squares_and_nonsquares (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    ((fqSquareUnits K q).image (normFiberU K q)).card = (q - 1) / 2 ∧
      ((fqNonsquareUnits K q).image (normFiberU K q)).card = (q - 1) / 2 := by
  have hinj : Set.InjOn (normFiberU K q) (fqUnitSet K q : Set K) := by
    intro ν₁ hν₁ ν₂ _ heq
    have ⟨hν0, hνq⟩ := mem_fqUnitSet.mp hν₁
    obtain ⟨x, hx0, hxν₁⟩ := FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero
      (Nat.card_eq_fintype_card.trans hK) hνq hν0
    have hx₂ : x ∈ normFiberU K q ν₂ := heq ▸ mem_normFiberU.mpr ⟨hx0, hxν₁⟩
    exact hxν₁.symm.trans (mem_normFiberU.mp hx₂).2
  exact ⟨(Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr fqSquareUnits_subset_fqUnitSet))).trans
      (card_fqSquareUnits hq hK),
    (Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr fqNonsquareUnits_subset_fqUnitSet))).trans
      (card_fqNonsquareUnits hq hK)⟩

end

end Papers.arxiv_2609_09943
