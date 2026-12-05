module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nitin Kenjale and Anuradha S. Garge, "On the Algebraic Structure Underlying the Support Enumerators
of Linear Codes", arXiv:2601.08744 (v1), https://arxiv.org/abs/2601.08744. Original paper copyright
(c) 2026 Nitin Kenjale and Anuradha S. Garge, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_08744/README.md. -/

public import Papers.arxiv_2601_08744.Preliminaries
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The Support Framework for Linear Codes

This module formalizes Section 2 (lines 160–303, excluding the
simplex-code illustration which appears in `SimplexHamming.lean`) of Nitin Kenjale and
Anuradha S. Garge, *On the Algebraic Structure Underlying the Support Enumerators of Linear Codes*
(`arXiv:2601.08744v1`):

1. **Codeword support, support distribution, and support enumerator (Definitions 2.1–2.3,
   lines 163–179)**: the finite support `codewordSupport c`
   of a word `c : ι → F`, the coordinate support distribution `supportDistribution C i`
   ($S_i = |\{c \in C : c_i \neq 0\}|$) and complementary zero-coordinate count
   `zeroCoordCount C i` ($|B| = |\{c \in C : c_i = 0\}|$), monomial-equivalence invariance
   (`supportDistribution_map_monomialEquiv`), the univariate support enumerator polynomial
   $S_C(z) = \sum_{i=1}^n S_i z^i$ (`supportEnumerator`) on `Fin n` with 1-indexed exponents
   `i.val + 1`, and the coordinate monomial sum $\sum_{i=1}^n z^i$ (`coordSumPoly`).
2. **Total support weight identity (Theorem 2.1, lines 183–206)**: double-counting
   equality $\sum_{i=1}^n S_i = \sum_{c \in C} \mathrm{wt}(c) = \sum_{w=1}^n w \cdot A_w$
   (`sum_supportDistribution_eq_sum_hammingNorm`,
   `sum_hammingNorm_eq_sum_mul_weightDistribution`,
   `sum_supportDistribution_eq_sum_mul_weightDistribution`,
   `sum_supportDistribution_linearCode_eq`,
   `eval_one_supportEnumerator_eq_sum_mul_weightDistribution`).
3. **Closed-form coordinate support distribution (Theorem 2.2, lines 227–303)**:
   character-sum representation of the zero indicator (`zeroIndicator_eq_sum_addChar`), unit
   character-sum evaluation (`sum_units_sum_addChar_coord`), exact count of codewords vanishing at
   coordinate `i` (`natCard_field_mul_zeroCoordCount`, `zeroCoordCount_eq_ite_nat`,
   `zeroCoordCount_eq_ite_field`), and the closed-form formula for $S_i$ depending on whether the
   standard basis vector $e_i$ lies in the Euclidean dual $C^\perp$
   (`natCard_field_mul_supportDistribution`, `supportDistribution_eq_ite_nat`,
   `supportDistribution_eq_ite`, `supportDistribution_eq_zero_of_single_mem_euclideanDual`,
   `supportDistribution_eq_of_single_notMem_euclideanDual`).

## Main declarations

* `Papers.arxiv_2601_08744.codewordSupport`,
  `Papers.arxiv_2601_08744.codewordSupport_def`,
  `Papers.arxiv_2601_08744.mem_codewordSupport`,
  `Papers.arxiv_2601_08744.coe_codewordSupport`,
  `Papers.arxiv_2601_08744.card_codewordSupport`,
  `Papers.arxiv_2601_08744.codewordSupport_zero`,
  `Papers.arxiv_2601_08744.codewordSupport_single`.
* `Papers.arxiv_2601_08744.supportDistribution`,
  `Papers.arxiv_2601_08744.supportDistribution_def`,
  `Papers.arxiv_2601_08744.supportDistribution_eq_card_filter`,
  `Papers.arxiv_2601_08744.supportDistribution_le_natCard`,
  `Papers.arxiv_2601_08744.supportDistribution_singleton_zero`,
  `Papers.arxiv_2601_08744.supportDistribution_bot`,
  `Papers.arxiv_2601_08744.supportDistribution_reindex`,
  `Papers.arxiv_2601_08744.supportDistribution_map_monomialEquiv`.
* `Papers.arxiv_2601_08744.zeroCoordCount`,
  `Papers.arxiv_2601_08744.zeroCoordCount_def`,
  `Papers.arxiv_2601_08744.zeroCoordCount_eq_card_filter`,
  `Papers.arxiv_2601_08744.supportDistribution_add_zeroCoordCount`,
  `Papers.arxiv_2601_08744.supportDistribution_eq_natCard_sub_zeroCoordCount`.
* `Papers.arxiv_2601_08744.supportEnumerator`,
  `Papers.arxiv_2601_08744.supportEnumerator_def`,
  `Papers.arxiv_2601_08744.coeff_supportEnumerator_zero`,
  `Papers.arxiv_2601_08744.coeff_supportEnumerator_succ`,
  `Papers.arxiv_2601_08744.eval_supportEnumerator`,
  `Papers.arxiv_2601_08744.eval_one_supportEnumerator`,
  `Papers.arxiv_2601_08744.map_supportEnumerator`,
  `Papers.arxiv_2601_08744.natDegree_supportEnumerator_le`.
* `Papers.arxiv_2601_08744.coordSumPoly`,
  `Papers.arxiv_2601_08744.coordSumPoly_def`,
  `Papers.arxiv_2601_08744.eval_coordSumPoly`,
  `Papers.arxiv_2601_08744.eval_one_coordSumPoly`.
* `Papers.arxiv_2601_08744.sum_supportDistribution_eq_sum_hammingNorm`,
  `Papers.arxiv_2601_08744.sum_supportDistribution_eq_sum_hammingNorm_coe`,
  `Papers.arxiv_2601_08744.sum_hammingNorm_eq_sum_range_mul_weightDistribution`,
  `Papers.arxiv_2601_08744.sum_hammingNorm_eq_sum_mul_weightDistribution`,
  `Papers.arxiv_2601_08744.sum_supportDistribution_eq_sum_mul_weightDistribution`,
  `Papers.arxiv_2601_08744.sum_supportDistribution_linearCode_eq`,
  `Papers.arxiv_2601_08744.sum_supportDistribution_linearCode_eq_sum_mul_weightDistribution`,
  `Papers.arxiv_2601_08744.eval_one_supportEnumerator_eq_sum_mul_weightDistribution`.
* `Papers.arxiv_2601_08744.zeroIndicator_eq_sum_addChar`,
  `Papers.arxiv_2601_08744.sum_units_sum_addChar_coord`,
  `Papers.arxiv_2601_08744.natCard_field_mul_zeroCoordCount`,
  `Papers.arxiv_2601_08744.natCard_field_dvd_natCard_of_single_notMem_euclideanDual`,
  `Papers.arxiv_2601_08744.zeroCoordCount_eq_ite_nat`,
  `Papers.arxiv_2601_08744.zeroCoordCount_eq_ite_field`,
  `Papers.arxiv_2601_08744.natCard_field_mul_supportDistribution`,
  `Papers.arxiv_2601_08744.supportDistribution_eq_ite_nat`,
  `Papers.arxiv_2601_08744.supportDistribution_eq_ite`,
  `Papers.arxiv_2601_08744.supportDistribution_eq_zero_of_single_mem_euclideanDual`,
  `Papers.arxiv_2601_08744.supportDistribution_eq_of_single_notMem_euclideanDual`.

## Source correspondence

* Section 2 (`Support-Identity-Kenjale-Garge.tex`, lines 160–303):
  * Definition 2.1 (lines 163–168): `Papers.arxiv_2601_08744.codewordSupport`,
    `Papers.arxiv_2601_08744.mem_codewordSupport`,
    `Papers.arxiv_2601_08744.coe_codewordSupport`,
    `Papers.arxiv_2601_08744.card_codewordSupport`.
  * Definition 2.2 (lines 169–172): `Papers.arxiv_2601_08744.supportDistribution`,
    `Papers.arxiv_2601_08744.supportDistribution_eq_card_filter`.
  * Definition 2.3 (lines 173–179): `Papers.arxiv_2601_08744.supportEnumerator`,
    `Papers.arxiv_2601_08744.coeff_supportEnumerator_succ`,
    `Papers.arxiv_2601_08744.coordSumPoly`.
  * Theorem 2.1 (lines 183–206):
    `Papers.arxiv_2601_08744.sum_supportDistribution_eq_sum_hammingNorm`,
    `Papers.arxiv_2601_08744.sum_hammingNorm_eq_sum_mul_weightDistribution`,
    `Papers.arxiv_2601_08744.sum_supportDistribution_eq_sum_mul_weightDistribution`,
    `Papers.arxiv_2601_08744.sum_supportDistribution_linearCode_eq`.
  * Theorem 2.2 and equation `(1)` (lines 227–303):
    `Papers.arxiv_2601_08744.zeroCoordCount`,
    `Papers.arxiv_2601_08744.supportDistribution_add_zeroCoordCount`,
    `Papers.arxiv_2601_08744.supportDistribution_eq_natCard_sub_zeroCoordCount`,
    `Papers.arxiv_2601_08744.zeroIndicator_eq_sum_addChar`,
    `Papers.arxiv_2601_08744.sum_units_sum_addChar_coord`,
    `Papers.arxiv_2601_08744.natCard_field_mul_zeroCoordCount`,
    `Papers.arxiv_2601_08744.zeroCoordCount_eq_ite_nat`,
    `Papers.arxiv_2601_08744.zeroCoordCount_eq_ite_field`,
    `Papers.arxiv_2601_08744.natCard_field_mul_supportDistribution`,
    `Papers.arxiv_2601_08744.supportDistribution_eq_ite_nat`,
    `Papers.arxiv_2601_08744.supportDistribution_eq_ite`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2601_08744

/-! ### Section 2: Codeword support, support distribution, and support enumerator -/

section SupportDefs

/-- The finite coordinate support $\mathrm{supp}(c) = \{i : c_i \neq 0\}$ of a word `c : ι → F`
on a finite index type `ι`. -/
def codewordSupport {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F] (c : ι → F) :
    Finset ι :=
  Finset.univ.filter (fun i ↦ c i ≠ 0)

/-- Definitional expansion of `Papers.arxiv_2601_08744.codewordSupport`. -/
theorem codewordSupport_def {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F] (c : ι → F) :
    codewordSupport c = Finset.univ.filter (fun i ↦ c i ≠ 0) := by
  rfl

@[simp, grind =]
theorem mem_codewordSupport {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]
    {c : ι → F} {i : ι} :
    i ∈ codewordSupport c ↔ c i ≠ 0 := by
  simp [codewordSupport_def]

/-- The coercion of `codewordSupport c` to `Set ι` is `Function.support c`. -/
@[simp]
theorem coe_codewordSupport {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F] (c : ι → F) :
    (codewordSupport c : Set ι) = Function.support c := by
  ext i
  simp

/-- The cardinality of `codewordSupport c` equals the Hamming weight `hammingNorm c`. -/
@[simp, grind =]
theorem card_codewordSupport {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F] (c : ι → F) :
    (codewordSupport c).card = hammingNorm c := by
  rfl

@[simp]
theorem codewordSupport_zero {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F] :
    codewordSupport (0 : ι → F) = ∅ := by
  ext i
  simp

/-- The support of a nonzero single-coordinate vector `Pi.single i a` (`a ≠ 0`) is `{i}`. -/
theorem codewordSupport_single {ι F : Type*} [Fintype ι] [DecidableEq ι] [Zero F]
    [DecidableEq F] (i : ι) {a : F} (ha : a ≠ 0) :
    codewordSupport (Pi.single i a) = {i} := by
  ext j
  simp [Pi.single_apply, ha]

/-- The support distribution $S_i(C) = |\{c \in C : c_i \neq 0\}|$ of a code `C : Set (ι → F)` at
coordinate `i : ι`, counting codewords in `C` whose `i`-th coordinate is nonzero. -/
noncomputable def supportDistribution {ι F : Type*} [Zero F] (C : Set (ι → F)) (i : ι) : ℕ :=
  Nat.card {c : ι → F // c ∈ C ∧ c i ≠ 0}

/-- Definitional expansion of `Papers.arxiv_2601_08744.supportDistribution`. -/
theorem supportDistribution_def {ι F : Type*} [Zero F] (C : Set (ι → F)) (i : ι) :
    supportDistribution C i = Nat.card {c : ι → F // c ∈ C ∧ c i ≠ 0} := by
  rfl

/-- For a finite code `C`, `supportDistribution C i` is the cardinality of the filter of
`hC.toFinset` consisting of codewords `c` with `c i ≠ 0`. -/
theorem supportDistribution_eq_card_filter {ι F : Type*} [Zero F] [DecidableEq F]
    {C : Set (ι → F)} (hC : C.Finite) (i : ι) :
    supportDistribution C i = #{c ∈ hC.toFinset | c i ≠ 0} := by
  refine (Nat.card_eq_card_finite_toFinset
    (hC.subset (t := {c | c ∈ C ∧ c i ≠ 0}) fun _ hc ↦ hc.1)).trans ?_
  congr 1
  ext c
  simp

/-- At every coordinate `i`, `supportDistribution C i` is at most `Nat.card C`. -/
theorem supportDistribution_le_natCard {ι F : Type*} [Zero F] {C : Set (ι → F)}
    (hC : C.Finite) (i : ι) :
    supportDistribution C i ≤ Nat.card C := by
  classical
  rw [supportDistribution_eq_card_filter hC i, Nat.card_eq_card_finite_toFinset hC]
  exact Finset.card_filter_le _ _

@[simp]
theorem supportDistribution_singleton_zero {ι F : Type*} [Zero F] (i : ι) :
    supportDistribution ({0} : Set (ι → F)) i = 0 := by
  rw [supportDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun ⟨c, hc, hci⟩ ↦ hci ?_⟩
  rw [Set.mem_singleton_iff] at hc
  simp [hc]

/-- The support distribution of the zero linear code `⊥` vanishes at every coordinate. -/
theorem supportDistribution_bot {ι F : Type*} [Semiring F] (i : ι) :
    supportDistribution ((⊥ : LinearCode F ι) : Set (ι → F)) i = 0 := by
  simp

/-- Reindexing a linear code `C` along a coordinate equivalence `e : κ ≃ ι` shifts its support
distribution by `e`: `supportDistribution (reindex C e) j = supportDistribution C (e j)`. -/
@[simp]
theorem supportDistribution_reindex {ι κ F : Type*} [Field F] (C : LinearCode F ι)
    (e : κ ≃ ι) (j : κ) :
    supportDistribution (TauCeti.reindex C e : Set (κ → F)) j =
      supportDistribution (C : Set (ι → F)) (e j) := by
  rw [supportDistribution_def, supportDistribution_def]
  refine Nat.card_congr
    { toFun := fun ⟨y, hy, hyj⟩ ↦
        ⟨LinearEquiv.funCongrLeft F F e.symm y, ?_, ?_⟩
      invFun := fun ⟨x, hx, hxj⟩ ↦
        ⟨LinearEquiv.funCongrLeft F F e x, ?_, ?_⟩
      left_inv := fun ⟨y, _, _⟩ ↦ Subtype.ext (by ext k; simp)
      right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (by ext i; simp) }
  · obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp hy
    have hxeq : LinearEquiv.funCongrLeft F F e.symm y = x := by
      ext i
      simpa using (hxy (e.symm i)).symm
    rwa [SetLike.mem_coe, hxeq]
  · simpa using hyj
  · exact TauCeti.mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩
  · simpa using hxj

/-- Applying a monomial equivalence `monomialEquiv u e` to a linear code `C` shifts its support
distribution by `e.symm`, since nonzero unit scalars preserve coordinate non-vanishing. -/
theorem supportDistribution_map_monomialEquiv {ι κ R : Type*} [CommRing R]
    (C : LinearCode R ι) (u : ι → Rˣ) (e : ι ≃ κ) (j : κ) :
    supportDistribution
        (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)) : Set (κ → R)) j =
      supportDistribution (C : Set (ι → R)) (e.symm j) := by
  rw [supportDistribution_def, supportDistribution_def]
  let f : (ι → R) ≃ₗ[R] (κ → R) := TauCeti.monomialEquiv u e
  have hnz (x : ι → R) : f x j ≠ 0 ↔ x (e.symm j) ≠ 0 := by
    change (TauCeti.monomialEquiv u e x) j ≠ 0 ↔ x (e.symm j) ≠ 0
    rw [TauCeti.monomialEquiv_apply]
    simp [Units.mul_right_eq_zero]
  refine Nat.card_congr
    { toFun := fun ⟨y, hy, hyj⟩ ↦ ⟨f.symm y, ?_, ?_⟩
      invFun := fun ⟨x, hx, hxj⟩ ↦ ⟨f x, ?_, ?_⟩
      left_inv := fun ⟨y, _, _⟩ ↦ Subtype.ext (f.apply_symm_apply y)
      right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (f.symm_apply_apply x) }
  · rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    change f.symm (f x) ∈ (C : Set (ι → R))
    rw [f.symm_apply_apply]
    exact hx
  · have h := hnz (f.symm y)
    rw [f.apply_symm_apply] at h
    exact h.mp hyj
  · exact Submodule.mem_map_of_mem hx
  · exact (hnz x).mpr hxj

/-- The zero-coordinate count $|B| = |\{c \in C : c_i = 0\}|$ of a code `C : Set (ι → F)` at
coordinate `i : ι`, counting codewords in `C` whose `i`-th coordinate vanishes. -/
noncomputable def zeroCoordCount {ι F : Type*} [Zero F] (C : Set (ι → F)) (i : ι) : ℕ :=
  Nat.card {c : ι → F // c ∈ C ∧ c i = 0}

/-- Definitional expansion of `Papers.arxiv_2601_08744.zeroCoordCount`. -/
theorem zeroCoordCount_def {ι F : Type*} [Zero F] (C : Set (ι → F)) (i : ι) :
    zeroCoordCount C i = Nat.card {c : ι → F // c ∈ C ∧ c i = 0} := by
  rfl

/-- For a finite code `C`, `zeroCoordCount C i` is the cardinality of the filter of
`hC.toFinset` consisting of codewords `c` with `c i = 0`. -/
theorem zeroCoordCount_eq_card_filter {ι F : Type*} [Zero F] [DecidableEq F]
    {C : Set (ι → F)} (hC : C.Finite) (i : ι) :
    zeroCoordCount C i = #{c ∈ hC.toFinset | c i = 0} := by
  refine (Nat.card_eq_card_finite_toFinset
    (hC.subset (t := {c | c ∈ C ∧ c i = 0}) fun _ hc ↦ hc.1)).trans ?_
  congr 1
  ext c
  simp

/-- Partition identity $C = A \sqcup B$ at coordinate `i`: for a finite code `C`, the count of
codewords nonzero at `i` plus the count of codewords zero at `i` equals `Nat.card C`. -/
theorem supportDistribution_add_zeroCoordCount {ι F : Type*} [Zero F] {C : Set (ι → F)}
    (hC : C.Finite) (i : ι) :
    supportDistribution C i + zeroCoordCount C i = Nat.card C := by
  classical
  rw [supportDistribution_eq_card_filter hC i, zeroCoordCount_eq_card_filter hC i,
    Nat.card_eq_card_finite_toFinset hC, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun c : ι → F ↦ c i = 0)

/-- Subtracting the zero-coordinate count from `Nat.card C` yields `supportDistribution C i`
($|A| = |C| - |B|$, equation `(1)` in the proof of the coordinate support formula). -/
theorem supportDistribution_eq_natCard_sub_zeroCoordCount {ι F : Type*} [Zero F]
    {C : Set (ι → F)} (hC : C.Finite) (i : ι) :
    supportDistribution C i = Nat.card C - zeroCoordCount C i := by
  have h := supportDistribution_add_zeroCoordCount hC i
  omega

/-- The support enumerator polynomial $S_C(z) = \sum_{i=1}^n S_i z^i$ of a code
`C : Set (Fin n → F)` with coefficients in a semiring `R`, where coordinate `i : Fin n`
corresponds to the 1-indexed monomial exponent `i.val + 1`. -/
noncomputable def supportEnumerator {n : ℕ} {F : Type*} [Zero F]
    (R : Type*) [Semiring R] (C : Set (Fin n → F)) : Polynomial R :=
  ∑ i : Fin n, Polynomial.C (supportDistribution C i : R) * Polynomial.X ^ (i.val + 1)

/-- Definitional expansion of `Papers.arxiv_2601_08744.supportEnumerator`. -/
theorem supportEnumerator_def {n : ℕ} {F : Type*} [Zero F]
    (R : Type*) [Semiring R] (C : Set (Fin n → F)) :
    supportEnumerator R C =
      ∑ i : Fin n, Polynomial.C (supportDistribution C i : R) * Polynomial.X ^ (i.val + 1) := by
  rfl

/-- The constant term (degree-`0` coefficient) of `supportEnumerator R C` vanishes. -/
@[simp]
theorem coeff_supportEnumerator_zero {n : ℕ} {F : Type*} [Zero F]
    (R : Type*) [Semiring R] (C : Set (Fin n → F)) :
    (supportEnumerator R C).coeff 0 = 0 := by
  rw [supportEnumerator_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Polynomial.coeff_X_pow]

/-- For each `i : Fin n`, the coefficient of $z^{i+1}$ in `supportEnumerator R C` is the support
distribution value `supportDistribution C i`. -/
theorem coeff_supportEnumerator_succ {n : ℕ} {F : Type*} [Zero F]
    (R : Type*) [Semiring R] (C : Set (Fin n → F)) (i : Fin n) :
    (supportEnumerator R C).coeff (i.val + 1) = (supportDistribution C i : R) := by
  rw [supportEnumerator_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right_iff]
    exact fun h ↦ absurd (Fin.ext (Nat.succ.inj h.symm)) hji
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluating `supportEnumerator R C` at `z : R` gives $\sum_{i=1}^n S_i z^i$. -/
theorem eval_supportEnumerator {n : ℕ} {F : Type*} [Zero F]
    (R : Type*) [Semiring R] (C : Set (Fin n → F)) (z : R) :
    (supportEnumerator R C).eval z =
      ∑ i : Fin n, (supportDistribution C i : R) * z ^ (i.val + 1) := by
  rw [supportEnumerator_def, Polynomial.eval_finsetSum]
  simp

/-- Evaluating `supportEnumerator R C` at `1` sums the support distribution over all coordinates. -/
@[simp]
theorem eval_one_supportEnumerator {n : ℕ} {F : Type*} [Zero F]
    (R : Type*) [Semiring R] (C : Set (Fin n → F)) :
    (supportEnumerator R C).eval 1 = ∑ i : Fin n, (supportDistribution C i : R) := by
  simp [eval_supportEnumerator]

/-- Applying a ring homomorphism `f : R →+* S` to `supportEnumerator R C` yields
`supportEnumerator S C`. -/
theorem map_supportEnumerator {n : ℕ} {F R S : Type*} [Zero F] [Semiring R] [Semiring S]
    (f : R →+* S) (C : Set (Fin n → F)) :
    (supportEnumerator R C).map f = supportEnumerator S C := by
  simp [supportEnumerator_def, Polynomial.map_sum]

/-- The degree of `supportEnumerator R C` is at most the code length `n`. -/
theorem natDegree_supportEnumerator_le {n : ℕ} {F : Type*} [Zero F]
    (R : Type*) [Semiring R] (C : Set (Fin n → F)) :
    (supportEnumerator R C).natDegree ≤ n := by
  rw [supportEnumerator_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

/-- The coordinate monomial sum polynomial $\sum_{i=1}^n z^i$ over `R`. -/
noncomputable def coordSumPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  ∑ i : Fin n, Polynomial.X ^ (i.val + 1)

/-- Definitional expansion of `Papers.arxiv_2601_08744.coordSumPoly`. -/
theorem coordSumPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    coordSumPoly R n = ∑ i : Fin n, Polynomial.X ^ (i.val + 1) := by
  rfl

/-- Evaluating `coordSumPoly R n` at `z : R` gives $\sum_{i=1}^n z^i$. -/
theorem eval_coordSumPoly (R : Type*) [Semiring R] (n : ℕ) (z : R) :
    (coordSumPoly R n).eval z = ∑ i : Fin n, z ^ (i.val + 1) := by
  rw [coordSumPoly_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_X_pow]

/-- Evaluating `coordSumPoly R n` at `1` yields `(n : R)`. -/
@[simp]
theorem eval_one_coordSumPoly (R : Type*) [Semiring R] (n : ℕ) :
    (coordSumPoly R n).eval 1 = (n : R) := by
  simp [eval_coordSumPoly]

end SupportDefs

/-! ### Section 2: Support distribution vs. weight distribution (Theorem 2.1) -/

section TotalSupportWeight

/-- Double-counting the nonzero entries of a finite code `C` across coordinates and across
codewords yields $\sum_{i \in \iota} S_i = \sum_{c \in C} \mathrm{wt}(c)$. -/
theorem sum_supportDistribution_eq_sum_hammingNorm {ι F : Type*} [Fintype ι] [Zero F]
    [DecidableEq F] {C : Set (ι → F)} (hC : C.Finite) :
    ∑ i : ι, supportDistribution C i = ∑ c ∈ hC.toFinset, hammingNorm c := by
  simp_rw [supportDistribution_eq_card_filter hC, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.card_filter]
  rfl

/-- Subtype-sum form of $\sum_{i \in \iota} S_i = \sum_{c \in C} \mathrm{wt}(c)$ for a finite linear
code `C : LinearCode F ι`. -/
theorem sum_supportDistribution_eq_sum_hammingNorm_coe {ι F : Type*} [Fintype ι] [Semiring F]
    [DecidableEq F] (C : LinearCode F ι) [Fintype C] :
    ∑ i : ι, supportDistribution (C : Set (ι → F)) i = ∑ c : C, hammingNorm (c : ι → F) := by
  have hC : (C : Set (ι → F)).Finite := Set.toFinite _
  rw [sum_supportDistribution_eq_sum_hammingNorm hC]
  exact Finset.sum_subtype (F := ‹Fintype C›) hC.toFinset (fun _ ↦ Set.Finite.mem_toFinset hC)
    hammingNorm

/-- Partitioning a finite code `C` by Hamming weight `w ∈ {0, ..., |ι|}` expresses the total
Hamming weight as $\sum_{w=0}^{|\iota|} w \cdot A_w(C)$. -/
theorem sum_hammingNorm_eq_sum_range_mul_weightDistribution {ι F : Type*} [Fintype ι] [Zero F]
    [DecidableEq F] {C : Set (ι → F)} (hC : C.Finite) :
    ∑ c ∈ hC.toFinset, hammingNorm c =
      ∑ w ∈ Finset.range (Fintype.card ι + 1), w * C.weightDistribution w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
    (t := Finset.range (Fintype.card ι + 1))
    (fun _ _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2, Finset.sum_const,
    smul_eq_mul, mul_comm, Set.weightDistribution_eq_card_filter hC w]

/-- Partitioning a finite code `C` by positive Hamming weight `w ∈ {1, ..., |ι|}` expresses the
total Hamming weight as $\sum_{w=1}^{|\iota|} w \cdot A_w(C)$. -/
theorem sum_hammingNorm_eq_sum_mul_weightDistribution {ι F : Type*} [Fintype ι] [Zero F]
    [DecidableEq F] {C : Set (ι → F)} (hC : C.Finite) :
    ∑ c ∈ hC.toFinset, hammingNorm c =
      ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * C.weightDistribution w := by
  rw [sum_hammingNorm_eq_sum_range_mul_weightDistribution hC]
  have hsub : Finset.Icc 1 (Fintype.card ι) ⊆ Finset.range (Fintype.card ι + 1) := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    exact Finset.mem_range_succ_iff.mpr hw.2
  refine (Finset.sum_subset hsub fun w hw hnot ↦ ?_).symm
  rw [Finset.mem_range_succ_iff] at hw
  rw [Finset.mem_Icc, not_and_or] at hnot
  have hw0 : w = 0 := by omega
  simp [hw0]

/-- **Total support weight identity** (Theorem 2.1): for any finite code
`C : Set (ι → F)`,
$$\sum_{i \in \iota} S_i = \sum_{c \in C} \mathrm{wt}(c) = \sum_{w=1}^{|\iota|} w \cdot A_w.$$ -/
theorem sum_supportDistribution_eq_sum_mul_weightDistribution {ι F : Type*} [Fintype ι]
    [Zero F] [DecidableEq F] {C : Set (ι → F)} (hC : C.Finite) :
    ∑ i : ι, supportDistribution C i = ∑ c ∈ hC.toFinset, hammingNorm c ∧
      ∑ c ∈ hC.toFinset, hammingNorm c =
        ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * C.weightDistribution w :=
  ⟨sum_supportDistribution_eq_sum_hammingNorm hC,
    sum_hammingNorm_eq_sum_mul_weightDistribution hC⟩

/-- **Total support weight identity for a linear code** (Theorem 2.1): for a
finite linear code `C : LinearCode F ι`,
$$\sum_{i \in \iota} S_i = \sum_{c \in C} \mathrm{wt}(c) = \sum_{w=1}^{|\iota|} w \cdot A_w.$$ -/
theorem sum_supportDistribution_linearCode_eq {ι F : Type*} [Fintype ι] [Semiring F]
    [DecidableEq F] (C : LinearCode F ι) [Fintype C] :
    ∑ i : ι, supportDistribution (C : Set (ι → F)) i = ∑ c : C, hammingNorm (c : ι → F) ∧
      ∑ c : C, hammingNorm (c : ι → F) =
        ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * (C : Set (ι → F)).weightDistribution w := by
  have hC : (C : Set (ι → F)).Finite := Set.toFinite _
  refine ⟨sum_supportDistribution_eq_sum_hammingNorm_coe C, ?_⟩
  rw [← sum_supportDistribution_eq_sum_hammingNorm_coe C,
    sum_supportDistribution_eq_sum_hammingNorm hC,
    sum_hammingNorm_eq_sum_mul_weightDistribution hC]

/-- Coordinate-to-weight identity for a linear code over a finite semiring without requiring a
`Fintype C` instance: $\sum_{i \in \iota} S_i = \sum_{w=1}^{|\iota|} w \cdot A_w$. -/
theorem sum_supportDistribution_linearCode_eq_sum_mul_weightDistribution {ι F : Type*} [Fintype ι]
    [Semiring F] [Finite F] [DecidableEq F] (C : LinearCode F ι) :
    ∑ i : ι, supportDistribution (C : Set (ι → F)) i =
      ∑ w ∈ Finset.Icc 1 (Fintype.card ι), w * (C : Set (ι → F)).weightDistribution w := by
  have hC : (C : Set (ι → F)).Finite := Set.toFinite _
  exact (sum_supportDistribution_eq_sum_hammingNorm hC).trans
    (sum_hammingNorm_eq_sum_mul_weightDistribution hC)

/-- Evaluating `supportEnumerator ℕ C` at `z = 1` for a finite code `C : Set (Fin n → F)` equals
$\sum_{w=1}^n w \cdot A_w(C)$. -/
theorem eval_one_supportEnumerator_eq_sum_mul_weightDistribution {n : ℕ} {F : Type*} [Zero F]
    [DecidableEq F] {C : Set (Fin n → F)} (hC : C.Finite) :
    (supportEnumerator ℕ C).eval 1 =
      ∑ w ∈ Finset.Icc 1 n, w * C.weightDistribution w := by
  rw [eval_one_supportEnumerator]
  simp only [Nat.cast_id]
  rw [sum_supportDistribution_eq_sum_hammingNorm hC,
    sum_hammingNorm_eq_sum_mul_weightDistribution hC, Fintype.card_fin]

end TotalSupportWeight

/-! ### Section 2: Coordinate support formula via character sums (Theorem 2.2) -/

section CoordinateSupportFormula

/-- Character-sum representation of the zero indicator $\delta_0(x)$ over a finite field `F`: for
any nontrivial additive character `χ : AddChar F S` with values in a characteristic-zero field `S`,
$\delta_0(x) = |F|^{-1} \sum_{a \in F} \chi(a x)$. -/
theorem zeroIndicator_eq_sum_addChar {F S : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field S] [CharZero S] {χ : AddChar F S} (hχ : χ ≠ 1) (x : F) :
    (if x = 0 then (1 : S) else 0) = (Nat.card F : S)⁻¹ * ∑ a : F, χ (a * x) := by
  rw [AddChar.sum_mulShift x (AddChar.IsPrimitive.of_ne_one hχ), ← Nat.card_eq_fintype_card]
  split_ifs
  · exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).symm
  · simp

/-- Evaluating the double character sum $\sum_{a \in F^\times} \sum_{c \in C} \chi(a c_i)$ via code
character orthogonality yields $(|F| - 1)|C|$ when $e_i \in C^\perp$ and `0` otherwise. -/
theorem sum_units_sum_addChar_coord {ι F S : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] [CommRing S] [IsDomain S]
    (C : LinearCode F ι) [Fintype C] {χ : AddChar F S} (hχ : χ ≠ 1) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    ∑ a : Fˣ, ∑ c : C, χ ((a : F) * (c : ι → F) i) =
      if Pi.single i (1 : F) ∈ C.euclideanDual then
        ((Nat.card F : S) - 1) * (Nat.card C : S)
      else 0 := by
  classical
  have hinner (a : Fˣ) :
      ∑ c : C, χ ((a : F) * (c : ι → F) i) =
        if Pi.single i (1 : F) ∈ C.euclideanDual then (Nat.card C : S) else 0 := by
    have hdot (c : C) :
        (a : F) * (c : ι → F) i = ((a : F) • Pi.single i (1 : F)) ⬝ᵥ (c : ι → F) := by
      simp
    simp_rw [hdot, ← charSum_eq_sum_subtype]
    rw [charSum_eq_ite C hχ]
    have hmem : (a : F) • Pi.single i (1 : F) ∈ C.euclideanDual ↔
        Pi.single i (1 : F) ∈ C.euclideanDual :=
      Submodule.smul_mem_iff C.euclideanDual a.ne_zero
    exact if_congr hmem rfl rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_units,
    Nat.card_eq_fintype_card]
  split_ifs
  · rw [nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · simp

private lemma sum_eq_zero_add_sum_units' {F M : Type*} [GroupWithZero F] [Fintype F] [DecidableEq F]
    [AddCommMonoid M] (f : F → M) :
    ∑ a : F, f a = f 0 + ∑ u : Fˣ, f (u : F) := by
  rw [← Finset.insert_erase (Finset.mem_univ (0 : F)),
    Finset.sum_insert (Finset.notMem_erase _ _)]
  congr 1
  refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa [Units.ext_iff] using h)
    (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩,
      Units.mk0_val u u.ne_zero⟩)
    (fun _ _ ↦ rfl)

/-- Division-free form of the zero-coordinate count formula for a linear code `C` over a finite
field `F`: $|F| \cdot |\{c \in C : c_i = 0\}|$ equals $|F| \cdot |C|$ if $e_i \in C^\perp$ and
$|C|$ otherwise. -/
theorem natCard_field_mul_zeroCoordCount {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    Nat.card F * zeroCoordCount (C : Set (ι → F)) i =
      if Pi.single i (1 : F) ∈ C.euclideanDual then Nat.card F * Nat.card C else Nat.card C := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype C := Fintype.ofFinite C
  let P := AddChar.FiniteField.primitiveChar F ℚ
    (by simpa [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm)
  let S := CyclotomicField P.n ℚ
  let χ : AddChar F S := P.char
  have hχ : χ ≠ 1 := by
    intro h1
    have hprim := P.prim (one_ne_zero : (1 : F) ≠ 0)
    apply hprim
    ext x
    simp [χ, h1]
  apply Nat.cast_injective (R := S)
  have hB : (Nat.card F : S) * (zeroCoordCount (C : Set (ι → F)) i : S) =
      ∑ c : C, ∑ a : F, χ (a * (c : ι → F) i) := by
    have hC : (C : Set (ι → F)).Finite := Set.toFinite _
    rw [zeroCoordCount_eq_card_filter hC i, Finset.card_filter, Nat.cast_sum, Finset.mul_sum,
      Finset.sum_subtype (F := ‹Fintype C›) hC.toFinset (fun _ ↦ Set.Finite.mem_toFinset hC)
        (fun x : ι → F ↦ (Nat.card F : S) * ((if x i = 0 then 1 else 0 : ℕ) : S))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [AddChar.sum_mulShift ((c : ι → F) i) P.prim, ← Nat.card_eq_fintype_card]
    split_ifs <;> simp
  rw [Nat.cast_mul, hB, Finset.sum_comm,
    sum_eq_zero_add_sum_units' (fun a : F ↦ ∑ c : C, χ (a * (c : ι → F) i))]
  have hzero : ∑ c : C, χ (0 * (c : ι → F) i) = (Nat.card C : S) := by
    simp [Nat.card_eq_fintype_card]
  rw [hzero, sum_units_sum_addChar_coord C hχ i]
  split_ifs
  · push_cast
    ring
  · ring

/-- If the standard basis vector $e_i$ does not lie in $C^\perp$, then $|F|$ divides $|C|$. -/
theorem natCard_field_dvd_natCard_of_single_notMem_euclideanDual {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] {C : LinearCode F ι} {i : ι}
    (hi : Pi.single i (1 : F) ∉ C.euclideanDual) :
    Nat.card F ∣ Nat.card C := by
  classical
  refine ⟨zeroCoordCount (C : Set (ι → F)) i, ?_⟩
  have h := natCard_field_mul_zeroCoordCount C i
  simp only [hi, ↓reduceIte] at h
  exact h.symm

/-- Exact natural-number formula for `zeroCoordCount` ($|B| = |\{c \in C : c_i = 0\}|$): it equals
`|C|` if $e_i \in C^\perp$ and `|C| / |F|` otherwise. -/
theorem zeroCoordCount_eq_ite_nat {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    zeroCoordCount (C : Set (ι → F)) i =
      if Pi.single i (1 : F) ∈ C.euclideanDual then Nat.card C else Nat.card C / Nat.card F := by
  have h := natCard_field_mul_zeroCoordCount C i
  have hq : 0 < Nat.card F := Nat.card_pos
  split_ifs with hi
  · simp only [hi, ↓reduceIte] at h
    exact Nat.eq_of_mul_eq_mul_left hq h
  · simp only [hi, ↓reduceIte] at h
    rw [← h, Nat.mul_div_right _ hq]

/-- Characteristic-zero field form of the zero-coordinate count formula (lines 288–294 of the
source paper): $|B| = |C|$ if $e_i \in C^\perp$ and $|C| / |F|$ otherwise. -/
theorem zeroCoordCount_eq_ite_field {ι F K : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] [Field K] [CharZero K] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    (zeroCoordCount (C : Set (ι → F)) i : K) =
      if Pi.single i (1 : F) ∈ C.euclideanDual then
        (Nat.card C : K)
      else
        (Nat.card C : K) / (Nat.card F : K) := by
  have hq : (Nat.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ hq
  have h := congrArg (Nat.cast (R := K)) (natCard_field_mul_zeroCoordCount C i)
  rw [Nat.cast_mul] at h
  rw [h]
  split_ifs
  · simp
  · rw [mul_div_cancel₀ _ hq]

/-- **Division-free coordinate support formula** (Theorem 2.2 in `ℕ`): for a linear code `C`
over a finite field `F`,
$$|F| \cdot S_i(C) = \begin{cases} 0 & \text{if } e_i \in C^\perp, \\
(|F| - 1) |C| & \text{otherwise.} \end{cases}$$ -/
theorem natCard_field_mul_supportDistribution {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    Nat.card F * supportDistribution (C : Set (ι → F)) i =
      if Pi.single i (1 : F) ∈ C.euclideanDual then 0 else (Nat.card F - 1) * Nat.card C := by
  have hC : (C : Set (ι → F)).Finite := Set.toFinite _
  have hpart := congrArg (Nat.card F * ·) (supportDistribution_add_zeroCoordCount hC i)
  rw [Nat.mul_add, natCard_field_mul_zeroCoordCount C i, SetLike.coe_sort_coe] at hpart
  split_ifs with hi
  · simp only [hi, ↓reduceIte] at hpart
    omega
  · simp only [hi, ↓reduceIte] at hpart
    have hsub : (Nat.card F - 1) * Nat.card C + Nat.card C = Nat.card F * Nat.card C := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ Nat.card_pos)]
    omega

/-- **Natural-number coordinate support formula** (Theorem 2.2 in `ℕ`): for a linear code `C`
over a finite field `F`,
$$S_i(C) = \begin{cases} 0 & \text{if } e_i \in C^\perp, \\
(|F| - 1) (|C| / |F|) & \text{otherwise.} \end{cases}$$ -/
theorem supportDistribution_eq_ite_nat {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    supportDistribution (C : Set (ι → F)) i =
      if Pi.single i (1 : F) ∈ C.euclideanDual then
        0
      else
        (Nat.card F - 1) * (Nat.card C / Nat.card F) := by
  have h := natCard_field_mul_supportDistribution C i
  have hq : 0 < Nat.card F := Nat.card_pos
  split_ifs with hi
  · simp only [hi, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left hq.ne'
  · simp only [hi, ↓reduceIte] at h
    have hdvd := natCard_field_dvd_natCard_of_single_notMem_euclideanDual hi
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [h, ← Nat.mul_assoc, Nat.mul_comm (Nat.card F) (Nat.card F - 1), Nat.mul_assoc,
      Nat.mul_div_cancel' hdvd]

/-- **Coordinate support distribution theorem** (Theorem 2.2): for a linear code `C` over a
finite field `F` and any characteristic-zero coefficient field `K`,
$$S_i(C) = \begin{cases} 0 & \text{if } e_i \in C^\perp, \\
\frac{|F| - 1}{|F|} |C| & \text{otherwise.} \end{cases}$$ -/
theorem supportDistribution_eq_ite {ι F K : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] [Field K] [CharZero K] (C : LinearCode F ι) (i : ι)
    [Decidable (Pi.single i (1 : F) ∈ C.euclideanDual)] :
    (supportDistribution (C : Set (ι → F)) i : K) =
      if Pi.single i (1 : F) ∈ C.euclideanDual then
        0
      else
        ((Nat.card F : K) - 1) / (Nat.card F : K) * (Nat.card C : K) := by
  have hq : (Nat.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ hq
  have h := congrArg (Nat.cast (R := K)) (natCard_field_mul_supportDistribution C i)
  rw [Nat.cast_mul] at h
  rw [h]
  split_ifs
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub Nat.card_pos, Nat.cast_one, ← mul_assoc,
      mul_div_cancel₀ _ hq]

/-- Branch of Theorem 2.2 when `Pi.single i 1 ∈ C.euclideanDual`:
`supportDistribution C i = 0`. -/
theorem supportDistribution_eq_zero_of_single_mem_euclideanDual {ι F : Type*} [Fintype ι]
    [DecidableEq ι] [Field F] [Finite F] {C : LinearCode F ι} {i : ι}
    (hi : Pi.single i (1 : F) ∈ C.euclideanDual) :
    supportDistribution (C : Set (ι → F)) i = 0 := by
  classical
  rw [supportDistribution_eq_ite_nat]
  simp [hi]

/-- Branch of Theorem 2.2 when `Pi.single i 1 ∉ C.euclideanDual`:
`supportDistribution C i = (|F| - 1) * (|C| / |F|)`. -/
theorem supportDistribution_eq_of_single_notMem_euclideanDual {ι F : Type*} [Fintype ι]
    [DecidableEq ι] [Field F] [Finite F] {C : LinearCode F ι} {i : ι}
    (hi : Pi.single i (1 : F) ∉ C.euclideanDual) :
    supportDistribution (C : Set (ι → F)) i = (Nat.card F - 1) * (Nat.card C / Nat.card F) := by
  classical
  rw [supportDistribution_eq_ite_nat]
  simp [hi]

end CoordinateSupportFormula

end Papers.arxiv_2601_08744
