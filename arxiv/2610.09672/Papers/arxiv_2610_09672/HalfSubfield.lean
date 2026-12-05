module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Finite Fields of Square Cardinality: Subfield, Trace, Norm, and Hilbert's Theorem 90

This module develops the foundational arithmetic of finite fields `F` of square cardinality `q`
(`IsSquare (Fintype.card F)`), i.e., `q = p ^ (2 * m)` for `p = ringChar F` and `m > 0`, as used
throughout `arXiv:2610.09672v1`:

1. **Square-cardinality arithmetic and half-Frobenius involution**:
   `sqrtCard`, `sqrtCard_sq`, `exists_prime_pow_sqrtCard`, `halfFrobenius` (`x ↦ x ^ sqrtCard F`),
   and characteristic-independent sign laws `neg_one_pow_sqrtCard` and
   `neg_one_pow_sqrtCard_add_one`.
2. **Canonical subfield `𝔽_{√q}`, trace, and norm**:
   `halfSubfield` (fixed subfield `{x : F | x ^ sqrtCard F = x}`), degree
   `Module.finrank (halfSubfield hq) F = 2`, cardinality `Nat.card (halfSubfield hq) = sqrtCard F`,
   Galois property, basis decomposition over `{1, η}` for `η ∉ halfSubfield hq`, and explicit
   trace and norm formulas `coe_trace_halfSubfield` and `coe_norm_halfSubfield` together with
   surjectivity on field elements and units.
3. **Group of `(√q + 1)`-st roots of unity**:
   `mem_rootsOfUnity_sqrtCard_add_one_iff`, `natCard_rootsOfUnity_sqrtCard_add_one`, and
   `ncard_pow_sqrtCard_add_one_eq_one`.
4. **Hilbert's Theorem 90 for `𝔽_q / 𝔽_{√q}`**:
   `ker_trace_halfSubfield`, `natCard_ker_trace_halfSubfield`, `ker_norm_halfSubfield`, and
   `setOf_norm_halfSubfield_eq_one`.

## Main declarations

* `Papers.«arxiv-2610.09672».sqrtCard`, `Papers.«arxiv-2610.09672».sqrtCard_sq`,
  `Papers.«arxiv-2610.09672».two_le_sqrtCard`, `Papers.«arxiv-2610.09672».four_le_card`,
  `Papers.«arxiv-2610.09672».card_sub_one_eq`,
  `Papers.«arxiv-2610.09672».exists_prime_pow_sqrtCard`,
  `Papers.«arxiv-2610.09672».pow_sqrtCard_pow_sqrtCard`,
  `Papers.«arxiv-2610.09672».neg_one_pow_sqrtCard`, `Papers.«arxiv-2610.09672».halfFrobenius`
* `Papers.«arxiv-2610.09672».halfSubfield`, `Papers.«arxiv-2610.09672».mem_halfSubfield_iff`,
  `Papers.«arxiv-2610.09672».natCard_halfSubfield`,
  `Papers.«arxiv-2610.09672».finrank_halfSubfield`,
  `Papers.«arxiv-2610.09672».exists_notMem_halfSubfield`,
  `Papers.«arxiv-2610.09672».add_mul_eq_zero_iff_of_notMem_halfSubfield`,
  `Papers.«arxiv-2610.09672».existsUnique_add_mul_of_notMem_halfSubfield`,
  `Papers.«arxiv-2610.09672».coe_trace_halfSubfield`,
  `Papers.«arxiv-2610.09672».coe_norm_halfSubfield`,
  `Papers.«arxiv-2610.09672».trace_halfSubfield_surjective`,
  `Papers.«arxiv-2610.09672».norm_halfSubfield_surjective`,
  `Papers.«arxiv-2610.09672».unitsMap_norm_halfSubfield_surjective`
* `Papers.«arxiv-2610.09672».natCard_rootsOfUnity_sqrtCard_add_one`,
  `Papers.«arxiv-2610.09672».ncard_pow_sqrtCard_add_one_eq_one`,
  `Papers.«arxiv-2610.09672».ker_trace_halfSubfield`,
  `Papers.«arxiv-2610.09672».ker_norm_halfSubfield`,
  `Papers.«arxiv-2610.09672».setOf_norm_halfSubfield_eq_one`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`, lines 76--196):
  * Preliminaries on `𝔽_q` with `q` an even power of a prime, `𝔽_{√q}`, `Tr`, and `Nm`.
  * Lemma (`\label{Hilbert}`, Hilbert's Theorem 90): `ker_trace_halfSubfield`,
    `ker_norm_halfSubfield`, `setOf_norm_halfSubfield_eq_one`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2610_09672

/-! ### 1. Square-Cardinality Arithmetic and Half-Frobenius Involution -/

section SqrtCard

/-- The integer square root `Nat.sqrt (Fintype.card F)` of the cardinality of a finite type,
equal to `√q` when `F` is a finite field of square cardinality `q`. -/
def sqrtCard (F : Type*) [Fintype F] : ℕ :=
  Nat.sqrt (Fintype.card F)

/-- Definitional unfolding of `sqrtCard`. -/
theorem sqrtCard_def (F : Type*) [Fintype F] :
    sqrtCard F = Nat.sqrt (Fintype.card F) := by rfl

variable {F : Type*} [Fintype F]

/-- When `Fintype.card F` is a square, `(sqrtCard F) ^ 2 = Fintype.card F`. -/
@[simp, grind =]
theorem sqrtCard_sq (hq : IsSquare (Fintype.card F)) :
    sqrtCard F ^ 2 = Fintype.card F := by
  rcases hq with ⟨r, hr⟩
  rw [sqrtCard_def, hr, Nat.sqrt_eq, sq]

/-- Multiplicative form of `sqrtCard_sq`: `sqrtCard F * sqrtCard F = Fintype.card F`. -/
theorem sqrtCard_mul_sqrtCard (hq : IsSquare (Fintype.card F)) :
    sqrtCard F * sqrtCard F = Fintype.card F := by
  rw [← sq, sqrtCard_sq hq]

end SqrtCard

section HalfFrobenius

variable {F : Type*} [Field F] [Fintype F]

/-- In a finite field of square cardinality `q`, the square root `√q` is at least `2`. -/
theorem two_le_sqrtCard (hq : IsSquare (Fintype.card F)) : 2 ≤ sqrtCard F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [← sqrtCard_sq hq] at h1
  by_contra! hlt
  interval_cases h : sqrtCard F <;> simp at h1

/-- Every finite field of square cardinality has at least `4` elements. -/
theorem four_le_card (hq : IsSquare (Fintype.card F)) : 4 ≤ Fintype.card F := by
  rw [← sqrtCard_sq hq]
  nlinarith [two_le_sqrtCard hq]

/-- Factorization `q - 1 = (√q - 1) * (√q + 1)` for a finite field of square cardinality `q`. -/
theorem card_sub_one_eq (hq : IsSquare (Fintype.card F)) :
    Fintype.card F - 1 = (sqrtCard F - 1) * (sqrtCard F + 1) := by
  have h2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
  rw [← sqrtCard_sq hq]
  zify [show 1 ≤ sqrtCard F by omega, show 1 ≤ sqrtCard F ^ 2 by nlinarith]
  ring

/-- A finite field of square cardinality has `√q = p ^ m` and `q = p ^ (2 * m)` for `p = ringChar F`
prime and some `m > 0`. -/
theorem exists_prime_pow_sqrtCard (hq : IsSquare (Fintype.card F)) :
    ∃ m > 0, Nat.Prime (ringChar F) ∧ sqrtCard F = ringChar F ^ m ∧
      Fintype.card F = ringChar F ^ (2 * m) := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hdvd : sqrtCard F ∣ ringChar F ^ (n : ℕ) := by
    rw [← hcard, ← sqrtCard_mul_sqrtCard hq]
    exact dvd_mul_right _ _
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hcard2 : ringChar F ^ (2 * m) = ringChar F ^ (n : ℕ) := by
    rw [← hcard, ← sqrtCard_sq hq, hm, ← pow_mul, mul_comm]
  have h2m : 2 * m = n := Nat.pow_right_injective hp.one_lt hcard2
  have hm_pos : 0 < m := by
    have hn_pos : 0 < (n : ℕ) := n.pos
    omega
  exact ⟨m, hm_pos, hp, hm, h2m ▸ hcard⟩

/-- Raising to the `√q`-th power twice is the identity on `F`. -/
@[simp]
theorem pow_sqrtCard_pow_sqrtCard (hq : IsSquare (Fintype.card F)) (x : F) :
    (x ^ sqrtCard F) ^ sqrtCard F = x := by
  rw [← pow_mul, sqrtCard_mul_sqrtCard hq, FiniteField.pow_card]

/-- Raising `-1` to the `√q`-th power yields `-1` in every characteristic (both `ringChar F = 2`
and odd characteristic). -/
@[simp]
theorem neg_one_pow_sqrtCard (hq : IsSquare (Fintype.card F)) :
    (-1 : F) ^ sqrtCard F = -1 := by
  by_cases h2 : ringChar F = 2
  · have hchar : CharP F 2 := ringChar.of_eq h2
    have hneg : (-1 : F) = 1 := CharTwo.neg_one_eq_one
    rw [hneg, one_pow]
  · obtain ⟨m, _, hp, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
    have hodd_p : Odd (ringChar F) := hp.odd_of_ne_two h2
    have hodd_sqrt : Odd (sqrtCard F) := hsqrt ▸ hodd_p.pow
    exact hodd_sqrt.neg_one_pow

/-- Raising `-1` to the `(√q + 1)`-st power yields `1` in every characteristic. -/
@[simp]
theorem neg_one_pow_sqrtCard_add_one (hq : IsSquare (Fintype.card F)) :
    (-1 : F) ^ (sqrtCard F + 1) = 1 := by
  rw [pow_succ, neg_one_pow_sqrtCard hq, neg_one_mul, neg_neg]

/-- Negation commutes with the `√q`-th power map on `F`. -/
theorem neg_pow_sqrtCard (hq : IsSquare (Fintype.card F)) (x : F) :
    (-x) ^ sqrtCard F = -(x ^ sqrtCard F) := by
  rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_sqrtCard hq, neg_one_mul]

/-- The half-Frobenius involution `x ↦ x ^ √q` on a finite field `F` of square cardinality `q`,
bundled as a ring automorphism `F ≃+* F`. -/
def halfFrobenius (hq : IsSquare (Fintype.card F)) : F ≃+* F where
  toFun x := x ^ sqrtCard F
  invFun x := x ^ sqrtCard F
  left_inv := pow_sqrtCard_pow_sqrtCard hq
  right_inv := pow_sqrtCard_pow_sqrtCard hq
  map_mul' x y := mul_pow x y (sqrtCard F)
  map_add' x y := by
    obtain ⟨m, _, hp, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
    have hExp : ExpChar F (ringChar F) := ExpChar.prime hp
    rw [hsqrt, add_pow_expChar_pow]

/-- Definitional formula for `halfFrobenius` as a function. -/
theorem halfFrobenius_def (hq : IsSquare (Fintype.card F)) :
    ⇑(halfFrobenius hq) = fun x : F ↦ x ^ sqrtCard F := by rfl

/-- Evaluation of `halfFrobenius` at `x : F`. -/
@[simp, grind =]
theorem halfFrobenius_apply (hq : IsSquare (Fintype.card F)) (x : F) :
    halfFrobenius hq x = x ^ sqrtCard F := by rfl

/-- Evaluation of `(halfFrobenius hq).toRingHom` at `x : F`. -/
theorem halfFrobenius_toRingHom_apply (hq : IsSquare (Fintype.card F)) (x : F) :
    (halfFrobenius hq).toRingHom x = x ^ sqrtCard F := by rfl

/-- The half-Frobenius automorphism is its own inverse. -/
@[simp]
theorem halfFrobenius_symm (hq : IsSquare (Fintype.card F)) :
    (halfFrobenius hq).symm = halfFrobenius hq := by rfl

/-- Applying `halfFrobenius` twice is the identity. -/
theorem halfFrobenius_apply_apply (hq : IsSquare (Fintype.card F)) (x : F) :
    halfFrobenius hq (halfFrobenius hq x) = x :=
  pow_sqrtCard_pow_sqrtCard hq x

/-- `halfFrobenius` is an involution. -/
theorem halfFrobenius_involutive (hq : IsSquare (Fintype.card F)) :
    Function.Involutive (halfFrobenius hq) :=
  pow_sqrtCard_pow_sqrtCard hq

/-- `halfFrobenius` is not the identity endomorphism of `F`. -/
theorem halfFrobenius_ne_id (hq : IsSquare (Fintype.card F)) :
    (halfFrobenius hq).toRingHom ≠ RingHom.id F := by
  intro h
  have h2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
  have hne : (Polynomial.X ^ sqrtCard F - Polynomial.X : F[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (by omega)
  have hdeg : (Polynomial.X ^ sqrtCard F - Polynomial.X : F[X]).natDegree = sqrtCard F :=
    Polynomial.natDegree_X_pow_sub_X (by omega)
  have hcard : Fintype.card F ≤ (Polynomial.X ^ sqrtCard F - Polynomial.X : F[X]).natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ) fun x _ ↦ ?_
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    exact DFunLike.congr_fun h x
  rw [hdeg, ← sqrtCard_sq hq] at hcard
  nlinarith

/-- Addition commutes with the `√q`-th power map on `F`. -/
theorem add_pow_sqrtCard (hq : IsSquare (Fintype.card F)) (x y : F) :
    (x + y) ^ sqrtCard F = x ^ sqrtCard F + y ^ sqrtCard F :=
  map_add (halfFrobenius hq) x y

/-- Subtraction commutes with the `√q`-th power map on `F`. -/
theorem sub_pow_sqrtCard (hq : IsSquare (Fintype.card F)) (x y : F) :
    (x - y) ^ sqrtCard F = x ^ sqrtCard F - y ^ sqrtCard F :=
  map_sub (halfFrobenius hq) x y

end HalfFrobenius

/-! ### 2. Canonical Subfield `𝔽_{√q}`, Trace, and Norm -/

section HalfSubfield

variable {F : Type*} [Field F] [Fintype F]

/-- The canonical subfield `𝔽_{√q}` of a finite field `F` of square cardinality `q`, defined as the
equalizer subfield `{x : F | x ^ √q = x}` of `halfFrobenius` and the identity. -/
def halfSubfield (hq : IsSquare (Fintype.card F)) : Subfield F :=
  (halfFrobenius hq).toRingHom.eqLocusField (RingHom.id F)

/-- Definitional unfolding of `halfSubfield`. -/
theorem halfSubfield_def (hq : IsSquare (Fintype.card F)) :
    halfSubfield hq = (halfFrobenius hq).toRingHom.eqLocusField (RingHom.id F) := by rfl

/-- The underlying subring of `halfSubfield` is `RingHom.eqLocus`. -/
theorem toSubring_halfSubfield (hq : IsSquare (Fintype.card F)) :
    (halfSubfield hq).toSubring = (halfFrobenius hq).toRingHom.eqLocus (RingHom.id F) := by rfl

/-- Membership in `halfSubfield` is characterized by `x ^ √q = x`. -/
@[simp, grind =]
theorem mem_halfSubfield_iff (hq : IsSquare (Fintype.card F)) {x : F} :
    x ∈ halfSubfield hq ↔ x ^ sqrtCard F = x := by rfl

/-- Carrier set of `halfSubfield`. -/
theorem coe_halfSubfield (hq : IsSquare (Fintype.card F)) :
    (halfSubfield hq : Set F) = {x : F | x ^ sqrtCard F = x} := by
  ext x
  exact mem_halfSubfield_iff hq

/-- There exists an element of `F` lying outside `halfSubfield`. -/
theorem exists_notMem_halfSubfield (hq : IsSquare (Fintype.card F)) :
    ∃ η : F, η ∉ halfSubfield hq := by
  by_contra! hall
  apply halfFrobenius_ne_id hq
  ext x
  exact (mem_halfSubfield_iff hq).mp (hall x)

/-- For any `η ∉ halfSubfield hq`, the pair `{1, η}` is linearly independent over
`halfSubfield hq`: `(a : F) + (b : F) * η = 0 ↔ a = 0 ∧ b = 0`. -/
theorem add_mul_eq_zero_iff_of_notMem_halfSubfield (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) (a b : halfSubfield hq) :
    (a : F) + (b : F) * η = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hσ : (a : F) + (b : F) * halfFrobenius hq η = 0 := by
    have hmap := congrArg (halfFrobenius hq) h
    rw [map_add, map_mul, map_zero, halfFrobenius_apply, halfFrobenius_apply,
      (mem_halfSubfield_iff hq).mp a.2, (mem_halfSubfield_iff hq).mp b.2] at hmap
    exact hmap
  have hη_ne : η - halfFrobenius hq η ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hη ((mem_halfSubfield_iff hq).mpr heq.symm)
  have hmul : (b : F) * (η - halfFrobenius hq η) = 0 := by linear_combination h - hσ
  have hb0 : b = 0 := Subtype.ext ((mul_eq_zero.mp hmul).resolve_right hη_ne)
  have ha0 : a = 0 := Subtype.ext (by simpa [hb0] using h)
  exact ⟨ha0, hb0⟩

/-- For any `η ∉ halfSubfield hq`, every `x : F` has a unique representation `a + b * η` with
`a, b ∈ halfSubfield hq`. -/
theorem existsUnique_add_mul_of_notMem_halfSubfield (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ∉ halfSubfield hq) (x : F) :
    ∃! ab : halfSubfield hq × halfSubfield hq, x = (ab.1 : F) + (ab.2 : F) * η := by
  have hη_ne : η - halfFrobenius hq η ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hη ((mem_halfSubfield_iff hq).mpr heq.symm)
  let bVal : F := (x - halfFrobenius hq x) / (η - halfFrobenius hq η)
  have hb_mem : bVal ∈ halfSubfield hq := by
    rw [mem_halfSubfield_iff]
    dsimp [bVal]
    rw [halfFrobenius_apply, halfFrobenius_apply, div_pow, sub_pow_sqrtCard hq,
      sub_pow_sqrtCard hq, pow_sqrtCard_pow_sqrtCard hq, pow_sqrtCard_pow_sqrtCard hq,
      ← neg_sub x (x ^ sqrtCard F), ← neg_sub η (η ^ sqrtCard F), neg_div_neg_eq]
  let aVal : F := x - bVal * η
  have ha_mem : aVal ∈ halfSubfield hq := by
    rw [mem_halfSubfield_iff]
    have hb_eq : bVal * (η - halfFrobenius hq η) = x - halfFrobenius hq x :=
      div_mul_cancel₀ _ hη_ne
    dsimp [aVal]
    rw [sub_pow_sqrtCard hq, mul_pow, (mem_halfSubfield_iff hq).mp hb_mem]
    rw [halfFrobenius_apply hq, halfFrobenius_apply hq] at hb_eq
    linear_combination hb_eq
  refine ⟨(⟨aVal, ha_mem⟩, ⟨bVal, hb_mem⟩), ?_, ?_⟩
  · dsimp [aVal]
    ring
  · rintro ⟨a', b'⟩ h'
    have hdiff : ((a' : F) - aVal) + ((b' : F) - bVal) * η = 0 := by
      have hx : aVal + bVal * η = x := by dsimp [aVal]; ring
      linear_combination -h' + hx
    have hzero : (⟨(a' : F) - aVal, Subfield.sub_mem _ a'.2 ha_mem⟩ : halfSubfield hq) = 0 ∧
        (⟨(b' : F) - bVal, Subfield.sub_mem _ b'.2 hb_mem⟩ : halfSubfield hq) = 0 :=
      (add_mul_eq_zero_iff_of_notMem_halfSubfield hq hη _ _).mp hdiff
    ext <;> simp [sub_eq_zero.mp (congrArg Subtype.val hzero.1),
      sub_eq_zero.mp (congrArg Subtype.val hzero.2)]

/-- The field extension `F / halfSubfield hq` has degree `2`. -/
theorem finrank_halfSubfield (hq : IsSquare (Fintype.card F)) :
    Module.finrank (halfSubfield hq) F = 2 := by
  obtain ⟨η, hη⟩ := exists_notMem_halfSubfield hq
  let v : Fin 2 → F := ![1, η]
  have hli : LinearIndependent (halfSubfield hq) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h01 : ((c 0 : halfSubfield hq) : F) + ((c 1 : halfSubfield hq) : F) * η = 0 := by
      simpa [v, Subfield.smul_def] using hc
    have hc01 := (add_mul_eq_zero_iff_of_notMem_halfSubfield hq hη (c 0) (c 1)).mp h01
    intro i
    fin_cases i
    · exact hc01.1
    · exact hc01.2
  have hspan : ⊤ ≤ Submodule.span (halfSubfield hq) (Set.range v) := by
    intro x _
    obtain ⟨⟨a, b⟩, hab, -⟩ := existsUnique_add_mul_of_notMem_halfSubfield hq hη x
    have hx_eq : x = a • v 0 + b • v 1 := by
      simpa [v, Subfield.smul_def] using hab
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B : Module.Basis (Fin 2) (halfSubfield hq) F := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- The subfield `halfSubfield` has exact cardinality `sqrtCard F`. -/
theorem natCard_halfSubfield (hq : IsSquare (Fintype.card F)) :
    Nat.card (halfSubfield hq) = sqrtCard F := by
  have hcard : Nat.card F = Nat.card (halfSubfield hq) ^ Module.finrank (halfSubfield hq) F :=
    Module.natCard_eq_pow_finrank (K := halfSubfield hq) (V := F)
  rw [finrank_halfSubfield hq, Nat.card_eq_fintype_card, ← sqrtCard_sq hq] at hcard
  exact (Nat.pow_left_injective two_ne_zero hcard).symm

/-- `F` is Galois over `halfSubfield`. -/
theorem isGalois_halfSubfield (hq : IsSquare (Fintype.card F)) :
    IsGalois (halfSubfield hq) F :=
  inferInstance

/-- Coercion of `Algebra.trace (halfSubfield hq) F x` to `F` is `x + x ^ sqrtCard F`. -/
@[simp, grind =]
theorem coe_trace_halfSubfield (hq : IsSquare (Fintype.card F)) (x : F) :
    (Algebra.trace (halfSubfield hq) F x : F) = x + x ^ sqrtCard F := by
  change algebraMap (halfSubfield hq) F (Algebra.trace (halfSubfield hq) F x) = x + x ^ sqrtCard F
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_halfSubfield hq, natCard_halfSubfield hq,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one]

/-- Coercion of `Algebra.norm (halfSubfield hq) x` to `F` is `x ^ (sqrtCard F + 1)`. -/
@[simp, grind =]
theorem coe_norm_halfSubfield (hq : IsSquare (Fintype.card F)) (x : F) :
    (Algebra.norm (halfSubfield hq) x : F) = x ^ (sqrtCard F + 1) := by
  change algebraMap (halfSubfield hq) F (Algebra.norm (halfSubfield hq) x) = x ^ (sqrtCard F + 1)
  rw [FiniteField.algebraMap_norm_eq_pow_sum, finrank_halfSubfield hq, natCard_halfSubfield hq,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm 1]

/-- Vanishing of `Algebra.trace (halfSubfield hq) F x` holds iff `x + x ^ sqrtCard F = 0`. -/
theorem trace_halfSubfield_eq_zero_iff (hq : IsSquare (Fintype.card F)) {x : F} :
    Algebra.trace (halfSubfield hq) F x = 0 ↔ x + x ^ sqrtCard F = 0 := by
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, coe_trace_halfSubfield hq]

/-- `Algebra.norm (halfSubfield hq) x = 1` holds iff `x ^ (sqrtCard F + 1) = 1`. -/
theorem norm_halfSubfield_eq_one_iff (hq : IsSquare (Fintype.card F)) {x : F} :
    Algebra.norm (halfSubfield hq) x = 1 ↔ x ^ (sqrtCard F + 1) = 1 := by
  rw [← Subtype.coe_inj, OneMemClass.coe_one, coe_norm_halfSubfield hq]

/-- `Algebra.norm (halfSubfield hq) x = 0` holds iff `x = 0`. -/
theorem norm_halfSubfield_eq_zero_iff (hq : IsSquare (Fintype.card F)) {x : F} :
    Algebra.norm (halfSubfield hq) x = 0 ↔ x = 0 := by
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, coe_norm_halfSubfield hq, pow_eq_zero_iff']
  simp

/-- The trace map `Algebra.trace (halfSubfield hq) F : F →ₗ[halfSubfield hq] halfSubfield hq` is
surjective. -/
theorem trace_halfSubfield_surjective (hq : IsSquare (Fintype.card F)) :
    Function.Surjective (Algebra.trace (halfSubfield hq) F) :=
  FiniteField.trace_surjective

/-- The norm map `Algebra.norm (halfSubfield hq) : F →* halfSubfield hq` is surjective (sending
`0` to `0` and units onto units). -/
theorem norm_halfSubfield_surjective (hq : IsSquare (Fintype.card F)) :
    Function.Surjective (Algebra.norm (halfSubfield hq) (S := F)) :=
  FiniteField.norm_surjective (halfSubfield hq) F

/-- The norm map restricts to a surjective homomorphism on units `Fˣ →* (halfSubfield hq)ˣ`. -/
theorem unitsMap_norm_halfSubfield_surjective (hq : IsSquare (Fintype.card F)) :
    Function.Surjective (Units.map (Algebra.norm (halfSubfield hq) (S := F))) :=
  FiniteField.unitsMap_norm_surjective (halfSubfield hq) F

/-- The element `-1 : F` has relative norm `1` over `halfSubfield hq`. -/
theorem norm_halfSubfield_neg_one (hq : IsSquare (Fintype.card F)) :
    Algebra.norm (halfSubfield hq) (-1 : F) = 1 :=
  (norm_halfSubfield_eq_one_iff hq).mpr (neg_one_pow_sqrtCard_add_one hq)

/-- Relative norm over `halfSubfield hq` is invariant under negation: `Nm(-x) = Nm(x)`. -/
@[simp]
theorem norm_halfSubfield_neg (hq : IsSquare (Fintype.card F)) (x : F) :
    Algebra.norm (halfSubfield hq) (-x) = Algebra.norm (halfSubfield hq) x := by
  rw [← neg_one_mul x, map_mul, norm_halfSubfield_neg_one hq, one_mul]

/-- Every `(√q + 1)`-st power `x ^ (sqrtCard F + 1)` lies in `halfSubfield hq`. -/
theorem pow_sqrtCard_add_one_mem_halfSubfield (hq : IsSquare (Fintype.card F)) (x : F) :
    x ^ (sqrtCard F + 1) ∈ halfSubfield hq := by
  rw [← coe_norm_halfSubfield hq x]
  exact (Algebra.norm (halfSubfield hq) x).2

/-- Every trace `x + x ^ sqrtCard F` lies in `halfSubfield hq`. -/
theorem add_pow_sqrtCard_mem_halfSubfield (hq : IsSquare (Fintype.card F)) (x : F) :
    x + x ^ sqrtCard F ∈ halfSubfield hq := by
  rw [← coe_trace_halfSubfield hq x]
  exact (Algebra.trace (halfSubfield hq) F x).2

/-- Every element of `halfSubfield hq` is of the form `x + x ^ sqrtCard F` for some `x : F`. -/
theorem exists_add_pow_sqrtCard_eq_of_mem_halfSubfield (hq : IsSquare (Fintype.card F)) {y : F}
    (hy : y ∈ halfSubfield hq) : ∃ x : F, x + x ^ sqrtCard F = y := by
  obtain ⟨x, hx⟩ := trace_halfSubfield_surjective hq ⟨y, hy⟩
  exact ⟨x, by simpa only [coe_trace_halfSubfield] using congrArg Subtype.val hx⟩

/-- Every element of `halfSubfield hq` is of the form `x ^ (sqrtCard F + 1)` for some `x : F`. -/
theorem exists_pow_sqrtCard_add_one_eq_of_mem_halfSubfield (hq : IsSquare (Fintype.card F))
    {y : F} (hy : y ∈ halfSubfield hq) : ∃ x : F, x ^ (sqrtCard F + 1) = y := by
  obtain ⟨x, hx⟩ := norm_halfSubfield_surjective hq ⟨y, hy⟩
  exact ⟨x, by simpa only [coe_norm_halfSubfield] using congrArg Subtype.val hx⟩

end HalfSubfield

/-! ### 3. The Group `μ_{√q + 1}` of `(√q + 1)`-st Roots of Unity -/

section RootsOfUnity

variable {F : Type*} [Field F] [Fintype F]

/-- A unit `u : Fˣ` lies in `rootsOfUnity (sqrtCard F + 1) F` iff
`(u : F) ^ (sqrtCard F + 1) = 1`. -/
theorem mem_rootsOfUnity_sqrtCard_add_one_iff {u : Fˣ} :
    u ∈ rootsOfUnity (sqrtCard F + 1) F ↔ (u : F) ^ (sqrtCard F + 1) = 1 :=
  mem_rootsOfUnity' (sqrtCard F + 1) u

/-- The subgroup `rootsOfUnity (sqrtCard F + 1) F` has order `sqrtCard F + 1`. -/
theorem natCard_rootsOfUnity_sqrtCard_add_one (hq : IsSquare (Fintype.card F)) :
    Nat.card (rootsOfUnity (sqrtCard F + 1) F) = sqrtCard F + 1 := by
  have hdvd : sqrtCard F + 1 ∣ Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, card_sub_one_eq hq]
    exact dvd_mul_left _ _
  have : HasEnoughRootsOfUnity F (sqrtCard F + 1) :=
    TauCeti.hasEnoughRootsOfUnity_of_dvd_natCard_sub_one hdvd
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity F (sqrtCard F + 1)

/-- There are exactly `sqrtCard F + 1` elements `x : F` satisfying `x ^ (sqrtCard F + 1) = 1`. -/
theorem ncard_pow_sqrtCard_add_one_eq_one (hq : IsSquare (Fintype.card F)) :
    {x : F | x ^ (sqrtCard F + 1) = 1}.ncard = sqrtCard F + 1 := by
  have himg : ((↑) : Fˣ → F) '' (rootsOfUnity (sqrtCard F + 1) F : Set Fˣ) =
      {x : F | x ^ (sqrtCard F + 1) = 1} :=
    Units.val_set_image_rootsOfUnity
  rw [← himg, Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq,
    SetLike.coe_sort_coe, natCard_rootsOfUnity_sqrtCard_add_one hq]

/-- Any `x : F` satisfying `x ^ (sqrtCard F + 1) = 1` is nonzero. -/
theorem ne_zero_of_pow_sqrtCard_add_one_eq_one {x : F}
    (hx : x ^ (sqrtCard F + 1) = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

/-- If `x ^ (sqrtCard F + 1) = 1`, then `x ^ sqrtCard F = x⁻¹`. -/
theorem pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one {x : F}
    (hx : x ^ (sqrtCard F + 1) = 1) : x ^ sqrtCard F = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rwa [← pow_succ]

/-- If `x ^ (sqrtCard F + 1) = 1`, then `(x ^ sqrtCard F) ^ (sqrtCard F + 1) = 1`. -/
theorem pow_sqrtCard_pow_sqrtCard_add_one_eq_one {x : F}
    (hx : x ^ (sqrtCard F + 1) = 1) : (x ^ sqrtCard F) ^ (sqrtCard F + 1) = 1 := by
  rw [pow_right_comm, hx, one_pow]

end RootsOfUnity

/-! ### 4. Hilbert's Theorem 90 for `𝔽_q / 𝔽_{√q}` -/

section Hilbert90

variable {F : Type*} [Field F] [Fintype F]

/-- **Additive Hilbert's Theorem 90**: the kernel of `Algebra.trace (halfSubfield hq) F` equals
`{α - α ^ √q | α ∈ F}`. -/
theorem ker_trace_halfSubfield (hq : IsSquare (Fintype.card F)) :
    (LinearMap.ker (Algebra.trace (halfSubfield hq) F) : Set F) =
      Set.range (fun α : F ↦ α - α ^ sqrtCard F) := by
  ext x
  rw [SetLike.mem_coe, LinearMap.mem_ker, FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub,
    natCard_halfSubfield hq, Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨-y, ?_⟩
    rw [neg_pow_sqrtCard hq]
    ring
  · rintro ⟨α, rfl⟩
    refine ⟨-α, ?_⟩
    rw [neg_pow_sqrtCard hq]
    ring

/-- The kernel of `Algebra.trace (halfSubfield hq) F` has cardinality `sqrtCard F`. -/
theorem natCard_ker_trace_halfSubfield (hq : IsSquare (Fintype.card F)) :
    Nat.card (LinearMap.ker (Algebra.trace (halfSubfield hq) F)) = sqrtCard F := by
  rw [FiniteField.natCard_ker_trace, natCard_halfSubfield hq, finrank_halfSubfield hq]
  simp

/-- **Multiplicative Hilbert's Theorem 90**: the kernel of the unit-group norm homomorphism
`Units.map (Algebra.norm (halfSubfield hq))` equals
`{α ^ (1 - (sqrtCard F : ℤ)) | α ∈ Fˣ}`. -/
theorem ker_norm_halfSubfield (hq : IsSquare (Fintype.card F)) :
    (MonoidHom.ker (Units.map (Algebra.norm (halfSubfield hq) (S := F))) : Set Fˣ) =
      Set.range (fun α : Fˣ ↦ α ^ (1 - (sqrtCard F : ℤ))) := by
  have h1 : 1 ≤ sqrtCard F := by
    have h2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
    omega
  have hz1 : (sqrtCard F : ℤ) - 1 = ((sqrtCard F - 1 : ℕ) : ℤ) := by omega
  ext u
  rw [SetLike.mem_coe, MonoidHom.mem_ker,
    FiniteField.units_norm_eq_one_iff_exists_pow_natCard_sub_one,
    natCard_halfSubfield hq, Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y⁻¹, ?_⟩
    rw [inv_zpow, ← zpow_neg, neg_sub, hz1, zpow_natCast]
  · rintro ⟨α, rfl⟩
    refine ⟨α⁻¹, ?_⟩
    rw [← zpow_natCast, ← hz1, ← neg_sub, zpow_neg, ← inv_zpow, inv_inv]

/-- The kernel of `Units.map (Algebra.norm (halfSubfield hq) (S := F))` is the subgroup
`rootsOfUnity (sqrtCard F + 1) F` of `(√q + 1)`-st roots of unity. -/
theorem ker_unitsMap_norm_halfSubfield_eq_rootsOfUnity (hq : IsSquare (Fintype.card F)) :
    MonoidHom.ker (Units.map (Algebra.norm (halfSubfield hq) (S := F))) =
      rootsOfUnity (sqrtCard F + 1) F := by
  ext u
  rw [MonoidHom.mem_ker, Units.ext_iff, mem_rootsOfUnity_sqrtCard_add_one_iff]
  exact norm_halfSubfield_eq_one_iff hq

/-- The kernel of `Units.map (Algebra.norm (halfSubfield hq) (S := F))` has cardinality
`sqrtCard F + 1`. -/
theorem natCard_ker_norm_halfSubfield (hq : IsSquare (Fintype.card F)) :
    Nat.card (MonoidHom.ker (Units.map (Algebra.norm (halfSubfield hq) (S := F)))) =
      sqrtCard F + 1 := by
  rw [ker_unitsMap_norm_halfSubfield_eq_rootsOfUnity hq, natCard_rootsOfUnity_sqrtCard_add_one hq]

/-- Field-element form of multiplicative Hilbert's Theorem 90:
`{x : F | Algebra.norm (halfSubfield hq) x = 1} = {x : F | ∃ α : F, α ≠ 0 ∧ x = α / α ^ √q}`. -/
theorem setOf_norm_halfSubfield_eq_one (hq : IsSquare (Fintype.card F)) :
    {x : F | Algebra.norm (halfSubfield hq) x = 1} =
      {x : F | ∃ α : F, α ≠ 0 ∧ x = α / α ^ sqrtCard F} := by
  ext x
  change Algebra.norm (halfSubfield hq) x = 1 ↔ ∃ α : F, α ≠ 0 ∧ x = α / α ^ sqrtCard F
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, Algebra.norm_zero] at hx
      exact zero_ne_one hx
    let u : Fˣ := Units.mk0 x hx0
    have hu : u ∈ MonoidHom.ker (Units.map (Algebra.norm (halfSubfield hq) (S := F))) := by
      rw [MonoidHom.mem_ker, Units.ext_iff]
      exact hx
    have hmem : u ∈ Set.range (fun α : Fˣ ↦ α ^ (1 - (sqrtCard F : ℤ))) := by
      rw [← ker_norm_halfSubfield hq]
      exact hu
    rcases hmem with ⟨α, hα⟩
    dsimp only at hα
    refine ⟨(α : F), α.ne_zero, ?_⟩
    have hx_eq : x = ((α ^ (1 - (sqrtCard F : ℤ)) : Fˣ) : F) := by
      rw [hα]
      rfl
    rw [hx_eq, Units.val_zpow_eq_zpow_val, zpow_sub₀ α.ne_zero, zpow_one, zpow_natCast,
      div_eq_mul_inv]
  · rintro ⟨α, hα, rfl⟩
    rw [norm_halfSubfield_eq_one_iff hq]
    have hαs : α ^ sqrtCard F ≠ 0 := pow_ne_zero _ hα
    have hpow : (α / α ^ sqrtCard F) ^ sqrtCard F = α ^ sqrtCard F / α := by
      rw [div_pow, pow_sqrtCard_pow_sqrtCard hq]
    rw [pow_succ, hpow]
    field_simp

/-- The norm-one kernel `{x : F // Algebra.norm (halfSubfield hq) x = 1}` has exact cardinality
`sqrtCard F + 1`. -/
theorem natCard_norm_halfSubfield_eq_one (hq : IsSquare (Fintype.card F)) :
    Nat.card {x : F // Algebra.norm (halfSubfield hq) x = 1} = sqrtCard F + 1 := by
  have hpos : 0 < sqrtCard F - 1 := Nat.sub_pos_of_lt (two_le_sqrtCard hq)
  rw [FiniteField.natCard_norm_fiber_of_ne_zero (one_ne_zero : (1 : halfSubfield hq) ≠ 0),
    natCard_halfSubfield hq, Nat.card_eq_fintype_card, card_sub_one_eq hq,
    Nat.mul_div_cancel_left _ hpos]

end Hilbert90

end Papers.arxiv_2610_09672
