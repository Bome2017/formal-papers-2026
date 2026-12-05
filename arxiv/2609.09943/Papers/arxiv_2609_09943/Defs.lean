module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.InformationTheory.Coding.Duality

/-!
# Quadratic Finite-Field Preliminaries and Hermitian Self-Orthogonal GRS Codes

This module formalizes Section 2 (*Preliminaries*) of Naihong Hu and Hong Ji,
*"Quantum MDS codes from complements of unions of finite-field subsets"* (`arXiv:2609.09943v1`),
verified under standard Lean axioms, together with MDS duality properties of
`Submodule.hermitianDual`, the canonical fixed subfield `fqSubfield`, and primitive generator
order formulas for `𝔽_{q^2} / 𝔽_q`.

## Main declarations

* `Papers.arxiv_2609_09943.one_lt_q_of_card_eq_sq`,
  `Papers.arxiv_2609_09943.q_pos_of_card_eq_sq`, `Papers.arxiv_2609_09943.pow_q_pow_q`,
  `Papers.arxiv_2609_09943.traceQ`, `Papers.arxiv_2609_09943.normQ`: quadratic field bounds,
  Frobenius involution, trace, and norm (built on `FiniteField.qFrobeniusEquiv`).
* `Papers.arxiv_2609_09943.fqSet`, `Papers.arxiv_2609_09943.fqSubfield`,
  `Papers.arxiv_2609_09943.fqSubfieldEquivFqSet`, `Papers.arxiv_2609_09943.card_fqSubfield`,
  `Papers.arxiv_2609_09943.fqUnitSet`, `Papers.arxiv_2609_09943.unitNormSet`: base subfield
  `𝔽_q` (as `Finset K` and `Subfield K`), `𝔽_q*`, and `U`, with cardinalities and surjectivity.
* `Papers.arxiv_2609_09943.exists_primitive_generator`,
  `Papers.arxiv_2609_09943.orderOf_pow_q_sub_one`,
  `Papers.arxiv_2609_09943.orderOf_pow_q_add_one`: primitive root of `Kˣ` and subgroup orders.
* `Papers.arxiv_2609_09943.isMDS_hermitianDual_iff`,
  `Papers.arxiv_2609_09943.mem_hermitianDual_grsCode_iff`,
  `Papers.arxiv_2609_09943.exists_hermitianSelfOrthogonal_grsCode_of_poly`: Hermitian dual MDS
  duality and polynomial criteria on `Submodule.hermitianDual` and
  `Submodule.IsHermitianSelfOrthogonal`.

## Source correspondence

* `hu-ji-2026.tex`, Section 2:
  Lemma 2.1 ↔ `mem_hermitianDual_grsCode_iff`;
  Proposition 2.2 ↔
  `exists_hermitianSelfOrthogonal_grsCode_of_poly`.

## Formalization notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2609_09943

/-! ### Quadratic finite field, Frobenius involution, trace, and norm -/

section TraceNormDefs

variable {K : Type*} [Field K]

/-- Relative trace `Tr(x) = x + x ^ q` for `𝔽_{q^2} / 𝔽_q`. -/
def traceQ (q : ℕ) (x : K) : K := x + x ^ q
/-- Defining equation for `traceQ`. -/
theorem traceQ_def (q : ℕ) (x : K) : traceQ q x = x + x ^ q := (rfl)

/-- Relative norm `N(x) = x ^ (q + 1)` for `𝔽_{q^2} / 𝔽_q`. -/
def normQ (q : ℕ) (x : K) : K := x ^ (q + 1)
/-- Defining equation for `normQ`. -/
theorem normQ_def (q : ℕ) (x : K) : normQ q x = x ^ (q + 1) := (rfl)
/-- `normQ q 0 = 0`. -/
@[simp] theorem normQ_zero (q : ℕ) : normQ q (0 : K) = 0 := by simp [normQ]
/-- `normQ q 1 = 1`. -/
@[simp] theorem normQ_one (q : ℕ) : normQ q (1 : K) = 1 := by simp [normQ]
/-- `normQ q` is multiplicative. -/
theorem normQ_mul (q : ℕ) (x y : K) : normQ q (x * y) = normQ q x * normQ q y := by
  simp [normQ, mul_pow]

end TraceNormDefs

section FieldPrelims

variable {K : Type*} [Field K] [Fintype K] {q : ℕ}

/-- In a finite field `K` of cardinality `q ^ 2`, `1 < q`. -/
theorem one_lt_q_of_card_eq_sq (hK : Fintype.card K = q ^ 2) : 1 < q :=
  FiniteField.one_lt_of_natCard_eq_sq (Nat.card_eq_fintype_card.trans hK)

/-- In a finite field `K` of cardinality `q ^ 2`, `0 < q`. -/
theorem q_pos_of_card_eq_sq (hK : Fintype.card K = q ^ 2) : 0 < q :=
  Nat.zero_lt_one.trans (one_lt_q_of_card_eq_sq hK)

/-- In a finite field `K` of cardinality `q ^ 2` with `q` odd, `3 ≤ q`. -/
theorem three_le_q_of_odd (hq : Odd q) (hK : Fintype.card K = q ^ 2) : 3 ≤ q := by
  have := one_lt_q_of_card_eq_sq hK; obtain ⟨_, rfl⟩ := hq; omega

/-- If `Fintype.card K = q ^ 2`, then `q = p ^ m` for a prime `p` with `CharP K p`. -/
theorem exists_prime_pow_of_card_eq_sq (hK : Fintype.card K = q ^ 2) :
    ∃ p m : ℕ, Nat.Prime p ∧ CharP K p ∧ q = p ^ m := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card K p
  obtain ⟨m, -, hqm⟩ := (Nat.dvd_prime_pow hprime).mp ⟨q, by rw [← hcard, hK, sq]⟩
  exact ⟨p, m, hprime, hchar, hqm⟩

/-- In a finite field `K` of cardinality `q ^ 2` with `q` odd, `(2 : K) ≠ 0`. -/
theorem two_ne_zero_of_odd (hq : Odd q) (hK : Fintype.card K = q ^ 2) : (2 : K) ≠ 0 := by
  have h1 := one_lt_q_of_card_eq_sq hK
  obtain ⟨p, m, hprime, hchar, rfl⟩ := exists_prime_pow_of_card_eq_sq hK
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hp_odd : Odd p := hq.of_dvd_nat (dvd_pow_self p hm0)
  have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hp_odd
  intro h2
  have h2' : ((2 : ℕ) : K) = 0 := by simpa using h2
  exact ((Nat.dvd_prime Nat.prime_two).mp ((CharP.cast_eq_zero_iff K p 2).mp h2')).elim
    hprime.ne_one hp2

/-- In a finite field `K` of cardinality `q ^ 2` with `q` odd, `(-1 : K) ≠ 1`. -/
theorem neg_one_ne_one_of_odd (hq : Odd q) (hK : Fintype.card K = q ^ 2) : (-1 : K) ≠ 1 :=
  fun h ↦ two_ne_zero_of_odd hq hK <| by
    rw [← one_add_one_eq_two]; nth_rw 1 [← h]; exact neg_add_cancel 1

/-- Raising to the `q`-th power is additive on `K` of cardinality `q ^ 2`. -/
theorem add_pow_q (hK : Fintype.card K = q ^ 2) (x y : K) : (x + y) ^ q = x ^ q + y ^ q := by
  simpa [FiniteField.qFrobeniusEquiv_apply] using
    (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)).map_add x y

/-- Raising to the `q`-th power preserves subtraction on `K` of cardinality `q ^ 2`. -/
theorem sub_pow_q (hK : Fintype.card K = q ^ 2) (x y : K) : (x - y) ^ q = x ^ q - y ^ q := by
  simpa [FiniteField.qFrobeniusEquiv_apply] using
    (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)).map_sub x y

/-- The `q`-th power map is an involution on `K` of cardinality `q ^ 2`. -/
theorem pow_q_pow_q (hK : Fintype.card K = q ^ 2) (x : K) : (x ^ q) ^ q = x := by
  simpa [FiniteField.qFrobeniusEquiv_apply] using
    FiniteField.qFrobeniusEquiv_involutive (Nat.card_eq_fintype_card.trans hK) x

/-- On `K` of cardinality `q ^ 2`, `traceQ q 0 = 0`. -/
@[simp] theorem traceQ_zero (hK : Fintype.card K = q ^ 2) : traceQ q (0 : K) = 0 := by
  simp [traceQ, (q_pos_of_card_eq_sq hK).ne']
/-- On `K` of cardinality `q ^ 2`, `traceQ q` is additive. -/
theorem traceQ_add (hK : Fintype.card K = q ^ 2) (x y : K) :
    traceQ q (x + y) = traceQ q x + traceQ q y := by simp only [traceQ, add_pow_q hK]; ring
/-- On `K` of cardinality `q ^ 2`, `traceQ q (x ^ q) = traceQ q x`. -/
theorem traceQ_pow_q (hK : Fintype.card K = q ^ 2) (x : K) :
    traceQ q (x ^ q) = traceQ q x := by simp only [traceQ, pow_q_pow_q hK, add_comm]
/-- On `K` of cardinality `q ^ 2`, `normQ q (x ^ q) = normQ q x`. -/
theorem normQ_pow_q (hK : Fintype.card K = q ^ 2) (x : K) : normQ q (x ^ q) = normQ q x := by
  rw [normQ, pow_succ, pow_q_pow_q hK, mul_comm, ← pow_succ, ← normQ]

/-- The fixed base subfield `𝔽_q = {x : K | x ^ q = x}` inside `K`, packaged as a `Subfield K`. -/
def fqSubfield (hK : Fintype.card K = q ^ 2) : Subfield K where
  carrier := {x : K | x ^ q = x}
  mul_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [mul_pow, ha, hb]
  one_mem' := one_pow q
  add_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [add_pow_q hK, ha, hb]
  zero_mem' := zero_pow (q_pos_of_card_eq_sq hK).ne'
  neg_mem' {x} hx := by
    dsimp at hx ⊢
    simpa [hx, FiniteField.qFrobeniusEquiv_apply] using
      (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)).map_neg x
  inv_mem' x hx := by dsimp at hx ⊢; rw [inv_pow, hx]
/-- Membership in `fqSubfield hK` is equivalent to `x ^ q = x`. -/
@[simp, grind =] theorem mem_fqSubfield (hK : Fintype.card K = q ^ 2) {x : K} :
    x ∈ fqSubfield hK ↔ x ^ q = x := Iff.rfl

end FieldPrelims

/-! ### Base subfield `fqSet`, `fqUnitSet`, `unitNormSet`, and primitive generators -/

/-- The fixed base subfield `𝔽_q = {x ∈ K | x ^ q = x}` as a `Finset K`. -/
def fqSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) : Finset K :=
  Finset.univ.filter fun x : K ↦ x ^ q = x
/-- Defining equation for `fqSet`. -/
theorem fqSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    fqSet K q = Finset.univ.filter fun x : K ↦ x ^ q = x := (rfl)

/-- The nonzero elements `𝔽_q* = {x ∈ K | x ≠ 0 ∧ x ^ q = x}` of `𝔽_q`. -/
def fqUnitSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) : Finset K :=
  Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ q = x
/-- Defining equation for `fqUnitSet`. -/
theorem fqUnitSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    fqUnitSet K q = Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ q = x := (rfl)

/-- The unit-norm kernel `U = {z ∈ K | z ^ (q + 1) = 1}` of `normQ q`. -/
def unitNormSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) : Finset K :=
  Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1
/-- Defining equation for `unitNormSet`. -/
theorem unitNormSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    unitNormSet K q = Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1 := (rfl)

section SubsetsAndGenerators

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Membership in `fqSet K q` is equivalent to `x ^ q = x`. -/
@[simp, grind =] theorem mem_fqSet {x : K} : x ∈ fqSet K q ↔ x ^ q = x := by simp [fqSet]

/-- Canonical equivalence between `fqSubfield hK` and `fqSet K q`. -/
def fqSubfieldEquivFqSet (hK : Fintype.card K = q ^ 2) : fqSubfield hK ≃ fqSet K q where
  toFun x := ⟨x.1, mem_fqSet.mpr x.2⟩
  invFun x := ⟨x.1, mem_fqSet.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Coercion compatibility for `fqSubfieldEquivFqSet`. -/
@[simp] theorem fqSubfieldEquivFqSet_coe (hK : Fintype.card K = q ^ 2) (x : fqSubfield hK) :
    ((fqSubfieldEquivFqSet hK x : fqSet K q) : K) = x := (rfl)
/-- Inverse coercion compatibility for `fqSubfieldEquivFqSet`. -/
@[simp] theorem fqSubfieldEquivFqSet_symm_coe (hK : Fintype.card K = q ^ 2) (x : fqSet K q) :
    ((fqSubfieldEquivFqSet hK).symm x : K) = x := (rfl)
/-- Explicit `Fintype` structure on `fqSubfield hK` transported from `fqSet K q`. -/
@[instance_reducible] def fintypeFqSubfield (hK : Fintype.card K = q ^ 2) :
    Fintype (fqSubfield hK) := Fintype.ofEquiv (fqSet K q) (fqSubfieldEquivFqSet hK).symm

/-- Canonical `Fintype` instance on `fqSubfield hK` when `[DecidableEq K]` is available. -/
instance instFintypeFqSubfield (hK : Fintype.card K = q ^ 2) : Fintype (fqSubfield hK) :=
  fintypeFqSubfield hK

/-- On `K` of cardinality `q ^ 2`, `0 ∈ fqSet K q`. -/
theorem zero_mem_fqSet (hK : Fintype.card K = q ^ 2) : (0 : K) ∈ fqSet K q := by
  rw [mem_fqSet, zero_pow (q_pos_of_card_eq_sq hK).ne']
/-- `1 ∈ fqSet K q`. -/
theorem one_mem_fqSet : (1 : K) ∈ fqSet K q := by rw [mem_fqSet, one_pow]
/-- `fqSet K q` is closed under negation on `K` of cardinality `q ^ 2`. -/
theorem neg_mem_fqSet (hK : Fintype.card K = q ^ 2) {x : K} (hx : x ∈ fqSet K q) :
    -x ∈ fqSet K q := by
  rw [mem_fqSet] at hx ⊢
  simpa [hx, FiniteField.qFrobeniusEquiv_apply] using
    (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)).map_neg x
/-- `-1 ∈ fqSet K q` on `K` of cardinality `q ^ 2`. -/
theorem neg_one_mem_fqSet (hK : Fintype.card K = q ^ 2) : (-1 : K) ∈ fqSet K q :=
  neg_mem_fqSet hK one_mem_fqSet
/-- `fqSet K q` is closed under addition on `K` of cardinality `q ^ 2`. -/
theorem add_mem_fqSet (hK : Fintype.card K = q ^ 2) {x y : K}
    (hx : x ∈ fqSet K q) (hy : y ∈ fqSet K q) : x + y ∈ fqSet K q := by
  rw [mem_fqSet] at hx hy ⊢; rw [add_pow_q hK, hx, hy]
/-- `fqSet K q` is closed under subtraction on `K` of cardinality `q ^ 2`. -/
theorem sub_mem_fqSet (hK : Fintype.card K = q ^ 2) {x y : K}
    (hx : x ∈ fqSet K q) (hy : y ∈ fqSet K q) : x - y ∈ fqSet K q := by
  rw [mem_fqSet] at hx hy ⊢; rw [sub_pow_q hK, hx, hy]
/-- `fqSet K q` is closed under multiplication. -/
theorem mul_mem_fqSet {x y : K} (hx : x ∈ fqSet K q) (hy : y ∈ fqSet K q) :
    x * y ∈ fqSet K q := by rw [mem_fqSet] at hx hy ⊢; rw [mul_pow, hx, hy]
/-- `fqSet K q` is closed under inversion. -/
theorem inv_mem_fqSet {x : K} (hx : x ∈ fqSet K q) : x⁻¹ ∈ fqSet K q := by
  rw [mem_fqSet] at hx ⊢; rw [inv_pow, hx]
/-- `fqSet K q` is closed under division. -/
theorem div_mem_fqSet {x y : K} (hx : x ∈ fqSet K q) (hy : y ∈ fqSet K q) :
    x / y ∈ fqSet K q := by rw [div_eq_mul_inv]; exact mul_mem_fqSet hx (inv_mem_fqSet hy)
/-- Every trace value `traceQ q x` lies in `fqSet K q`. -/
theorem traceQ_mem_fqSet (hK : Fintype.card K = q ^ 2) (x : K) : traceQ q x ∈ fqSet K q := by
  rw [mem_fqSet, traceQ, add_pow_q hK, pow_q_pow_q hK, add_comm]
/-- Every norm value `normQ q x` lies in `fqSet K q`. -/
theorem normQ_mem_fqSet (hK : Fintype.card K = q ^ 2) (x : K) : normQ q x ∈ fqSet K q := by
  rw [mem_fqSet]
  exact (show (normQ q x) ^ q = normQ q (x ^ q) by simp [normQ, ← pow_mul, mul_comm]).trans
    (normQ_pow_q hK x)

/-- Membership in `fqUnitSet K q` is equivalent to `x ≠ 0 ∧ x ^ q = x`. -/
@[simp, grind =] theorem mem_fqUnitSet {x : K} : x ∈ fqUnitSet K q ↔ x ≠ 0 ∧ x ^ q = x := by
  simp [fqUnitSet]

/-- On `K` of cardinality `q ^ 2`, `x ∈ fqUnitSet K q ↔ x ^ (q - 1) = 1`. -/
theorem mem_fqUnitSet_iff_pow_sub_one (hK : Fintype.card K = q ^ 2) {x : K} :
    x ∈ fqUnitSet K q ↔ x ^ (q - 1) = 1 := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq1.le
  rw [mem_fqUnitSet]
  refine ⟨fun ⟨hx0, hxq⟩ ↦ mul_right_cancel₀ hx0 (by rw [← pow_succ, hq_eq, one_mul, hxq]),
    fun hpow ↦ ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  exact ⟨hx0, by rw [← hq_eq, pow_succ, hpow, one_mul]⟩

/-- Membership in `unitNormSet K q` is equivalent to `z ^ (q + 1) = 1`. -/
@[simp, grind =] theorem mem_unitNormSet {z : K} : z ∈ unitNormSet K q ↔ z ^ (q + 1) = 1 := by
  simp [unitNormSet]
/-- Every element of `unitNormSet K q` is nonzero. -/
theorem ne_zero_of_mem_unitNormSet {z : K} (hz : z ∈ unitNormSet K q) : z ≠ 0 := by
  rintro rfl; rw [mem_unitNormSet, zero_pow (Nat.succ_ne_zero q)] at hz; exact zero_ne_one hz
/-- For `z ∈ unitNormSet K q`, `z ^ q = z⁻¹`. -/
theorem pow_q_of_mem_unitNormSet {z : K} (hz : z ∈ unitNormSet K q) : z ^ q = z⁻¹ := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_unitNormSet hz
  exact mul_right_cancel₀ hz0 (by rw [← pow_succ, mem_unitNormSet.mp hz, inv_mul_cancel₀ hz0])
/-- `1 ∈ unitNormSet K q`. -/
theorem one_mem_unitNormSet : (1 : K) ∈ unitNormSet K q := by rw [mem_unitNormSet, one_pow]
/-- When `q` is odd, `-1 ∈ unitNormSet K q`. -/
theorem neg_one_mem_unitNormSet (hq : Odd q) : (-1 : K) ∈ unitNormSet K q := by
  rw [mem_unitNormSet]; exact (hq.add_odd odd_one).neg_one_pow
/-- `unitNormSet K q` is closed under multiplication. -/
theorem mul_mem_unitNormSet {z₁ z₂ : K}
    (hz₁ : z₁ ∈ unitNormSet K q) (hz₂ : z₂ ∈ unitNormSet K q) : z₁ * z₂ ∈ unitNormSet K q := by
  rw [mem_unitNormSet] at hz₁ hz₂ ⊢; rw [mul_pow, hz₁, hz₂, mul_one]
/-- `unitNormSet K q` is closed under inversion. -/
theorem inv_mem_unitNormSet {z : K} (hz : z ∈ unitNormSet K q) : z⁻¹ ∈ unitNormSet K q := by
  rw [mem_unitNormSet] at hz ⊢; rw [inv_pow, hz, inv_one]

omit [DecidableEq K] in
/-- For every nonzero `x : K` on `K` of cardinality `q ^ 2`, `x ^ ((q - 1) * (q + 1)) = 1`. -/
theorem pow_q_sub_one_mul_q_add_one_eq_one (hK : Fintype.card K = q ^ 2) {x : K} (hx : x ≠ 0) :
    x ^ ((q - 1) * (q + 1)) = 1 := by
  rw [show (q - 1) * (q + 1) = Fintype.card K - 1 by rw [hK, mul_comm, ← Nat.sq_sub_sq, one_pow]]
  exact FiniteField.pow_card_sub_one_eq_one x hx

omit [Fintype K] in
private lemma card_filter_pow_eq_le (s : Finset K) {n : ℕ} (hn : 0 < n) (b : K) :
    ({x ∈ s | x ^ n = b}).card ≤ n := by
  have hne : (X ^ n - C b : K[X]) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn b
  refine (Polynomial.card_le_degree_of_subset_roots (p := (X ^ n - C b : K[X]))
    fun x hx ↦ ?_).trans (by simp : (X ^ n - C b : K[X]).natDegree = n).le
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, (Finset.mem_filter.mp hx).2,
    sub_self]

private lemma pow_image_eq_of_mul_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcard : Fintype.card K - 1 = m * n) {T : Finset K} (hT : ∀ y, y ∈ T ↔ y ^ n = 1)
    (hsub : ((Finset.univ : Finset K).erase 0).image (· ^ m) ⊆ T) :
    T.card = n ∧ ((Finset.univ : Finset K).erase 0).image (· ^ m) = T := by
  have hs : ((Finset.univ : Finset K).erase 0).card = m * n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have hfib := Finset.card_le_mul_card_image ((Finset.univ : Finset K).erase 0) m fun b _ ↦
    card_filter_pow_eq_le _ hm b
  rw [hs] at hfib
  have hge := Nat.le_of_mul_le_mul_left hfib hm
  have hle_T : T.card ≤ n := by
    rw [show T = {y ∈ (Finset.univ : Finset K) | y ^ n = 1} by ext y; simp [hT]]
    exact card_filter_pow_eq_le Finset.univ hn 1
  have hle_img := Finset.card_le_card hsub
  exact ⟨by omega, Finset.eq_of_subset_of_card_le hsub (by omega)⟩

private lemma fqUnitSet_ker_range (hK : Fintype.card K = q ^ 2) :
    (fqUnitSet K q).card = q - 1 ∧
      ((Finset.univ : Finset K).erase 0).image (· ^ (q + 1)) = fqUnitSet K q := by
  refine pow_image_eq_of_mul_eq (by positivity) (Nat.sub_pos_of_lt (one_lt_q_of_card_eq_sq hK))
    (by rw [hK, ← Nat.sq_sub_sq, one_pow]) (fun _ ↦ mem_fqUnitSet_iff_pow_sub_one hK) fun _ hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_fqUnitSet_iff_pow_sub_one hK, ← pow_mul, mul_comm]
  exact pow_q_sub_one_mul_q_add_one_eq_one hK (Finset.mem_erase.mp hx).1

private lemma unitNormSet_ker_range (hK : Fintype.card K = q ^ 2) :
    (unitNormSet K q).card = q + 1 ∧
      ((Finset.univ : Finset K).erase 0).image (· ^ (q - 1)) = unitNormSet K q := by
  refine pow_image_eq_of_mul_eq (Nat.sub_pos_of_lt (one_lt_q_of_card_eq_sq hK)) (by positivity)
    (by rw [hK, mul_comm, ← Nat.sq_sub_sq, one_pow]) (fun _ ↦ mem_unitNormSet) fun _ hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_unitNormSet, ← pow_mul]
  exact pow_q_sub_one_mul_q_add_one_eq_one hK (Finset.mem_erase.mp hx).1

/-- On `K` of cardinality `q ^ 2`, `(fqUnitSet K q).card = q - 1`. -/
theorem card_fqUnitSet (hK : Fintype.card K = q ^ 2) : (fqUnitSet K q).card = q - 1 :=
  (fqUnitSet_ker_range hK).1

/-- On `K` of cardinality `q ^ 2`, `(unitNormSet K q).card = q + 1`. -/
theorem card_unitNormSet (hK : Fintype.card K = q ^ 2) : (unitNormSet K q).card = q + 1 :=
  (unitNormSet_ker_range hK).1

/-- Surjectivity of `x ↦ x ^ (q - 1)` from `K \ {0}` onto `unitNormSet K q`. -/
theorem exists_pow_sub_one_eq_of_mem_unitNormSet (hK : Fintype.card K = q ^ 2) {δ : K}
    (hδ : δ ∈ unitNormSet K q) : ∃ x : K, x ≠ 0 ∧ x ^ (q - 1) = δ := by
  rw [← (unitNormSet_ker_range hK).2, Finset.mem_image] at hδ
  obtain ⟨x, hx, hpow⟩ := hδ; exact ⟨x, (Finset.mem_erase.mp hx).1, hpow⟩

/-- On `K` of cardinality `q ^ 2`, `(fqSet K q).card = q`. -/
theorem card_fqSet (hK : Fintype.card K = q ^ 2) : (fqSet K q).card = q := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hins : fqSet K q = insert (0 : K) (fqUnitSet K q) := by
    ext x; simp only [mem_fqSet, Finset.mem_insert, mem_fqUnitSet]
    by_cases hx : x = 0 <;> [simp [hx, zero_pow (q_pos_of_card_eq_sq hK).ne']; simp [hx]]
  rw [hins, Finset.card_insert_of_notMem (by simp [mem_fqUnitSet]), card_fqUnitSet hK]; omega

omit [DecidableEq K] in
/-- The `Nat.card` of the fixed subfield `fqSubfield hK` is `q`. -/
theorem natCard_fqSubfield (hK : Fintype.card K = q ^ 2) : Nat.card (fqSubfield hK) = q := by
  classical
  rw [Nat.card_congr (fqSubfieldEquivFqSet hK), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_fqSet hK]

omit [DecidableEq K] in
/-- The `Fintype.card` of the fixed subfield `fqSubfield hK` is `q`. -/
theorem card_fqSubfield (hK : Fintype.card K = q ^ 2) [Fintype (fqSubfield hK)] :
    Fintype.card (fqSubfield hK) = q := by
  rw [← Nat.card_eq_fintype_card, natCard_fqSubfield hK]

omit [DecidableEq K] in
/-- The unit group `Kˣ` of `K` of cardinality `q ^ 2` has a generator `g` of order `q ^ 2 - 1`. -/
theorem exists_primitive_generator (hK : Fintype.card K = q ^ 2) :
    ∃ g : Kˣ, orderOf g = q ^ 2 - 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hK] at hg
  exact ⟨g, hg⟩

omit [DecidableEq K] in
/-- If `orderOf g = q ^ 2 - 1` in `Kˣ`, then `orderOf (g ^ (q - 1)) = q + 1`. -/
theorem orderOf_units_pow_q_sub_one (hK : Fintype.card K = q ^ 2) {g : Kˣ}
    (hg : orderOf g = q ^ 2 - 1) : orderOf (g ^ (q - 1)) = q + 1 := by
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
  rw [orderOf_pow, hg, hfac, Nat.gcd_eq_right (dvd_mul_right (q - 1) (q + 1)),
    Nat.mul_div_right (q + 1) (Nat.sub_pos_of_lt (one_lt_q_of_card_eq_sq hK))]

omit [DecidableEq K] in
/-- If `orderOf g = q ^ 2 - 1` in `Kˣ`, then `orderOf ((g : K) ^ (q - 1)) = q + 1`. -/
theorem orderOf_pow_q_sub_one (hK : Fintype.card K = q ^ 2) {g : Kˣ}
    (hg : orderOf g = q ^ 2 - 1) : orderOf ((g : K) ^ (q - 1)) = q + 1 := by
  rw [← Units.val_pow_eq_pow_val, orderOf_units, orderOf_units_pow_q_sub_one hK hg]

omit [Fintype K] [DecidableEq K] in
/-- If `orderOf g = q ^ 2 - 1` in `Kˣ`, then `orderOf (g ^ (q + 1)) = q - 1`. -/
theorem orderOf_units_pow_q_add_one [Finite K] {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) :
    orderOf (g ^ (q + 1)) = q - 1 := by
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by rw [← Nat.sq_sub_sq, one_pow]
  rw [orderOf_pow, hg, hfac, Nat.gcd_eq_right (dvd_mul_right (q + 1) (q - 1)),
    Nat.mul_div_right (q - 1) (Nat.succ_pos q)]

omit [Fintype K] [DecidableEq K] in
/-- If `orderOf g = q ^ 2 - 1` in `Kˣ`, then `orderOf ((g : K) ^ (q + 1)) = q - 1`. -/
theorem orderOf_pow_q_add_one [Finite K] {g : Kˣ} (hg : orderOf g = q ^ 2 - 1) :
    orderOf ((g : K) ^ (q + 1)) = q - 1 := by
  rw [← Units.val_pow_eq_pow_val, orderOf_units, orderOf_units_pow_q_add_one hg]

end SubsetsAndGenerators

/-! ### Hermitian duals, MDS duality, vanishing polynomials, and Lagrange coefficients -/

section PolyAndNodalDefs

variable {K : Type*} [Field K]

/-- Coordinatewise `q`-th power map `x^q = (x_i^q)_{i ∈ ι}` on words `x : ι → K`. -/
def wordFrobenius (q : ℕ) {ι : Type*} (x : ι → K) : ι → K := fun i ↦ (x i) ^ q
/-- Defining equation for `wordFrobenius`. -/
theorem wordFrobenius_def (q : ℕ) {ι : Type*} (x : ι → K) :
    wordFrobenius q x = fun i ↦ (x i) ^ q := (rfl)
/-- Pointwise evaluation of `wordFrobenius q x` at `i`. -/
@[simp, grind =] theorem wordFrobenius_apply (q : ℕ) {ι : Type*} (x : ι → K) (i : ι) :
    wordFrobenius q x i = (x i) ^ q := (rfl)

/-- Monic vanishing polynomial `F_S(X) = ∏ β ∈ S, (X - C β)` of `S : Finset K`. -/
def vanishingPoly (S : Finset K) : K[X] := ∏ β ∈ S, (X - C β)
/-- Defining product formula for `vanishingPoly`. -/
theorem vanishingPoly_def (S : Finset K) : vanishingPoly S = ∏ β ∈ S, (X - C β) := (rfl)
/-- `vanishingPoly S` is monic. -/
theorem monic_vanishingPoly (S : Finset K) : (vanishingPoly S).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun β _ ↦ Polynomial.monic_X_sub_C β
/-- `(vanishingPoly S).natDegree = S.card`. -/
@[simp] theorem natDegree_vanishingPoly (S : Finset K) : (vanishingPoly S).natDegree = S.card := by
  rw [vanishingPoly, Polynomial.natDegree_prod_of_monic _ _ fun β _ ↦ Polynomial.monic_X_sub_C β]
  simp
/-- Pointwise evaluation formula for `vanishingPoly S`. -/
theorem eval_vanishingPoly (S : Finset K) (x : K) :
    (vanishingPoly S).eval x = ∏ β ∈ S, (x - β) := by simp [vanishingPoly, Polynomial.eval_prod]
/-- `(vanishingPoly S).eval x = 0 ↔ x ∈ S`. -/
@[simp] theorem eval_vanishingPoly_eq_zero_iff (S : Finset K) (x : K) :
    (vanishingPoly S).eval x = 0 ↔ x ∈ S := by
  simp [eval_vanishingPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Barycentric Lagrange coefficient `w_α = ∏_{β ∈ A \ {α}} (α - β)⁻¹` via `grsNodalUnit`. -/
def lagrangeCoeff (A : Finset K) (α : A) : K :=
  (TauCeti.grsNodalUnit Subtype.val_injective α : K)
/-- Defining equation for `lagrangeCoeff`. -/
theorem lagrangeCoeff_def (A : Finset K) (α : A) :
    lagrangeCoeff A α = (TauCeti.grsNodalUnit Subtype.val_injective α : K) := (rfl)
/-- Every `lagrangeCoeff A α` is nonzero. -/
theorem lagrangeCoeff_ne_zero (A : Finset K) (α : A) : lagrangeCoeff A α ≠ 0 := Units.ne_zero _

/-- Explicit product formula `lagrangeCoeff A α = ∏ β ∈ A.erase α, (α - β)⁻¹`. -/
theorem lagrangeCoeff_eq_prod_inv [DecidableEq K] (A : Finset K) (α : A) :
    lagrangeCoeff A α = ∏ β ∈ A.erase (α : K), ((α : K) - β)⁻¹ := by
  rw [lagrangeCoeff_def, TauCeti.coe_grsNodalUnit]
  let emb : A ↪ K := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (Finset.univ.erase α).map emb = A.erase (α : K) := by
    ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, emb,
      Function.Embedding.coeFn_mk, ne_eq]
    exact ⟨fun ⟨⟨y, hyA⟩, hyne, hxy⟩ ↦ hxy ▸ ⟨fun h ↦ hyne (Subtype.ext h), hyA⟩,
      fun ⟨hxne, hxA⟩ ↦ ⟨⟨x, hxA⟩, fun h ↦ hxne (congrArg Subtype.val h), rfl⟩⟩
  rw [← hmap, Finset.prod_map]; rfl

/-- Derivative formula `lagrangeCoeff A α = ((derivative (vanishingPoly A)).eval α)⁻¹`. -/
theorem lagrangeCoeff_eq_inv_eval_derivative (A : Finset K) (α : A) :
    lagrangeCoeff A α = ((Polynomial.derivative (vanishingPoly A)).eval (α : K))⁻¹ := by
  classical
  have hsplit : vanishingPoly A = (X - C (α : K)) * vanishingPoly (A.erase (α : K)) := by
    rw [vanishingPoly_def, vanishingPoly_def, ← Finset.mul_prod_erase A _ α.2]
  have hderiv : (Polynomial.derivative (vanishingPoly A)).eval (α : K) =
      ∏ β ∈ A.erase (α : K), ((α : K) - β) := by
    rw [hsplit, Polynomial.derivative_mul]; simp [eval_vanishingPoly]
  rw [lagrangeCoeff_eq_prod_inv, hderiv, Finset.prod_inv_distrib]

/-- Euler–Jacobi vanishing: `∑ α : A, lagrangeCoeff A α * p.eval α = 0` for `deg p < |A| - 1`. -/
theorem sum_lagrangeCoeff_mul_eval_eq_zero (A : Finset K) {p : K[X]}
    (hp : p.degree < ↑(A.card - 1)) : ∑ α : A, lagrangeCoeff A α * p.eval (α : K) = 0 := by
  apply TauCeti.sum_grsNodalUnit_mul_eval_eq_zero Subtype.val_injective
  simpa [Fintype.card_coe] using hp

end PolyAndNodalDefs

section CodingPrelims

variable {K : Type*} [Field K] [Fintype K] {q : ℕ}

/-- `x ∈ Submodule.hermitianDual q _ C` iff `wordFrobenius q x ∈ Submodule.euclideanDual C`. -/
theorem mem_hermitianDual_iff_wordFrobenius_mem_euclideanDual (hK : Fintype.card K = q ^ 2)
    {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode K ι) (x : ι → K) :
    x ∈ Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C ↔
      wordFrobenius q x ∈ Submodule.euclideanDual C := by
  rw [Submodule.mem_hermitianDual, Submodule.mem_euclideanDual]
  refine forall₂_congr fun c _ ↦ ?_
  simp only [CodingTheory.hermitianInner_def, dotProduct, wordFrobenius_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ mul_comm ((x i) ^ q) (c i)]

/-- `Submodule.hermitianDual q _ C ≠ ⊥ ↔ C ≠ ⊤`. -/
theorem hermitianDual_ne_bot_iff (hK : Fintype.card K = q ^ 2) {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode K ι} :
    Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C ≠ ⊥ ↔ C ≠ ⊤ := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simpa only [Submodule.hermitianDual_hermitianDual, Submodule.hermitianDual_bot] using
    congrArg (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK)) h

/-- Every nonzero Hermitian self-orthogonal code has `finrank K C < Fintype.card ι`. -/
theorem finrank_lt_card_of_isHermitianSelfOrthogonal_of_ne_bot (hK : Fintype.card K = q ^ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode K ι}
    (hC : Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK) C)
    (hbot : C ≠ ⊥) :
    Module.finrank K C < Fintype.card ι := by
  have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hbot
  have hpos : 0 < Module.finrank K C := Module.finrank_pos
  have h2 := hC.two_mul_finrank_le_card
  omega

/-- `wordFrobenius q` is an involution on `ι → K`. -/
@[simp] theorem wordFrobenius_wordFrobenius (hK : Fintype.card K = q ^ 2) {ι : Type*}
    (x : ι → K) : wordFrobenius q (wordFrobenius q x) = x := by
  ext i; rw [wordFrobenius_apply, wordFrobenius_apply, pow_q_pow_q hK]

/-- `wordFrobenius q` preserves Hamming distance on `ι → K`. -/
@[simp] theorem hammingDist_wordFrobenius [DecidableEq K] (hK : Fintype.card K = q ^ 2)
    {ι : Type*} [Fintype ι] (x y : ι → K) :
    hammingDist (wordFrobenius q x) (wordFrobenius q y) = hammingDist x y := by
  simp only [hammingDist, wordFrobenius_apply]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa only [pow_q_pow_q hK] using congrArg (· ^ q) h

/-- `Submodule.hermitianDual q _ C` and `Submodule.euclideanDual C` have equal minimum
Hamming distance. -/
theorem hammingMinDist_hermitianDual_eq_euclideanDual [DecidableEq K]
    (hK : Fintype.card K = q ^ 2) {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode K ι) :
    (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C :
        Set (ι → K)).hammingMinDist =
      (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist := by
  have himg :
      wordFrobenius q ''
        (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C : Set (ι → K)) =
      (Submodule.euclideanDual C : Set (ι → K)) := by
    ext y; simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_hermitianDual_iff_wordFrobenius_mem_euclideanDual hK C
      x).mp hx, fun hy ↦ ⟨wordFrobenius q y, ?_, wordFrobenius_wordFrobenius hK y⟩⟩
    rwa [mem_hermitianDual_iff_wordFrobenius_mem_euclideanDual hK C, wordFrobenius_wordFrobenius hK]
  rw [← himg, Set.hammingMinDist_image (wordFrobenius q)]
  exact fun x _ y _ _ ↦ hammingDist_wordFrobenius hK x y

/-- For `C ≠ ⊥` and `C ≠ ⊤`,
`TauCeti.IsMDS (Submodule.hermitianDual q _ C) ↔ TauCeti.IsMDS C`. -/
theorem isMDS_hermitianDual_iff [DecidableEq K] (hK : Fintype.card K = q ^ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode K ι} (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    TauCeti.IsMDS (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C) ↔
      TauCeti.IsMDS C := by
  have hne_h : Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C ≠ ⊥ :=
    (hermitianDual_ne_bot_iff hK).mpr htop
  have hne_e : C.euclideanDual ≠ ⊥ := fun h ↦ htop <| by
    simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
      congrArg Submodule.euclideanDual h
  have hdim :
      Module.finrank K (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C) =
        Module.finrank K C.euclideanDual := by
    have h1 := Submodule.finrank_add_finrank_hermitianDual (Nat.card_eq_fintype_card.trans hK) C
    have h2 := Submodule.finrank_add_finrank_euclideanDual C
    omega
  rw [TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop, TauCeti.isMDS_iff_of_ne_bot hne_h,
    TauCeti.isMDS_iff_of_ne_bot hne_e, hdim, hammingMinDist_hermitianDual_eq_euclideanDual hK C]

/-- For a proper nonzero MDS code `C`,
`(Submodule.hermitianDual q _ C).hammingMinDist = finrank K C + 1`. -/
theorem hammingMinDist_hermitianDual_of_isMDS [DecidableEq K] (hK : Fintype.card K = q ^ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode K ι}
    (hbot : C ≠ ⊥) (htop : C ≠ ⊤) (hmds : TauCeti.IsMDS C) :
    (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C :
        Set (ι → K)).hammingMinDist =
      Module.finrank K C + 1 := by
  have hsum := ((isMDS_hermitianDual_iff hK hbot htop).mpr hmds).finrank_add_hammingMinDist
  have hdim := Submodule.finrank_add_finrank_hermitianDual (Nat.card_eq_fintype_card.trans hK) C
  omega

/-- Polynomial characterization of codewords in
`Submodule.hermitianDual q _ (grsCode Subtype.val v k)`. -/
theorem mem_hermitianDual_grsCode_iff (hK : Fintype.card K = q ^ 2) (A : Finset K)
    (v : A → Kˣ) {k : ℕ} (hk : k ≤ A.card) (f : Polynomial.degreeLT K k) :
    TauCeti.grsEvalLinearMap (Subtype.val : A → K) v k f ∈
        Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK)
          (TauCeti.grsCode (Subtype.val : A → K) v k) ↔
      ∃ g : K[X], g ∈ Polynomial.degreeLT K (A.card - k) ∧
        ∀ α : A, (v α : K) ^ (q + 1) * (f.1.eval (α : K)) ^ q =
          lagrangeCoeff A α * g.eval (α : K) := by
  have hk' : k ≤ Fintype.card A := by simpa [Fintype.card_coe] using hk
  rw [mem_hermitianDual_iff_wordFrobenius_mem_euclideanDual hK,
    TauCeti.euclideanDual_grsCode Subtype.val_injective v hk', Fintype.card_coe,
    TauCeti.mem_grsCode]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ forall_congr' fun α ↦ ?_
  rw [TauCeti.coe_grsDualMultiplier, wordFrobenius_apply, TauCeti.grsEvalLinearMap_apply,
    mul_pow, ← lagrangeCoeff_def, ← mul_right_inj' (Units.ne_zero (v α))]
  have hcancel : (v α : K) * (((↑(v α)⁻¹ : K) * lagrangeCoeff A α) * g.eval (α : K)) =
      lagrangeCoeff A α * g.eval (α : K) := by
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hcancel, pow_succ', mul_assoc, eq_comm]

/-- Frobenius polynomial twist `f^{[q]}(X) = ∑ j, f_j^q X^{q j}` of `f : K[X]`. -/
def polyFrobeniusTwist (hK : Fintype.card K = q ^ 2) (f : K[X]) : K[X] :=
  (f.map (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK) : K →+* K)).expand
    K q
/-- Defining equation for `polyFrobeniusTwist`. -/
theorem polyFrobeniusTwist_def (hK : Fintype.card K = q ^ 2) (f : K[X]) :
    polyFrobeniusTwist hK f =
      (f.map
        (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK) : K →+* K)).expand
        K q := (rfl)
/-- `(polyFrobeniusTwist hK f).eval x = (f.eval x) ^ q`. -/
@[simp, grind =] theorem eval_polyFrobeniusTwist (hK : Fintype.card K = q ^ 2) (f : K[X])
    (x : K) : (polyFrobeniusTwist hK f).eval x = (f.eval x) ^ q := by
  let e := FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)
  rw [polyFrobeniusTwist_def, Polynomial.expand_eval, Polynomial.eval_map,
    ← FiniteField.qFrobeniusEquiv_apply (Nat.card_eq_fintype_card.trans hK) x,
    ← FiniteField.qFrobeniusEquiv_apply (Nat.card_eq_fintype_card.trans hK) (f.eval x)]
  exact Polynomial.eval₂_at_apply (e : K →+* K) x
/-- `(polyFrobeniusTwist hK f).natDegree = q * f.natDegree`. -/
@[simp] theorem natDegree_polyFrobeniusTwist (hK : Fintype.card K = q ^ 2) (f : K[X]) :
    (polyFrobeniusTwist hK f).natDegree = q * f.natDegree := by
  rw [polyFrobeniusTwist_def, Polynomial.natDegree_expand, mul_comm,
    Polynomial.natDegree_map_eq_of_injective
      (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)).injective]

/-- Polynomial criterion producing column multipliers `v : A → Kˣ` for a Hermitian self-orthogonal
`[A.card, k, A.card - k + 1]_{q^2}` MDS GRS code. -/
theorem exists_hermitianSelfOrthogonal_grsCode_of_poly [DecidableEq K]
    (hK : Fintype.card K = q ^ 2) (A : Finset K) {k : ℕ} (hk : 1 ≤ k) {h : K[X]}
    (hdeg : h.natDegree + q * (k - 1) + k + 1 ≤ A.card)
    (hh : ∀ α : A, lagrangeCoeff A α * h.eval (α : K) ∈ fqUnitSet K q) :
    ∃ v : A → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : A → K) v k) ∧
      TauCeti.IsMDS (TauCeti.grsCode (Subtype.val : A → K) v k) ∧
      Module.finrank K (TauCeti.grsCode (Subtype.val : A → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : A → K) v k : Set (A → K)).hammingMinDist =
        A.card - k + 1 := by
  have hk_le : k ≤ A.card := by omega
  have hk_le' : k ≤ Fintype.card A := by simpa [Fintype.card_coe] using hk_le
  have hv_ex : ∀ α : A, ∃ x : K, x ≠ 0 ∧ x ^ (q + 1) = lagrangeCoeff A α * h.eval (α : K) :=
    fun α ↦
      let ⟨h0, hq⟩ := mem_fqUnitSet.mp (hh α)
      FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero
        (Nat.card_eq_fintype_card.trans hK) hq h0
  let v : A → Kˣ := fun α ↦
    Units.mk0 (Classical.choose (hv_ex α)) (Classical.choose_spec (hv_ex α)).1
  have hv_pow : ∀ α : A, (v α : K) ^ (q + 1) = lagrangeCoeff A α * h.eval (α : K) :=
    fun α ↦ (Classical.choose_spec (hv_ex α)).2
  refine ⟨v, ?_, TauCeti.isMDS_grsCode Subtype.val_injective v hk hk_le',
    TauCeti.finrank_grsCode Subtype.val_injective v hk_le',
    by simpa [Fintype.card_coe] using
      TauCeti.hammingMinDist_grsCode Subtype.val_injective v hk hk_le'⟩
  rw [Submodule.isHermitianSelfOrthogonal_def]; intro x hx
  rw [TauCeti.grsCode_def, LinearMap.mem_range] at hx; obtain ⟨f, rfl⟩ := hx
  rw [mem_hermitianDual_grsCode_iff hK A v hk_le f]
  refine ⟨h * polyFrobeniusTwist hK f.1, ?_, fun α ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT]
    by_cases hg0 : h * polyFrobeniusTwist hK f.1 = 0
    · rw [hg0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hf0 : f.1 ≠ 0 := by rintro h0; apply hg0; simp [polyFrobeniusTwist, h0]
      have hf_deg :=
        (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
      have hle1 := Polynomial.natDegree_mul_le (p := h) (q := polyFrobeniusTwist hK f.1)
      rw [natDegree_polyFrobeniusTwist hK] at hle1
      have hle2 : q * f.1.natDegree ≤ q * (k - 1) := Nat.mul_le_mul_left q (by omega)
      rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt]; omega
  · rw [Polynomial.eval_mul, eval_polyFrobeniusTwist, ← mul_assoc, ← hv_pow α]

end CodingPrelims

end Papers.arxiv_2609_09943
