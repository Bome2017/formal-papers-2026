module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2609_09943.CosetIntersections

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2609_09943.ComplementConstruction

/-!
# Anti-Frobenius Coordinates, Trace Fibers, and Monic Vanishing Polynomials

This module formalizes the second part of Section 3.2 (*Intersection formulas and vanishing
polynomials*) of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of
finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_09943.IsAntiFrobenius`, `Papers.arxiv_2609_09943.exists_isAntiFrobenius`,
  `Papers.arxiv_2609_09943.add_mul_pow_q_of_isAntiFrobenius`,
  `Papers.arxiv_2609_09943.traceQ_add_mul_of_isAntiFrobenius`,
  `Papers.arxiv_2609_09943.traceQ_neg_mul_add_mul_of_isAntiFrobenius`,
  `Papers.arxiv_2609_09943.normQ_add_mul_of_isAntiFrobenius`,
  `Papers.arxiv_2609_09943.eq_add_mul_of_isAntiFrobenius`,
  `Papers.arxiv_2609_09943.add_mul_eq_zero_iff_of_isAntiFrobenius`,
  `Papers.arxiv_2609_09943.antiFrobeniusEquiv`: anti-Frobenius basis `{1, ω}` and coordinate API.
* `Papers.arxiv_2609_09943.traceFiberL`, `Papers.arxiv_2609_09943.twistedTraceFiberK`,
  `Papers.arxiv_2609_09943.traceIntersectionPoint`,
  `Papers.arxiv_2609_09943.traceFiberL_inter_twistedTraceFiberK`,
  `Papers.arxiv_2609_09943.traceFiberL_inter_cosetM`,
  `Papers.arxiv_2609_09943.twistedTraceFiberK_inter_cosetM`: trace/twisted-trace affine lines and
  coset intersections.
* `Papers.arxiv_2609_09943.quadCharQ`,
  `Papers.arxiv_2609_09943.card_traceFiberL_inter_normFiberU`,
  `Papers.arxiv_2609_09943.card_twistedTraceFiberK_inter_normFiberU`,
  `Papers.arxiv_2609_09943.vanishingPoly_traceFiberL`,
  `Papers.arxiv_2609_09943.vanishingPoly_normFiberU`,
  `Papers.arxiv_2609_09943.vanishingPoly_twistedTraceFiberK`,
  `Papers.arxiv_2609_09943.vanishingPoly_cosetM`,
  `Papers.arxiv_2609_09943.separable_vanishingPoly`,
  `Papers.arxiv_2609_09943.separable_basic_vanishing_polynomials`:
  quadratic-character trace–norm intersection formulas and monic separable vanishing polynomials.

## Source correspondence

* `hu-ji-2026.tex`, Section 3.2 (lines 357–460):
  Anti-Frobenius coordinate identities (lines 357–362) ↔ `exists_isAntiFrobenius`,
  `add_mul_pow_q_of_isAntiFrobenius`, `traceQ_add_mul_of_isAntiFrobenius`,
  `traceQ_neg_mul_add_mul_of_isAntiFrobenius`, `normQ_add_mul_of_isAntiFrobenius`,
  `eq_add_mul_of_isAntiFrobenius`, `antiFrobeniusEquiv`;
  Proposition 3.6 ↔ `traceFiberL_eq_image`,
  `twistedTraceFiberK_eq_image`, `traceFiberL_inter_twistedTraceFiberK`,
  `traceFiberL_inter_cosetM`, `twistedTraceFiberK_inter_cosetM`;
  Lemma 3.7 ↔
  `card_traceFiberL_inter_normFiberU`, `card_twistedTraceFiberK_inter_normFiberU`;
  Lemma 3.8 ↔ `vanishingPoly_traceFiberL`,
  `vanishingPoly_normFiberU`, `vanishingPoly_twistedTraceFiberK`, `vanishingPoly_cosetM`,
  `separable_vanishingPoly`, `separable_basic_vanishing_polynomials`.

## Formalization notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2609_09943

/-! ### Anti-Frobenius elements, coordinate decomposition, and trace fibers -/

/-- An element `ω : K` is anti-Frobenius for `x ↦ x ^ q` if `ω ≠ 0` and `ω ^ q = -ω`. -/
def IsAntiFrobenius {K : Type*} [Field K] (q : ℕ) (ω : K) : Prop := ω ≠ 0 ∧ ω ^ q = -ω
/-- Defining conjunction for `IsAntiFrobenius`. -/
theorem isAntiFrobenius_def {K : Type*} [Field K] (q : ℕ) (ω : K) :
    IsAntiFrobenius q ω ↔ ω ≠ 0 ∧ ω ^ q = -ω := Iff.rfl
/-- An anti-Frobenius element is nonzero. -/
theorem IsAntiFrobenius.ne_zero {K : Type*} [Field K] {q : ℕ} {ω : K}
    (hω : IsAntiFrobenius q ω) : ω ≠ 0 := hω.1
/-- An anti-Frobenius element satisfies `ω ^ q = -ω`. -/
theorem IsAntiFrobenius.pow_q {K : Type*} [Field K] {q : ℕ} {ω : K}
    (hω : IsAntiFrobenius q ω) : ω ^ q = -ω := hω.2

/-- The trace fiber `L_c = {x ∈ K | traceQ q x = c}` associated to `c : K`. -/
def traceFiberL (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (c : K) : Finset K :=
  Finset.univ.filter fun x : K ↦ traceQ q x = c
/-- Defining equation for `traceFiberL`. -/
theorem traceFiberL_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (c : K) :
    traceFiberL K q c = Finset.univ.filter fun x : K ↦ traceQ q x = c := (rfl)

/-- The twisted trace fiber `K_e = {x ∈ K | traceQ q (-ω * x) = e}` associated to `ω, e : K`. -/
def twistedTraceFiberK (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ω e : K) :
    Finset K :=
  Finset.univ.filter fun x : K ↦ traceQ q (-ω * x) = e
/-- Defining equation for `twistedTraceFiberK`. -/
theorem twistedTraceFiberK_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (ω e : K) :
    twistedTraceFiberK K q ω e = Finset.univ.filter fun x : K ↦ traceQ q (-ω * x) = e := (rfl)

/-- The unique intersection point `x_{c,e} = (c - e / ω) / 2` of `L_c` and `K_e`. -/
def traceIntersectionPoint {K : Type*} [Field K] (ω c e : K) : K := (c - e / ω) / 2
/-- Defining equation for `traceIntersectionPoint`. -/
theorem traceIntersectionPoint_def {K : Type*} [Field K] (ω c e : K) :
    traceIntersectionPoint ω c e = (c - e / ω) / 2 := (rfl)

section AntiFrobeniusAndIntersections

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

omit [DecidableEq K] in
/-- On `K` of cardinality `q ^ 2` with `q` odd, there exists `ω : K` with `IsAntiFrobenius q ω`. -/
theorem exists_isAntiFrobenius (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    ∃ ω : K, IsAntiFrobenius q ω := by
  classical
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  obtain ⟨ω, hω0, hω_pow⟩ :=
    exists_pow_sub_one_eq_of_mem_unitNormSet hK (neg_one_mem_unitNormSet hq)
  exact ⟨ω, hω0, by rw [← Nat.sub_add_cancel hq1.le, pow_succ, hω_pow, neg_one_mul]⟩

/-- An anti-Frobenius element `ω` does not belong to `fqSet K q` when `q` is odd. -/
theorem IsAntiFrobenius.notMem_fqSet (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) : ω ∉ fqSet K q :=
  fun hfq ↦ self_ne_neg_of_ne_zero hq hK hω.ne_zero ((mem_fqSet.mp hfq).symm.trans hω.pow_q)

/-- For any anti-Frobenius element `ω`, its square `Δ = ω ^ 2` belongs to `fqNonsquareUnits K q`. -/
theorem IsAntiFrobenius.sq_mem_fqNonsquareUnits (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) : ω ^ 2 ∈ fqNonsquareUnits K q := by
  rw [mem_fqNonsquareUnits, mem_fqUnitSet]
  refine ⟨⟨pow_ne_zero 2 hω.ne_zero, by rw [← pow_mul, mul_comm 2 q, pow_mul, hω.pow_q, neg_sq]⟩,
    ?_⟩
  rw [mem_fqSquareUnits]
  rintro ⟨_, y, hy, hy2⟩
  have hy_fq : y ∈ fqSet K q := mem_fqSet.mpr (mem_fqUnitSet.mp hy).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2.symm with rfl | rfl
  · exact hω.notMem_fqSet hq hK hy_fq
  · exact hω.notMem_fqSet hq hK (neg_mem_fqSet hK hy_fq)

/-- For any anti-Frobenius element `ω`, `ω ^ 2 ∈ fqSet K q`. -/
theorem IsAntiFrobenius.sq_mem_fqSet {ω : K} (hω : IsAntiFrobenius q ω) : ω ^ 2 ∈ fqSet K q := by
  rw [mem_fqSet, ← pow_mul, mul_comm 2 q, pow_mul, hω.pow_q, neg_sq]

/-- On `K` of cardinality `q ^ 2`, `(2 : K) ∈ fqSet K q`. -/
theorem two_mem_fqSet (hK : Fintype.card K = q ^ 2) : (2 : K) ∈ fqSet K q := by
  rw [← one_add_one_eq_two]; exact add_mem_fqSet hK one_mem_fqSet one_mem_fqSet

omit [Fintype K] [DecidableEq K] in
/-- When `q` is odd and `IsAntiFrobenius q ω`, `traceQ q (-ω * x) = ω * (x ^ q - x)`. -/
theorem traceQ_neg_mul_eq_of_isAntiFrobenius (hq : Odd q) {ω : K} (hω : IsAntiFrobenius q ω)
    (x : K) : traceQ q (-ω * x) = ω * (x ^ q - x) := by
  rw [traceQ_def, mul_pow, hq.neg_pow, hω.pow_q, neg_neg]; ring

/-- Frobenius action in `{1, ω}`: for `s, t ∈ fqSet K q`, `(s + ω * t) ^ q = s - ω * t`. -/
theorem add_mul_pow_q_of_isAntiFrobenius (hK : Fintype.card K = q ^ 2) {ω s t : K}
    (hω : IsAntiFrobenius q ω) (hs : s ∈ fqSet K q) (ht : t ∈ fqSet K q) :
    (s + ω * t) ^ q = s - ω * t := by
  rw [add_pow_q hK, mul_pow, mem_fqSet.mp hs, mem_fqSet.mp ht, hω.pow_q, neg_mul, ← sub_eq_add_neg]

/-- Relative trace in `{1, ω}`: for `s, t ∈ fqSet K q`, `traceQ q (s + ω * t) = 2 * s`. -/
theorem traceQ_add_mul_of_isAntiFrobenius (hK : Fintype.card K = q ^ 2) {ω s t : K}
    (hω : IsAntiFrobenius q ω) (hs : s ∈ fqSet K q) (ht : t ∈ fqSet K q) :
    traceQ q (s + ω * t) = 2 * s := by
  rw [traceQ_def, add_mul_pow_q_of_isAntiFrobenius hK hω hs ht]; ring

/-- Twisted trace in `{1, ω}`: for odd `q` and `s, t ∈ fqSet K q`,
`traceQ q (-ω * (s + ω * t)) = -2 * ω ^ 2 * t`. -/
theorem traceQ_neg_mul_add_mul_of_isAntiFrobenius (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω s t : K} (hω : IsAntiFrobenius q ω) (hs : s ∈ fqSet K q) (ht : t ∈ fqSet K q) :
    traceQ q (-ω * (s + ω * t)) = -2 * ω ^ 2 * t := by
  rw [traceQ_neg_mul_eq_of_isAntiFrobenius hq hω, add_mul_pow_q_of_isAntiFrobenius hK hω hs ht]
  ring

/-- Relative norm in `{1, ω}`: for `s, t ∈ fqSet K q`,
`normQ q (s + ω * t) = s ^ 2 - ω ^ 2 * t ^ 2`. -/
theorem normQ_add_mul_of_isAntiFrobenius (hK : Fintype.card K = q ^ 2) {ω s t : K}
    (hω : IsAntiFrobenius q ω) (hs : s ∈ fqSet K q) (ht : t ∈ fqSet K q) :
    normQ q (s + ω * t) = s ^ 2 - ω ^ 2 * t ^ 2 := by
  rw [normQ_def, pow_succ', add_mul_pow_q_of_isAntiFrobenius hK hω hs ht]; ring

/-- Linear independence of `{1, ω}` over `fqSet K q`: `s + ω * t = 0 ↔ s = 0 ∧ t = 0`. -/
theorem add_mul_eq_zero_iff_of_isAntiFrobenius (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω s t : K} (hω : IsAntiFrobenius q ω) (hs : s ∈ fqSet K q) (ht : t ∈ fqSet K q) :
    s + ω * t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have htr := traceQ_add_mul_of_isAntiFrobenius hK hω hs ht
  rw [h, traceQ_zero hK] at htr
  have hs0 : s = 0 := (mul_eq_zero.mp htr.symm).resolve_left (two_ne_zero_of_odd hq hK)
  rw [hs0, zero_add] at h
  exact ⟨hs0, (mul_eq_zero.mp h).resolve_left hω.ne_zero⟩

/-- Coordinate injectivity in `{1, ω}`: `s₁ + ω * t₁ = s₂ + ω * t₂ ↔ s₁ = s₂ ∧ t₁ = t₂`. -/
theorem add_mul_inj_of_isAntiFrobenius (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω s₁ t₁ s₂ t₂ : K} (hω : IsAntiFrobenius q ω)
    (hs₁ : s₁ ∈ fqSet K q) (ht₁ : t₁ ∈ fqSet K q)
    (hs₂ : s₂ ∈ fqSet K q) (ht₂ : t₂ ∈ fqSet K q) :
    s₁ + ω * t₁ = s₂ + ω * t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  rw [← sub_eq_zero, show s₁ + ω * t₁ - (s₂ + ω * t₂) = (s₁ - s₂) + ω * (t₁ - t₂) by ring,
    add_mul_eq_zero_iff_of_isAntiFrobenius hq hK hω (sub_mem_fqSet hK hs₁ hs₂)
      (sub_mem_fqSet hK ht₁ ht₂), sub_eq_zero, sub_eq_zero]

/-- The first `{1, ω}`-coordinate `traceQ q x / 2` lies in `fqSet K q`. -/
theorem antiFrobenius_fstCoord_mem_fqSet (hK : Fintype.card K = q ^ 2) (x : K) :
    traceQ q x / 2 ∈ fqSet K q := div_mem_fqSet (traceQ_mem_fqSet hK x) (two_mem_fqSet hK)

/-- The second `{1, ω}`-coordinate `-traceQ q (-ω * x) / (2 * ω ^ 2)` lies in `fqSet K q`. -/
theorem antiFrobenius_sndCoord_mem_fqSet (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) (x : K) : -traceQ q (-ω * x) / (2 * ω ^ 2) ∈ fqSet K q :=
  div_mem_fqSet (neg_mem_fqSet hK (traceQ_mem_fqSet hK (-ω * x)))
    (mul_mem_fqSet (two_mem_fqSet hK) hω.sq_mem_fqSet)

omit [DecidableEq K] in
/-- Explicit `{1, ω}`-coordinate decomposition:
`x = traceQ q x / 2 + ω * (-traceQ q (-ω * x) / (2 * ω ^ 2))`. -/
theorem eq_add_mul_of_isAntiFrobenius (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) (x : K) :
    x = traceQ q x / 2 + ω * (-traceQ q (-ω * x) / (2 * ω ^ 2)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  have hω0 : ω ≠ 0 := hω.ne_zero
  rw [traceQ_def, traceQ_neg_mul_eq_of_isAntiFrobenius hq hω]; field_simp [h2, hω0]; ring

/-- Bijection `K ≃ fqSet K q × fqSet K q` induced by `x = s + ω * t`. -/
def antiFrobeniusEquiv (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) : K ≃ fqSet K q × fqSet K q where
  toFun x := (⟨traceQ q x / 2, antiFrobenius_fstCoord_mem_fqSet hK x⟩,
    ⟨-traceQ q (-ω * x) / (2 * ω ^ 2), antiFrobenius_sndCoord_mem_fqSet hK hω x⟩)
  invFun p := (p.1 : K) + ω * (p.2 : K)
  left_inv x := (eq_add_mul_of_isAntiFrobenius hq hK hω x).symm
  right_inv := fun ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ ↦ by
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
    ext <;> dsimp
    · rw [traceQ_add_mul_of_isAntiFrobenius hK hω hs ht, mul_div_cancel_left₀ s h2]
    · rw [traceQ_neg_mul_add_mul_of_isAntiFrobenius hq hK hω hs ht, neg_mul, neg_mul, neg_neg,
        mul_div_cancel_left₀ t (mul_ne_zero h2 (pow_ne_zero 2 hω.ne_zero))]

/-- Inverse evaluation formula for `antiFrobeniusEquiv`. -/
@[simp] theorem antiFrobeniusEquiv_symm_apply (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) (p : fqSet K q × fqSet K q) :
    (antiFrobeniusEquiv hq hK hω).symm p = (p.1 : K) + ω * (p.2 : K) := (rfl)

/-! ### Affine parameterizations and intersections of `L_c`, `K_e`, and `M_δ` -/

/-- Membership in `traceFiberL K q c` is equivalent to `traceQ q x = c`. -/
@[simp, grind =] theorem mem_traceFiberL {c x : K} :
    x ∈ traceFiberL K q c ↔ traceQ q x = c := by simp [traceFiberL]

/-- Distinct parameters `c₁ ≠ c₂` give disjoint trace fibers. -/
theorem disjoint_traceFiberL {c₁ c₂ : K} (h : c₁ ≠ c₂) :
    Disjoint (traceFiberL K q c₁) (traceFiberL K q c₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    h ((mem_traceFiberL.mp hx₁).symm.trans (mem_traceFiberL.mp hx₂))

/-- On `K` of cardinality `q ^ 2`, `0 ∈ traceFiberL K q 0`. -/
theorem zero_mem_traceFiberL_zero (hK : Fintype.card K = q ^ 2) :
    (0 : K) ∈ traceFiberL K q 0 := by rw [mem_traceFiberL, traceQ_zero hK]

/-- Membership in `twistedTraceFiberK K q ω e` is equivalent to `traceQ q (-ω * x) = e`. -/
@[simp, grind =] theorem mem_twistedTraceFiberK {ω e x : K} :
    x ∈ twistedTraceFiberK K q ω e ↔ traceQ q (-ω * x) = e := by simp [twistedTraceFiberK]

/-- Distinct parameters `e₁ ≠ e₂` give disjoint twisted trace fibers. -/
theorem disjoint_twistedTraceFiberK {ω e₁ e₂ : K} (h : e₁ ≠ e₂) :
    Disjoint (twistedTraceFiberK K q ω e₁) (twistedTraceFiberK K q ω e₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    h ((mem_twistedTraceFiberK.mp hx₁).symm.trans (mem_twistedTraceFiberK.mp hx₂))

/-- For odd `q`, `IsAntiFrobenius q ω`, and `c ∈ fqSet K q`, `L_c = c / 2 + ω • fqSet K q`. -/
theorem traceFiberL_eq_image (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) {c : K} (hc : c ∈ fqSet K q) :
    traceFiberL K q c = (fqSet K q).image (fun t ↦ c / 2 + ω * t) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  have hω0 : ω ≠ 0 := hω.ne_zero
  have hc_q : c ^ q = c := mem_fqSet.mp hc
  have h2_q : (2 : K) ^ q = 2 := mem_fqSet.mp (two_mem_fqSet hK)
  ext x; simp only [mem_traceFiberL, traceQ_def, Finset.mem_image, mem_fqSet]
  constructor
  · intro hx
    refine ⟨(x - c / 2) / ω, ?_, by field_simp [hω0]; ring⟩
    rw [div_pow, sub_pow_q hK, div_pow, hc_q, h2_q, hω.pow_q, eq_sub_of_add_eq' hx]
    field_simp [h2, hω0]; ring
  · rintro ⟨t, ht, rfl⟩
    rw [add_pow_q hK, div_pow, mul_pow, hc_q, h2_q, hω.pow_q, ht]; field_simp [h2]; ring

/-- For odd `q`, `IsAntiFrobenius q ω`, and `e ∈ fqSet K q`,
`K_e = -e / (2 * ω) + fqSet K q`. -/
theorem twistedTraceFiberK_eq_image (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) {e : K} (he : e ∈ fqSet K q) :
    twistedTraceFiberK K q ω e = (fqSet K q).image (fun s ↦ -e / (2 * ω) + s) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  have hω0 : ω ≠ 0 := hω.ne_zero
  have he_q : e ^ q = e := mem_fqSet.mp he
  have h2_q : (2 : K) ^ q = 2 := mem_fqSet.mp (two_mem_fqSet hK)
  ext x; simp only [mem_twistedTraceFiberK, traceQ_neg_mul_eq_of_isAntiFrobenius hq hω,
    Finset.mem_image, mem_fqSet]
  constructor
  · intro hx
    refine ⟨x + e / (2 * ω), ?_, by ring⟩
    rw [add_pow_q hK, div_pow, mul_pow, he_q, h2_q, hω.pow_q,
      show x ^ q = x + e / ω from eq_add_of_sub_eq' ((eq_div_iff hω0).mpr (by rw [mul_comm, hx]))]
    field_simp [h2, hω0]; ring
  · rintro ⟨s, hs, rfl⟩
    rw [add_pow_q hK, div_pow, hq.neg_pow, mul_pow, he_q, h2_q, hω.pow_q, hs]
    field_simp [h2, hω0]; ring

/-- For odd `q` and every `c ∈ fqSet K q`, `(traceFiberL K q c).card = q`. -/
theorem card_traceFiberL (hq : Odd q) (hK : Fintype.card K = q ^ 2) {c : K}
    (hc : c ∈ fqSet K q) : (traceFiberL K q c).card = q := by
  obtain ⟨ω, hω⟩ := exists_isAntiFrobenius hq hK
  rw [traceFiberL_eq_image hq hK hω hc]
  have hinj : Function.Injective (fun t : K ↦ c / 2 + ω * t) :=
    fun _ _ h ↦ mul_left_cancel₀ hω.ne_zero (add_left_cancel h)
  rw [Finset.card_image_of_injective _ hinj, card_fqSet hK]

/-- For odd `q`, `IsAntiFrobenius q ω`, and `e ∈ fqSet K q`,
`(twistedTraceFiberK K q ω e).card = q`. -/
theorem card_twistedTraceFiberK (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) {e : K} (he : e ∈ fqSet K q) :
    (twistedTraceFiberK K q ω e).card = q := by
  rw [twistedTraceFiberK_eq_image hq hK hω he]
  have hinj : Function.Injective (fun s : K ↦ -e / (2 * ω) + s) := fun _ _ h ↦ add_left_cancel h
  rw [Finset.card_image_of_injective _ hinj, card_fqSet hK]

/-- For odd `q`, `IsAntiFrobenius q ω`, and `c, e ∈ fqSet K q`,
`traceFiberL K q c ∩ twistedTraceFiberK K q ω e = {traceIntersectionPoint ω c e}`. -/
theorem traceFiberL_inter_twistedTraceFiberK (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) {c e : K} (hc : c ∈ fqSet K q) (he : e ∈ fqSet K q) :
    traceFiberL K q c ∩ twistedTraceFiberK K q ω e = {traceIntersectionPoint ω c e} := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  have hω0 : ω ≠ 0 := hω.ne_zero
  ext x
  rw [Finset.mem_inter, mem_traceFiberL, mem_twistedTraceFiberK,
    traceQ_neg_mul_eq_of_isAntiFrobenius hq hω, traceQ_def, Finset.mem_singleton,
    traceIntersectionPoint_def]
  constructor
  · rintro ⟨h1, h2'⟩
    have hdiff : x ^ q - x = e / ω := by rw [eq_div_iff hω0, mul_comm, h2']
    have h2x : 2 * x = c - e / ω := by
      calc 2 * x = (x + x ^ q) - (x ^ q - x) := by ring
        _ = c - e / ω := by rw [h1, hdiff]
    rw [eq_div_iff h2, mul_comm, h2x]
  · rintro rfl
    have hpow : ((c - e / ω) / 2) ^ q = (c + e / ω) / 2 := by
      rw [div_pow, sub_pow_q hK, div_pow, mem_fqSet.mp hc, mem_fqSet.mp he,
        mem_fqSet.mp (two_mem_fqSet hK), hω.pow_q, div_neg, sub_neg_eq_add]
    rw [hpow]; exact ⟨by field_simp [h2]; ring, by field_simp [h2, hω0]; ring⟩

/-- For odd `q`, `IsAntiFrobenius q ω`, and `c, e ∈ fqSet K q`,
`normQ q (traceIntersectionPoint ω c e) = (c ^ 2 - e ^ 2 / ω ^ 2) / 4`. -/
theorem normQ_traceIntersectionPoint (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) {c e : K} (hc : c ∈ fqSet K q) (he : e ∈ fqSet K q) :
    normQ q (traceIntersectionPoint ω c e) = (c ^ 2 - e ^ 2 / ω ^ 2) / 4 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hω0 : ω ≠ 0 := hω.ne_zero
  rw [normQ_def, pow_succ', traceIntersectionPoint_def]
  have hpow : ((c - e / ω) / 2) ^ q = (c + e / ω) / 2 := by
    rw [div_pow, sub_pow_q hK, div_pow, mem_fqSet.mp hc, mem_fqSet.mp he,
      mem_fqSet.mp (two_mem_fqSet hK), hω.pow_q, div_neg, sub_neg_eq_add]
  rw [hpow]; field_simp [h2, h4, hω0]; ring

/-- For every `δ ≠ -1`, `traceFiberL K q 0` and `cosetM K q δ` are disjoint. -/
theorem traceFiberL_zero_inter_cosetM (hK : Fintype.card K = q ^ 2) {δ : K} (hδ1 : δ ≠ -1) :
    traceFiberL K q 0 ∩ cosetM K q δ = ∅ := by
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel (one_lt_q_of_card_eq_sq hK).le
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have htr : traceQ q x = 0 := mem_traceFiberL.mp (Finset.mem_inter.mp hx).1
  obtain ⟨hx0, hxδ⟩ := mem_cosetM.mp (Finset.mem_inter.mp hx).2
  have hxq : x ^ q = δ * x := by rw [← hq_eq, pow_succ, hxδ]
  rw [traceQ_def, hxq] at htr
  have hmul : (δ + 1) * x = 0 := by linear_combination htr
  exact hx0 ((mul_eq_zero.mp hmul).resolve_left fun h0 ↦ hδ1 (eq_neg_of_add_eq_zero_left h0))

/-- For `c ∈ fqUnitSet K q` and `δ ∈ unitNormSet K q` with `δ ≠ -1`,
`traceFiberL K q c ∩ cosetM K q δ = {c / (δ + 1)}`. -/
theorem traceFiberL_inter_cosetM (hK : Fintype.card K = q ^ 2) {c : K} (hc : c ∈ fqUnitSet K q)
    {δ : K} (hδ : δ ∈ unitNormSet K q) (hδ1 : δ ≠ -1) :
    traceFiberL K q c ∩ cosetM K q δ = {c / (δ + 1)} := by
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel (one_lt_q_of_card_eq_sq hK).le
  obtain ⟨hc0, hc_q⟩ := mem_fqUnitSet.mp hc
  have hδ0 : δ ≠ 0 := ne_zero_of_mem_unitNormSet hδ
  have hδ_q : δ ^ q = δ⁻¹ := pow_q_of_mem_unitNormSet hδ
  have hδ_add : δ + 1 ≠ 0 := fun h0 ↦ hδ1 (eq_neg_of_add_eq_zero_left h0)
  have h1δ_add : 1 + δ ≠ 0 := by rwa [add_comm]
  ext x; simp only [Finset.mem_inter, mem_traceFiberL, traceQ_def, mem_cosetM, Finset.mem_singleton]
  constructor
  · rintro ⟨htr, _, hxδ⟩
    rw [← hq_eq, pow_succ, hxδ] at htr
    exact (eq_div_iff hδ_add).mpr (by linear_combination htr)
  · rintro rfl
    have hx0 : c / (δ + 1) ≠ 0 := div_ne_zero hc0 hδ_add
    have hxq : (c / (δ + 1)) ^ q = δ * (c / (δ + 1)) := by
      rw [div_pow, add_pow_q hK, one_pow, hc_q, hδ_q]; field_simp [hδ0, hδ_add, h1δ_add]; ring
    refine ⟨by rw [hxq]; field_simp [hδ_add]; ring, hx0, ?_⟩
    apply mul_right_cancel₀ hx0; rw [← pow_succ, hq_eq, hxq]

/-- For odd `q`, `IsAntiFrobenius q ω`, and `δ ≠ 1`,
`twistedTraceFiberK K q ω 0 ∩ cosetM K q δ = ∅`. -/
theorem twistedTraceFiberK_zero_inter_cosetM (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {δ : K} (hδ1 : δ ≠ 1) :
    twistedTraceFiberK K q ω 0 ∩ cosetM K q δ = ∅ := by
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel (one_lt_q_of_card_eq_sq hK).le
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have htr : traceQ q (-ω * x) = 0 := mem_twistedTraceFiberK.mp (Finset.mem_inter.mp hx).1
  obtain ⟨hx0, hxδ⟩ := mem_cosetM.mp (Finset.mem_inter.mp hx).2
  rw [traceQ_neg_mul_eq_of_isAntiFrobenius hq hω, ← hq_eq, pow_succ, hxδ] at htr
  have hmul : (ω * (δ - 1)) * x = 0 := by linear_combination htr
  exact hx0 ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hω.ne_zero (sub_ne_zero.mpr hδ1)))

/-- For `e ∈ fqUnitSet K q` and `δ ∈ unitNormSet K q` with `δ ≠ 1`,
`twistedTraceFiberK K q ω e ∩ cosetM K q δ = {e / (ω * (δ - 1))}`. -/
theorem twistedTraceFiberK_inter_cosetM (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) {e : K} (he : e ∈ fqUnitSet K q) {δ : K}
    (hδ : δ ∈ unitNormSet K q) (hδ1 : δ ≠ 1) :
    twistedTraceFiberK K q ω e ∩ cosetM K q δ = {e / (ω * (δ - 1))} := by
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel (one_lt_q_of_card_eq_sq hK).le
  obtain ⟨he0, he_q⟩ := mem_fqUnitSet.mp he
  have hω0 : ω ≠ 0 := hω.ne_zero
  have hδ0 : δ ≠ 0 := ne_zero_of_mem_unitNormSet hδ
  have hδ_q : δ ^ q = δ⁻¹ := pow_q_of_mem_unitNormSet hδ
  have hδ_sub : δ - 1 ≠ 0 := sub_ne_zero.mpr hδ1
  have hcoeff : ω * (δ - 1) ≠ 0 := mul_ne_zero hω0 hδ_sub
  ext x
  simp only [Finset.mem_inter, mem_twistedTraceFiberK,
    traceQ_neg_mul_eq_of_isAntiFrobenius hq hω, mem_cosetM, Finset.mem_singleton]
  constructor
  · rintro ⟨htr, _, hxδ⟩
    rw [← hq_eq, pow_succ, hxδ] at htr
    exact (eq_div_iff hcoeff).mpr (by linear_combination htr)
  · rintro rfl
    have hx0 : e / (ω * (δ - 1)) ≠ 0 := div_ne_zero he0 hcoeff
    have hxq : (e / (ω * (δ - 1))) ^ q = δ * (e / (ω * (δ - 1))) := by
      rw [div_pow, mul_pow, sub_pow_q hK, one_pow, he_q, hω.pow_q, hδ_q]
      field_simp [hω0, hδ0, hδ_sub]; ring
    refine ⟨by rw [hxq]; field_simp [hω0, hδ_sub], hx0, ?_⟩
    apply mul_right_cancel₀ hx0; rw [← pow_succ, hq_eq, hxq]

end AntiFrobeniusAndIntersections

/-! ### Extended quadratic character `quadCharQ` and trace–norm intersections -/

/-- The extended quadratic character `χ` of `fqSet K q = 𝔽_q`, taking value `0` at `0`, `1` on
`fqSquareUnits K q`, and `-1` on `fqNonsquareUnits K q`. -/
def quadCharQ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (a : K) : ℤ :=
  if a = 0 then 0 else if a ∈ fqSquareUnits K q then 1 else -1
/-- Defining equation for `quadCharQ`. -/
theorem quadCharQ_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (a : K) :
    quadCharQ K q a = if a = 0 then 0 else if a ∈ fqSquareUnits K q then 1 else -1 := (rfl)

section QuadCharAndVanishing

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- `quadCharQ K q 0 = 0`. -/
@[simp] theorem quadCharQ_zero : quadCharQ K q (0 : K) = 0 := by simp [quadCharQ]

/-- On `fqSquareUnits K q`, `quadCharQ K q` evaluates to `1`. -/
theorem quadCharQ_of_mem_fqSquareUnits {a : K} (ha : a ∈ fqSquareUnits K q) :
    quadCharQ K q a = 1 := by
  simp [quadCharQ, (mem_fqUnitSet.mp (fqSquareUnits_subset_fqUnitSet ha)).1, ha]

/-- On `fqNonsquareUnits K q`, `quadCharQ K q` evaluates to `-1`. -/
theorem quadCharQ_of_mem_fqNonsquareUnits {a : K} (ha : a ∈ fqNonsquareUnits K q) :
    quadCharQ K q a = -1 := by
  obtain ⟨ha_unit, ha_not_sq⟩ := mem_fqNonsquareUnits.mp ha
  simp [quadCharQ, (mem_fqUnitSet.mp ha_unit).1, ha_not_sq]

private lemma card_filter_sq_eq_of_mem_fqSet (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {b : K} (hb : b ∈ fqSet K q) :
    (({t ∈ fqSet K q | t ^ 2 = b}).card : ℤ) = 1 + quadCharQ K q b := by
  by_cases hb0 : b = 0
  · subst hb0
    have hset : {t ∈ fqSet K q | t ^ 2 = (0 : K)} = {(0 : K)} := by
      ext t; simp only [Finset.mem_filter, sq_eq_zero_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ zero_mem_fqSet hK, h⟩⟩
    rw [hset, Finset.card_singleton, quadCharQ_zero]; rfl
  · by_cases hbsq : b ∈ fqSquareUnits K q
    · rw [quadCharQ_of_mem_fqSquareUnits hbsq]
      obtain ⟨_, y, hy_unit, rfl⟩ := mem_fqSquareUnits.mp hbsq
      obtain ⟨hy0, hy_q⟩ := mem_fqUnitSet.mp hy_unit
      have hy_fq : y ∈ fqSet K q := mem_fqSet.mpr hy_q
      have hset : {t ∈ fqSet K q | t ^ 2 = y ^ 2} = ({y, -y} : Finset K) := by
        ext t; simp only [Finset.mem_filter, sq_eq_sq_iff_eq_or_eq_neg, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro (rfl | rfl) <;>
          [exact ⟨hy_fq, Or.inl rfl⟩; exact ⟨neg_mem_fqSet hK hy_fq, Or.inr rfl⟩]⟩
      rw [hset, Finset.card_pair (self_ne_neg_of_ne_zero hq hK hy0)]; rfl
    · have hb_nsq : b ∈ fqNonsquareUnits K q :=
        mem_fqNonsquareUnits.mpr ⟨mem_fqUnitSet.mpr ⟨hb0, mem_fqSet.mp hb⟩, hbsq⟩
      rw [quadCharQ_of_mem_fqNonsquareUnits hb_nsq]
      have hset : {t ∈ fqSet K q | t ^ 2 = b} = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
          obtain ⟨ht_fq, rfl⟩ := Finset.mem_filter.mp ht
          have ht0 : t ≠ 0 := by rintro rfl; exact hb0 (zero_pow (by decide))
          exact hbsq (mem_fqSquareUnits.mpr ⟨mem_fqUnitSet.mpr ⟨hb0, mem_fqSet.mp hb⟩, t,
            mem_fqUnitSet.mpr ⟨ht0, mem_fqSet.mp ht_fq⟩, rfl⟩)
      rw [hset, Finset.card_empty]; rfl

private lemma quadCharQ_div_four_mul_sq_of_isAntiFrobenius (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω a : K} (hω : IsAntiFrobenius q ω) (ha : a ∈ fqSet K q) :
    quadCharQ K q (a / (4 * ω ^ 2)) = -quadCharQ K q a := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have ha_unit : a ∈ fqUnitSet K q := mem_fqUnitSet.mpr ⟨ha0, mem_fqSet.mp ha⟩
    have h4_sq : (4 : K) ∈ fqSquareUnits K q := by
      have h2_unit : (2 : K) ∈ fqUnitSet K q :=
        mem_fqUnitSet.mpr ⟨h2, mem_fqSet.mp (two_mem_fqSet hK)⟩
      have h4_unit : (4 : K) ∈ fqUnitSet K q := by
        rw [show (4 : K) = 2 * 2 by norm_num]
        exact mem_fqUnitSet.mpr
          ⟨mul_ne_zero h2 h2, mem_fqSet.mp (mul_mem_fqSet (two_mem_fqSet hK) (two_mem_fqSet hK))⟩
      exact mem_fqSquareUnits.mpr ⟨h4_unit, 2, h2_unit, by norm_num⟩
    have h4_pow : (4 : K) ^ ((q - 1) / 2) = 1 := (mem_fqSquareUnits_iff_pow hq hK).mp h4_sq
    have hω_pow : (ω ^ 2) ^ ((q - 1) / 2) = -1 :=
      (mem_fqNonsquareUnits_iff_pow hq hK).mp (hω.sq_mem_fqNonsquareUnits hq hK)
    have hdiv_pow : (a / (4 * ω ^ 2)) ^ ((q - 1) / 2) = -(a ^ ((q - 1) / 2)) := by
      rw [div_pow, mul_pow, h4_pow, hω_pow, one_mul, div_neg, div_one]
    by_cases hasq : a ∈ fqSquareUnits K q
    · have hnsq : a / (4 * ω ^ 2) ∈ fqNonsquareUnits K q := by
        rw [mem_fqNonsquareUnits_iff_pow hq hK, hdiv_pow,
          (mem_fqSquareUnits_iff_pow hq hK).mp hasq]
      rw [quadCharQ_of_mem_fqSquareUnits hasq, quadCharQ_of_mem_fqNonsquareUnits hnsq]
    · have hansq : a ∈ fqNonsquareUnits K q := mem_fqNonsquareUnits.mpr ⟨ha_unit, hasq⟩
      have hsq : a / (4 * ω ^ 2) ∈ fqSquareUnits K q := by
        rw [mem_fqSquareUnits_iff_pow hq hK, hdiv_pow,
          (mem_fqNonsquareUnits_iff_pow hq hK).mp hansq, neg_neg]
      rw [quadCharQ_of_mem_fqNonsquareUnits hansq, quadCharQ_of_mem_fqSquareUnits hsq, neg_neg]

/-- For odd `q`, `c ∈ fqSet K q`, and `ν ∈ fqUnitSet K q`,
`((traceFiberL K q c ∩ normFiberU K q ν).card : ℤ) = 1 - quadCharQ K q (c ^ 2 - 4 * ν)`. -/
theorem card_traceFiberL_inter_normFiberU (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {c ν : K} (hc : c ∈ fqSet K q) (hν : ν ∈ fqUnitSet K q) :
    ((traceFiberL K q c ∩ normFiberU K q ν).card : ℤ) =
      1 - quadCharQ K q (c ^ 2 - 4 * ν) := by
  obtain ⟨ω, hω⟩ := exists_isAntiFrobenius hq hK
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hω0 : ω ≠ 0 := hω.ne_zero
  obtain ⟨hν0, hν_q⟩ := mem_fqUnitSet.mp hν
  have h2_fq : (2 : K) ∈ fqSet K q := two_mem_fqSet hK
  have h4_fq : (4 : K) ∈ fqSet K q := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_mem_fqSet h2_fq h2_fq
  let a : K := c ^ 2 - 4 * ν
  have ha_fq : a ∈ fqSet K q := by
    dsimp [a]; rw [sq]
    exact sub_mem_fqSet hK (mul_mem_fqSet hc hc) (mul_mem_fqSet h4_fq (mem_fqSet.mpr hν_q))
  let b : K := a / (4 * ω ^ 2)
  have hb_fq : b ∈ fqSet K q := div_mem_fqSet ha_fq (mul_mem_fqSet h4_fq hω.sq_mem_fqSet)
  have hpow_iff : ∀ t ∈ fqSet K q, (c / 2 + ω * t) ^ (q + 1) = ν ↔ t ^ 2 = b := fun t ht_fq ↦ by
    rw [← normQ_def, normQ_add_mul_of_isAntiFrobenius hK hω (div_mem_fqSet hc h2_fq) ht_fq]
    dsimp [b, a]
    constructor <;> (intro h; field_simp [h2, h4, hω0] at h ⊢; linear_combination -h)
  have himg : traceFiberL K q c ∩ normFiberU K q ν =
      ({t ∈ fqSet K q | t ^ 2 = b}).image (fun t ↦ c / 2 + ω * t) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hxL, hxU⟩
      rw [traceFiberL_eq_image hq hK hω hc, Finset.mem_image] at hxL
      obtain ⟨t, ht_fq, rfl⟩ := hxL
      exact ⟨t, ⟨ht_fq, (hpow_iff t ht_fq).mp (mem_normFiberU.mp hxU).2⟩, rfl⟩
    · rintro ⟨t, ⟨ht_fq, ht_sq⟩, rfl⟩
      rw [traceFiberL_eq_image hq hK hω hc]
      have hpow := (hpow_iff t ht_fq).mpr ht_sq
      refine ⟨Finset.mem_image_of_mem _ ht_fq, mem_normFiberU.mpr ⟨fun h0 ↦ ?_, hpow⟩⟩
      rw [h0, zero_pow (Nat.succ_ne_zero q)] at hpow; exact hν0 hpow.symm
  have hinj : Function.Injective (fun t : K ↦ c / 2 + ω * t) :=
    fun _ _ h ↦ mul_left_cancel₀ hω0 (add_left_cancel h)
  rw [himg, Finset.card_image_of_injective _ hinj, card_filter_sq_eq_of_mem_fqSet hq hK hb_fq,
    quadCharQ_div_four_mul_sq_of_isAntiFrobenius hq hK hω ha_fq, sub_eq_add_neg]

/-- For odd `q`, `IsAntiFrobenius q ω`, `e ∈ fqSet K q`, and `ν ∈ fqUnitSet K q`,
`((twistedTraceFiberK K q ω e ∩ normFiberU K q ν).card : ℤ) =
  1 + quadCharQ K q (ν + e ^ 2 / (4 * ω ^ 2))`. -/
theorem card_twistedTraceFiberK_inter_normFiberU (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {e ν : K} (he : e ∈ fqSet K q)
    (hν : ν ∈ fqUnitSet K q) :
    ((twistedTraceFiberK K q ω e ∩ normFiberU K q ν).card : ℤ) =
      1 + quadCharQ K q (ν + e ^ 2 / (4 * ω ^ 2)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hq hK
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hω0 : ω ≠ 0 := hω.ne_zero
  obtain ⟨hν0, hν_q⟩ := mem_fqUnitSet.mp hν
  have h2_fq : (2 : K) ∈ fqSet K q := two_mem_fqSet hK
  have h4_fq : (4 : K) ∈ fqSet K q := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_mem_fqSet h2_fq h2_fq
  let b : K := ν + e ^ 2 / (4 * ω ^ 2)
  have hb_fq : b ∈ fqSet K q := by
    dsimp [b]; rw [sq e]
    exact add_mem_fqSet hK (mem_fqSet.mpr hν_q)
      (div_mem_fqSet (mul_mem_fqSet he he) (mul_mem_fqSet h4_fq hω.sq_mem_fqSet))
  have hpow_iff : ∀ s ∈ fqSet K q, (-e / (2 * ω) + s) ^ (q + 1) = ν ↔ s ^ 2 = b := fun s hs_fq ↦ by
    have hq_s : (-e / (2 * ω) + s) ^ q = e / (2 * ω) + s := by
      rw [add_pow_q hK, div_pow, hq.neg_pow, mul_pow, mem_fqSet.mp he, mem_fqSet.mp h2_fq,
        hω.pow_q, mem_fqSet.mp hs_fq]; field_simp [h2, hω0]
    rw [pow_succ, hq_s]; dsimp [b]
    constructor <;> (intro h; field_simp [h2, h4, hω0] at h ⊢; linear_combination h)
  have himg : twistedTraceFiberK K q ω e ∩ normFiberU K q ν =
      ({s ∈ fqSet K q | s ^ 2 = b}).image (fun s ↦ -e / (2 * ω) + s) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hxK, hxU⟩
      rw [twistedTraceFiberK_eq_image hq hK hω he, Finset.mem_image] at hxK
      obtain ⟨s, hs_fq, rfl⟩ := hxK
      exact ⟨s, ⟨hs_fq, (hpow_iff s hs_fq).mp (mem_normFiberU.mp hxU).2⟩, rfl⟩
    · rintro ⟨s, ⟨hs_fq, hs_sq⟩, rfl⟩
      rw [twistedTraceFiberK_eq_image hq hK hω he]
      have hpow := (hpow_iff s hs_fq).mpr hs_sq
      refine ⟨Finset.mem_image_of_mem _ hs_fq, mem_normFiberU.mpr ⟨fun h0 ↦ ?_, hpow⟩⟩
      rw [h0, zero_pow (Nat.succ_ne_zero q)] at hpow; exact hν0 hpow.symm
  have hinj : Function.Injective (fun s : K ↦ -e / (2 * ω) + s) := fun _ _ h ↦ add_left_cancel h
  rw [himg, Finset.card_image_of_injective _ hinj, card_filter_sq_eq_of_mem_fqSet hq hK hb_fq]

/-! ### Monic vanishing polynomials of `L_c`, `𝒰_ν`, `K_e`, `M_δ`, and their unions -/

omit [Fintype K] [DecidableEq K] in
private lemma vanishingPoly_eq_of_monic_of_natDegree_eq (S : Finset K) {P : K[X]}
    (hmonic : P.Monic) (hdeg : P.natDegree = S.card) (heval : ∀ α ∈ S, P.eval α = 0) :
    vanishingPoly S = P := by
  obtain ⟨Q, rfl⟩ := vanishingPoly_dvd_of_eval_eq_zero S heval
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic.def]
    have hlead := hmonic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, (monic_vanishingPoly S).leadingCoeff, one_mul] at hlead
    exact hlead
  rw [Polynomial.natDegree_mul (monic_vanishingPoly S).ne_zero hQ_monic.ne_zero,
    natDegree_vanishingPoly] at hdeg
  rw [Polynomial.eq_one_of_monic_natDegree_zero hQ_monic (by omega), mul_one]

/-- For odd `q` and `c ∈ fqSet K q`, `vanishingPoly (traceFiberL K q c) = X ^ q + X - C c`. -/
theorem vanishingPoly_traceFiberL (hq : Odd q) (hK : Fintype.card K = q ^ 2) {c : K}
    (hc : c ∈ fqSet K q) :
    vanishingPoly (traceFiberL K q c) = Polynomial.X ^ q + Polynomial.X - Polynomial.C c := by
  have hXC_deg : (Polynomial.X - Polynomial.C c : K[X]).natDegree <
      (Polynomial.X ^ q : K[X]).natDegree := by
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]
    exact one_lt_q_of_card_eq_sq hK
  have hrew : (Polynomial.X ^ q + Polynomial.X - Polynomial.C c : K[X]) =
      Polynomial.X ^ q + (Polynomial.X - Polynomial.C c) := add_sub_assoc _ _ _
  have hmonic : (Polynomial.X ^ q + Polynomial.X - Polynomial.C c : K[X]).Monic := by
    rw [hrew]; exact (Polynomial.monic_X_pow q).add_of_left (Polynomial.degree_lt_degree hXC_deg)
  have hdeg : (Polynomial.X ^ q + Polynomial.X - Polynomial.C c : K[X]).natDegree =
      (traceFiberL K q c).card := by
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hXC_deg,
      Polynomial.natDegree_X_pow, card_traceFiberL hq hK hc]
  refine vanishingPoly_eq_of_monic_of_natDegree_eq _ hmonic hdeg fun α hα ↦ ?_
  have htr : α + α ^ q = c := by rw [← traceQ_def]; exact mem_traceFiberL.mp hα
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  linear_combination htr

/-- For `ν ∈ fqUnitSet K q`, `vanishingPoly (normFiberU K q ν) = X ^ (q + 1) - C ν`. -/
theorem vanishingPoly_normFiberU (hK : Fintype.card K = q ^ 2) {ν : K}
    (hν : ν ∈ fqUnitSet K q) :
    vanishingPoly (normFiberU K q ν) = Polynomial.X ^ (q + 1) - Polynomial.C ν := by
  refine vanishingPoly_eq_of_monic_of_natDegree_eq _
    (Polynomial.monic_X_pow_sub_C ν (Nat.succ_ne_zero q))
    (by rw [Polynomial.natDegree_X_pow_sub_C, card_normFiberU hK hν]) fun α hα ↦ ?_
  simp [(mem_normFiberU.mp hα).2]

/-- For odd `q`, `IsAntiFrobenius q ω`, and `e ∈ fqSet K q`,
`vanishingPoly (twistedTraceFiberK K q ω e) = X ^ q - X - C (e / ω)`. -/
theorem vanishingPoly_twistedTraceFiberK (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K}
    (hω : IsAntiFrobenius q ω) {e : K} (he : e ∈ fqSet K q) :
    vanishingPoly (twistedTraceFiberK K q ω e) =
      Polynomial.X ^ q - Polynomial.X - Polynomial.C (e / ω) := by
  have hXC_deg : (Polynomial.X + Polynomial.C (e / ω) : K[X]).natDegree <
      (Polynomial.X ^ q : K[X]).natDegree := by
    rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_pow]
    exact one_lt_q_of_card_eq_sq hK
  have hrew : (Polynomial.X ^ q - Polynomial.X - Polynomial.C (e / ω) : K[X]) =
      Polynomial.X ^ q - (Polynomial.X + Polynomial.C (e / ω)) := sub_sub _ _ _
  have hmonic : (Polynomial.X ^ q - Polynomial.X - Polynomial.C (e / ω) : K[X]).Monic := by
    rw [hrew]; exact (Polynomial.monic_X_pow q).sub_of_left (Polynomial.degree_lt_degree hXC_deg)
  have hdeg : (Polynomial.X ^ q - Polynomial.X - Polynomial.C (e / ω) : K[X]).natDegree =
      (twistedTraceFiberK K q ω e).card := by
    rw [hrew, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hXC_deg,
      Polynomial.natDegree_X_pow, card_twistedTraceFiberK hq hK hω he]
  refine vanishingPoly_eq_of_monic_of_natDegree_eq _ hmonic hdeg fun α hα ↦ ?_
  have htr : ω * (α ^ q - α) = e := by
    rw [← traceQ_neg_mul_eq_of_isAntiFrobenius hq hω]; exact mem_twistedTraceFiberK.mp hα
  have hdiff : α ^ q - α = e / ω := by rw [eq_div_iff hω.ne_zero, mul_comm, htr]
  simp [hdiff]

/-- For `δ ∈ unitNormSet K q`, `vanishingPoly (cosetM K q δ) = X ^ (q - 1) - C δ`. -/
theorem vanishingPoly_cosetM (hK : Fintype.card K = q ^ 2) {δ : K}
    (hδ : δ ∈ unitNormSet K q) :
    vanishingPoly (cosetM K q δ) = Polynomial.X ^ (q - 1) - Polynomial.C δ := by
  refine vanishingPoly_eq_of_monic_of_natDegree_eq _
    (Polynomial.monic_X_pow_sub_C δ (Nat.sub_pos_of_lt (one_lt_q_of_card_eq_sq hK)).ne')
    (by rw [Polynomial.natDegree_X_pow_sub_C, card_cosetM hK hδ]) fun α hα ↦ ?_
  simp [(mem_cosetM.mp hα).2]

omit [Fintype K] in
/-- Vanishing polynomial of a pairwise disjoint `biUnion` is the product of vanishing polynomials.
-/
theorem vanishingPoly_biUnion_of_pairwiseDisjoint {ι : Type*} (I : Finset ι)
    (B : ι → Finset K) (hdisj : Set.PairwiseDisjoint (I : Set ι) B) :
    vanishingPoly (I.biUnion B) = ∏ i ∈ I, vanishingPoly (B i) := by
  simp only [vanishingPoly_def]; exact Finset.prod_biUnion hdisj

/-- For odd `q` and `C ⊆ fqSet K q`,
`vanishingPoly (C.biUnion (traceFiberL K q)) = ∏ c ∈ C, (X ^ q + X - C c)`. -/
theorem vanishingPoly_biUnion_traceFiberL (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C : Finset K} (hC : C ⊆ fqSet K q) :
    vanishingPoly (C.biUnion (traceFiberL K q)) =
      ∏ c ∈ C, (Polynomial.X ^ q + Polynomial.X - Polynomial.C c) := by
  rw [vanishingPoly_biUnion_of_pairwiseDisjoint C (traceFiberL K q)
    (fun _ _ _ _ hne ↦ disjoint_traceFiberL hne)]
  exact Finset.prod_congr rfl fun c hc ↦ vanishingPoly_traceFiberL hq hK (hC hc)

/-- For `N ⊆ fqUnitSet K q`,
`vanishingPoly (N.biUnion (normFiberU K q)) = ∏ ν ∈ N, (X ^ (q + 1) - C ν)`. -/
theorem vanishingPoly_biUnion_normFiberU (hK : Fintype.card K = q ^ 2) {N : Finset K}
    (hN : N ⊆ fqUnitSet K q) :
    vanishingPoly (N.biUnion (normFiberU K q)) =
      ∏ ν ∈ N, (Polynomial.X ^ (q + 1) - Polynomial.C ν) := by
  rw [vanishingPoly_biUnion_of_pairwiseDisjoint N (normFiberU K q)
    (fun _ _ _ _ hne ↦ disjoint_normFiberU hne)]
  exact Finset.prod_congr rfl fun ν hν ↦ vanishingPoly_normFiberU hK (hN hν)

/-- For odd `q`, `IsAntiFrobenius q ω`, and `E ⊆ fqSet K q`,
`vanishingPoly (E.biUnion (twistedTraceFiberK K q ω)) = ∏ e ∈ E, (X ^ q - X - C (e / ω))`. -/
theorem vanishingPoly_biUnion_twistedTraceFiberK (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {E : Finset K} (hE : E ⊆ fqSet K q) :
    vanishingPoly (E.biUnion (twistedTraceFiberK K q ω)) =
      ∏ e ∈ E, (Polynomial.X ^ q - Polynomial.X - Polynomial.C (e / ω)) := by
  rw [vanishingPoly_biUnion_of_pairwiseDisjoint E (twistedTraceFiberK K q ω)
    (fun _ _ _ _ hne ↦ disjoint_twistedTraceFiberK hne)]
  exact Finset.prod_congr rfl fun e he ↦ vanishingPoly_twistedTraceFiberK hq hK hω (hE he)

/-- For `D ⊆ unitNormSet K q`,
`vanishingPoly (D.biUnion (cosetM K q)) = ∏ δ ∈ D, (X ^ (q - 1) - C δ)`. -/
theorem vanishingPoly_biUnion_cosetM (hK : Fintype.card K = q ^ 2) {D : Finset K}
    (hD : D ⊆ unitNormSet K q) :
    vanishingPoly (D.biUnion (cosetM K q)) =
      ∏ δ ∈ D, (Polynomial.X ^ (q - 1) - C δ) := by
  rw [vanishingPoly_biUnion_of_pairwiseDisjoint D (cosetM K q)
    (fun _ _ _ _ hne ↦ disjoint_cosetM hne)]
  exact Finset.prod_congr rfl fun δ hδ ↦ vanishingPoly_cosetM hK (hD hδ)

omit [Fintype K] [DecidableEq K] in
/-- Every monic vanishing polynomial `vanishingPoly S = ∏ β ∈ S, (X - C β)` is separable (has only
simple roots). -/
theorem separable_vanishingPoly (S : Finset K) : (vanishingPoly S).Separable := by
  rw [vanishingPoly_def]
  exact Polynomial.separable_prod'
    (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
    (fun a _ ↦ Polynomial.separable_X_sub_C)

/-- All four basic vanishing polynomials `X ^ q + X - C c` (`c ∈ fqSet K q`),
`X ^ (q + 1) - C ν` (`ν ∈ fqUnitSet K q`), `X ^ q - X - C (e / ω)` (`e ∈ fqSet K q`), and
`X ^ (q - 1) - C δ` (`δ ∈ unitNormSet K q`) are separable (have only simple roots). -/
theorem separable_basic_vanishing_polynomials (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {c e ν δ : K}
    (hc : c ∈ fqSet K q) (he : e ∈ fqSet K q)
    (hν : ν ∈ fqUnitSet K q) (hδ : δ ∈ unitNormSet K q) :
    (Polynomial.X ^ q + Polynomial.X - Polynomial.C c : K[X]).Separable ∧
      (Polynomial.X ^ (q + 1) - Polynomial.C ν : K[X]).Separable ∧
      (Polynomial.X ^ q - Polynomial.X - Polynomial.C (e / ω) : K[X]).Separable ∧
      (Polynomial.X ^ (q - 1) - Polynomial.C δ : K[X]).Separable := by
  rw [← vanishingPoly_traceFiberL hq hK hc, ← vanishingPoly_normFiberU hK hν,
    ← vanishingPoly_twistedTraceFiberK hq hK hω he, ← vanishingPoly_cosetM hK hδ]
  exact ⟨separable_vanishingPoly _, separable_vanishingPoly _,
    separable_vanishingPoly _, separable_vanishingPoly _⟩

end QuadCharAndVanishing

end Papers.arxiv_2609_09943
