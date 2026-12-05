module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang and Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.RiemannRochDim

import Mathlib.Data.Int.ModEq
import Papers.arxiv_2605_29311.FloorCeil

/-!
# One-Point Weierstrass Semigroups and Gap Sets on Linearized Function Fields

Weierstrass gap sets $G(Q_l)$ and Weierstrass semigroups $H(Q_l)$ at totally ramified places $Q_l$
of degree one ($l \in I$, $d_l = 1$) on linearized function fields $F = K(x, y)$ over $K(x)$
(`arXiv:2605.29311`, Section 3).

## Main declarations

- `Papers.«arxiv-2605.29311».existsUnique_lt_pow_and_dvd_sub_poleMult`,
  `Papers.«arxiv-2605.29311».isGap_ramifiedPlace_iff`,
  `Papers.«arxiv-2605.29311».isGap_ramifiedPlace_iff_forall`: modular residue uniqueness and
  floor-sum gap characterization at $Q_l$.
- `Papers.«arxiv-2605.29311».gap_param_unique`,
  `Papers.«arxiv-2605.29311».isGap_ramifiedPlace_iff_exists_param`,
  `Papers.«arxiv-2605.29311».setOf_isGap_ramifiedPlace_eq`,
  `Papers.«arxiv-2605.29311».coe_weierstrassGaps_ramifiedPlace_eq`,
  `Papers.«arxiv-2605.29311».setOf_isGap_ramifiedPlace_eq_neg_one`,
  `Papers.«arxiv-2605.29311».coe_weierstrassGaps_ramifiedPlace_eq_neg_one`,
  `Papers.«arxiv-2605.29311».setOf_isGap_ramifiedPlace_eq_mod_inv`,
  `Papers.«arxiv-2605.29311».coe_weierstrassGaps_ramifiedPlace_eq_mod_inv`: unified
  parametrization of $G(Q_l)$ for $\gcd(p, \lambda) = 1$ and canonical specializations.
- `Papers.«arxiv-2605.29311».setOf_isGap_ramifiedPlace_eq_of_modeq`,
  `Papers.«arxiv-2605.29311».weierstrassGaps_ramifiedPlace_eq_of_modeq`,
  `Papers.«arxiv-2605.29311».weierstrassSemigroup_ramifiedPlace_eq_of_modeq`: congruence
  invariance of $G(Q_i)$ and $H(Q_i)$ when $n_i \equiv n_j \pmod{p^n}$.
- `Papers.«arxiv-2605.29311».onePointGen`,
  `Papers.«arxiv-2605.29311».natCast_onePointGen`,
  `Papers.«arxiv-2605.29311».weierstrassSemigroup_ramifiedPlace_eq_closure`,
  `Papers.«arxiv-2605.29311».weierstrassSemigroup_ramifiedPlace_eq_closure_image`,
  `Papers.«arxiv-2605.29311».weierstrassMultiplicity_ramifiedPlace`,
  `Papers.«arxiv-2605.29311».weierstrassMultiplicity_ramifiedPlace_of_two_le_card`,
  `Papers.«arxiv-2605.29311».weierstrassMultiplicity_ramifiedPlace_of_card_eq_one`,
  `Papers.«arxiv-2605.29311».weierstrassFrobenius_ramifiedPlace`,
  `Papers.«arxiv-2605.29311».isSymmetricWeierstrass_ramifiedPlace_iff`: generator system,
  multiplicity, Frobenius number, and symmetry criterion of $H(Q_l)$.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{one_gap}`: `existsUnique_lt_pow_and_dvd_sub_poleMult`, `isGap_ramifiedPlace_iff`,
  `isGap_ramifiedPlace_iff_forall`.
- `\label{gap_set}`: `gap_param_unique`, `isGap_ramifiedPlace_iff_exists_param`,
  `setOf_isGap_ramifiedPlace_eq`, `coe_weierstrassGaps_ramifiedPlace_eq`.
- `\label{description2}`: `setOf_isGap_ramifiedPlace_eq_neg_one`,
  `coe_weierstrassGaps_ramifiedPlace_eq_neg_one`.
- `\label{description3}`: `setOf_isGap_ramifiedPlace_eq_mod_inv`,
  `coe_weierstrassGaps_ramifiedPlace_eq_mod_inv`.
- `\label{semigroup_equal}`: `setOf_isGap_ramifiedPlace_eq_of_modeq`,
  `weierstrassGaps_ramifiedPlace_eq_of_modeq`, `weierstrassSemigroup_ramifiedPlace_eq_of_modeq`.
- `\label{semigroup}`: `onePointGen`, `natCast_onePointGen`,
  `weierstrassSemigroup_ramifiedPlace_eq_closure`,
  `weierstrassSemigroup_ramifiedPlace_eq_closure_image`.
- `\label{m_and_F}`: `weierstrassMultiplicity_ramifiedPlace`,
  `weierstrassMultiplicity_ramifiedPlace_of_two_le_card`,
  `weierstrassMultiplicity_ramifiedPlace_of_card_eq_one`, `weierstrassFrobenius_ramifiedPlace`.
- `\label{sym_thm}`: `isSymmetricWeierstrass_ramifiedPlace_iff`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial _root_.TauCeti.AlgebraicGeometry

/-! ### 1. Modular Uniqueness and Residue-Jump Gap Criterion -/

section ModularResidue

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]

include heq in
private lemma gcd_mul_pow_eq_one_of_poleMult {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) {lam : ℤ}
    (hlam : Int.gcd (p : ℤ) lam = 1) :
    Int.gcd (lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ))
      ((p ^ n : ℕ) : ℤ) = 1 := by
  have hc1 : Nat.Coprime lam.natAbs p := Nat.coprime_comm.mp hlam
  have hc2 : Nat.Coprime (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l) p :=
    poleMult_coprime heq hl
  rw [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    ← Nat.coprime_iff_gcd_eq_one]
  exact (hc1.mul_left hc2).pow_right n

include heq in
private lemma gcd_poleMult_pow_eq_one {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Int.gcd (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) ((p ^ n : ℕ) : ℤ) = 1 := by
  simpa only [one_mul] using gcd_mul_pow_eq_one_of_poleMult (K := K) (p := p) (n := n) (L := L)
    (α := α) hl (Int.gcd_one_right (p : ℤ))

variable [Fact p.Prime]

include heq in
/-- For `l ∈ poleIndexSet` and any integer `a`, there exists a unique natural number `k < p ^ n`
such that `((p ^ n : ℕ) : ℤ)` divides `a - k * n_l`. -/
theorem existsUnique_lt_pow_and_dvd_sub_poleMult {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : ℤ) :
    ∃! k : ℕ, k < p ^ n ∧
      ((p ^ n : ℕ) : ℤ) ∣
        (a - (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ)) :=
  FloorCeil.existsUnique_lt_and_dvd_sub_mul (pow_pos (Fact.out : p.Prime).pos n)
    (gcd_poleMult_pow_eq_one (K := K) (p := p) (n := n) (L := L) (α := α) hl) a

include heq in
/-- **Uniqueness of `(i, j)` in the unified gap parametrization**: for `Int.gcd (p : ℤ) lam = 1`,
`l ∈ I`, and `i₁, i₂ ∈ Finset.Icc 1 (p ^ n - 1)`, equality
`j₁ * p ^ n - i₁ * lam * n_l = j₂ * p ^ n - i₂ * lam * n_l` forces `i₁ = i₂` and `j₁ = j₂`. -/
theorem gap_param_unique {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) {lam : ℤ}
    (hlam : Int.gcd (p : ℤ) lam = 1) {i₁ i₂ : ℕ}
    (hi₁ : i₁ ∈ Finset.Icc 1 (p ^ n - 1)) (hi₂ : i₂ ∈ Finset.Icc 1 (p ^ n - 1)) {j₁ j₂ : ℤ}
    (heq_val : j₁ * ((p ^ n : ℕ) : ℤ) -
        (i₁ : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) =
      j₂ * ((p ^ n : ℕ) : ℤ) -
        (i₂ : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hNz : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) := Int.natCast_pos.mpr (pow_pos (Fact.out : p.Prime).pos n)
  have hgcd := gcd_mul_pow_eq_one_of_poleMult (K := K) (p := p) (n := n) (L := L) (α := α) hl hlam
  obtain ⟨q, hq⟩ := (FloorCeil.dvd_mul_iff_dvd_of_gcd_eq_one hgcd
    ((i₁ : ℤ) - (i₂ : ℤ))).mp ⟨j₁ - j₂, by linarith⟩
  rw [Finset.mem_Icc] at hi₁ hi₂
  have hi₁_lt : (i₁ : ℤ) < ((p ^ n : ℕ) : ℤ) := by omega
  have hi₂_lt : (i₂ : ℤ) < ((p ^ n : ℕ) : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  obtain rfl : i₁ = i₂ := by omega
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp
    (show (j₁ - j₂) * ((p ^ n : ℕ) : ℤ) = 0 by linarith)).resolve_right hNz.ne')⟩

end ModularResidue

section GapCriterionAndParametrization

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

/-- Existential floor-sum characterization of Weierstrass gaps at a rational pole place `Q_l`:
for any `a : ℕ`, `a` is a gap at `Q_l` iff some `k < p ^ n` satisfies `p ^ n ∣ (a - k n_l)` and
`⌊(a - k n_l) / p ^ n⌋ + ∑_{i ∈ I \ {l}} ⌊(-k n_i) / p ^ n⌋ d_i ≤ -1`. -/
theorem isGap_ramifiedPlace_iff {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    (a : ℕ) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a ↔
      ∃ k < p ^ n,
        ((p ^ n : ℕ) : ℤ) ∣
          ((a : ℤ) - (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ)) ∧
        ⌊(((a : ℤ) - (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ +
          ∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).erase l,
            ⌊((-(k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly i : ℤ) ≤ -1 := by
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let Ql := ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp) l hl
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨fun hg ↦ False.elim (Ql.not_isGap_zero hg), fun ⟨k, hk_lt, hk_dvd, hle⟩ ↦ ?_⟩
    obtain rfl : k = 0 := (existsUnique_lt_pow_and_dvd_sub_poleMult (K := K) (p := p) (n := n)
      (L := L) (α := α) hl 0).unique ⟨hk_lt, hk_dvd⟩ ⟨hN, by simp⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero, neg_zero, Int.cast_zero, zero_div,
      Int.floor_zero, Finset.sum_const_zero, add_zero] at hle; omega
  · rw [Ql.isGap_iff_dim_eq (isFunctionField (p := p) (n := n)) ha,
      show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 by omega,
      dim_zsmul_ramifiedPlace_toNat hl (a : ℤ), dim_zsmul_ramifiedPlace_toNat hl ((a : ℤ) - 1)]
    obtain ⟨k₀, ⟨hk₀_lt, hk₀_dvd⟩, hk₀_uniq⟩ :=
      existsUnique_lt_pow_and_dvd_sub_poleMult (K := K) (p := p) (n := n) (L := L) (α := α) hl a
    let rest : ℕ → ℤ := fun k ↦ ∑ i ∈ (poleIndexSet s n₀).erase l,
      ⌊((-(k : ℤ) * (poleMult nExp n₀ i : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly i : ℤ)
    let termA : ℕ → ℕ := fun k ↦ (⌊(((a : ℤ) - (k : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) /
      ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly l : ℤ) + rest k + 1).toNat
    let termB : ℕ → ℕ := fun k ↦ (⌊((((a : ℤ) - 1) - (k : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) /
      ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly l : ℤ) + rest k + 1).toNat
    change ∑ k ∈ Finset.range (p ^ n), termA k = ∑ k ∈ Finset.range (p ^ n), termB k ↔ _
    have hother : ∀ k ∈ (Finset.range (p ^ n)).erase k₀, termA k = termB k := fun k hk ↦ by
      have hndvd : ¬ ((p ^ n : ℕ) : ℤ) ∣ ((a : ℤ) - (k : ℤ) * (poleMult nExp n₀ l : ℤ)) :=
        fun hd ↦ Finset.ne_of_mem_erase hk
          (hk₀_uniq k ⟨Finset.mem_range.mp (Finset.mem_of_mem_erase hk), hd⟩)
      dsimp only [termA, termB]
      rw [show ((a : ℤ) - 1) - (k : ℤ) * (poleMult nExp n₀ l : ℤ) =
          ((a : ℤ) - (k : ℤ) * (poleMult nExp n₀ l : ℤ)) - 1 by ring,
        FloorCeil.floor_sub_one_div_eq_of_not_dvd hN hndvd]
    have hk₀_mem : k₀ ∈ Finset.range (p ^ n) := Finset.mem_range.mpr hk₀_lt
    rw [← Finset.add_sum_erase _ termA hk₀_mem, ← Finset.add_sum_erase _ termB hk₀_mem,
      Finset.sum_congr rfl hother, add_right_cancel_iff]
    dsimp only [termA, termB]
    rw [hdl, Nat.cast_one, mul_one, mul_one,
      show ((a : ℤ) - 1) - (k₀ : ℤ) * (poleMult nExp n₀ l : ℤ) =
        ((a : ℤ) - (k₀ : ℤ) * (poleMult nExp n₀ l : ℤ)) - 1 by ring,
      FloorCeil.floor_sub_one_div_eq_sub_one_of_dvd hN hk₀_dvd]
    let xVal := ⌊(((a : ℤ) - (k₀ : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ +
      rest k₀
    have hB : (⌊(((a : ℤ) - (k₀ : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ -
        1 + rest k₀ + 1).toNat = xVal.toNat := congrArg Int.toNat (by dsimp only [xVal]; ring)
    change (xVal + 1).toNat = _ ↔ _
    rw [hB, show ((xVal + 1).toNat = xVal.toNat) ↔ xVal ≤ -1 by omega]
    refine ⟨fun hle ↦ ⟨k₀, hk₀_lt, hk₀_dvd, hle⟩, fun ⟨k, hk_lt, hk_dvd, hle⟩ ↦ ?_⟩
    obtain rfl : k = k₀ := hk₀_uniq k ⟨hk_lt, hk_dvd⟩
    exact hle

/-- Universal floor-sum characterization of Weierstrass gaps at `Q_l` for any `a : ℕ`. -/
theorem isGap_ramifiedPlace_iff_forall {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    (a : ℕ) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a ↔
      ∀ k < p ^ n,
        ((p ^ n : ℕ) : ℤ) ∣
          ((a : ℤ) - (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ)) →
        ⌊(((a : ℤ) - (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ +
          ∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).erase l,
            ⌊((-(k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly i : ℤ) ≤ -1 := by
  rw [isGap_ramifiedPlace_iff hl hdl a]
  obtain ⟨k₀, ⟨hk₀_lt, hk₀_dvd⟩, hk₀_uniq⟩ :=
    existsUnique_lt_pow_and_dvd_sub_poleMult (K := K) (p := p) (n := n) (L := L) (α := α) hl a
  exact ⟨fun ⟨k, hk_lt, hk_dvd, hle⟩ k' hk'_lt hk'_dvd ↦
      (hk₀_uniq k' ⟨hk'_lt, hk'_dvd⟩).trans (hk₀_uniq k ⟨hk_lt, hk_dvd⟩).symm ▸ hle,
    fun hall ↦ ⟨k₀, hk₀_lt, hk₀_dvd, hall k₀ hk₀_lt hk₀_dvd⟩⟩

/-! ### 2. Unified Parametrization of `G(Q_l)` and Canonical Specializations -/

private lemma coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    ((ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassGaps : Set ℕ) =
      {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a} :=
  Set.ext fun a ↦ (ramifiedPlace (p := p) (n := n) l hl).mem_weierstrassGaps_iff_isGap
    (isFunctionField (p := p) (n := n)) (isIntegrallyClosedIn (p := p) (n := n)) a

private lemma isNumericalSemigroup_ramifiedPlace {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
      l hl).weierstrassSemigroup.IsNumericalSemigroup :=
  (ramifiedPlace (p := p) (n := n) l hl).isNumericalSemigroup_weierstrassSemigroup
    (isFunctionField (p := p) (n := n)) (isIntegrallyClosedIn (p := p) (n := n))

private lemma totalPoleOrder_int_eq :
    (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) =
      ∑ k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) * (placeDeg pPoly k : ℤ) := by
  rw [totalPoleOrder_def]; push_cast; rfl

private def gapUpperBound (lam : ℤ) (l i : ℕ) : ℤ :=
  let n₀ := nZero s r pPoly qPoly nExp mExp
  (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
      ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
    (∑ k ∈ poleIndexSet s n₀,
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
        (placeDeg pPoly k : ℤ)) +
    ⌊(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1

private lemma isGap_of_param {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    {lam : ℤ} {i : ℕ} {j : ℤ}
    (hj_hi : j ≤ gapUpperBound (s := s) (r := r) (p := p) (n := n)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam l i)
    {a : ℕ}
    (ha_eq : (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) -
        (i : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ)) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
      l hl).IsGap a := by
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let I := poleIndexSet s n₀
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨u, ⟨hu_lt, hu_dvd⟩, _⟩ :=
    existsUnique_lt_pow_and_dvd_sub_poleMult (K := K) (p := p) (n := n) (L := L) (α := α) hl a
  have hu_mod : ((p ^ n : ℕ) : ℤ) ∣ ((u : ℤ) + (i : ℤ) * lam) := by
    obtain ⟨q, hq⟩ := hu_dvd
    have hgcd := gcd_poleMult_pow_eq_one (K := K) (p := p) (n := n) (L := L) (α := α) hl
    refine (FloorCeil.dvd_mul_iff_dvd_of_gcd_eq_one hgcd ((u : ℤ) + (i : ℤ) * lam)).mp ⟨j - q, ?_⟩
    calc ((u : ℤ) + (i : ℤ) * lam) * (poleMult nExp n₀ l : ℤ)
      _ = j * ((p ^ n : ℕ) : ℤ) - ((a : ℤ) - (u : ℤ) * (poleMult nExp n₀ l : ℤ)) := by
          dsimp only [n₀] at ha_eq ⊢; linarith
      _ = ((p ^ n : ℕ) : ℤ) * (j - q) := by rw [hq]; ring
  rw [isGap_ramifiedPlace_iff hl hdl a]
  refine ⟨u, hu_lt, hu_dvd, ?_⟩
  have hterm_l :
      ⌊(((a : ℤ) - (u : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ =
        j - (poleMult nExp n₀ l : ℤ) * ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by
    have hu_eq := FloorCeil.neg_natCast_eq_sub_natCast_mul_ceil_of_dvd hN hu_lt hu_mod
    have hnum : (a : ℤ) - (u : ℤ) * (poleMult nExp n₀ l : ℤ) =
        0 + (j - (poleMult nExp n₀ l : ℤ) *
          ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) * ((p ^ n : ℕ) : ℤ) := by
      calc (a : ℤ) - (u : ℤ) * (poleMult nExp n₀ l : ℤ)
        _ = (-(u : ℤ) - (i : ℤ) * lam) * (poleMult nExp n₀ l : ℤ) + j * ((p ^ n : ℕ) : ℤ) := by
            linarith
        _ = _ := by rw [sub_eq_add_neg, hu_eq]; ring
    rw [hnum, FloorCeil.floor_add_mul_natCast_div hN 0]; simp
  rw [hterm_l, Finset.sum_congr rfl fun k _ ↦ by
    rw [FloorCeil.floor_neg_natCast_mul_div_of_dvd hN hu_lt hu_mod (poleMult nExp n₀ k : ℤ)]]
  have h1 := Finset.add_sum_erase I
    (fun k ↦ ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
      (placeDeg pPoly k : ℤ)) hl
  have h2 := Finset.add_sum_erase I
    (fun k ↦ (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ)) hl
  rw [hdl, Nat.cast_one, mul_one] at h1 h2
  have hm_er : ∑ k ∈ I.erase l, (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ) =
      (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) - (poleMult nExp n₀ l : ℤ) := by
    linarith [totalPoleOrder_int_eq (K := K) (s := s) (r := r) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp)]
  have hsplit_sub :
      ∑ k ∈ I.erase l,
        (⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ -
            (poleMult nExp n₀ k : ℤ) * ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) *
          (placeDeg pPoly k : ℤ) =
        (∑ k ∈ I.erase l,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k : ℤ)) -
        ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) - (poleMult nExp n₀ l : ℤ)) *
          ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by
    rw [← hm_er, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit_sub]; dsimp only [gapUpperBound] at hj_hi; linarith

private lemma fiber_card_nonneg_and_sum {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) {lam : ℤ}
    (hlam : Int.gcd (p : ℤ) lam = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (∀ i ∈ Finset.Icc 1 (p ^ n - 1),
      0 ≤ gapUpperBound (s := s) (r := r) (p := p) (n := n)
            (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam l i + 1 -
          ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) ∧
    ∑ i ∈ Finset.Icc 1 (p ^ n - 1),
      (gapUpperBound (s := s) (r := r) (p := p) (n := n)
          (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam l i + 1 -
        ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) =
      (genus K (FunctionField K L s r α pPoly qPoly nExp mExp) : ℤ) := by
  intro n₀
  let I := poleIndexSet s n₀
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hNq : (0 : ℚ) < ((p ^ n : ℕ) : ℚ) := Nat.cast_pos.mpr hN
  have hlam_pn : Int.gcd lam ((p ^ n : ℕ) : ℤ) = 1 := by
    have hc : Nat.Coprime lam.natAbs p := Nat.coprime_comm.mp hlam
    rw [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact hc.pow_right n
  have hm_eq := totalPoleOrder_int_eq (K := K) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
    (nExp := nExp) (mExp := mExp)
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · dsimp only [gapUpperBound]
    have hceil_i := FloorCeil.le_natCast_mul_ceil_intCast_div hN ((i : ℤ) * lam)
    have hceil_mul : ∀ k : ℕ,
        (((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ) ≤
          (((poleMult nExp n₀ k : ℤ) *
            ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ : ℤ) : ℚ) := fun k ↦ by
      rw [div_le_iff₀ hNq]
      have hm := mul_le_mul_of_nonneg_right hceil_i (Int.natCast_nonneg (poleMult nExp n₀ k))
      exact_mod_cast (by linarith : (i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) ≤
        ((poleMult nExp n₀ k : ℤ) * ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) *
          ((p ^ n : ℕ) : ℤ))
    have hfl_le : ∀ k : ℕ,
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ ≤
          (poleMult nExp n₀ k : ℤ) * ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ :=
      fun k ↦ Int.floor_le_iff.mpr (by linarith [hceil_mul k])
    have hcl_le := Int.ceil_le.mpr (hceil_mul l)
    have hsum_le :
        ∑ k ∈ I.erase l,
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ) ≤
        ∑ k ∈ I.erase l, ((poleMult nExp n₀ k : ℤ) *
            ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) * (placeDeg pPoly k : ℤ) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hfl_le k) (Int.natCast_nonneg _)
    have hm_sum : (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
        ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        ∑ k ∈ I, ((poleMult nExp n₀ k : ℤ) * ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) *
          (placeDeg pPoly k : ℤ) := by
      rw [hm_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs1 := Finset.add_sum_erase I
      (fun k ↦ ((poleMult nExp n₀ k : ℤ) * ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) *
        (placeDeg pPoly k : ℤ)) hl
    have hs2 := Finset.add_sum_erase I
      (fun k ↦ ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
        (placeDeg pPoly k : ℤ)) hl
    have hdl_ge : 1 ≤ (placeDeg pPoly l : ℤ) := by exact_mod_cast placeDeg_pos heq hl
    have hl_nn := mul_nonneg (sub_nonneg.mpr (hfl_le l)) (show 0 ≤ (placeDeg pPoly l : ℤ) - 1 by
      linarith)
    linarith
  · have hterm_eq : ∀ i ∈ Finset.Icc 1 (p ^ n - 1),
        gapUpperBound (s := s) (r := r) (p := p) (n := n)
            (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam l i + 1 -
          ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) - 1) +
          (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
            ⌊(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ -
          ∑ k ∈ I,
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have hi_lt : i < p ^ n := by omega
      have hc1 := FloorCeil.ceil_sub_floor_natCast_mul_div_of_gcd_eq_one hi.1 hi_lt hlam_pn
      have hc2 : ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ = 1 := by
        simpa only [mul_assoc] using
          FloorCeil.ceil_sub_floor_natCast_mul_div_of_gcd_eq_one hi.1 hi_lt
            (gcd_mul_pow_eq_one_of_poleMult (K := K) (p := p) (n := n) (L := L) (α := α) hl hlam)
      dsimp only [gapUpperBound]
      rw [show ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        ⌊(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ + 1 by omega]
      linarith
    rw [Finset.sum_congr rfl hterm_eq]
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    have hcard_Icc : ((Finset.Icc 1 (p ^ n - 1)).card : ℤ) = ((p ^ n : ℕ) : ℤ) - 1 := by
      rw [Nat.card_Icc]; omega
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Icc,
      ← Finset.mul_sum]
    have hswap :
        ∑ i ∈ Finset.Icc 1 (p ^ n - 1), ∑ k ∈ I,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k : ℤ) =
        ∑ k ∈ I, (placeDeg pPoly k : ℤ) * ∑ i ∈ Finset.Icc 1 (p ^ n - 1),
          ⌊(((i : ℤ) * (lam * (poleMult nExp n₀ k : ℤ)) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_assoc (i : ℤ), mul_comm _ (placeDeg pPoly k : ℤ)]
    have h2_inner :
        2 * ∑ k ∈ I, (placeDeg pPoly k : ℤ) * ∑ i ∈ Finset.Icc 1 (p ^ n - 1),
            ⌊(((i : ℤ) * (lam * (poleMult nExp n₀ k : ℤ)) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ =
        (lam * (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) -
          ∑ k ∈ I, (placeDeg pPoly k : ℤ)) * (((p ^ n : ℕ) : ℤ) - 1) := by
      have hcongr :
          2 * ∑ k ∈ I, (placeDeg pPoly k : ℤ) * ∑ i ∈ Finset.Icc 1 (p ^ n - 1),
              ⌊(((i : ℤ) * (lam * (poleMult nExp n₀ k : ℤ)) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ =
          ∑ k ∈ I, (placeDeg pPoly k : ℤ) *
            ((lam * (poleMult nExp n₀ k : ℤ) - 1) * (((p ^ n : ℕ) : ℤ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hs := FloorCeil.two_mul_sum_Icc_floor_mul_div_int_of_gcd_eq_one hN
          (gcd_mul_pow_eq_one_of_poleMult (K := K) (p := p) (n := n) (L := L) (α := α) hk hlam)
        calc 2 * ((placeDeg pPoly k : ℤ) * ∑ i ∈ Finset.Icc 1 (p ^ n - 1),
              ⌊(((i : ℤ) * (lam * (poleMult nExp n₀ k : ℤ)) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)
          _ = (placeDeg pPoly k : ℤ) * (2 * ∑ i ∈ Finset.Icc 1 (p ^ n - 1),
              ⌊(((i : ℤ) * (lam * (poleMult nExp n₀ k : ℤ)) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋) := by
                ring
          _ = (placeDeg pPoly k : ℤ) *
              ((lam * (poleMult nExp n₀ k : ℤ) - 1) * (((p ^ n : ℕ) : ℤ) - 1)) := by rw [hs]
      rw [hcongr, hm_eq, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap, mul_sub, mul_add,
      show 2 * ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
          ∑ x ∈ Finset.Icc 1 (p ^ n - 1), ⌊(((x : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋) =
        (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
          (2 * ∑ x ∈ Finset.Icc 1 (p ^ n - 1), ⌊(((x : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)
        by ring,
      FloorCeil.two_mul_sum_Icc_floor_mul_div_int_of_gcd_eq_one hN hlam_pn, h2_inner,
      two_mul_genus_eq, ← hm_eq, Nat.cast_pow]
    ring

/-- **Unified coprime-`lam` gap parametrization**: for any integer `lam` with
`Int.gcd (p : ℤ) lam = 1`, `l ∈ I`, and `d_l = 1`, `{a : ℕ | Q_l.IsGap a}` equals the set of
`a : ℕ` representable as `j * p ^ n - i * lam * n_l` for `1 ≤ i ≤ p ^ n - 1` and `j` in
`[⌈(i * lam * n_l) / p ^ n⌉, m * ⌈(i * lam) / p ^ n⌉ - ∑ ⌊(i * lam * n_k) / p ^ n⌋ d_k +
⌊(i * lam * n_l) / p ^ n⌋ - 1]`. -/
theorem setOf_isGap_ramifiedPlace_eq {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a} =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j ∧
        j ≤ (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
            ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
          (∑ k ∈ poleIndexSet s n₀,
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ)) +
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) - (i : ℤ) * lam * (poleMult nExp n₀ l : ℤ)} := by
  classical
  intro n₀
  let Ql := ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp) l hl
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  let lo : ℕ → ℤ := fun i ↦
    ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
  let hi : ℕ → ℤ := fun i ↦
    gapUpperBound (s := s) (r := r) (p := p) (n := n)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam l i
  let Pset : Finset (ℕ × ℤ) := (Finset.Icc 1 (p ^ n - 1)).biUnion fun i ↦
    (Finset.Icc (lo i) (hi i)).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let valZ : ℕ × ℤ → ℤ := fun ij ↦
    ij.2 * ((p ^ n : ℕ) : ℤ) - (ij.1 : ℤ) * lam * (poleMult nExp n₀ l : ℤ)
  have hval_nn : ∀ ij ∈ Pset, 0 ≤ valZ ij := fun ⟨i, j⟩ hij ↦ by
    obtain ⟨i', _, hij_map⟩ := Finset.mem_biUnion.mp hij
    obtain ⟨j', hj_mem, heq_p⟩ := Finset.mem_map.mp hij_map
    cases heq_p
    have hceil := FloorCeil.le_natCast_mul_ceil_intCast_div hN
      ((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ))
    have hmul := mul_le_mul_of_nonneg_left (Finset.mem_Icc.mp hj_mem).1
      (Int.natCast_nonneg (p ^ n))
    dsimp only [valZ, lo] at hmul ⊢; linarith
  let valN : ℕ × ℤ → ℕ := fun ij ↦ (valZ ij).toNat
  have hvalN_cast : ∀ ij ∈ Pset, ((valN ij : ℕ) : ℤ) = valZ ij :=
    fun ij hij ↦ Int.toNat_of_nonneg (hval_nn ij hij)
  let Gfin : Finset ℕ := Pset.image valN
  have hG_coe : (Gfin : Set ℕ) = {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
      lo i ≤ j ∧ j ≤ hi i ∧ (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) -
        (i : ℤ) * lam * (poleMult nExp n₀ l : ℤ)} := by
    ext a
    simp only [Gfin, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨i, hi_m, j, hj1, hj2, ha_eq⟩ ↦ ?_⟩
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      have hcast := hvalN_cast (i, j) hij
      obtain ⟨i', hi', hij_map⟩ := Finset.mem_biUnion.mp hij
      obtain ⟨j', hj', heq_p⟩ := Finset.mem_map.mp hij_map
      cases heq_p
      exact ⟨i, hi', j, (Finset.mem_Icc.mp hj').1, (Finset.mem_Icc.mp hj').2, hcast⟩
    · have hij : (i, j) ∈ Pset := Finset.mem_biUnion.mpr
        ⟨i, hi_m, Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, rfl⟩⟩
      exact ⟨(i, j), hij, Nat.cast_injective (R := ℤ) (by rw [hvalN_cast (i, j) hij, ha_eq])⟩
  have hG_sub : Gfin ⊆ Ql.weierstrassGaps := fun a ha ↦ by
    have ha_s : a ∈ (Gfin : Set ℕ) := ha
    rw [hG_coe] at ha_s
    obtain ⟨i, _, j, _, hj2, ha_eq⟩ := ha_s
    exact (Ql.mem_weierstrassGaps_iff_isGap (isFunctionField (p := p) (n := n))
      (isIntegrallyClosedIn (p := p) (n := n)) a).mpr (isGap_of_param hl hdl hj2 ha_eq)
  have hinj : Set.InjOn valN (Pset : Set (ℕ × ℤ)) := fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heqN ↦ by
    have hz : valZ (i₁, j₁) = valZ (i₂, j₂) := by
      rw [← hvalN_cast (i₁, j₁) h₁, ← hvalN_cast (i₂, j₂) h₂, heqN]
    obtain ⟨i₁', hi₁', hm₁⟩ := Finset.mem_biUnion.mp h₁
    obtain ⟨_, _, hp₁⟩ := Finset.mem_map.mp hm₁
    obtain ⟨i₂', hi₂', hm₂⟩ := Finset.mem_biUnion.mp h₂
    obtain ⟨_, _, hp₂⟩ := Finset.mem_map.mp hm₂
    cases hp₁; cases hp₂
    obtain ⟨rfl, rfl⟩ := gap_param_unique (K := K) (p := p) (n := n) (L := L) (α := α)
      hl hlam hi₁' hi₂' hz
    rfl
  obtain ⟨hnn, hsum_g⟩ := fiber_card_nonneg_and_sum (K := K) (p := p) (n := n) (L := L) (α := α)
    hl hlam
  have hcard_Pset : (Pset.card : ℤ) =
      (genus K (FunctionField K L s r α pPoly qPoly nExp mExp) : ℤ) := by
    rw [Finset.card_biUnion]
    · rw [Nat.cast_sum, ← hsum_g]
      refine Finset.sum_congr rfl fun i hi_m ↦ ?_
      rw [Finset.card_map, Int.card_Icc, Int.toNat_of_nonneg (hnn i hi_m)]
    · intro i₁ _ i₂ _ hne s hs₁ hs₂ x hx
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp (hs₁ hx)
      obtain ⟨_, _, hp⟩ := Finset.mem_map.mp (hs₂ hx)
      exact False.elim (hne (Prod.mk.inj hp).1.symm)
  have hcard_Gfin : Gfin.card = Ql.weierstrassGaps.card := by
    rw [Finset.card_image_of_injOn hinj, Ql.card_weierstrassGaps
      (isFunctionField (p := p) (n := n)) ((degree_ramifiedPlace l hl).trans hdl)]
    exact_mod_cast hcard_Pset
  rw [← coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap hl,
    ← Finset.eq_of_subset_of_card_le hG_sub hcard_Gfin.ge, hG_coe]
  rfl

/-- `Finset`-coercion form of `setOf_isGap_ramifiedPlace_eq` for `weierstrassGaps`. -/
theorem coe_weierstrassGaps_ramifiedPlace_eq {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ((ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassGaps : Set ℕ) =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j ∧
        j ≤ (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
            ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
          (∑ k ∈ poleIndexSet s n₀,
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ)) +
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) - (i : ℤ) * lam * (poleMult nExp n₀ l : ℤ)} :=
  (coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap hl).trans
    (setOf_isGap_ramifiedPlace_eq hl hdl hlam)

/-- Elementwise form of `setOf_isGap_ramifiedPlace_eq`. -/
theorem isGap_ramifiedPlace_iff_exists_param {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) (a : ℕ) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a ↔
      ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        ⌈(((i : ℤ) * lam *
            (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ ≤ j ∧
        j ≤ (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
            ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
          (∑ k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
            ⌊(((i : ℤ) * lam *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) +
          ⌊(((i : ℤ) * lam *
              (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ - 1 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) -
          (i : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) :=
  Set.ext_iff.mp (setOf_isGap_ramifiedPlace_eq (K := K) (p := p) (n := n) (L := L)
    (α := α) hl hdl hlam) a

/-- **Gap parametrization at `lam = -1`**: at a rational pole place `Q_l`, `G(Q_l)` consists of
`j * p ^ n + i * n_l` for `1 ≤ i ≤ p ^ n - 1` and
`⌈(-i * n_l) / p ^ n⌉ ≤ j ≤ ∑_{k ∈ I} ⌈(i * n_k) / p ^ n⌉ * d_k - ⌈(i * n_l) / p ^ n⌉ - 1`. -/
theorem setOf_isGap_ramifiedPlace_eq_neg_one {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a} =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        ⌈((-(i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j ∧
        j ≤ (∑ k ∈ poleIndexSet s n₀,
            ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
              (placeDeg pPoly k : ℤ)) -
          ⌈(((i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ - 1 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * (poleMult nExp n₀ l : ℤ)} := by
  intro n₀
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rw [setOf_isGap_ramifiedPlace_eq hl hdl (by simp : Int.gcd (p : ℤ) (-1 : ℤ) = 1)]
  ext a; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ exists_congr fun j ↦ ?_
  rw [Finset.mem_Icc] at hi
  have h2 : ∀ x : ℤ, (i : ℤ) * (-1 : ℤ) * x = -((i : ℤ) * x) := fun x ↦ by ring
  have hceil0 : ⌈(((i : ℤ) * (-1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 := by
    rw [show (i : ℤ) * (-1 : ℤ) = -(i : ℤ) by ring, Int.cast_neg,
      FloorCeil.ceil_neg_natCast_div_eq_zero (by omega : i < p ^ n)]
  have hsum_neg :
      ∑ k ∈ poleIndexSet s n₀,
        ⌊(((i : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
          (placeDeg pPoly k : ℤ) =
      -(∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [h2, FloorCeil.floor_neg_intCast_div_natCast hN, neg_mul]
  rw [hceil0, mul_zero, hsum_neg, h2 (poleMult nExp n₀ l : ℤ),
    show -(i : ℤ) * (poleMult nExp n₀ l : ℤ) = -((i : ℤ) * (poleMult nExp n₀ l : ℤ)) by ring,
    FloorCeil.floor_neg_intCast_div_natCast hN]
  exact ⟨fun ⟨hlo, hhi, heq_a⟩ ↦ ⟨hlo, by linarith, by linarith⟩,
    fun ⟨hlo, hhi, heq_a⟩ ↦ ⟨hlo, by linarith, by linarith⟩⟩

/-- `Finset`-coercion form of `setOf_isGap_ramifiedPlace_eq_neg_one`. -/
theorem coe_weierstrassGaps_ramifiedPlace_eq_neg_one {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ((ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassGaps : Set ℕ) =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        ⌈((-(i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j ∧
        j ≤ (∑ k ∈ poleIndexSet s n₀,
            ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
              (placeDeg pPoly k : ℤ)) -
          ⌈(((i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ - 1 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * (poleMult nExp n₀ l : ℤ)} :=
  (coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap hl).trans
    (setOf_isGap_ramifiedPlace_eq_neg_one hl hdl)

/-- **Gap parametrization at a modular inverse (`-(lam * n_l) ≡ 1 [ZMOD p ^ n]`)**: when `lam` is a
modular inverse of `-n_l` modulo `p ^ n`, `G(Q_l)` consists of `j * p ^ n + i` for
`1 ≤ i ≤ p ^ n - 1` and
`0 ≤ j ≤ m * ⌈(i * lam) / p ^ n⌉ - ∑_{k ∈ I} ⌊(i * lam * n_k) / p ^ n⌋ * d_k - 2`. -/
theorem setOf_isGap_ramifiedPlace_eq_mod_inv {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    {lam : ℤ}
    (hinv : -(lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ)) ≡
      1 [ZMOD ((p ^ n : ℕ) : ℤ)]) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a} =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        0 ≤ j ∧
        j ≤ (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
            ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
          (∑ k ∈ poleIndexSet s n₀,
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ)) - 2 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) + (i : ℤ)} := by
  intro n₀
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hg0 : genus K (FunctionField K L s r α pPoly qPoly nExp mExp) = 0 := by
      rw [genus_eq, pow_zero, Nat.sub_self, zero_mul, Nat.zero_div]
    ext a
    simp only [Set.mem_ofPred_eq, pow_zero, Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.notMem_empty, false_and, exists_false, iff_false]
    exact (ramifiedPlace (p := p) (n := 0) l hl).not_isGap_of_two_mul_genus_le
      (isFunctionField (p := p) (n := 0)) (isIntegrallyClosedIn (p := p) (n := 0))
      (by rw [hg0]; omega)
  · have hN : 0 < p ^ n := pow_pos hp.pos n
    obtain ⟨b, hb⟩ : ((p ^ n : ℕ) : ℤ) ∣ (-(lam * (poleMult nExp n₀ l : ℤ)) - 1) := hinv.symm.dvd
    have hlam_gcd : Int.gcd (p : ℤ) lam = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
      refine hp.coprime_iff_not_dvd.mpr fun hp_dvd ↦ ?_
      have hp_lam : (p : ℤ) ∣ lam := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp_dvd)
      have hp_pn : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p hn.ne'
      have hp_1 : (p : ℤ) ∣ (1 : ℤ) := by
        rw [show (1 : ℤ) = -(lam * (poleMult nExp n₀ l : ℤ)) - ((p ^ n : ℕ) : ℤ) * b by linarith]
        exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hp_lam _)) (dvd_mul_of_dvd_left hp_pn _)
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp_1)
    rw [setOf_isGap_ramifiedPlace_eq hl hdl hlam_gcd]
    ext a; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi_lt : i < p ^ n := by omega
    have hnum_i : (i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) =
        -(i : ℤ) + (-(i : ℤ) * b) * ((p ^ n : ℕ) : ℤ) := by
      calc (i : ℤ) * lam * (poleMult nExp n₀ l : ℤ)
        _ = (i : ℤ) * (lam * (poleMult nExp n₀ l : ℤ)) := mul_assoc _ _ _
        _ = (i : ℤ) * (-1 - ((p ^ n : ℕ) : ℤ) * b) := by congr 1; linarith
        _ = -(i : ℤ) + (-(i : ℤ) * b) * ((p ^ n : ℕ) : ℤ) := by ring
    have hc_l : ⌈(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        -(i : ℤ) * b := by
      rw [hnum_i, FloorCeil.ceil_add_mul_natCast_div hN (-(i : ℤ)) (-(i : ℤ) * b), Int.cast_neg,
        FloorCeil.ceil_neg_natCast_div_eq_zero hi_lt, zero_add]
    have hf_l : ⌊(((i : ℤ) * lam * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ =
        -(i : ℤ) * b - 1 := by
      rw [hnum_i, FloorCeil.floor_add_mul_natCast_div hN (-(i : ℤ)) (-(i : ℤ) * b), Int.cast_neg,
        FloorCeil.floor_neg_natCast_div_eq_neg_one hi.1 hi_lt.le]
      ring
    rw [hc_l, hf_l]
    refine ⟨fun ⟨j', hj'1, hj'2, ha_eq⟩ ↦ ⟨j' + (i : ℤ) * b, by linarith, by linarith, ?_⟩,
      fun ⟨j, hj1, hj2, ha_eq⟩ ↦ ⟨j - (i : ℤ) * b, by linarith, by linarith, ?_⟩⟩ <;>
      (rw [ha_eq, hnum_i]; ring)

/-- `Finset`-coercion form of `setOf_isGap_ramifiedPlace_eq_mod_inv`. -/
theorem coe_weierstrassGaps_ramifiedPlace_eq_mod_inv {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    {lam : ℤ}
    (hinv : -(lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ)) ≡
      1 [ZMOD ((p ^ n : ℕ) : ℤ)]) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ((ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassGaps : Set ℕ) =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        0 ≤ j ∧
        j ≤ (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
            ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
          (∑ k ∈ poleIndexSet s n₀,
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ)) - 2 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) + (i : ℤ)} :=
  (coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap hl).trans
    (setOf_isGap_ramifiedPlace_eq_mod_inv hl hdl hinv)

/-! ### 3. Congruence Invariance of Gaps and Weierstrass Semigroups -/

/-- **Congruence invariance of gap sets**: if two rational pole places `Q_i, Q_j` (`i, j ∈ I`,
`d_i = d_j = 1`) satisfy `n_i ≡ n_j [MOD p ^ n]`, then
`{a : ℕ | Q_i.IsGap a} = {a : ℕ | Q_j.IsGap a}`. -/
theorem setOf_isGap_ramifiedPlace_eq_of_modeq {i j : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hj : j ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hdi : placeDeg pPoly i = 1) (hdj : placeDeg pPoly j = 1)
    (hmod : poleMult nExp (nZero s r pPoly qPoly nExp mExp) i ≡
      poleMult nExp (nZero s r pPoly qPoly nExp mExp) j [MOD p ^ n]) :
    {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        i hi).IsGap a} =
      {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        j hj).IsGap a} := by
  let n₀ := nZero s r pPoly qPoly nExp mExp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [setOf_isGap_ramifiedPlace_eq_mod_inv hi hdi (lam := 0) Int.modEq_one,
      setOf_isGap_ramifiedPlace_eq_mod_inv hj hdj (lam := 0) Int.modEq_one]
  · have hgcd_i : Int.gcd (poleMult nExp n₀ i : ℤ) (p : ℤ) = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
      exact poleMult_coprime heq hi
    obtain ⟨lam, -, -, -, q, hq⟩ := FloorCeil.exists_int_gcd_eq_one_and_dvd_neg_mul_sub_one
      (Fact.out : p.Prime) hn hgcd_i
    have hinvi : -(lam * (poleMult nExp n₀ i : ℤ)) ≡ 1 [ZMOD ((p ^ n : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-q, by ring_nf at hq ⊢; linarith⟩
    have hinvj : -(lam * (poleMult nExp n₀ j : ℤ)) ≡ 1 [ZMOD ((p ^ n : ℕ) : ℤ)] :=
      (((Int.natCast_modEq_iff.mpr hmod).symm.mul_left lam).neg).trans hinvi
    rw [setOf_isGap_ramifiedPlace_eq_mod_inv hi hdi hinvi,
      setOf_isGap_ramifiedPlace_eq_mod_inv hj hdj hinvj]

/-- **Congruence invariance of `weierstrassGaps`** when `n_i ≡ n_j [MOD p ^ n]`. -/
theorem weierstrassGaps_ramifiedPlace_eq_of_modeq {i j : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hj : j ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hdi : placeDeg pPoly i = 1) (hdj : placeDeg pPoly j = 1)
    (hmod : poleMult nExp (nZero s r pPoly qPoly nExp mExp) i ≡
      poleMult nExp (nZero s r pPoly qPoly nExp mExp) j [MOD p ^ n]) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        i hi).weierstrassGaps =
      (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        j hj).weierstrassGaps := by
  rw [← Finset.coe_inj, coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap hi,
    coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap hj]
  exact setOf_isGap_ramifiedPlace_eq_of_modeq hi hj hdi hdj hmod

/-- **Congruence invariance of `weierstrassSemigroup`** when `n_i ≡ n_j [MOD p ^ n]`. -/
theorem weierstrassSemigroup_ramifiedPlace_eq_of_modeq {i j : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hj : j ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hdi : placeDeg pPoly i = 1) (hdj : placeDeg pPoly j = 1)
    (hmod : poleMult nExp (nZero s r pPoly qPoly nExp mExp) i ≡
      poleMult nExp (nZero s r pPoly qPoly nExp mExp) j [MOD p ^ n]) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        i hi).weierstrassSemigroup =
      (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        j hj).weierstrassSemigroup := by
  have hset := Set.ext_iff.mp (setOf_isGap_ramifiedPlace_eq_of_modeq (K := K) (p := p) (n := n)
    (L := L) (α := α) hi hj hdi hdj hmod)
  ext a
  have ha := hset a
  simp only [Set.mem_ofPred_eq, Place.isGap_iff_not_isPoleNumber, not_iff_not] at ha
  rwa [Place.mem_weierstrassSemigroup_iff, Place.mem_weierstrassSemigroup_iff]

end GapCriterionAndParametrization

/-! ### 4. Generator System, Multiplicity, Frobenius Number, and Symmetry -/

section GeneratorsMultiplicityFrobeniusSymmetry

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}

/-- The `i`-th Apéry-type generator `(∑_{k ∈ I} ⌈i n_k / p^n⌉ d_k - ⌈i n_l / p^n⌉) p^n + i n_l`
of the Weierstrass semigroup `H(Q_l)`. -/
def onePointGen (p n s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) (l i : ℕ) : ℕ :=
  let n₀ := nZero s r pPoly qPoly nExp mExp
  ((∑ k ∈ (poleIndexSet s n₀).erase l,
      ⌈(((i * poleMult nExp n₀ k : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat * placeDeg pPoly k) +
    ⌈(((i * poleMult nExp n₀ l : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat *
      (placeDeg pPoly l - 1)) * p ^ n +
    i * poleMult nExp n₀ l

/-- Definitional unfolding of `onePointGen`. -/
theorem onePointGen_def (p n s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) (l i : ℕ) :
    onePointGen p n s r pPoly qPoly nExp mExp l i =
      let n₀ := nZero s r pPoly qPoly nExp mExp
      ((∑ k ∈ (poleIndexSet s n₀).erase l,
          ⌈(((i * poleMult nExp n₀ k : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat * placeDeg pPoly k) +
        ⌈(((i * poleMult nExp n₀ l : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat *
          (placeDeg pPoly l - 1)) * p ^ n +
        i * poleMult nExp n₀ l := rfl

/-- Exact `ℤ`-cast formula for `onePointGen` at a rational pole place (`l ∈ I`, `d_l = 1`),
exhibiting zero `.toNat` or natural-subtraction truncation. -/
theorem natCast_onePointGen {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    (i : ℕ) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ((onePointGen p n s r pPoly qPoly nExp mExp l i : ℕ) : ℤ) =
      ((∑ k ∈ poleIndexSet s n₀,
          ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
            (placeDeg pPoly k : ℤ)) -
        ⌈(((i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) *
        ((p ^ n : ℕ) : ℤ) +
        (i : ℤ) * (poleMult nExp n₀ l : ℤ) := by
  intro n₀
  rw [onePointGen_def]; dsimp only
  rw [hdl, Nat.sub_self, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum]
  have hsplit := Finset.add_sum_erase (poleIndexSet s n₀)
    (fun k ↦ ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
      (placeDeg pPoly k : ℤ)) hl
  rw [hdl, Nat.cast_one, mul_one] at hsplit
  have hcongr :
      ∑ k ∈ (poleIndexSet s n₀).erase l,
        ((⌈(((i * poleMult nExp n₀ k : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat *
          placeDeg pPoly k : ℕ) : ℤ) =
      ∑ k ∈ (poleIndexSet s n₀).erase l,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.cast_mul, Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)))]; push_cast; rfl
  have hdiff : ∑ k ∈ (poleIndexSet s n₀).erase l,
      ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
        (placeDeg pPoly k : ℤ) =
      (∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
      ⌈(((i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by linarith
  rw [hcongr, hdiff]

variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

private theorem mem_weierstrassSemigroup_ramifiedPlace_iff {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    (a : ℕ) :
    a ∈ (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassSemigroup ↔
      (∃ j : ℕ, a = j * p ^ n) ∨
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℕ,
          a = onePointGen p n s r pPoly qPoly nExp mExp l i + j * p ^ n := by
  let n₀ := nZero s r pPoly qPoly nExp mExp
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rw [Place.mem_weierstrassSemigroup_iff]
  have hnot_gap :
      (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsPoleNumber a ↔
      a ∉ {x : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly)
        (mExp := mExp) l hl).IsGap x} := by
    rw [Set.mem_ofPred_eq, Place.isGap_iff_not_isPoleNumber, not_not]
  rw [hnot_gap, setOf_isGap_ramifiedPlace_eq_neg_one hl hdl, Set.mem_ofPred_eq]
  let S_i : ℕ → ℤ := fun i ↦
    (∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
      ⌈(((i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
  constructor
  · intro hnot
    obtain ⟨i, ⟨hi_lt, hi_dvd⟩, _⟩ :=
      existsUnique_lt_pow_and_dvd_sub_poleMult (K := K) (p := p) (n := n) (L := L) (α := α)
        hl (a : ℤ)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · obtain ⟨q, hq⟩ := hi_dvd
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hq
      have hq_nn : 0 ≤ q := by nlinarith [Int.natCast_pos.mpr hN]
      exact Or.inl ⟨q.toNat, Nat.cast_injective (R := ℤ)
        (by rw [Nat.cast_mul, Int.toNat_of_nonneg hq_nn, mul_comm, ← hq])⟩
    · refine Or.inr ⟨i, Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩, ?_⟩
      obtain ⟨j, hj⟩ := hi_dvd
      have ha_eq : (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * (poleMult nExp n₀ l : ℤ) := by
        dsimp only [n₀] at hj ⊢; linarith
      have hj_lo : ⌈((-(i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j := by
        rw [Int.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hN)]
        exact_mod_cast (by linarith : -(i : ℤ) * (poleMult nExp n₀ l : ℤ) ≤
          j * ((p ^ n : ℕ) : ℤ))
      have hj_ge : S_i i ≤ j := by
        by_contra hlt
        exact hnot ⟨i, Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩, j, hj_lo,
          by dsimp only [S_i] at hlt; linarith, ha_eq⟩
      refine ⟨(j - S_i i).toNat, Nat.cast_injective (R := ℤ) ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, natCast_onePointGen hl hdl i,
        Int.toNat_of_nonneg (sub_nonneg.mpr hj_ge)]
      dsimp only [S_i, n₀] at ha_eq ⊢; linarith
  · rintro (⟨j, rfl⟩ | ⟨i, hi_mem, k, rfl⟩)
    · rintro ⟨i, hi_mem, j', _, _, ha_eq⟩
      rw [Finset.mem_Icc] at hi_mem; rw [Nat.cast_mul] at ha_eq
      have hi_lt : i < p ^ n := by omega
      have hgcd := gcd_poleMult_pow_eq_one (K := K) (p := p) (n := n) (L := L) (α := α) hl
      exact FloorCeil.not_dvd_natCast_mul_of_gcd_eq_one hi_mem.1 hi_lt hgcd
        ⟨(j : ℤ) - j', by linarith⟩
    · rintro ⟨i', hi'_mem, j', _, hj'_hi, ha_eq⟩
      rw [Nat.cast_add, Nat.cast_mul, natCast_onePointGen hl hdl i] at ha_eq
      obtain ⟨rfl, hj_eq⟩ := gap_param_unique (K := K) (p := p) (n := n) (L := L) (α := α) hl
        (by simp : Int.gcd (p : ℤ) (-1) = 1) hi_mem hi'_mem
        (show (S_i i + (k : ℤ)) * ((p ^ n : ℕ) : ℤ) -
            (i : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ l : ℤ) =
          j' * ((p ^ n : ℕ) : ℤ) - (i' : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ l : ℤ) by
          dsimp only [S_i, n₀] at ha_eq ⊢; linarith)
      dsimp only [S_i] at hj_eq; linarith

/-- **Explicit generating set of `H(Q_l)`**: at any rational pole place `Q_l` (`l ∈ I`, `d_l = 1`),
`Q_l.weierstrassSemigroup` is generated as an `AddSubmonoid ℕ` by `p ^ n` together with
`{onePointGen ... l i | i ∈ Finset.Icc 1 (p ^ n - 1)}`. -/
theorem weierstrassSemigroup_ramifiedPlace_eq_closure {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassSemigroup =
      AddSubmonoid.closure
        (insert (p ^ n)
          (onePointGen p n s r pPoly qPoly nExp mExp l ''
            (Finset.Icc 1 (p ^ n - 1) : Set ℕ))) := by
  let S := AddSubmonoid.closure
    (insert (p ^ n)
      (onePointGen p n s r pPoly qPoly nExp mExp l '' (Finset.Icc 1 (p ^ n - 1) : Set ℕ)))
  apply le_antisymm
  · intro a ha
    rw [mem_weierstrassSemigroup_ramifiedPlace_iff hl hdl a] at ha
    have hpn_mem : p ^ n ∈ S := AddSubmonoid.subset_closure (Set.mem_insert _ _)
    rcases ha with ⟨j, rfl⟩ | ⟨i, hi_mem, j, rfl⟩
    · simpa only [smul_eq_mul] using S.nsmul_mem hpn_mem j
    · exact S.add_mem (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ ⟨i, hi_mem, rfl⟩))
        (by simpa only [smul_eq_mul] using S.nsmul_mem hpn_mem j)
  · rw [AddSubmonoid.closure_le]
    rintro a (rfl | ⟨i, hi_mem, rfl⟩)
    · exact (mem_weierstrassSemigroup_ramifiedPlace_iff hl hdl (p ^ n)).mpr
        (Or.inl ⟨1, (one_mul _).symm⟩)
    · exact (mem_weierstrassSemigroup_ramifiedPlace_iff hl hdl _).mpr
        (Or.inr ⟨i, hi_mem, 0, by simp⟩)

/-- Inlined generator-system form of `weierstrassSemigroup_ramifiedPlace_eq_closure`. -/
theorem weierstrassSemigroup_ramifiedPlace_eq_closure_image {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassSemigroup =
      AddSubmonoid.closure
        (insert (p ^ n)
          ((fun i : ℕ ↦
              (((∑ k ∈ poleIndexSet s n₀,
                    ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
                      (placeDeg pPoly k : ℤ)) -
                  ⌈(((i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) *
                ((p ^ n : ℕ) : ℤ) +
                (i : ℤ) * (poleMult nExp n₀ l : ℤ)).toNat) ''
            (Finset.Icc 1 (p ^ n - 1) : Set ℕ))) := by
  intro n₀
  rw [weierstrassSemigroup_ramifiedPlace_eq_closure hl hdl]
  congr 2; refine Set.image_congr fun i _ ↦ ?_
  rw [← natCast_onePointGen hl hdl i, Int.toNat_natCast]

/-- **Multiplicity of `H(Q_l)`**: at any rational pole place `Q_l` (`l ∈ I`, `d_l = 1`),
`Q_l.weierstrassMultiplicity` equals `p ^ n` if `2 ≤ |I|` and `min (p ^ n) n_l` if `|I| = 1`. -/
theorem weierstrassMultiplicity_ramifiedPlace {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassMultiplicity =
      if 2 ≤ (poleIndexSet s n₀).card then p ^ n
      else min (p ^ n) (poleMult nExp n₀ l) := by
  intro n₀
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ n := pow_pos hp.pos n
  have hnum := isNumericalSemigroup_ramifiedPlace (K := K) (p := p) (n := n) (L := L) (α := α) hl
  rw [Place.weierstrassMultiplicity_def]
  have hpn_mem := (mem_weierstrassSemigroup_ramifiedPlace_iff (K := K) (p := p) (n := n) (L := L)
    (α := α) hl hdl (p ^ n)).mpr (Or.inl ⟨1, (one_mul _).symm⟩)
  split_ifs with hcard
  · apply le_antisymm (AddSubmonoid.numericalMultiplicity_le hpn_mem hN)
    have hm_mem := AddSubmonoid.numericalMultiplicity_mem hnum
    have hm_pos := AddSubmonoid.numericalMultiplicity_pos hnum
    rw [mem_weierstrassSemigroup_ramifiedPlace_iff hl hdl] at hm_mem
    rcases hm_mem with ⟨j, hj⟩ | ⟨i, hi_mem, j, hj⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · omega
      · exact hj ▸ Nat.le_mul_of_pos_left _ hj_pos
    · have hcard_er : 0 < ((poleIndexSet s n₀).erase l).card := by
        rw [Finset.card_erase_eq_ite, ite_eq_left hl]; omega
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hcard_er
      have hq_pos : (0 : ℚ) < ((i * poleMult nExp n₀ k₀ : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ) :=
        div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Finset.mem_Icc.mp hi_mem).1
          (poleMult_pos heq (Finset.mem_of_mem_erase hk₀)))) (Nat.cast_pos.mpr hN)
      have hceil_pos : 1 ≤ ⌈(((i * poleMult nExp n₀ k₀ : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat := by
        have := Int.one_le_ceil_iff.mpr hq_pos; omega
      have hterm_pos : 1 ≤ ⌈(((i * poleMult nExp n₀ k₀ : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat *
          placeDeg pPoly k₀ :=
        Nat.mul_pos hceil_pos (placeDeg_pos heq (Finset.mem_of_mem_erase hk₀))
      have hsum_pos : 1 ≤ ∑ k ∈ (poleIndexSet s n₀).erase l,
          ⌈(((i * poleMult nExp n₀ k : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat * placeDeg pPoly k :=
        hterm_pos.trans (Finset.single_le_sum
          (f := fun k ↦ ⌈(((i * poleMult nExp n₀ k : ℕ) : ℚ) / ((p ^ n : ℕ) : ℚ))⌉.toNat *
            placeDeg pPoly k) (fun _ _ ↦ Nat.zero_le _) hk₀)
      rw [hj, onePointGen_def]; dsimp only
      calc p ^ n = 1 * p ^ n := (one_mul _).symm
        _ ≤ _ := le_add_of_le_left (le_add_of_le_left
          (Nat.mul_le_mul_right (p ^ n) (le_add_of_le_left hsum_pos)))
  · have hcard_pos : 0 < (poleIndexSet s n₀).card := Finset.card_pos.mpr (poleIndexSet_nonempty heq)
    have hcard1 : (poleIndexSet s n₀).card = 1 := by omega
    have herase_empty : (poleIndexSet s n₀).erase l = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hl, hcard1]
    have hgen_eq : ∀ i : ℕ, onePointGen p n s r pPoly qPoly nExp mExp l i =
        i * poleMult nExp n₀ l := fun i ↦ by
      rw [onePointGen_def]; dsimp only
      rw [herase_empty, Finset.sum_empty, hdl, Nat.sub_self, mul_zero, add_zero, zero_mul, zero_add]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero]
      have hnl_ge1 : 1 ≤ poleMult nExp n₀ l := poleMult_pos heq hl
      rw [min_eq_left hnl_ge1]
      exact le_antisymm (AddSubmonoid.numericalMultiplicity_le hpn_mem Nat.one_pos)
        (AddSubmonoid.numericalMultiplicity_pos hnum)
    · have hpn_ge2 : 2 ≤ p ^ n := (hp.two_le.trans_eq (pow_one p).symm).trans
        (Nat.pow_le_pow_right hp.pos hn)
      have hnl_mem := (mem_weierstrassSemigroup_ramifiedPlace_iff (K := K) (p := p) (n := n)
        (L := L) (α := α) hl hdl (poleMult nExp n₀ l)).mpr
        (Or.inr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, 0,
          by rw [hgen_eq 1, one_mul, zero_mul, add_zero]⟩)
      apply le_antisymm
      · rcases le_total (p ^ n) (poleMult nExp n₀ l) with hle | hle
        · rw [min_eq_left hle]; exact AddSubmonoid.numericalMultiplicity_le hpn_mem hN
        · rw [min_eq_right hle]
          exact AddSubmonoid.numericalMultiplicity_le hnl_mem (poleMult_pos heq hl)
      · have hm_mem := AddSubmonoid.numericalMultiplicity_mem hnum
        have hm_pos := AddSubmonoid.numericalMultiplicity_pos hnum
        rw [mem_weierstrassSemigroup_ramifiedPlace_iff hl hdl] at hm_mem
        rcases hm_mem with ⟨j, hj⟩ | ⟨i, hi_mem, j, hj⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · omega
          · exact (min_le_left _ _).trans (hj ▸ Nat.le_mul_of_pos_left _ hj_pos)
        · rw [hj, hgen_eq i]
          exact (min_le_right _ _).trans
            (le_add_right (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hi_mem).1))

/-- Specialization of `weierstrassMultiplicity_ramifiedPlace` when `2 ≤ |I|`. -/
theorem weierstrassMultiplicity_ramifiedPlace_of_two_le_card {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    (hcard : 2 ≤ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassMultiplicity = p ^ n := by
  rw [weierstrassMultiplicity_ramifiedPlace hl hdl, ite_eq_left hcard]

/-- Specialization of `weierstrassMultiplicity_ramifiedPlace` when `|I| = 1`. -/
theorem weierstrassMultiplicity_ramifiedPlace_of_card_eq_one {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1)
    (hcard : (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card = 1) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassMultiplicity =
      min (p ^ n) (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l) := by
  rw [weierstrassMultiplicity_ramifiedPlace hl hdl, ite_eq_right (by omega)]

/-- Frobenius number of `H(Q_l)`: at any rational pole place `Q_l` (`l ∈ I`, `d_l = 1`),
`F_{H(Q_l)} = (m - ∑_{k ∈ I} ⌊n_k / p^n⌋ d_k + ⌊n_l / p^n⌋ - 1) p^n - n_l`. -/
theorem weierstrassFrobenius_ramifiedPlace {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassFrobenius =
      ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) -
          (∑ k ∈ poleIndexSet s n₀,
            ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) +
          ⌊((poleMult nExp n₀ l : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1) *
        ((p ^ n : ℕ) : ℤ) -
        (poleMult nExp n₀ l : ℤ) := by
  intro n₀
  let I := poleIndexSet s n₀
  let Ql := ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp) l hl
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ n := pow_pos hp.pos n
  have hdeg1 : Ql.degree = 1 := (degree_ramifiedPlace l hl).trans hdl
  have hnum := isNumericalSemigroup_ramifiedPlace (K := K) (p := p) (n := n) (L := L) (α := α) hl
  set F_val : ℤ :=
    ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) -
        (∑ k ∈ I, ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) +
        ⌊((poleMult nExp n₀ l : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1) *
      ((p ^ n : ℕ) : ℤ) - (poleMult nExp n₀ l : ℤ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hg0 : Ql.weierstrassSemigroup.numericalGenus = 0 := by
      rw [Ql.numericalGenus_weierstrassSemigroup (isFunctionField (p := p) (n := 0)) hdeg1,
        genus_eq, pow_zero, Nat.sub_self, zero_mul, Nat.zero_div]
    rw [Place.weierstrassFrobenius_def, (AddSubmonoid.numericalGenus_eq_zero_iff hnum).mp hg0,
      AddSubmonoid.numericalFrobenius_top]
    dsimp only [F_val]
    simp only [pow_zero, Nat.cast_one, div_one, Int.floor_intCast, mul_one]
    linarith [totalPoleOrder_int_eq (K := K) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
      (nExp := nExp) (mExp := mExp)]
  · have hpn_ge2 : 2 ≤ p ^ n := (hp.two_le.trans_eq (pow_one p).symm).trans
      (Nat.pow_le_pow_right hp.pos hn)
    let S_i : ℕ → ℤ := fun i ↦
      (∑ k ∈ I, ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
        ⌈(((i : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
    have hS_mono : ∀ {i₁ i₂ : ℕ}, i₁ ≤ i₂ → S_i i₁ ≤ S_i i₂ := fun {i₁ i₂} hle ↦ by
      have h1 := Finset.add_sum_erase I
        (fun k ↦ ⌈(((i₁ : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) hl
      have h2 := Finset.add_sum_erase I
        (fun k ↦ ⌈(((i₂ : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) hl
      rw [hdl, Nat.cast_one, mul_one] at h1 h2
      have herase_le :
          ∑ k ∈ I.erase l, ⌈(((i₁ : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
              (placeDeg pPoly k : ℤ) ≤
          ∑ k ∈ I.erase l, ⌈(((i₂ : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
              (placeDeg pPoly k : ℤ) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (Int.ceil_mono (div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_right _ hle) (Nat.cast_nonneg _)))
          (Int.natCast_nonneg _)
      dsimp only [S_i]; linarith
    have hF_expr : F_val =
        (S_i (p ^ n - 1) - 1) * ((p ^ n : ℕ) : ℤ) +
          ((p ^ n - 1 : ℕ) : ℤ) * (poleMult nExp n₀ l : ℤ) := by
      have hpn_sub : ((p ^ n - 1 : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) - 1 := by omega
      have hceil_k : ∀ k : ℕ,
          ⌈((((p ^ n - 1 : ℕ) : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
            (poleMult nExp n₀ k : ℤ) - ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ :=
        fun k ↦ by rw [hpn_sub, FloorCeil.ceil_natCast_sub_one_mul_div hN]
      have hsum_c :
          ∑ k ∈ I, ⌈((((p ^ n - 1 : ℕ) : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌉ * (placeDeg pPoly k : ℤ) =
          (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) -
            ∑ k ∈ I, ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ) := by
        rw [totalPoleOrder_int_eq, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hceil_k k]; ring
      dsimp only [S_i, F_val]
      rw [hsum_c, hceil_k l, hpn_sub]; ring
    by_cases hg0 : genus K (FunctionField K L s r α pPoly qPoly nExp mExp) = 0
    · have hnum_g0 : Ql.weierstrassSemigroup.numericalGenus = 0 := by
        rw [Ql.numericalGenus_weierstrassSemigroup (isFunctionField (p := p) (n := n)) hdeg1, hg0]
      rw [Place.weierstrassFrobenius_def, (AddSubmonoid.numericalGenus_eq_zero_iff hnum).mp hnum_g0,
        AddSubmonoid.numericalFrobenius_top]
      have h2g := two_mul_genus_eq (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      rw [hg0, Nat.cast_zero, mul_zero] at h2g
      have hpn_ne : ((p : ℤ) ^ n - 1) ≠ 0 := by
        have : (2 : ℤ) ≤ (p : ℤ) ^ n := by exact_mod_cast hpn_ge2
        omega
      have hsum_eq2 : (∑ i ∈ I, (poleMult nExp n₀ i : ℤ) * (placeDeg pPoly i : ℤ)) +
          (∑ i ∈ I, (placeDeg pPoly i : ℤ)) = 2 := by
        linarith [(mul_eq_zero.mp h2g.symm).resolve_left hpn_ne]
      have h1 := Finset.add_sum_erase I
        (fun i ↦ (poleMult nExp n₀ i : ℤ) * (placeDeg pPoly i : ℤ)) hl
      have h2 := Finset.add_sum_erase I (fun i ↦ (placeDeg pPoly i : ℤ)) hl
      rw [hdl, Nat.cast_one, mul_one] at h1
      rw [hdl, Nat.cast_one] at h2
      have herase_empty : I.erase l = ∅ := by
        by_contra hne
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hk_pos : (0 : ℤ) < (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ) +
            (placeDeg pPoly k : ℤ) := by
          have := poleMult_pos heq (Finset.mem_of_mem_erase hk)
          have := placeDeg_pos heq (Finset.mem_of_mem_erase hk)
          positivity
        have hle := Finset.single_le_sum
          (f := fun i ↦ (poleMult nExp n₀ i : ℤ) * (placeDeg pPoly i : ℤ) + (placeDeg pPoly i : ℤ))
          (fun _ _ ↦ by positivity) hk
        rw [Finset.sum_add_distrib] at hle
        have hnl_ge1 : (1 : ℤ) ≤ (poleMult nExp n₀ l : ℤ) := by exact_mod_cast poleMult_pos heq hl
        linarith
      rw [herase_empty, Finset.sum_empty, add_zero] at h1 h2
      have hnl_eq1 : poleMult nExp n₀ l = 1 := by omega
      have hfl0 : ⌊((1 : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ = 0 := by
        simpa using FloorCeil.floor_natCast_div_eq_zero (i := 1) (by omega : 1 < p ^ n)
      have hm_eq1 : (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) = 1 := by
        rw [totalPoleOrder_int_eq, ← h1, hnl_eq1, Nat.cast_one]
      have hsum_fl0 : ∑ k ∈ I,
          ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ) = 0 := by
        rw [← Finset.add_sum_erase I _ hl, herase_empty, Finset.sum_empty, add_zero, hnl_eq1,
          Nat.cast_one, hfl0, zero_mul]
      dsimp only [F_val]; rw [hm_eq1, hsum_fl0, hnl_eq1, Nat.cast_one, hfl0]; ring
    · obtain ⟨g₀, hg₀_mem⟩ := Ql.weierstrassGaps_nonempty_of_one_le_genus
        (isFunctionField (p := p) (n := n)) hdeg1 (Nat.pos_of_ne_zero hg0)
      have hg₀_gap : g₀ ∈ {a : ℕ | Ql.IsGap a} := by
        rw [← coe_weierstrassGaps_ramifiedPlace_eq_setOf_isGap hl]; exact hg₀_mem
      rw [setOf_isGap_ramifiedPlace_eq_neg_one hl hdl, Set.mem_ofPred_eq] at hg₀_gap
      obtain ⟨i₀, hi₀_mem, j₀, hj₀_lo, hj₀_hi, _⟩ := hg₀_gap
      have hlo_last :
          ⌈((-(p ^ n - 1 : ℕ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤
            S_i (p ^ n - 1) - 1 := by
        have hle1 :
            ⌈((-(p ^ n - 1 : ℕ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤
              ⌈((-(i₀ : ℤ) * (poleMult nExp n₀ l : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by
          refine Int.ceil_mono (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
          have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hi₀_mem).2)
            (Int.natCast_nonneg (poleMult nExp n₀ l))
          exact_mod_cast (by linarith :
            -((p ^ n - 1 : ℕ) : ℤ) * (poleMult nExp n₀ l : ℤ) ≤
              -(i₀ : ℤ) * (poleMult nExp n₀ l : ℤ))
        have hle2 := hS_mono (Finset.mem_Icc.mp hi₀_mem).2
        dsimp only [S_i] at hle2; linarith
      have hF_nn : 0 ≤ F_val := by
        rw [hF_expr]
        have hceil := FloorCeil.le_natCast_mul_ceil_intCast_div hN
          (-((p ^ n - 1 : ℕ) : ℤ) * (poleMult nExp n₀ l : ℤ))
        have hmul := mul_le_mul_of_nonneg_left hlo_last (Int.natCast_nonneg (p ^ n))
        linarith
      rw [Place.weierstrassFrobenius_def, ← Int.toNat_of_nonneg hF_nn,
        AddSubmonoid.numericalFrobenius_eq_natCast_iff]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [Place.mem_weierstrassSemigroup_iff, ← Ql.isGap_iff_not_isPoleNumber]
        change F_val.toNat ∈ {a : ℕ | Ql.IsGap a}
        rw [setOf_isGap_ramifiedPlace_eq_neg_one hl hdl, Set.mem_ofPred_eq]
        exact ⟨p ^ n - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, S_i (p ^ n - 1) - 1,
          hlo_last, le_rfl, by rw [Int.toNat_of_nonneg hF_nn, hF_expr]⟩
      · by_contra hnot_mem
        rw [Place.mem_weierstrassSemigroup_iff, ← Ql.isGap_iff_not_isPoleNumber] at hnot_mem
        have hk_gap : k ∈ {a : ℕ | Ql.IsGap a} := hnot_mem
        rw [setOf_isGap_ramifiedPlace_eq_neg_one hl hdl, Set.mem_ofPred_eq] at hk_gap
        obtain ⟨i, hi_mem, j, _, hj_hi, hk_eq⟩ := hk_gap
        have hi_le : i ≤ p ^ n - 1 := (Finset.mem_Icc.mp hi_mem).2
        have hS_le := hS_mono hi_le
        have hj_le : j ≤ S_i (p ^ n - 1) - 1 := by dsimp only [S_i] at hS_le; linarith
        have hm1 := mul_le_mul_of_nonneg_right hj_le (Int.natCast_nonneg (p ^ n))
        have hm2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_le)
          (Int.natCast_nonneg (poleMult nExp n₀ l))
        have hgt : F_val < (k : ℤ) := by omega
        linarith [hk_eq, hF_expr]

/-- **Symmetry criterion for `H(Q_l)`**: at any rational pole place `Q_l` (`l ∈ I`, `d_l = 1`),
`Q_l` is Weierstrass-symmetric (`F_{H(Q_l)} = 2g - 1`) if and only if
`n_k ≡ -1 [ZMOD p ^ n]` for every `k ∈ I \ {l}`. -/
theorem isSymmetricWeierstrass_ramifiedPlace_iff {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hdl : placeDeg pPoly l = 1) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsSymmetricWeierstrass ↔
      ∀ k ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).erase l,
        (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) ≡
          -1 [ZMOD ((p ^ n : ℕ) : ℤ)] := by
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let I := poleIndexSet s n₀
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rw [Place.isSymmetricWeierstrass_iff, weierstrassFrobenius_ramifiedPlace hl hdl,
    two_mul_genus_eq]
  let deficit : ℕ → ℤ := fun k ↦
    ((p ^ n : ℕ) : ℤ) * ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ +
      ((p ^ n : ℕ) : ℤ) - 1 - (poleMult nExp n₀ k : ℤ)
  have hdiff :
      (((p : ℤ) ^ n - 1) *
          ((∑ i ∈ I, (poleMult nExp n₀ i : ℤ) * (placeDeg pPoly i : ℤ)) +
            (∑ i ∈ I, (placeDeg pPoly i : ℤ)) - 2) - 1) -
        (((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) -
            (∑ k ∈ I, ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k : ℤ)) +
            ⌊((poleMult nExp n₀ l : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1) *
          ((p ^ n : ℕ) : ℤ) - (poleMult nExp n₀ l : ℤ)) =
        ∑ k ∈ I.erase l, deficit k * (placeDeg pPoly k : ℤ) := by
    have h1 := Finset.add_sum_erase I
      (fun k ↦ (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ)) hl
    have h2 := Finset.add_sum_erase I (fun k ↦ (placeDeg pPoly k : ℤ)) hl
    have h3 := Finset.add_sum_erase I
      (fun k ↦ ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) hl
    rw [hdl, Nat.cast_one, mul_one] at h1 h3
    rw [hdl, Nat.cast_one] at h2
    have hsum_def :
        ∑ k ∈ I.erase l, deficit k * (placeDeg pPoly k : ℤ) =
        ((p ^ n : ℕ) : ℤ) * (∑ k ∈ I.erase l,
            ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) +
          (((p ^ n : ℕ) : ℤ) - 1) * (∑ k ∈ I.erase l, (placeDeg pPoly k : ℤ)) -
          (∑ k ∈ I.erase l, (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [deficit]; ring
    have hm_eq := totalPoleOrder_int_eq (K := K) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
      (nExp := nExp) (mExp := mExp)
    have hcast_pn : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ n := Nat.cast_pow p n
    rw [hm_eq, hsum_def, hcast_pn]
    have h1' : (poleMult nExp n₀ l : ℤ) +
        ∑ k ∈ I.erase l, (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ) =
        ∑ k ∈ I, (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ) := h1
    have h3' : ⌊((poleMult nExp n₀ l : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ +
        ∑ k ∈ I.erase l, ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
          (placeDeg pPoly k : ℤ) =
        ∑ k ∈ I, ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ) :=
      h3
    rw [← h1', ← h2, ← h3']
    ring
  rw [show (((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) -
        (∑ k ∈ I, ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) +
        ⌊((poleMult nExp n₀ l : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1) *
      ((p ^ n : ℕ) : ℤ) - (poleMult nExp n₀ l : ℤ) =
      ((p : ℤ) ^ n - 1) *
        ((∑ i ∈ I, (poleMult nExp n₀ i : ℤ) * (placeDeg pPoly i : ℤ)) +
          (∑ i ∈ I, (placeDeg pPoly i : ℤ)) - 2) - 1) ↔
      ∑ k ∈ I.erase l, deficit k * (placeDeg pPoly k : ℤ) = 0 from
      ⟨fun h ↦ by linarith [hdiff], fun h ↦ by linarith [hdiff]⟩,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
      (FloorCeil.natCast_mul_floor_intCast_div_add_sub_one_sub_nonneg hN _) (Int.natCast_nonneg _)]
  refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  have hdk_pos : (0 : ℤ) < (placeDeg pPoly k : ℤ) :=
    Int.natCast_pos.mpr (placeDeg_pos heq (Finset.mem_of_mem_erase hk))
  rw [mul_eq_zero, or_iff_left hdk_pos.ne']
  change ((p ^ n : ℕ) : ℤ) * ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ +
      ((p ^ n : ℕ) : ℤ) - 1 - (poleMult nExp n₀ k : ℤ) = 0 ↔ _
  rw [FloorCeil.natCast_mul_floor_intCast_div_add_sub_one_sub_eq_zero_iff hN, Int.modEq_iff_dvd]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨-q, by dsimp only [n₀] at hq; linarith⟩,
    fun ⟨q, hq⟩ ↦ ⟨-q, by dsimp only [n₀] at hq ⊢; linarith⟩⟩

end GeneratorsMultiplicityFrobeniusSymmetry

end Papers.arxiv_2605_29311

end
