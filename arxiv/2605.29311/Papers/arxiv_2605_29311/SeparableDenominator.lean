module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang, Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.MultipointCorollaries
public import Papers.arxiv_2605_29311.OnePointWeierstrass

import Papers.arxiv_2605_29311.FloorCeil

/-!
# Linearized Function Fields with Separable Denominator (Section 5)

This module formalizes the general results of Section 5 of `arXiv:2605.29311`, specializing
Sections 3 and 4 to linearized function fields whose denominator $g(x) = \prod_{i=1}^s p_i(x)$
is separable (`nExp i = 1` for all `1 ≤ i ≤ s`).

## Main declarations

- `Papers.«arxiv-2605.29311».finIccPoleEmb`,
  `Papers.«arxiv-2605.29311».finZeroIccPoleEmb`:
  canonical index embeddings for $(Q_1, \dots, Q_t)$ and $(Q_\infty, Q_1, \dots, Q_t)$.
- **Case $n_0 \le 0$ (`\label{form1}`)**:
  `setOf_isGap_ramifiedPlace_separable_nonpos`,
  `coe_weierstrassGaps_ramifiedPlace_separable_nonpos`,
  `weierstrassSemigroup_ramifiedPlace_separable_nonpos`,
  `weierstrassMultiplicity_ramifiedPlace_separable_nonpos`,
  `weierstrassFrobenius_ramifiedPlace_separable_nonpos`,
  `multipointGamma_separable_nonpos`.
- **Case $n_0 > 0$, infinite place $Q_\infty$ (`\label{form2}` and Corollary 5.4)**:
  `setOf_isGap_infty_separable_pos`, `coe_weierstrassGaps_infty_separable_pos`,
  `weierstrassSemigroup_infty_separable_pos`, `weierstrassMultiplicity_infty_separable_pos`,
  `weierstrassMultiplicity_infty_separable_pos_of_pos`,
  `weierstrassFrobenius_infty_separable_pos`, `multipointGamma_infty_separable_pos`,
  `nZero_pos_of_s_eq_zero`, `weierstrassSemigroup_infty_of_s_eq_zero`,
  `isSymmetricWeierstrass_infty_of_s_eq_zero`.
- **Case $n_0 > 0$, finite places $Q_l$ (`\label{form3}`)**:
  `setOf_isGap_ramifiedPlace_separable_pos`,
  `coe_weierstrassGaps_ramifiedPlace_separable_pos`,
  `weierstrassSemigroup_ramifiedPlace_separable_pos`,
  `weierstrassMultiplicity_ramifiedPlace_separable_pos`,
  `weierstrassFrobenius_ramifiedPlace_separable_pos`,
  `multipointGamma_ramifiedPlace_separable_pos`.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- Proposition 5.1 (`\label{form1}`, `main_4_.tex:788–802`): `*_separable_nonpos`.
- Proposition 5.3 (`\label{form2}`, `main_4_.tex:837–851`): `*_infty_separable_pos`.
- Corollary 5.4 (`main_4_.tex:873–875`): `weierstrassSemigroup_infty_of_s_eq_zero`,
  `isSymmetricWeierstrass_infty_of_s_eq_zero`.
- Proposition 5.5 (`\label{form3}`, `main_4_.tex:882–896`): `*_ramifiedPlace_separable_pos`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial _root_.TauCeti.AlgebraicGeometry _root_.FunctionField.Weierstrass

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

/-! ### 1. Index Embeddings and Separable-Denominator Helpers -/

section Helpers

/-- Canonical embedding `Fin t ↪ poleIndexSet s n₀` sending `k ↦ k + 1` for `t ≤ s`. -/
def finIccPoleEmb {t : ℕ} (ht : t ≤ s) :
    Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) where
  toFun k := ⟨k.1 + 1, mem_poleIndexSet_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  inj' k₁ k₂ h := by
    have hval : k₁.1 + 1 = k₂.1 + 1 := congrArg Subtype.val h
    exact Fin.ext (by omega)

/-- Evaluating `finIccPoleEmb ht` at `k` gives `k.1 + 1`. -/
@[simp]
theorem finIccPoleEmb_apply_val {t : ℕ} (ht : t ≤ s) (k : Fin t) :
    (finIccPoleEmb (r := r) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      ht k).1 = k.1 + 1 := rfl

/-- Canonical embedding `Fin (t + 1) ↪ poleIndexSet s n₀` sending `0 ↦ 0` (`Q_∞`) and
`k ↦ k` (`Q_k`) for `1 ≤ k ≤ t`, assuming `t ≤ s` and `0 < n₀`. -/
def finZeroIccPoleEmb {t : ℕ} (ht : t ≤ s) (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) :
    Fin (t + 1) ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) where
  toFun k := ⟨k.1, by
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · rw [hk0]; exact zero_mem_poleIndexSet_iff.mpr hn0
    · exact mem_poleIndexSet_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  inj' k₁ k₂ h := Fin.ext (congrArg Subtype.val h)

/-- Evaluating `finZeroIccPoleEmb ht hn0` at `k` gives `k.1`. -/
@[simp]
theorem finZeroIccPoleEmb_apply_val {t : ℕ} (ht : t ≤ s)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) (k : Fin (t + 1)) :
    (finZeroIccPoleEmb (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      ht hn0 k).1 = k.1 := rfl

private lemma coe_weierstrassGaps_ramifiedPlace_eq_setOf {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    ((ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).weierstrassGaps : Set ℕ) =
      {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        l hl).IsGap a} :=
  Set.ext fun a ↦ (ramifiedPlace (p := p) (n := n) l hl).mem_weierstrassGaps_iff_isGap
    (isFunctionField (p := p) (n := n)) (isIntegrallyClosedIn (p := p) (n := n)) a

private lemma poleIndexSet_eq_Icc_of_nonpos {n₀ : ℤ} (hn0 : n₀ ≤ 0) :
    poleIndexSet s n₀ = Finset.Icc 1 s := by
  rw [poleIndexSet_def, ite_eq_left hn0]

private lemma poleIndexSet_eq_insert_of_pos {n₀ : ℤ} (hn0 : 0 < n₀) :
    poleIndexSet s n₀ = insert 0 (Finset.Icc 1 s) := by
  rw [poleIndexSet_def, ite_eq_right (not_le.mpr hn0)]
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma zero_notMem_Icc_one (s : ℕ) : (0 : ℕ) ∉ Finset.Icc 1 s := by
  simp

private lemma poleMult_eq_one_of_mem_Icc (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1) {n₀ : ℤ}
    {i : ℕ} (hi : i ∈ Finset.Icc 1 s) : poleMult nExp n₀ i = 1 := by
  rw [poleMult_of_ne_zero _ _ (by have := (Finset.mem_Icc.mp hi).1; omega), hsep i hi]

private lemma sum_Icc_split_placeDeg {t : ℕ} (ht : t ≤ s)
    (hd : ∀ i ∈ Finset.Icc 1 t, placeDeg pPoly i = 1) :
    ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k =
      t + ∑ k ∈ Finset.Icc (t + 1) s, placeDeg pPoly k := by
  have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) s) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2; omega
  have hunion : Finset.Icc 1 t ∪ Finset.Icc (t + 1) s = Finset.Icc 1 s := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_congr rfl hd, Finset.sum_const, Nat.card_Icc]
  simp

private lemma sum_Icc_split_placeDeg_int {t : ℕ} (ht : t ≤ s)
    (hd : ∀ i ∈ Finset.Icc 1 t, placeDeg pPoly i = 1) :
    ∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ) =
      (t : ℤ) + ∑ k ∈ Finset.Icc (t + 1) s, (placeDeg pPoly k : ℤ) := by
  have h := sum_Icc_split_placeDeg (pPoly := pPoly) ht hd
  exact_mod_cast h

omit [Fact p.Prime] [CharP K p] in
include heq in
private lemma le_sum_Icc_placeDeg : s ≤ ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k := by
  have h1 : ∀ k ∈ Finset.Icc 1 s, 1 ≤ placeDeg pPoly k := fun k hk ↦
    placeDeg_pos heq (mem_poleIndexSet_of_mem_Icc hk)
  calc s = ∑ _k ∈ Finset.Icc 1 s, 1 := by simp
    _ ≤ ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k := Finset.sum_le_sum h1

private lemma totalPoleOrder_separable_nonpos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : nZero s r pPoly qPoly nExp mExp ≤ 0) :
    totalPoleOrder s r pPoly qPoly nExp mExp = ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k := by
  rw [totalPoleOrder_def, poleIndexSet_eq_Icc_of_nonpos hn0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [poleMult_eq_one_of_mem_Icc hsep hk, one_mul]

private lemma totalPoleOrder_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) :
    (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) =
      (∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) + nZero s r pPoly qPoly nExp mExp := by
  rw [totalPoleOrder_def, poleIndexSet_eq_insert_of_pos hn0,
    Finset.sum_insert (zero_notMem_Icc_one s), poleMult_zero, placeDeg_zero, mul_one]
  have hsum : ∑ k ∈ Finset.Icc 1 s,
      poleMult nExp (nZero s r pPoly qPoly nExp mExp) k * placeDeg pPoly k =
      ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [poleMult_eq_one_of_mem_Icc hsep hk, one_mul]
  rw [hsum, Nat.cast_add, Int.toNat_of_nonneg hn0.le, Nat.cast_sum, add_comm]

private lemma ceil_i_mul_one_div {i : ℕ} (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) :
    ⌈(((i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 1 := by
  have hi_b := Finset.mem_Icc.mp hi
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  simpa using FloorCeil.ceil_natCast_div_eq_one hi_b.1 (by omega : i ≤ p ^ n)

private lemma ceil_neg_i_mul_one_div {i : ℕ} (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) :
    ⌈((-(i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 := by
  have hi_b := Finset.mem_Icc.mp hi
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  simpa using FloorCeil.ceil_neg_natCast_div_eq_zero (by omega : i < p ^ n)

private lemma floor_one_div_pow_eq_zero (hn : 0 < n) :
    ⌊((1 : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hN2 : 2 ≤ p ^ n :=
    (hp2.trans_eq (pow_one p).symm).trans (Nat.pow_le_pow_right (by omega) hn)
  simpa using FloorCeil.floor_natCast_div_eq_zero (N := p ^ n) (i := 1) (by omega)

omit [CharP K p] in
private lemma sum_Icc_ceil_mul_placeDeg_separable
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1) {n₀ : ℤ} {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) :
    ∑ k ∈ Finset.Icc 1 s,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ) =
      ∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ) :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one,
      ceil_i_mul_one_div (p := p) (n := n) hi, one_mul]

omit [Fact p.Prime] in
private lemma multipointGamma_set_ext {t : ℕ} {P Q : (Fin t → ℕ) → ℕ → Prop}
    (h : ∀ a i, i ∈ Finset.Icc 1 (p ^ n - 1) → (P a i ↔ Q a i)) :
    {a : Fin t → ℕ | (∀ r₀ : Fin t, 0 < a r₀) ∧ ∃ i ∈ Finset.Icc 1 (p ^ n - 1), P a i} =
      {a : Fin t → ℕ | (∀ r₀ : Fin t, 0 < a r₀) ∧ ∃ i ∈ Finset.Icc 1 (p ^ n - 1), Q a i} := by
  ext a
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right (h a i)

end Helpers

/-! ### 2. Case `n₀ ≤ 0` (`\label{form1}`) -/

section CaseNonpos

/-- For a separable denominator with `n₀ ≤ 0`, `2 ≤ s`, `1 ≤ l ≤ s`, and `d_l = 1`,
`G(Q_l) = {j * p^n + i | 1 ≤ i ≤ p^n - 1, 0 ≤ j ≤ ∑_{k=1}^s d_k - 2}`. -/
theorem setOf_isGap_ramifiedPlace_separable_nonpos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : nZero s r pPoly qPoly nExp mExp ≤ 0) (hs : 2 ≤ s)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).IsGap a} =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℕ,
        j ≤ (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 2 ∧ a = j * p ^ n + i} := by
  have hD2 : 2 ≤ ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k :=
    hs.trans (le_sum_Icc_placeDeg (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
  have hlI : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) := mem_poleIndexSet_of_mem_Icc hl
  rw [setOf_isGap_ramifiedPlace_eq_neg_one (p := p) (n := n) hlI hdl]
  ext a
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have hnl : poleMult nExp (nZero s r pPoly qPoly nExp mExp) l = 1 :=
    poleMult_eq_one_of_mem_Icc hsep hl
  have hlo0 : ⌈((-(i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 :=
    ceil_neg_i_mul_one_div (p := p) (n := n) hi
  have hcl1 : ⌈(((i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 1 :=
    ceil_i_mul_one_div (p := p) (n := n) hi
  have hsum :
      ∑ k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        ⌈(((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ * (placeDeg pPoly k : ℤ) =
        ∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ) := by
    rw [poleIndexSet_eq_Icc_of_nonpos hn0]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, hcl1, one_mul]
  rw [hsum, hnl, Nat.cast_one, hlo0, hcl1, mul_one]
  constructor
  · rintro ⟨jZ, hj0, hjhi, ha⟩
    refine ⟨jZ.toNat, ?_, ?_⟩
    · have hjhi' : jZ ≤ ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k : ℕ) : ℤ) - 2 := by
        push_cast at hjhi ⊢; linarith
      omega
    · have : (a : ℤ) = ((jZ.toNat * p ^ n + i : ℕ) : ℤ) := by
        rw [ha, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hj0]
      exact_mod_cast this
  · rintro ⟨j, hjhi, ha⟩
    refine ⟨(j : ℤ), Int.natCast_nonneg j, ?_, ?_⟩
    · have : (j : ℤ) ≤ ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k : ℕ) : ℤ) - 2 := by omega
      push_cast at this ⊢; linarith
    · rw [ha]; push_cast; ring

/-- `Finset`-coercion form of `setOf_isGap_ramifiedPlace_separable_nonpos`. -/
theorem coe_weierstrassGaps_ramifiedPlace_separable_nonpos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : nZero s r pPoly qPoly nExp mExp ≤ 0) (hs : 2 ≤ s)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    ((ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassGaps : Set ℕ) =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℕ,
        j ≤ (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 2 ∧ a = j * p ^ n + i} :=
  (coe_weierstrassGaps_ramifiedPlace_eq_setOf (p := p) (n := n)
    (mem_poleIndexSet_of_mem_Icc hl)).trans
    (setOf_isGap_ramifiedPlace_separable_nonpos hsep hn0 hs hl hdl)

/-- For a separable denominator with `n₀ ≤ 0`, `2 ≤ s`, `1 ≤ l ≤ s`, and `d_l = 1`,
`H(Q_l) = {a ∈ ℕ | (∑_{k=1}^s d_k - 1) * p^n ≤ a} ∪ {k * p^n | k ∈ ℕ}`. -/
theorem weierstrassSemigroup_ramifiedPlace_separable_nonpos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : nZero s r pPoly qPoly nExp mExp ≤ 0) (hs : 2 ≤ s)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    ((ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassSemigroup : Set ℕ) =
      {a : ℕ | ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 1) * p ^ n ≤ a} ∪
        {a : ℕ | ∃ k : ℕ, a = k * p ^ n} := by
  have hD2 : 2 ≤ ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k :=
    hs.trans (le_sum_Icc_placeDeg (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlI : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) := mem_poleIndexSet_of_mem_Icc hl
  let Ql := ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp) l hlI
  have hgap : {a : ℕ | Ql.IsGap a} =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℕ,
        j ≤ (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 2 ∧ a = j * p ^ n + i} :=
    setOf_isGap_ramifiedPlace_separable_nonpos hsep hn0 hs hl hdl
  ext a
  change a ∈ Ql.weierstrassSemigroup ↔ _
  rw [Place.mem_weierstrassSemigroup_iff, ← not_not (a := Ql.IsPoleNumber a),
    ← Place.isGap_iff_not_isPoleNumber,
    show Ql.IsGap a ↔ ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℕ,
        j ≤ (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 2 ∧ a = j * p ^ n + i from
      Set.ext_iff.mp hgap a]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hnot
    by_cases hmod : a % p ^ n = 0
    · exact Or.inr ⟨a / p ^ n, by
        have := Nat.div_add_mod a (p ^ n); rw [hmod, mul_comm] at this; omega⟩
    · left
      have hrem_pos : 1 ≤ a % p ^ n := Nat.pos_of_ne_zero hmod
      have hrem_lt : a % p ^ n < p ^ n := Nat.mod_lt a hN
      have hrem_mem : a % p ^ n ∈ Finset.Icc 1 (p ^ n - 1) :=
        Finset.mem_Icc.mpr ⟨hrem_pos, by omega⟩
      have hdiv_eq : a = (a / p ^ n) * p ^ n + a % p ^ n := by
        have := Nat.div_add_mod a (p ^ n); rw [mul_comm] at this; exact this.symm
      have hj_gt : (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 2 < a / p ^ n := by
        by_contra hle
        exact hnot ⟨a % p ^ n, hrem_mem, a / p ^ n, Nat.not_lt.mp hle, hdiv_eq⟩
      have hj_ge : (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 1 ≤ a / p ^ n := by omega
      calc ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 1) * p ^ n
          ≤ (a / p ^ n) * p ^ n := Nat.mul_le_mul_right _ hj_ge
        _ ≤ (a / p ^ n) * p ^ n + a % p ^ n := Nat.le_add_right _ _
        _ = a := hdiv_eq.symm
  · rintro (hge | ⟨k, rfl⟩) ⟨i, hi, j, hj, ha⟩
    · have hi_b := Finset.mem_Icc.mp hi
      have hlt : j * p ^ n + i < ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 1) * p ^ n := by
        have hstep : j + 1 ≤ (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 1 := by omega
        calc j * p ^ n + i < j * p ^ n + p ^ n := by omega
          _ = (j + 1) * p ^ n := by ring
          _ ≤ ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) - 1) * p ^ n :=
            Nat.mul_le_mul_right _ hstep
      omega
    · have hi_b := Finset.mem_Icc.mp hi
      have hmod := congrArg (· % p ^ n) ha
      rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : i < p ^ n)]
        at hmod
      omega

/-- **Multiplicity of `H(Q_l)` for `n₀ ≤ 0`**: for `2 ≤ s`, `1 ≤ l ≤ s`, and `d_l = 1`,
`m_{H(Q_l)} = p^n`. -/
theorem weierstrassMultiplicity_ramifiedPlace_separable_nonpos
    (hn0 : nZero s r pPoly qPoly nExp mExp ≤ 0) (hs : 2 ≤ s)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassMultiplicity = p ^ n := by
  refine weierstrassMultiplicity_ramifiedPlace_of_two_le_card (p := p) (n := n)
    (mem_poleIndexSet_of_mem_Icc hl) hdl ?_
  rw [poleIndexSet_eq_Icc_of_nonpos hn0, Nat.card_Icc]; omega

/-- **Frobenius number of `H(Q_l)` for a separable denominator with `n₀ ≤ 0`**: for `1 ≤ l ≤ s`
and `d_l = 1`, `F_{H(Q_l)} = (∑_{k=1}^s d_k - 1) * p^n - 1`. -/
theorem weierstrassFrobenius_ramifiedPlace_separable_nonpos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : nZero s r pPoly qPoly nExp mExp ≤ 0)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassFrobenius =
      ((∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) - 1) * ((p ^ n : ℕ) : ℤ) - 1 := by
  have hn : 0 < n := heq.n_pos
  rw [weierstrassFrobenius_ramifiedPlace (p := p) (n := n) (mem_poleIndexSet_of_mem_Icc hl) hdl]
  rw [totalPoleOrder_separable_nonpos hsep hn0, poleIndexSet_eq_Icc_of_nonpos hn0,
    poleMult_eq_one_of_mem_Icc hsep hl, Nat.cast_one, floor_one_div_pow_eq_zero (p := p) hn]
  have hsum0 : ∑ k ∈ Finset.Icc 1 s,
      ⌊((poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
        (placeDeg pPoly k : ℤ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, floor_one_div_pow_eq_zero (p := p) hn,
        zero_mul]
  rw [hsum0, sub_zero, add_zero, Nat.cast_sum]

/-- **Multipoint `Γ(Q_1, …, Q_t)` for a separable denominator with `n₀ ≤ 0`**: for `2 ≤ t ≤ s`
and `d_i = 1` (`1 ≤ i ≤ t`),
`Γ(Q_1, …, Q_t) = {(j_1 p^n + i, …, j_t p^n + i) ∈ ℕ^t | 1 ≤ i ≤ p^n - 1, j_k ≥ 0,
∑_{k=1}^t j_k = ∑_{k=t+1}^s d_k}`. -/
theorem multipointGamma_separable_nonpos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : nZero s r pPoly qPoly nExp mExp ≤ 0)
    {t : ℕ} (ht2 : 2 ≤ t) (hts : t ≤ s)
    (hd : ∀ i ∈ Finset.Icc 1 t, placeDeg pPoly i = 1) :
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α)
          (finIccPoleEmb (r := r) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
            (mExp := mExp) hts)) =
      {a | (∀ r₀ : Fin t, 0 < a r₀) ∧
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin t → ℕ,
          (∑ r₀ : Fin t, j r₀ = ∑ k ∈ Finset.Icc (t + 1) s, placeDeg pPoly k) ∧
          ∀ r₀ : Fin t, a r₀ = j r₀ * p ^ n + i} := by
  have hd' : ∀ r₀ : Fin t, placeDeg pPoly
      (finIccPoleEmb (r := r) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
        (mExp := mExp) hts r₀).1 = 1 :=
    fun r₀ ↦ hd (r₀.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [multipointGamma_eq_neg_one (p := p) (n := n) ht2 _ hd']
  refine multipointGamma_set_ext (p := p) (n := n) fun a i hi ↦ ?_
  have hlo0 := ceil_neg_i_mul_one_div (p := p) (n := n) hi
  have hcl1 := ceil_i_mul_one_div (p := p) (n := n) hi
  have hnm : ∀ r₀ : Fin t, poleMult nExp (nZero s r pPoly qPoly nExp mExp) (r₀.1 + 1) = 1 :=
    fun r₀ ↦ poleMult_eq_one_of_mem_Icc hsep (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsum_I :
      (∑ k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        ⌈(((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ * (placeDeg pPoly k : ℤ)) -
      (∑ r₀ : Fin t,
        ⌈(((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (r₀.1 + 1) : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉) =
      ∑ k ∈ Finset.Icc (t + 1) s, (placeDeg pPoly k : ℤ) := by
    rw [poleIndexSet_eq_Icc_of_nonpos hn0, sum_Icc_ceil_mul_placeDeg_separable (p := p) (n := n)
      hsep hi]
    have h2 : ∑ r₀ : Fin t,
        ⌈(((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (r₀.1 + 1) : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ = (t : ℤ) := by
      rw [Finset.sum_congr rfl fun r₀ _ ↦ by rw [hnm r₀, Nat.cast_one, hcl1]]
      simp
    rw [h2, sum_Icc_split_placeDeg_int hts hd]; ring
  simp only [finIccPoleEmb_apply_val]
  rw [hsum_I]
  constructor
  · rintro ⟨jZ, hjlo, hjsum, ha⟩
    have hjnn : ∀ r₀ : Fin t, 0 ≤ jZ r₀ := fun r₀ ↦ by
      have := hjlo r₀; rw [hnm r₀, Nat.cast_one, hlo0] at this; exact this
    refine ⟨fun r₀ ↦ (jZ r₀).toNat, ?_, fun r₀ ↦ ?_⟩
    · have hcast : ((∑ r₀ : Fin t, (jZ r₀).toNat : ℕ) : ℤ) =
          ((∑ k ∈ Finset.Icc (t + 1) s, placeDeg pPoly k : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Finset.sum_congr rfl fun r₀ _ ↦ Int.toNat_of_nonneg (hjnn r₀), hjsum,
          Nat.cast_sum]
      exact_mod_cast hcast
    · have hcast : (a r₀ : ℤ) = (((jZ r₀).toNat * p ^ n + i : ℕ) : ℤ) := by
        rw [ha r₀, hnm r₀, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul,
          Int.toNat_of_nonneg (hjnn r₀)]
      exact_mod_cast hcast
  · rintro ⟨j, hjsum, ha⟩
    refine ⟨fun r₀ ↦ (j r₀ : ℤ), fun r₀ ↦ ?_, ?_, fun r₀ ↦ ?_⟩
    · rw [hnm r₀, Nat.cast_one, hlo0]; exact Int.natCast_nonneg _
    · rw [← Nat.cast_sum, hjsum, Nat.cast_sum]
    · rw [hnm r₀, Nat.cast_one, mul_one, ha r₀]; push_cast; ring

end CaseNonpos

/-! ### 3. Case `n₀ > 0`: Infinite Place `Q_∞` (`\label{form2}` and Corollary 5.4) -/

section CasePosInfty

/-- For a separable denominator with `n₀ > 0`,
`G(Q_∞) = {j * p^n + i * n₀ | 1 ≤ i ≤ p^n - 1, ⌈-i n₀ / p^n⌉ ≤ j ≤ ∑_{k=1}^s d_k - 1}`. -/
theorem setOf_isGap_infty_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr hn0)).IsGap a} =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        ⌈((-(i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j ∧
        j ≤ (∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) - 1 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * n₀} := by
  intro n₀
  have hcast_n0 : (poleMult nExp n₀ 0 : ℤ) = n₀ := by
    rw [poleMult_zero, Int.toNat_of_nonneg hn0.le]
  rw [setOf_isGap_ramifiedPlace_eq_neg_one (p := p) (n := n)
    (zero_mem_poleIndexSet_iff.mpr hn0) (placeDeg_zero pPoly)]
  ext a
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ exists_congr fun j ↦ ?_
  have hcl1 : ⌈(((i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 1 :=
    ceil_i_mul_one_div (p := p) (n := n) hi
  have hsum :
      (∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
        ⌈(((i : ℤ) * (poleMult nExp n₀ 0 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        ∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ) := by
    rw [poleIndexSet_eq_insert_of_pos hn0, Finset.sum_insert (zero_notMem_Icc_one s),
      placeDeg_zero, Nat.cast_one, mul_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, hcl1, one_mul]
  rw [hsum, hcast_n0]

/-- `Finset`-coercion form of `setOf_isGap_infty_separable_pos`. -/
theorem coe_weierstrassGaps_infty_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ((ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr hn0)).weierstrassGaps : Set ℕ) =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℤ,
        ⌈((-(i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j ∧
        j ≤ (∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) - 1 ∧
        (a : ℤ) = j * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * n₀} :=
  (coe_weierstrassGaps_ramifiedPlace_eq_setOf (p := p) (n := n)
    (zero_mem_poleIndexSet_iff.mpr hn0)).trans
    (setOf_isGap_infty_separable_pos hsep hn0)

/-- For a separable denominator with `n₀ > 0`,
`H(Q_∞) = ⟨p^n, p^n * ∑_{k=1}^s d_k + i * n₀ : 1 ≤ i ≤ p^n - 1⟩`. -/
theorem weierstrassSemigroup_infty_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr hn0)).weierstrassSemigroup =
      AddSubmonoid.closure
        (insert (p ^ n)
          ((fun i : ℕ ↦ p ^ n * (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) + i * n₀.toNat) ''
            (Finset.Icc 1 (p ^ n - 1) : Set ℕ))) := by
  intro n₀
  rw [weierstrassSemigroup_ramifiedPlace_eq_closure_image (p := p) (n := n)
    (zero_mem_poleIndexSet_iff.mpr hn0) (placeDeg_zero pPoly)]
  congr 2
  refine Set.image_congr fun i hi ↦ ?_
  have hi' : i ∈ Finset.Icc 1 (p ^ n - 1) := hi
  have hcl1 : ⌈(((i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 1 :=
    ceil_i_mul_one_div (p := p) (n := n) hi'
  have hsum :
      (∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
        ⌈(((i : ℤ) * (poleMult nExp n₀ 0 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k : ℕ) : ℤ) := by
    rw [poleIndexSet_eq_insert_of_pos hn0, Finset.sum_insert (zero_notMem_Icc_one s),
      placeDeg_zero, Nat.cast_one, mul_one, add_sub_cancel_left, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, hcl1, one_mul]
  rw [hsum, poleMult_zero]
  have hval : ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k : ℕ) : ℤ) * ((p ^ n : ℕ) : ℤ) +
      (i : ℤ) * (n₀.toNat : ℤ) =
      ((p ^ n * (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) + i * n₀.toNat : ℕ) : ℤ) := by
    push_cast; ring
  rw [hval, Int.toNat_natCast]

/-- Sharp multiplicity of `H(Q_∞)` for `n₀ > 0`: `p^n` when `1 ≤ s` and
`min (p^n) n₀.toNat` when `s = 0`. -/
theorem weierstrassMultiplicity_infty_separable_pos
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr hn0)).weierstrassMultiplicity =
      if 1 ≤ s then p ^ n else min (p ^ n) (nZero s r pPoly qPoly nExp mExp).toNat := by
  rw [weierstrassMultiplicity_ramifiedPlace (p := p) (n := n)
    (zero_mem_poleIndexSet_iff.mpr hn0) (placeDeg_zero pPoly)]
  have hcard : (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card = s + 1 := by
    rw [poleIndexSet_eq_insert_of_pos hn0, Finset.card_insert_of_notMem (zero_notMem_Icc_one s),
      Nat.card_Icc]; omega
  rw [hcard, poleMult_zero]
  by_cases hs : 1 ≤ s
  · rw [ite_eq_left (by omega : 2 ≤ s + 1), ite_eq_left hs]
  · rw [ite_eq_right (by omega : ¬ 2 ≤ s + 1), ite_eq_right hs]

/-- Multiplicity of `H(Q_∞)` for `n₀ > 0` and `1 ≤ s`: `m_{H(Q_∞)} = p^n`. -/
theorem weierstrassMultiplicity_infty_separable_pos_of_pos
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) (hs : 1 ≤ s) :
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr hn0)).weierstrassMultiplicity = p ^ n := by
  rw [weierstrassMultiplicity_infty_separable_pos hn0, ite_eq_left hs]

/-- Frobenius number of `H(Q_∞)` for a separable denominator with `n₀ > 0`:
`F_{H(Q_∞)} = p^n * (∑_{k=1}^s d_k + n₀ - 1) - n₀`. -/
theorem weierstrassFrobenius_infty_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr hn0)).weierstrassFrobenius =
      ((p ^ n : ℕ) : ℤ) * ((∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) + n₀ - 1) - n₀ := by
  intro n₀
  have hn : 0 < n := heq.n_pos
  have hcast_n0 : (poleMult nExp n₀ 0 : ℤ) = n₀ := by
    rw [poleMult_zero, Int.toNat_of_nonneg hn0.le]
  rw [weierstrassFrobenius_ramifiedPlace (p := p) (n := n)
    (zero_mem_poleIndexSet_iff.mpr hn0) (placeDeg_zero pPoly)]
  rw [totalPoleOrder_separable_pos hsep hn0, poleIndexSet_eq_insert_of_pos hn0,
    Finset.sum_insert (zero_notMem_Icc_one s), placeDeg_zero, Nat.cast_one, mul_one]
  have hsum0 : ∑ k ∈ Finset.Icc 1 s,
      ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, floor_one_div_pow_eq_zero (p := p) hn,
        zero_mul]
  rw [hsum0, add_zero, hcast_n0]; ring

/-- Multipoint `Γ(Q_∞, Q_1, …, Q_t)` for a separable denominator with `n₀ > 0`, `1 ≤ t ≤ s`, and
`d_i = 1` for `1 ≤ i ≤ t`: tuples `(j_0 p^n + i n₀, j_1 p^n + i, …, j_t p^n + i) ∈ ℕ^{t+1}` with
`1 ≤ i ≤ p^n - 1`, `j_0 ≥ ⌈-i n₀ / p^n⌉`, `j_k ≥ 0` (`1 ≤ k ≤ t`), and
`∑_{k=0}^t j_k = ∑_{k=t+1}^s d_k`. -/
theorem multipointGamma_infty_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp)
    {t : ℕ} (ht1 : 1 ≤ t) (hts : t ≤ s)
    (hd : ∀ i ∈ Finset.Icc 1 t, placeDeg pPoly i = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α)
          (finZeroIccPoleEmb (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
            hts hn0)) =
      {a | (∀ r₀ : Fin (t + 1), 0 < a r₀) ∧
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin (t + 1) → ℤ,
          ⌈((-(i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j 0 ∧
          (∀ r₀ : Fin (t + 1), r₀ ≠ 0 → 0 ≤ j r₀) ∧
          (∑ r₀ : Fin (t + 1), j r₀ = ∑ k ∈ Finset.Icc (t + 1) s, (placeDeg pPoly k : ℤ)) ∧
          (a 0 : ℤ) = j 0 * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * n₀ ∧
          ∀ r₀ : Fin (t + 1), r₀ ≠ 0 → (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) + (i : ℤ)} := by
  intro n₀
  have hcast_n0 : (poleMult nExp n₀ 0 : ℤ) = n₀ := by
    rw [poleMult_zero, Int.toNat_of_nonneg hn0.le]
  have hd' : ∀ r₀ : Fin (t + 1), placeDeg pPoly
      (finZeroIccPoleEmb (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        hts hn0 r₀).1 = 1 := fun r₀ ↦ by
    rw [finZeroIccPoleEmb_apply_val]
    rcases eq_or_ne r₀.1 0 with h0 | h0
    · rw [h0]; exact placeDeg_zero pPoly
    · exact hd r₀.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [multipointGamma_eq_neg_one (p := p) (n := n) (by omega : 2 ≤ t + 1) _ hd']
  refine multipointGamma_set_ext (p := p) (n := n) fun a i hi ↦ ?_
  have hlo0 := ceil_neg_i_mul_one_div (p := p) (n := n) hi
  have hcl1 := ceil_i_mul_one_div (p := p) (n := n) hi
  have hnm : ∀ r₀ : Fin (t + 1), r₀ ≠ 0 → poleMult nExp n₀ r₀.1 = 1 := fun r₀ hr₀ ↦ by
    have hval0 : r₀.1 ≠ 0 := by intro h; exact hr₀ (Fin.ext h)
    exact poleMult_eq_one_of_mem_Icc hsep (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsum_target :
      (∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
      (∑ r₀ : Fin (t + 1),
        ⌈(((i : ℤ) * (poleMult nExp n₀ r₀.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) =
      ∑ k ∈ Finset.Icc (t + 1) s, (placeDeg pPoly k : ℤ) := by
    rw [poleIndexSet_eq_insert_of_pos hn0, Finset.sum_insert (zero_notMem_Icc_one s),
      placeDeg_zero, Nat.cast_one, mul_one,
      sum_Icc_ceil_mul_placeDeg_separable (p := p) (n := n) hsep hi,
      Fin.sum_univ_succ (f := fun r₀ : Fin (t + 1) ↦
        ⌈(((i : ℤ) * (poleMult nExp n₀ r₀.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉)]
    have h2 : ∑ k : Fin t,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k.succ.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = (t : ℤ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [hnm k.succ (Fin.succ_ne_zero k), Nat.cast_one, hcl1]]
      simp
    rw [h2, Fin.val_zero, sum_Icc_split_placeDeg_int hts hd]; ring
  simp only [finZeroIccPoleEmb_apply_val]
  rw [hsum_target]
  refine exists_congr fun j ↦ ?_
  have hlo_iff :
      (∀ r₀ : Fin (t + 1),
        ⌈((-(i : ℤ) * (poleMult nExp n₀ r₀.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) ↔
      ⌈((-(i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ≤ j 0 ∧
        ∀ r₀ : Fin (t + 1), r₀ ≠ 0 → 0 ≤ j r₀ := by
    constructor
    · intro h
      refine ⟨by simpa only [Fin.val_zero, hcast_n0] using h 0, fun r₀ hr₀ ↦ ?_⟩
      have := h r₀; rwa [hnm r₀ hr₀, Nat.cast_one, hlo0] at this
    · rintro ⟨h0, hne⟩ r₀
      rcases eq_or_ne r₀ 0 with rfl | hr₀
      · simpa only [Fin.val_zero, hcast_n0] using h0
      · rw [hnm r₀ hr₀, Nat.cast_one, hlo0]; exact hne r₀ hr₀
  have ha_iff :
      (∀ r₀ : Fin (t + 1),
        (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * (poleMult nExp n₀ r₀.1 : ℤ)) ↔
      (a 0 : ℤ) = j 0 * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * n₀ ∧
        ∀ r₀ : Fin (t + 1), r₀ ≠ 0 → (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) + (i : ℤ) := by
    constructor
    · intro h
      refine ⟨by simpa only [Fin.val_zero, hcast_n0] using h 0, fun r₀ hr₀ ↦ ?_⟩
      have := h r₀; rwa [hnm r₀ hr₀, Nat.cast_one, mul_one] at this
    · rintro ⟨h0, hne⟩ r₀
      rcases eq_or_ne r₀ 0 with rfl | hr₀
      · simpa only [Fin.val_zero, hcast_n0] using h0
      · rw [hnm r₀ hr₀, Nat.cast_one, mul_one]; exact hne r₀ hr₀
  rw [hlo_iff, ha_iff]
  tauto

omit [Fact p.Prime] [CharP K p] in
include heq in
/-- When `s = 0` in `IsLinearizedEquation`, the standing hypothesis `(s, r) ≠ (0, 0)` forces
`0 < n₀`. -/
theorem nZero_pos_of_s_eq_zero (hs : s = 0) :
    0 < nZero s r pPoly qPoly nExp mExp := by
  subst hs
  have hr : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    exact heq.sr_ne_zero (Prod.ext rfl hr')
  have h1mem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
  have hq1_pos : 1 ≤ mExp 1 * (qPoly 1).natDegree :=
    Nat.mul_pos (heq.mExp_pos h1mem) (heq.qPoly_irreducible h1mem).natDegree_pos
  have hsum_pos : 1 ≤ ∑ j ∈ Finset.Icc 1 r, mExp j * (qPoly j).natDegree :=
    hq1_pos.trans (Finset.single_le_sum (f := fun j ↦ mExp j * (qPoly j).natDegree)
      (fun _ _ ↦ Nat.zero_le _) h1mem)
  rw [nZero_def]
  have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
  rw [hIcc0, Finset.sum_empty, Nat.cast_zero, sub_zero]
  exact_mod_cast hsum_pos

/-- **Generators of `H(Q_∞)` when `s = 0`**: for `L(y) = f(x)`, `H(Q_∞) = ⟨p^n, n₀⟩`. -/
theorem weierstrassSemigroup_infty_of_s_eq_zero (hs : s = 0) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr (nZero_pos_of_s_eq_zero (K := K) (p := p) (n := n)
          (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
          (mExp := mExp) hs))).weierstrassSemigroup =
      AddSubmonoid.closure {p ^ n, n₀.toNat} := by
  intro n₀
  have hn0 : 0 < n₀ := nZero_pos_of_s_eq_zero (K := K) (p := p) (n := n) (L := L) (s := s)
    (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) hs
  have hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1 := fun i hi ↦ by
    rw [hs] at hi; exact absurd (Finset.mem_Icc.mp hi) (by omega)
  rw [weierstrassSemigroup_infty_separable_pos hsep hn0]
  have hIcc0 : Finset.Icc 1 s = ∅ := by rw [hs]; decide
  have hsum0 : ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k = 0 := by rw [hIcc0, Finset.sum_empty]
  simp only [hsum0, mul_zero, zero_add]
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro a (rfl | ⟨i, _, rfl⟩)
    · exact AddSubmonoid.subset_closure (by simp)
    · change i * n₀.toNat ∈ AddSubmonoid.closure {p ^ n, n₀.toNat}
      simpa only [smul_eq_mul] using
        AddSubmonoid.nsmul_mem (AddSubmonoid.closure {p ^ n, n₀.toNat})
          (AddSubmonoid.subset_closure (by simp : n₀.toNat ∈ ({p ^ n, n₀.toNat} : Set ℕ))) i
  · rw [AddSubmonoid.closure_le]
    rintro a (rfl | rfl)
    · exact AddSubmonoid.subset_closure (Set.mem_insert _ _)
    · have hn : 0 < n := heq.n_pos
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hN2 : 2 ≤ p ^ n :=
        (hp2.trans_eq (pow_one p).symm).trans (Nat.pow_le_pow_right (by omega) hn)
      exact AddSubmonoid.subset_closure
        (Set.mem_insert_of_mem _ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, one_mul _⟩)

/-- **Symmetry of `H(Q_∞)` when `s = 0`**: for `L(y) = f(x)`, `H(Q_∞)` is symmetric. -/
theorem isSymmetricWeierstrass_infty_of_s_eq_zero (hs : s = 0) :
    (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp)
        0 (zero_mem_poleIndexSet_iff.mpr (nZero_pos_of_s_eq_zero (K := K) (p := p) (n := n)
          (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
          (mExp := mExp) hs))).IsSymmetricWeierstrass := by
  have hn0 := nZero_pos_of_s_eq_zero (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
    (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) hs
  rw [isSymmetricWeierstrass_ramifiedPlace_iff (p := p) (n := n)
    (zero_mem_poleIndexSet_iff.mpr hn0) (placeDeg_zero pPoly)]
  intro k hk
  rw [poleIndexSet_eq_insert_of_pos hn0, hs] at hk
  have hempty : (insert 0 (Finset.Icc 1 0)).erase 0 = ∅ := by decide
  rw [hempty] at hk
  exact absurd hk (Finset.notMem_empty k)

end CasePosInfty

/-! ### 4. Case `n₀ > 0`: Finite Ramified Places `Q_l` (`\label{form3}`) -/

section CasePosFinite

/-- **Gap set `G(Q_l)` for a separable denominator with `n₀ > 0`**: for `1 ≤ l ≤ s` and `d_l = 1`,
`G(Q_l) = {j * p^n + i | 1 ≤ i ≤ p^n - 1, 0 ≤ j ≤ ∑_{k=1}^s d_k + ⌈i n₀ / p^n⌉ - 2}`. -/
theorem setOf_isGap_ramifiedPlace_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    {a : ℕ | (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).IsGap a} =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℕ,
        (j : ℤ) ≤ (∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) +
          ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ - 2 ∧
        a = j * p ^ n + i} := by
  intro n₀
  have hcast_n0 : (poleMult nExp n₀ 0 : ℤ) = n₀ := by
    rw [poleMult_zero, Int.toNat_of_nonneg hn0.le]
  rw [setOf_isGap_ramifiedPlace_eq_neg_one (p := p) (n := n)
    (mem_poleIndexSet_of_mem_Icc hl) hdl]
  ext a
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have hnl : poleMult nExp n₀ l = 1 := poleMult_eq_one_of_mem_Icc hsep hl
  have hlo0 : ⌈((-(i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 :=
    ceil_neg_i_mul_one_div (p := p) (n := n) hi
  have hcl1 : ⌈(((i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 1 :=
    ceil_i_mul_one_div (p := p) (n := n) hi
  have hsum :
      ∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ) =
        ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ +
          ∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ) := by
    rw [poleIndexSet_eq_insert_of_pos hn0, Finset.sum_insert (zero_notMem_Icc_one s),
      placeDeg_zero, Nat.cast_one, mul_one, hcast_n0]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, hcl1, one_mul]
  rw [hsum, hnl, Nat.cast_one, hlo0, hcl1, mul_one]
  constructor
  · rintro ⟨jZ, hj0, hjhi, ha⟩
    refine ⟨jZ.toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg hj0]; linarith
    · have : (a : ℤ) = ((jZ.toNat * p ^ n + i : ℕ) : ℤ) := by
        rw [ha, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hj0]
      exact_mod_cast this
  · rintro ⟨j, hjhi, ha⟩
    refine ⟨(j : ℤ), Int.natCast_nonneg j, by linarith, ?_⟩
    rw [ha]; push_cast; ring

/-- `Finset`-coercion form of `setOf_isGap_ramifiedPlace_separable_pos`. -/
theorem coe_weierstrassGaps_ramifiedPlace_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ((ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassGaps : Set ℕ) =
      {a : ℕ | ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : ℕ,
        (j : ℤ) ≤ (∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) +
          ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ - 2 ∧
        a = j * p ^ n + i} :=
  (coe_weierstrassGaps_ramifiedPlace_eq_setOf (p := p) (n := n)
    (mem_poleIndexSet_of_mem_Icc hl)).trans
    (setOf_isGap_ramifiedPlace_separable_pos hsep hn0 hl hdl)

/-- **Weierstrass semigroup `H(Q_l)` for a separable denominator with `n₀ > 0`**: for `1 ≤ l ≤ s`
and `d_l = 1`, `H(Q_l) = ⟨p^n, (∑_{k=1}^s d_k + ⌈i n₀ / p^n⌉ - 1) * p^n + i : 1 ≤ i ≤ p^n - 1⟩`.
-/
theorem weierstrassSemigroup_ramifiedPlace_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassSemigroup =
      AddSubmonoid.closure
        (insert (p ^ n)
          ((fun i : ℕ ↦
            ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) +
              ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉.toNat - 1) * p ^ n + i) ''
            (Finset.Icc 1 (p ^ n - 1) : Set ℕ))) := by
  intro n₀
  have hcast_n0 : (poleMult nExp n₀ 0 : ℤ) = n₀ := by
    rw [poleMult_zero, Int.toNat_of_nonneg hn0.le]
  have hs1 : 1 ≤ s := by have := Finset.mem_Icc.mp hl; omega
  have hD1 : 1 ≤ ∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k :=
    hs1.trans (le_sum_Icc_placeDeg (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
  rw [weierstrassSemigroup_ramifiedPlace_eq_closure_image (p := p) (n := n)
    (mem_poleIndexSet_of_mem_Icc hl) hdl]
  congr 2
  refine Set.image_congr fun i hi ↦ ?_
  have hi' : i ∈ Finset.Icc 1 (p ^ n - 1) := hi
  have hcl1 : ⌈(((i : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 1 :=
    ceil_i_mul_one_div (p := p) (n := n) hi'
  have hnl : poleMult nExp n₀ l = 1 := poleMult_eq_one_of_mem_Icc hsep hl
  have hceil_nn : 0 ≤ ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ :=
    Int.ceil_nonneg (by positivity)
  have hsum :
      ∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ) =
        ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ +
          ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k : ℕ) : ℤ) := by
    rw [poleIndexSet_eq_insert_of_pos hn0, Finset.sum_insert (zero_notMem_Icc_one s),
      placeDeg_zero, Nat.cast_one, mul_one, hcast_n0, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, hcl1, one_mul]
  rw [hsum, hnl, Nat.cast_one, hcl1, mul_one]
  have hval :
      (⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ +
          ((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k : ℕ) : ℤ) - 1) * ((p ^ n : ℕ) : ℤ) + (i : ℤ) =
      ((((∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) +
          ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉.toNat - 1) * p ^ n + i : ℕ) : ℤ) := by
    have hge1 : 1 ≤ (∑ k ∈ Finset.Icc 1 s, placeDeg pPoly k) +
        ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉.toNat := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one,
      Int.toNat_of_nonneg hceil_nn]
    ring
  rw [hval, Int.toNat_natCast]

/-- **Multiplicity of `H(Q_l)` for `n₀ > 0`**: for `1 ≤ l ≤ s` and `d_l = 1`, `m_{H(Q_l)} = p^n`.
-/
theorem weierstrassMultiplicity_ramifiedPlace_separable_pos
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassMultiplicity = p ^ n := by
  refine weierstrassMultiplicity_ramifiedPlace_of_two_le_card (p := p) (n := n)
    (mem_poleIndexSet_of_mem_Icc hl) hdl ?_
  have hs1 : 1 ≤ s := by have := Finset.mem_Icc.mp hl; omega
  rw [poleIndexSet_eq_insert_of_pos hn0, Finset.card_insert_of_notMem (zero_notMem_Icc_one s),
    Nat.card_Icc]
  omega

/-- **Frobenius number of `H(Q_l)` for a separable denominator with `n₀ > 0`**: for `1 ≤ l ≤ s`
and `d_l = 1`, `F_{H(Q_l)} = (∑_{k=1}^s d_k + n₀ - ⌊n₀ / p^n⌋ - 1) * p^n - 1`. -/
theorem weierstrassFrobenius_ramifiedPlace_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 s) (hdl : placeDeg pPoly l = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (ramifiedPlace (p := p) (n := n) (L := L) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l (mem_poleIndexSet_of_mem_Icc hl)).weierstrassFrobenius =
      ((∑ k ∈ Finset.Icc 1 s, (placeDeg pPoly k : ℤ)) + n₀ -
          ⌊(n₀ : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ - 1) * ((p ^ n : ℕ) : ℤ) - 1 := by
  intro n₀
  have hn : 0 < n := heq.n_pos
  have hcast_n0 : (poleMult nExp n₀ 0 : ℤ) = n₀ := by
    rw [poleMult_zero, Int.toNat_of_nonneg hn0.le]
  rw [weierstrassFrobenius_ramifiedPlace (p := p) (n := n) (mem_poleIndexSet_of_mem_Icc hl) hdl]
  rw [totalPoleOrder_separable_pos hsep hn0, poleIndexSet_eq_insert_of_pos hn0,
    Finset.sum_insert (zero_notMem_Icc_one s), placeDeg_zero, Nat.cast_one, mul_one,
    hcast_n0, poleMult_eq_one_of_mem_Icc hsep hl, Nat.cast_one,
    floor_one_div_pow_eq_zero (p := p) hn]
  have hsum0 : ∑ k ∈ Finset.Icc 1 s,
      ⌊((poleMult nExp n₀ k : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [poleMult_eq_one_of_mem_Icc hsep hk, Nat.cast_one, floor_one_div_pow_eq_zero (p := p) hn,
        zero_mul]
  rw [hsum0, add_zero, add_zero]

/-- **Multipoint `Γ(Q_1, …, Q_t)` for a separable denominator with `n₀ > 0`**: for `2 ≤ t ≤ s`
and `d_i = 1` (`1 ≤ i ≤ t`),
`Γ(Q_1, …, Q_t) = {(j_1 p^n + i, …, j_t p^n + i) ∈ ℕ^t | 1 ≤ i ≤ p^n - 1, j_k ≥ 0,
∑_{k=1}^t j_k = ∑_{k=t+1}^s d_k + ⌈i n₀ / p^n⌉}`. -/
theorem multipointGamma_ramifiedPlace_separable_pos
    (hsep : ∀ i ∈ Finset.Icc 1 s, nExp i = 1)
    (hn0 : 0 < nZero s r pPoly qPoly nExp mExp)
    {t : ℕ} (ht2 : 2 ≤ t) (hts : t ≤ s)
    (hd : ∀ i ∈ Finset.Icc 1 t, placeDeg pPoly i = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α)
          (finIccPoleEmb (r := r) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
            (mExp := mExp) hts)) =
      {a | (∀ r₀ : Fin t, 0 < a r₀) ∧
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin t → ℕ,
          ((∑ r₀ : Fin t, j r₀ : ℕ) : ℤ) =
            (∑ k ∈ Finset.Icc (t + 1) s, (placeDeg pPoly k : ℤ)) +
              ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ ∧
          ∀ r₀ : Fin t, a r₀ = j r₀ * p ^ n + i} := by
  intro n₀
  have hcast_n0 : (poleMult nExp n₀ 0 : ℤ) = n₀ := by
    rw [poleMult_zero, Int.toNat_of_nonneg hn0.le]
  have hd' : ∀ r₀ : Fin t, placeDeg pPoly
      (finIccPoleEmb (r := r) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp)
        (mExp := mExp) hts r₀).1 = 1 :=
    fun r₀ ↦ hd (r₀.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [multipointGamma_eq_neg_one (p := p) (n := n) ht2 _ hd']
  refine multipointGamma_set_ext (p := p) (n := n) fun a i hi ↦ ?_
  have hlo0 := ceil_neg_i_mul_one_div (p := p) (n := n) hi
  have hcl1 := ceil_i_mul_one_div (p := p) (n := n) hi
  have hnm : ∀ r₀ : Fin t, poleMult nExp n₀ (r₀.1 + 1) = 1 :=
    fun r₀ ↦ poleMult_eq_one_of_mem_Icc hsep (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsum_I :
      (∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
      (∑ r₀ : Fin t,
        ⌈(((i : ℤ) * (poleMult nExp n₀ (r₀.1 + 1) : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) =
      (∑ k ∈ Finset.Icc (t + 1) s, (placeDeg pPoly k : ℤ)) +
        ⌈(((i : ℤ) * n₀ : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by
    rw [poleIndexSet_eq_insert_of_pos hn0, Finset.sum_insert (zero_notMem_Icc_one s),
      placeDeg_zero, Nat.cast_one, mul_one, hcast_n0,
      sum_Icc_ceil_mul_placeDeg_separable (p := p) (n := n) hsep hi]
    have h2 : ∑ r₀ : Fin t,
        ⌈(((i : ℤ) * (poleMult nExp n₀ (r₀.1 + 1) : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ = (t : ℤ) := by
      rw [Finset.sum_congr rfl fun r₀ _ ↦ by rw [hnm r₀, Nat.cast_one, hcl1]]
      simp
    rw [h2, sum_Icc_split_placeDeg_int hts hd]; ring
  simp only [finIccPoleEmb_apply_val]
  rw [hsum_I]
  constructor
  · rintro ⟨jZ, hjlo, hjsum, ha⟩
    have hjnn : ∀ r₀ : Fin t, 0 ≤ jZ r₀ := fun r₀ ↦ by
      have := hjlo r₀; rw [hnm r₀, Nat.cast_one, hlo0] at this; exact this
    refine ⟨fun r₀ ↦ (jZ r₀).toNat, ?_, fun r₀ ↦ ?_⟩
    · rw [Nat.cast_sum, Finset.sum_congr rfl fun r₀ _ ↦ Int.toNat_of_nonneg (hjnn r₀), hjsum]
    · have hcast : (a r₀ : ℤ) = (((jZ r₀).toNat * p ^ n + i : ℕ) : ℤ) := by
        rw [ha r₀, hnm r₀, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul,
          Int.toNat_of_nonneg (hjnn r₀)]
      exact_mod_cast hcast
  · rintro ⟨j, hjsum, ha⟩
    refine ⟨fun r₀ ↦ (j r₀ : ℤ), fun r₀ ↦ ?_, ?_, fun r₀ ↦ ?_⟩
    · rw [hnm r₀, Nat.cast_one, hlo0]; exact Int.natCast_nonneg _
    · rw [← Nat.cast_sum, hjsum]
    · rw [hnm r₀, Nat.cast_one, mul_one, ha r₀]; push_cast; ring

end CasePosFinite

end Papers.arxiv_2605_29311

end
