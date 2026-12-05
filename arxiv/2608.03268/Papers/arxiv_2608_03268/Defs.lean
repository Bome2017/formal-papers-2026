module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Costello, Gaurish Korpal, "On pairs
   of primes with small order reciprocity", arXiv:2608.03268, https://arxiv.org/abs/2608.03268,
   DOI: https://doi.org/10.1090/conm/840/16821. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Order Reciprocity, Pairing-Friendly 2-Cycles, and the MNT Family

This module formalizes the core definitions and examples from Section 1 of Costello and Korpal,
*On pairs of primes with small order reciprocity* (`arXiv:2608.03268`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_03268.HasOrderReciprocity`: `(k, k')`-order reciprocity for primes `p, q`,
  with symmetry, divisibility, and minimal-exponent characterizations.
- `Papers.arxiv_2608_03268.IsSmallEmbeddingDegree`,
  `Papers.arxiv_2608_03268.IsInterestingSmallOrder`,
  `Papers.arxiv_2608_03268.IsCryptographicallyLargePrime`: cryptographic parameter ranges.
- `Papers.arxiv_2608_03268.IsEllipticCurve2Cycle`,
  `Papers.arxiv_2608_03268.IsPairingFriendlyElliptic2Cycle`: `2`-cycles of elliptic curves over
  prime fields via Mathlib's `WeierstrassCurve`.
- `Papers.arxiv_2608_03268.mntPrimeP`, `Papers.arxiv_2608_03268.mntPrimeQ`,
  `Papers.arxiv_2608_03268.mnt_hasOrderReciprocity`: the Miyaji–Nakabayashi–Takano `(4, 6)`
  family `p = x^2 - x + 1`, `q = x^2 + 1`.
- `Papers.arxiv_2608_03268.example_620461_15493_reciprocity`,
  `Papers.arxiv_2608_03268.example_15493_hasse_bounds`,
  `Papers.arxiv_2608_03268.example_15493_sq_hasse_bounds`,
  `Papers.arxiv_2608_03268.example_genus2_weil_cofactors`: the `(12, 12)`-order reciprocity
  example `(620461, 15493)` and its Hasse/Weil interval bounds.

## Source correspondence

- `arxiv.tex`:
  - Definition 1.1 (`def:main`): `HasOrderReciprocity`, `hasOrderReciprocity_iff_minPow`.
  - Section 1 (`sec:2cycle`): `IsSmallEmbeddingDegree`, `IsInterestingSmallOrder`,
    `IsCryptographicallyLargePrime`, `IsEllipticCurve2Cycle`, `IsPairingFriendlyElliptic2Cycle`.
  - Equation (1.1) (`eq:MNT`): `mntPrimeP`, `mntPrimeQ`, `mnt_hasOrderReciprocity`.
  - Example 1.2 (`eg:1212`): `example_620461_15493_reciprocity`, `example_15493_hasse_bounds`,
    `example_15493_sq_hasse_bounds`, `exampleEllipticCurve620461`, `example_genus2_weil_cofactors`.

## Formalization Notes

None in Section 1; see `README.md#formalization-notes` for Section 1.2.
-/

@[expose] public section

namespace Papers.arxiv_2608_03268

/-! ### 1. Definition of `(k, k')`-Order Reciprocity -/

/-- Two prime numbers `p` and `q` have *`(k, k')`-order reciprocity* if `p ≠ q`,
`orderOf (p : ZMod q) = k`, and `orderOf (q : ZMod p) = k'`; equivalently, `k` and `k'` are the
smallest positive natural numbers such that `p ^ k ≡ 1 [MOD q]` and `q ^ k' ≡ 1 [MOD p]`. -/
def HasOrderReciprocity (p q k k' : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧ orderOf (p : ZMod q) = k ∧ orderOf (q : ZMod p) = k'

/-- Definitional equality for `HasOrderReciprocity`. -/
theorem hasOrderReciprocity_def (p q k k' : ℕ) :
    HasOrderReciprocity p q k k' =
      (p.Prime ∧ q.Prime ∧ p ≠ q ∧ orderOf (p : ZMod q) = k ∧ orderOf (q : ZMod p) = k') :=
  rfl

@[simp, grind =]
theorem hasOrderReciprocity_iff {p q k k' : ℕ} :
    HasOrderReciprocity p q k k' ↔
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ orderOf (p : ZMod q) = k ∧ orderOf (q : ZMod p) = k' :=
  Iff.rfl

theorem HasOrderReciprocity.prime_left {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    p.Prime :=
  h.1

theorem HasOrderReciprocity.prime_right {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    q.Prime :=
  h.2.1

theorem HasOrderReciprocity.ne {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    p ≠ q :=
  h.2.2.1

theorem HasOrderReciprocity.orderOf_right {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    orderOf (p : ZMod q) = k :=
  h.2.2.2.1

theorem HasOrderReciprocity.orderOf_left {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    orderOf (q : ZMod p) = k' :=
  h.2.2.2.2

/-- Symmetry of order reciprocity: `(p, q)` has `(k, k')`-order reciprocity if and only if
`(q, p)` has `(k', k)`-order reciprocity. -/
theorem HasOrderReciprocity.symm {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    HasOrderReciprocity q p k' k :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

theorem hasOrderReciprocity_symm_iff {p q k k' : ℕ} :
    HasOrderReciprocity p q k k' ↔ HasOrderReciprocity q p k' k :=
  ⟨HasOrderReciprocity.symm, HasOrderReciprocity.symm⟩

private lemma zmod_natCast_ne_zero_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm

/-- If `HasOrderReciprocity p q k k'`, then `0 < k`. -/
theorem HasOrderReciprocity.pos_left {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    0 < k := by
  have hpq : (p : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne h.1 h.2.1 h.2.2.1
  have : Fact q.Prime := ⟨h.2.1⟩
  have hq1 : 0 < q - 1 := by
    have := h.2.1.one_lt
    omega
  rw [← h.2.2.2.1]
  exact orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, hq1, ZMod.pow_card_sub_one_eq_one hpq⟩)

/-- If `HasOrderReciprocity p q k k'`, then `0 < k'`. -/
theorem HasOrderReciprocity.pos_right {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    0 < k' :=
  h.symm.pos_left

/-- If `HasOrderReciprocity p q k k'`, then `k ∣ q - 1`. -/
theorem HasOrderReciprocity.dvd_sub_one_right {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    k ∣ q - 1 := by
  have hpq : (p : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne h.1 h.2.1 h.2.2.1
  have : Fact q.Prime := ⟨h.2.1⟩
  rw [← h.2.2.2.1]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hpq)

/-- If `HasOrderReciprocity p q k k'`, then `k' ∣ p - 1`. -/
theorem HasOrderReciprocity.dvd_sub_one_left {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    k' ∣ p - 1 :=
  h.symm.dvd_sub_one_right

/-- If `HasOrderReciprocity p q k k'`, then `q ≡ 1 [MOD k]`. -/
theorem HasOrderReciprocity.modEq_one_right {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    q ≡ 1 [MOD k] :=
  ((Nat.modEq_iff_dvd' h.2.1.pos).mpr h.dvd_sub_one_right).symm

/-- If `HasOrderReciprocity p q k k'`, then `p ≡ 1 [MOD k']`. -/
theorem HasOrderReciprocity.modEq_one_left {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    p ≡ 1 [MOD k'] :=
  h.symm.modEq_one_right

/-- If `HasOrderReciprocity p q k k'`, then `p ^ k ≡ 1 [MOD q]`. -/
theorem HasOrderReciprocity.pow_modEq_one_right {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    p ^ k ≡ 1 [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [← h.2.2.2.1, pow_orderOf_eq_one]

/-- If `HasOrderReciprocity p q k k'`, then `q ^ k' ≡ 1 [MOD p]`. -/
theorem HasOrderReciprocity.pow_modEq_one_left {p q k k' : ℕ} (h : HasOrderReciprocity p q k k') :
    q ^ k' ≡ 1 [MOD p] :=
  h.symm.pow_modEq_one_right

/-- Minimal-exponent characterization matching Definition 1.1: distinct primes `p` and `q` satisfy
`HasOrderReciprocity p q k k'` if and only if `k` and `k'` are the smallest positive natural
numbers such that `p ^ k ≡ 1 [MOD q]` and `q ^ k' ≡ 1 [MOD p]`. -/
theorem hasOrderReciprocity_iff_minPow {p q k k' : ℕ} :
    HasOrderReciprocity p q k k' ↔
      p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (0 < k ∧ p ^ k ≡ 1 [MOD q] ∧ ∀ d : ℕ, 0 < d → d < k → ¬ p ^ d ≡ 1 [MOD q]) ∧
        (0 < k' ∧ q ^ k' ≡ 1 [MOD p] ∧ ∀ d : ℕ, 0 < d → d < k' → ¬ q ^ d ≡ 1 [MOD p]) := by
  have single_iff (a b m : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) :
      orderOf (a : ZMod b) = m ↔
        0 < m ∧ a ^ m ≡ 1 [MOD b] ∧ ∀ d : ℕ, 0 < d → d < m → ¬ a ^ d ≡ 1 [MOD b] := by
    have : Fact b.Prime := ⟨hb⟩
    have hab0 : (a : ZMod b) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne ha hb hab
    have hb1 : 0 < b - 1 := by
      have := hb.one_lt
      omega
    have hpos : 0 < orderOf (a : ZMod b) :=
      orderOf_pos_iff.mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨b - 1, hb1, ZMod.pow_card_sub_one_eq_one hab0⟩)
    constructor
    · rintro rfl
      refine ⟨hpos, ?_, fun d hd hlt hmod ↦ ?_⟩
      · rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        exact pow_orderOf_eq_one _
      · have hcast : ((a : ZMod b) ^ d) = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff (a ^ d) 1 b).mpr hmod
        exact Nat.not_le_of_gt hlt (orderOf_le_of_pow_eq_one hd hcast)
    · rintro ⟨hm0, hm_mod, hmin⟩
      have hcast : ((a : ZMod b) ^ m) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff (a ^ m) 1 b).mpr hm_mod
      have hle : orderOf (a : ZMod b) ≤ m := orderOf_le_of_pow_eq_one hm0 hcast
      by_contra hne
      have hlt : orderOf (a : ZMod b) < m := Nat.lt_of_le_of_ne hle hne
      refine hmin _ hpos hlt ?_
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact pow_orderOf_eq_one _
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · exact (single_iff p q k h.1 h.2.1 h.2.2.1).mp h.2.2.2.1
    · exact (single_iff q p k' h.2.1 h.1 h.2.2.1.symm).mp h.2.2.2.2
  · rintro ⟨hp, hq, hpq, hk, hk'⟩
    refine ⟨hp, hq, hpq, ?_, ?_⟩
    · exact (single_iff p q k hp hq hpq).mpr hk
    · exact (single_iff q p k' hq hp hpq.symm).mpr hk'

/-! ### 2. Cryptographic Ranges and Pairing-Friendly 2-Cycles -/

/-- Practical embedding-degree bound `1 ≤ k ≤ 50` for pairing-friendly curves (Section 1). -/
def IsSmallEmbeddingDegree (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ 50

/-- Non-MNT embedding-degree range `5 ≤ k ≤ 50` studied in Section 1.2. -/
def IsInterestingSmallOrder (k : ℕ) : Prop :=
  5 ≤ k ∧ k ≤ 50

/-- Cryptographic lower bound `2 ^ 160 ≤ p` on prime size for ECDLP security (Section 1). -/
def IsCryptographicallyLargePrime (p : ℕ) : Prop :=
  p.Prime ∧ 2 ^ 160 ≤ p

/-- Two elliptic curves `E / 𝔽_p` and `E' / 𝔽_q` form a *`2`-cycle* if `#E(𝔽_p) = q` and
`#E'(𝔽_q) = p` (Section 1). -/
def IsEllipticCurve2Cycle {p q : ℕ}
    (E : WeierstrassCurve (ZMod p)) (E' : WeierstrassCurve (ZMod q)) : Prop :=
  E.IsElliptic ∧ E'.IsElliptic ∧ Nat.card E.toAffine.Point = q ∧ Nat.card E'.toAffine.Point = p

/-- A `2`-cycle of elliptic curves `E / 𝔽_p`, `E' / 𝔽_q` is *pairing-friendly* with embedding
degrees `(k, k')` if `(p, q)` has `(k, k')`-order reciprocity and `1 ≤ k, k' ≤ 50`. -/
def IsPairingFriendlyElliptic2Cycle {p q : ℕ}
    (E : WeierstrassCurve (ZMod p)) (E' : WeierstrassCurve (ZMod q)) (k k' : ℕ) : Prop :=
  IsEllipticCurve2Cycle E E' ∧ HasOrderReciprocity p q k k' ∧
    IsSmallEmbeddingDegree k ∧ IsSmallEmbeddingDegree k'

/-! ### 3. The Miyaji–Nakabayashi–Takano (MNT) Family -/

/-- First MNT prime polynomial `p(x) = x ^ 2 - x + 1` (Equation `1.1`). -/
def mntPrimeP (x : ℕ) : ℕ :=
  x ^ 2 - x + 1

/-- Second MNT prime polynomial `q(x) = x ^ 2 + 1` (Equation `1.1`). -/
def mntPrimeQ (x : ℕ) : ℕ :=
  x ^ 2 + 1

/-- Every prime pair `(p, q) = (x ^ 2 - x + 1, x ^ 2 + 1)` from the MNT parameterisation with
`3 ≤ x` has `(4, 6)`-order reciprocity (Section 1.1, Equation `1.1`). -/
theorem mnt_hasOrderReciprocity {x : ℕ} (hx : 3 ≤ x)
    (hp : (mntPrimeP x).Prime) (hq : (mntPrimeQ x).Prime) :
    HasOrderReciprocity (mntPrimeP x) (mntPrimeQ x) 4 6 := by
  set p := mntPrimeP x
  set q := mntPrimeQ x
  have hp_def : p = x ^ 2 - x + 1 := rfl
  have hq_def : q = x ^ 2 + 1 := rfl
  have h2x_le : 2 * x ≤ x ^ 2 := by nlinarith
  have hp_gt3 : 3 < p := by omega
  have hq_gt2 : 2 < q := by omega
  have hp_ne_q : p ≠ q := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hx_lt_p : x < p := by omega
  -- Modulo q = x^2 + 1, x^2 = -1, so p = x^2 - x + 1 = -x and p^2 = -1.
  have hxq_sq : ((x : ZMod q) ^ 2) = -1 := by
    have h0 : ((x ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
      have hq0 : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
      simpa [hq_def] using hq0
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hp_mod_q : (p : ZMod q) = -(x : ZMod q) := by
    have hsub : x ≤ x ^ 2 := by omega
    have hcast : ((p : ℕ) : ZMod q) = ((x ^ 2 : ℕ) : ZMod q) - ((x : ℕ) : ZMod q) + 1 := by
      rw [hp_def, Nat.cast_add, Nat.cast_sub hsub, Nat.cast_one]
    push_cast at hcast
    rw [hcast, hxq_sq]
    ring
  have hp2_mod_q : ((p : ZMod q) ^ 2) = -1 := by
    rw [hp_mod_q, neg_sq, hxq_sq]
  have hp4_mod_q : ((p : ZMod q) ^ 4) = 1 := by
    calc
      ((p : ZMod q) ^ 4) = ((p : ZMod q) ^ 2) ^ 2 := by ring
      _ = (-1 : ZMod q) ^ 2 := by rw [hp2_mod_q]
      _ = 1 := neg_one_sq
  have hneg1_ne_one_q : (-1 : ZMod q) ≠ 1 := by
    intro h1
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      calc
        (2 : ZMod q) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self 1
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hord_q : orderOf (p : ZMod q) = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime hp4_mod_q fun l hl hl4 ↦ ?_
    have hl2 : l ∣ 2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from hl4)
    have hle : l ≤ 2 := Nat.le_of_dvd (by decide) hl2
    have hl_ge := hl.two_le
    have hl_eq : l = 2 := by omega
    rw [hl_eq]
    simpa [hp2_mod_q] using hneg1_ne_one_q
  -- Modulo p = x^2 - x + 1, x^2 - x + 1 = 0, so q = x^2 + 1 = x and q^3 = x^3 = -1.
  have hxp_quad : ((x : ZMod p) ^ 2) - (x : ZMod p) + 1 = 0 := by
    have hsub : x ≤ x ^ 2 := by omega
    have h0 : ((x ^ 2 - x + 1 : ℕ) : ZMod p) = 0 := by
      have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
      simpa [hp_def] using hp0
    rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_one] at h0
    push_cast at h0
    exact h0
  have hq_mod_p : (q : ZMod p) = (x : ZMod p) := by
    have hcast : ((q : ℕ) : ZMod p) = ((x : ZMod p) ^ 2) + 1 := by
      rw [hq_def]
      push_cast
      rfl
    linear_combination hcast + hxp_quad
  have hq3_mod_p : ((q : ZMod p) ^ 3) = -1 := by
    rw [hq_mod_p]
    linear_combination ((x : ZMod p) + 1) * hxp_quad
  have hq6_mod_p : ((q : ZMod p) ^ 6) = 1 := by
    calc
      ((q : ZMod p) ^ 6) = ((q : ZMod p) ^ 3) ^ 2 := by ring
      _ = (-1 : ZMod p) ^ 2 := by rw [hq3_mod_p]
      _ = 1 := neg_one_sq
  have hneg1_ne_one_p : (-1 : ZMod p) ≠ 1 := by
    intro h1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      calc
        (2 : ZMod p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hq2_ne_one_p : ((q : ZMod p) ^ 2) ≠ 1 := by
    intro h1
    have hq_eq_neg1 : (q : ZMod p) = -1 := by
      calc
        (q : ZMod p) = (q : ZMod p) * 1 := (mul_one _).symm
        _ = (q : ZMod p) * ((q : ZMod p) ^ 2) := by rw [h1]
        _ = (q : ZMod p) ^ 3 := by ring
        _ = -1 := hq3_mod_p
    have hx_add1 : ((x + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [← hq_mod_p, hq_eq_neg1]
      ring
    have hdvd : p ∣ x + 1 := (ZMod.natCast_eq_zero_iff (x + 1) p).mp hx_add1
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hp_eq : p = x ^ 2 - x + 1 := hp_def
    have hx_quad : 3 * x ≤ x ^ 2 := by nlinarith
    omega
  have hord_p : orderOf (q : ZMod p) = 6 := by
    refine orderOf_eq_of_pow_and_pow_div_prime hq6_mod_p fun l hl hl6 ↦ ?_
    rcases hl.dvd_mul.mp (show l ∣ 2 * 3 from hl6) with hl2 | hl3
    · have hl_eq : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hl2
      rw [hl_eq]
      simpa [hq3_mod_p] using hneg1_ne_one_p
    · have hl_eq : l = 3 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3
      rw [hl_eq]
      exact hq2_ne_one_p
  exact ⟨hp, hq, hp_ne_q, hord_q, hord_p⟩

/-- At the boundary parameter `x = 2`, `(mntPrimeP 2, mntPrimeQ 2) = (3, 5)` has `(4, 2)`-order
reciprocity rather than `(4, 6)`. -/
theorem mnt_small_case_two : HasOrderReciprocity (mntPrimeP 2) (mntPrimeQ 2) 4 2 := by
  refine ⟨by norm_num [mntPrimeP], by norm_num [mntPrimeQ], by decide, ?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun l hl hl4 ↦ ?_
    have hl2 : l ∣ 2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from hl4)
    have hle := Nat.le_of_dvd (by decide) hl2
    have hl_ge := hl.two_le
    have hleq : l = 2 := by omega
    rw [hleq]
    decide
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun l hl hl2 ↦ ?_
    have hleq : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hl2
    rw [hleq]
    decide

/-! ### 4. Example 1.2: `(p, q) = (620461, 15493)` and Relaxed `2`-Cycles -/

private lemma prime_15493 : Nat.Prime 15493 := by norm_num

private lemma prime_620461 : Nat.Prime 620461 := by norm_num

/-- The prime pair `(p, q) = (620461, 15493)` has `(12, 12)`-order reciprocity (Example 1.2). -/
theorem example_620461_15493_reciprocity : HasOrderReciprocity 620461 15493 12 12 := by
  refine ⟨prime_620461, prime_15493, by decide, ?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun l hl hl12 ↦ ?_
    rcases hl.dvd_mul.mp (show l ∣ 4 * 3 from hl12) with hl4 | hl3
    · have hl2 : l ∣ 2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from hl4)
      have hle := Nat.le_of_dvd (by decide) hl2
      have hl_ge := hl.two_le
      have hleq : l = 2 := by omega
      rw [hleq]
      decide
    · have hleq : l = 3 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3
      rw [hleq]
      decide
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun l hl hl12 ↦ ?_
    rcases hl.dvd_mul.mp (show l ∣ 4 * 3 from hl12) with hl4 | hl3
    · have hl2 : l ∣ 2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from hl4)
      have hle := Nat.le_of_dvd (by decide) hl2
      have hl_ge := hl.two_le
      have hleq : l = 2 := by omega
      rw [hleq]
      decide
    · have hleq : l = 3 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3
      rw [hleq]
      decide

/-- Hasse interval arithmetic for `E' / 𝔽_{15493}` in Example 1.2: every integer `N` satisfying
`|N - (15493 + 1)| ≤ 2 * √15493` lies in `[15246, 15742]`, which excludes `p = 620461`. -/
theorem example_15493_hasse_bounds (N : ℕ)
    (hhasse : |(N : ℝ) - (15493 + 1)| ≤ 2 * Real.sqrt 15493) :
    15246 ≤ N ∧ N ≤ 15742 := by
  have hsqrt_lt : Real.sqrt 15493 < (124.5 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have habs := abs_le.mp hhasse
  have hlow : (15245 : ℝ) < (N : ℝ) := by linarith
  have hhigh : (N : ℝ) < (15743 : ℝ) := by linarith
  have hlow_nat : 15245 < N := by exact_mod_cast hlow
  have hhigh_nat : N < 15743 := by exact_mod_cast hhigh
  exact ⟨by omega, by omega⟩

/-- Over `𝔽_{15493^2}`, the Hasse interval `[15493^2 + 1 - 2 * 15493, 15493^2 + 1 + 2 * 15493]`
equals `[240002064, 240064036]` and contains no multiple `h' * 620461` (`386 * 620461 = 239497946`
and `387 * 620461 = 240118407`; Example 1.2). -/
theorem example_15493_sq_hasse_bounds :
    15493 ^ 2 + 1 - 2 * 15493 = 240002064 ∧
    15493 ^ 2 + 1 + 2 * 15493 = 240064036 ∧
    386 * 620461 < 240002064 ∧
    240064036 < 387 * 620461 ∧
    ∀ h' : ℕ, ¬ (240002064 ≤ h' * 620461 ∧ h' * 620461 ≤ 240064036) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun h' ⟨h1, h2⟩ ↦ by omega⟩

/-- The elliptic curve `E / 𝔽_{620461} : y^2 = x^3 + 30984 x + 426966` from Example 1.2. -/
def exampleEllipticCurve620461 : WeierstrassCurve (ZMod 620461) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 30984
  a₆ := 426966

/-- `exampleEllipticCurve620461` is nonsingular over `𝔽_{620461}` (`Δ ≠ 0`). -/
theorem exampleEllipticCurve620461_isElliptic : exampleEllipticCurve620461.IsElliptic := by
  have : Fact (Nat.Prime 620461) := ⟨prime_620461⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  dsimp only [exampleEllipticCurve620461, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num
  intro h0
  have hdvd : 620461 ∣ 1982426916397248 :=
    (ZMod.natCast_eq_zero_iff 1982426916397248 620461).mp h0
  norm_num at hdvd

/-- Genus-2 Weil interval arithmetic and trace check for Example 1.2 (`q = 15493`, `p = 620461`):
every cofactor `h'` with `h' * p` in the genus-2 Weil interval `[(√q - 1)^4, (√q + 1)^4]` lies in
`{375, ..., 399}` (in particular `383 ∈ {374, ..., 399}` lies inside the interval), and the trace
`t = 620461 + 1 - 40 * 15493 = 742` satisfies `|t| ≤ 2 * √620461`. -/
theorem example_genus2_weil_cofactors :
    (∀ h' : ℕ,
      (Real.sqrt 15493 - 1) ^ 4 ≤ (h' * 620461 : ℝ) →
      (h' * 620461 : ℝ) ≤ (Real.sqrt 15493 + 1) ^ 4 →
      375 ≤ h' ∧ h' ≤ 399) ∧
    ((Real.sqrt 15493 - 1) ^ 4 ≤ (383 * 620461 : ℝ) ∧
      (383 * 620461 : ℝ) ≤ (Real.sqrt 15493 + 1) ^ 4) ∧
    (620461 + 1 - 40 * 15493 = 742 ∧ |(742 : ℝ)| ≤ 2 * Real.sqrt 620461) := by
  have hsqrt_q_gt : (124.47 : ℝ) < Real.sqrt 15493 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_q_lt : Real.sqrt 15493 < (124.48 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlow_q : (123.47 : ℝ) ^ 4 < (Real.sqrt 15493 - 1) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have hhigh_q : (Real.sqrt 15493 + 1) ^ 4 < (125.48 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  have hlow_q_up : (Real.sqrt 15493 - 1) ^ 4 < (123.48 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have hhigh_q_lo : (125.47 : ℝ) ^ 4 < (Real.sqrt 15493 + 1) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  norm_num at hlow_q hhigh_q hlow_q_up hhigh_q_lo
  have h383_lo : (90812685325761 / 390625 : ℝ) ≤ (383 * 620461 : ℝ) := by norm_num
  have h383_hi : (383 * 620461 : ℝ) ≤ (24783326133529681 / 100000000 : ℝ) := by norm_num
  have hsqrt_p_gt : (787.6 : ℝ) < Real.sqrt 620461 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨fun h' h1 h2 ↦ ?_, ⟨hlow_q_up.le.trans h383_lo, h383_hi.trans hhigh_q_lo.le⟩,
    ⟨by norm_num, ?_⟩⟩
  · have hcast1 : (374 : ℝ) < (h' : ℝ) := by nlinarith
    have hcast2 : (h' : ℝ) < (400 : ℝ) := by nlinarith
    have hnat1 : 374 < h' := by exact_mod_cast hcast1
    have hnat2 : h' < 400 := by exact_mod_cast hcast2
    exact ⟨by omega, by omega⟩
  · rw [abs_of_pos (by norm_num)]
    linarith

end Papers.arxiv_2608_03268
