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

public import Papers.arxiv_2608_03268.Defs

/-!
# Extremal Regimes and Open Questions on Order Reciprocity

This module formalizes Section 1.2 of Costello and Korpal, *On pairs of primes with small order
reciprocity* (`arXiv:2608.03268`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_03268.no_prime_pair_reciprocity_two_two`: nonexistence of prime pairs with
  `(2, 2)`-order reciprocity.
- `Papers.arxiv_2608_03268.no_prime_pair_reciprocity_sub_one_self`: disproof of literal
  `(p - 1, q - 1)`-order reciprocity (clarifying the index order `(q - 1, p - 1)` in Section 1.2).
- `Papers.arxiv_2608_03268.infinite_reciprocity_primitive_root_of_artin`,
  `Papers.arxiv_2608_03268.infinite_reciprocity_primitive_root_of_heathBrown`: infinitude of
  prime pairs `(p, q)` with `(q - 1, p - 1)`-order reciprocity under Artin's primitive root
  conjecture or Heath-Brown's three-prime progression property.
- `Papers.arxiv_2608_03268.OpenQuestion1`, `Papers.arxiv_2608_03268.OpenQuestion2`,
  `Papers.arxiv_2608_03268.OpenQuestion3`, `Papers.arxiv_2608_03268.OpenQuestion4`:
  formal statements of Open Questions 1–4 in Section 1.2.
- `Papers.arxiv_2608_03268.openQuestion1_implies_finite_twelve_twelve`,
  `Papers.arxiv_2608_03268.not_openQuestion4_implies_finite_in_box`: structural implications
  among Open Questions 1, 2, and 4.

## Source correspondence

- `arxiv.tex`:
  - Section 1.2, first claim & Footnote 2: `no_prime_pair_reciprocity_two_two`.
  - Section 1.2, second claim & Footnote 2: `no_prime_pair_reciprocity_sub_one_self`,
    `infinite_reciprocity_primitive_root_of_artin`,
    `infinite_reciprocity_primitive_root_of_heathBrown`.
  - Section 1.2, Open Questions 1–4: `OpenQuestion1`, `OpenQuestion2`, `OpenQuestion3`,
    `OpenQuestion4`, `openQuestion1_implies_finite_twelve_twelve`,
    `not_openQuestion4_implies_finite_in_box`.

## Formalization Notes

- Section 1.2 writes `(p - 1, q - 1)`-order reciprocity where Definition 1.1 assigns the first
  component to `ord_q(p) = q - 1` and the second to `ord_p(q) = p - 1`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03268

/-! ### 1. Nonexistence at `(2, 2)` and Literal `(p - 1, q - 1)` -/

private lemma prime_dvd_add_one_of_orderOf_eq_two {p q : ℕ} (_hp : p.Prime) (hq : q.Prime)
    (hord : orderOf (p : ZMod q) = 2) : q ∣ p + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hp2 : ((p : ZMod q) ^ 2) = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  have hp1 : (p : ZMod q) ≠ 1 := by
    intro h1
    have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 1) (by simpa using h1)
    omega
  have hprod : ((p : ZMod q) - 1) * ((p : ZMod q) + 1) = 0 := by
    linear_combination hp2
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · exact False.elim (hp1 (sub_eq_zero.mp hsub))
  · have hcast : ((p + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      exact hadd
    exact (ZMod.natCast_eq_zero_iff (p + 1) q).mp hcast

/-- There are no pairs of prime numbers `(p, q)` with `(2, 2)`-order reciprocity (Section 1.2). -/
theorem no_prime_pair_reciprocity_two_two :
    ¬ ∃ p q : ℕ, HasOrderReciprocity p q 2 2 := by
  rintro ⟨p, q, h⟩
  have hp := h.prime_left
  have hq := h.prime_right
  have hpq := h.ne
  have hq_dvd : q ∣ p + 1 := prime_dvd_add_one_of_orderOf_eq_two hp hq h.orderOf_right
  have hp_dvd : p ∣ q + 1 := prime_dvd_add_one_of_orderOf_eq_two hq hp h.orderOf_left
  have hq_le : q ≤ p + 1 := Nat.le_of_dvd (by omega) hq_dvd
  have hp_le : p ≤ q + 1 := Nat.le_of_dvd (by omega) hp_dvd
  have h2_q : 2 ∣ q - 1 := h.dvd_sub_one_right
  have h2_p : 2 ∣ p - 1 := h.dvd_sub_one_left
  have hp_ge2 := hp.two_le
  have hq_ge2 := hq.two_le
  omega

/-- Literal `(p - 1, q - 1)`-order reciprocity (`ord_q(p) = p - 1` and `ord_p(q) = q - 1`) has no
prime solutions `(p, q)`: divisibility `p - 1 ∣ q - 1` and `q - 1 ∣ p - 1` forces `p = q`,
contradicting `p ≠ q` (Section 1.2 index transposition; see `README.md#formalization-notes`). -/
theorem no_prime_pair_reciprocity_sub_one_self :
    ¬ ∃ p q : ℕ, HasOrderReciprocity p q (p - 1) (q - 1) := by
  rintro ⟨p, q, h⟩
  have h1 : p - 1 ∣ q - 1 := h.dvd_sub_one_right
  have h2 : q - 1 ∣ p - 1 := h.dvd_sub_one_left
  have heq_sub : p - 1 = q - 1 := Nat.dvd_antisymm h1 h2
  have hp2 := h.prime_left.two_le
  have hq2 := h.prime_right.two_le
  exact h.ne (by omega)

/-! ### 2. Infinitely Many Prime Pairs with `(q - 1, p - 1)`-Order Reciprocity -/

private lemma not_isSquare_two_int : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨r, hr⟩
  have habs : 2 = r.natAbs * r.natAbs := by
    have h1 := congr_arg Int.natAbs hr
    simpa [Int.natAbs_mul] using h1
  rcases Nat.prime_two.eq_one_or_self_of_dvd r.natAbs ⟨r.natAbs, habs⟩ with h1 | h2
  · rw [h1] at habs
    omega
  · rw [h2] at habs
    omega

/-- Assuming Artin's primitive root conjecture (`Int.ArtinPrimitiveRootConjecture`), there exist
infinitely many pairs of distinct primes `(p, q)` with `(q - 1, p - 1)`-order reciprocity
(`ord_q(p) = q - 1` and `ord_p(q) = p - 1`), instantiated along `q = 2` and odd primes `p` modulo
which `2` is a primitive root. -/
theorem infinite_reciprocity_primitive_root_of_artin (hArtin : Int.ArtinPrimitiveRootConjecture) :
    {pair : ℕ × ℕ | HasOrderReciprocity pair.1 pair.2 (pair.2 - 1) (pair.1 - 1)}.Infinite := by
  have h2 : Int.IsArtinPrimitiveRoot 2 := hArtin 2 (by decide) not_isSquare_two_int
  have hinf_odd : {p : ℕ | p.Prime ∧ p ≠ 2 ∧ orderOf ((2 : ℤ) : ZMod p) = p - 1}.Infinite := by
    refine (h2.sdiff (Set.finite_singleton 2)).mono fun p hp ↦ ?_
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hp ⊢
    exact ⟨hp.1.1, hp.2, hp.1.2⟩
  refine (hinf_odd.image (f := fun p ↦ (p, 2)) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)).mono ?_
  rintro _ ⟨p, ⟨hp, hp2, hord2⟩, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hmod2 : (p : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    have h20 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h20, zero_mul, zero_add]
  refine ⟨hp, Nat.prime_two, hp2, ?_, ?_⟩
  · rw [hmod2, orderOf_one]
  · simpa using hord2

/-- Assuming Heath-Brown's three-prime progression property (`Nat.HeathBrownThreePrimesProperty`),
there exist infinitely many pairs of distinct primes `(p, q)` with `(q - 1, p - 1)`-order
reciprocity (`ord_q(p) = q - 1` and `ord_p(q) = p - 1`; Section 1.2). -/
theorem infinite_reciprocity_primitive_root_of_heathBrown
    (hHB : Nat.HeathBrownThreePrimesProperty) :
    {pair : ℕ × ℕ | HasOrderReciprocity pair.1 pair.2 (pair.2 - 1) (pair.1 - 1)}.Infinite := by
  refine hHB.infinite_mutual_primitive_root_primes.mono fun pair h ↦ ?_
  simp only [Set.mem_ofPred_eq] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### 3. Open Questions 1–4 (Section 1.2) -/

/-- **Open Question 1** (Section 1.2): Is `(620461, 15493)` (up to swapping the pair) the only
prime pair with `(12, 12)`-order reciprocity? -/
def OpenQuestion1 : Prop :=
  ∀ p q : ℕ, HasOrderReciprocity p q 12 12 →
    (p = 620461 ∧ q = 15493) ∨ (p = 15493 ∧ q = 620461)

/-- **Open Question 2** (Section 1.2): Are there fixed values `(k, k')` with `min k k' > 4` for
which infinitely many prime pairs have `(k, k')`-order reciprocity? -/
def OpenQuestion2 : Prop :=
  ∃ k k' : ℕ, 4 < min k k' ∧ {pair : ℕ × ℕ | HasOrderReciprocity pair.1 pair.2 k k'}.Infinite

/-- **Open Question 3** (Section 1.2): Are there fixed values `(k, k')` with `min k k' > 2` for
which no prime pairs have `(k, k')`-order reciprocity? -/
def OpenQuestion3 : Prop :=
  ∃ k k' : ℕ, 2 < min k k' ∧ ¬ ∃ p q : ℕ, HasOrderReciprocity p q k k'

/-- **Open Question 4** (Section 1.2): Are there any cryptographically large prime pairs
(`2 ^ 160 ≤ p, q`) with small `(k, k')`-order reciprocity (`5 ≤ k, k' ≤ 50`)? -/
def OpenQuestion4 : Prop :=
  ∃ p q k k' : ℕ,
    IsCryptographicallyLargePrime p ∧ IsCryptographicallyLargePrime q ∧
    IsInterestingSmallOrder k ∧ IsInterestingSmallOrder k' ∧
    HasOrderReciprocity p q k k'

/-- If `OpenQuestion1` holds, the set of prime pairs with `(12, 12)`-order reciprocity is finite
(of size at most `2`). -/
theorem openQuestion1_implies_finite_twelve_twelve (hq1 : OpenQuestion1) :
    {pair : ℕ × ℕ | HasOrderReciprocity pair.1 pair.2 12 12}.Finite := by
  refine ((Set.finite_singleton (15493, 620461)).insert (620461, 15493)).subset fun pair hp ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff] at hp ⊢
  exact hq1 pair.1 pair.2 hp

private lemma le_pow_sub_one_of_orderOf_eq {a b k : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) (hk : orderOf (a : ZMod b) = k) : b ≤ a ^ k - 1 := by
  have hmod : a ^ k ≡ 1 [MOD b] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [← hk, pow_orderOf_eq_one]
  have hdvd : b ∣ a ^ k - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow k a ha.pos)).mp hmod.symm
  have hpos : 0 < a ^ k - 1 := by
    have : Fact b.Prime := ⟨hb⟩
    have ha0 : (a : ZMod b) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hab ((Nat.prime_dvd_prime_iff_eq hb ha).mp hd).symm
    have hb1 : 0 < b - 1 := by
      have := hb.one_lt
      omega
    have hk_pos : 0 < k := by
      rw [← hk]
      exact orderOf_pos_iff.mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨b - 1, hb1, ZMod.pow_card_sub_one_eq_one ha0⟩)
    have ha2 : 2 ≤ a := ha.two_le
    have hpow2 : 2 ≤ a ^ k := le_trans ha2 (Nat.le_self_pow hk_pos.ne' a)
    omega
  exact Nat.le_of_dvd hpos hdvd

/-- If `OpenQuestion4` is false, then for every fixed `(k, k')` with `5 ≤ k, k' ≤ 50`, only
finitely many prime pairs have `(k, k')`-order reciprocity. -/
theorem not_openQuestion4_implies_finite_in_box (hnq4 : ¬ OpenQuestion4)
    {k k' : ℕ} (hk : IsInterestingSmallOrder k) (hk' : IsInterestingSmallOrder k') :
    {pair : ℕ × ℕ | HasOrderReciprocity pair.1 pair.2 k k'}.Finite := by
  let B : ℕ := 2 ^ 160
  let M : ℕ := max B (B ^ max k k')
  refine ((Finset.Iic M ×ˢ Finset.Iic M).finite_toSet).subset fun ⟨p, q⟩ hpq ↦ ?_
  simp only [Finset.coe_product, Finset.coe_Iic, Set.mem_prod, Set.mem_Iic,
    Set.mem_ofPred_eq] at hpq ⊢
  have hnot_both : ¬ (B ≤ p ∧ B ≤ q) := fun ⟨hpB, hqB⟩ ↦
    hnq4 ⟨p, q, k, k', ⟨hpq.prime_left, hpB⟩, ⟨hpq.prime_right, hqB⟩, hk, hk', hpq⟩
  have hq_le_pk : q ≤ p ^ k := by
    have := le_pow_sub_one_of_orderOf_eq hpq.prime_left hpq.prime_right hpq.ne hpq.orderOf_right
    omega
  have hp_le_qk' : p ≤ q ^ k' := by
    have := le_pow_sub_one_of_orderOf_eq hpq.prime_right hpq.prime_left hpq.ne.symm hpq.orderOf_left
    omega
  by_cases hpB : p ≤ B
  · refine ⟨le_trans hpB (le_max_left _ _), ?_⟩
    have hpk : p ^ k ≤ B ^ max k k' :=
      le_trans (Nat.pow_le_pow_left hpB k) (Nat.pow_le_pow_right (by positivity) (le_max_left k k'))
    exact le_trans (le_trans hq_le_pk hpk) (le_max_right _ _)
  · push Not at hpB
    have hqB : q ≤ B := by
      by_contra hq_gt
      push Not at hq_gt
      exact hnot_both ⟨hpB.le, hq_gt.le⟩
    refine ⟨?_, le_trans hqB (le_max_left _ _)⟩
    have hqk' : q ^ k' ≤ B ^ max k k' :=
      le_trans (Nat.pow_le_pow_left hqB k')
        (Nat.pow_le_pow_right (by positivity) (le_max_right k k'))
    exact le_trans (le_trans hp_le_qk' hqk') (le_max_right _ _)

end Papers.arxiv_2608_03268
