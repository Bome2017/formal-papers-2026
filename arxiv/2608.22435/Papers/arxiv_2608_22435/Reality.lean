module

/- Source paper attribution (adapted work):
   Adapted from: Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto,
   "Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$", arXiv:2608.22435 (2026-08-23),
   https://arxiv.org/abs/2608.22435.
   Copyright (c) 2026 Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade
   Roberto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2608_22435.Basic

import Mathlib.NumberTheory.SumFourSquares

/-!
# Real Reducedness, Formal Reality, and the Invertible Part `U(n)` of `M(n)`

This module establishes the non-reality classification theorems for the Marshall quotients
`M(n) = Papers.arxiv_2608_22435.MarshallQuotient n` (`n ≥ 1`) and analyzes the
invertible-plus-zero subset `U(n) = Papers.arxiv_2608_22435.MarshallQuotient.unitPart n`:

1. **Local two-squares obstruction**: for every prime `p`, there exist nonzero residues
   `u, v : ZMod p` such that `u ^ 2 + v ^ 2` is not a nonzero square in `ZMod p`.
2. **Failure of real reducedness and formal reality**: `M(n)` is never real reduced for any
   `n ≥ 1`, and `M(n)` is never formally real for any `n ≥ 2`.
3. **Submultiring and hyperfield classification of `U(n)`**: `U(n)` is a submultiring of `M(n)` if
   and only if `n = 1` or `n` is prime, is an induced hyperfield if and only if `n` is prime, and
   is never a real reduced multiring or induced real reduced `KrasnerHyperfield`.

## Main declarations

- `Papers.arxiv_2608_22435.exists_sq_add_sq_not_nonzero_sq`,
  `Papers.arxiv_2608_22435.exists_sq_add_sq_eq_zero_or_not_isSquare`: local prime obstruction
  showing that some sum of two nonzero squares in `ZMod p` is not a nonzero square.
- `Papers.arxiv_2608_22435.MarshallQuotient.not_isRealReduced`: failure of
  `Multiring.IsRealReduced` on `MarshallQuotient n` for every `n ≥ 1`.
- `Papers.arxiv_2608_22435.MarshallQuotient.not_isFormallyReal`: failure of
  `Multiring.IsFormallyReal` on `MarshallQuotient n` for every `n ≥ 2`.
- `Papers.arxiv_2608_22435.MarshallQuotient.isSubmultiring_unitPart_iff`: characterization of
  when `unitPart n` is a submultiring (`n = 1 ∨ Nat.Prime n`).
- `Papers.arxiv_2608_22435.MarshallQuotient.isInducedHyperfield_unitPart_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.isHyperfieldSubmultiring_unitPart_iff`:
  characterization of when `unitPart n` carries an induced `KrasnerHyperfield` structure
  (`Nat.Prime n`).
- `Papers.arxiv_2608_22435.MarshallQuotient.not_isRealReduced_unitPart`,
  `Papers.arxiv_2608_22435.MarshallQuotient.not_isInducedRealReducedHyperfield_unitPart`: failure
  of real reducedness on `unitPart n` both as a submultiring and as an induced `KrasnerHyperfield`.

## Source correspondence

- Source paper: `new-version.tex` (`arXiv:2608.22435`):
  - `\label{lem:two-squares-local}`:
    `Papers.arxiv_2608_22435.exists_sq_add_sq_not_nonzero_sq`,
    `Papers.arxiv_2608_22435.exists_sq_add_sq_eq_zero_or_not_isSquare`.
  - `\label{teo:not-real-reduced}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.not_isRealReduced`.
  - `\label{teo:not-formally-real}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.not_isFormallyReal`.
  - `\label{teo:unit-submultiring}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.isSubmultiring_unitPart_iff`.
  - `\label{cor:unit-hyperfield}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.isInducedHyperfield_unitPart_iff`,
    `Papers.arxiv_2608_22435.MarshallQuotient.isHyperfieldSubmultiring_unitPart_iff`.
  - `\label{cor:unit-not-real-reduced}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.not_isRealReduced_unitPart`,
    `Papers.arxiv_2608_22435.MarshallQuotient.not_isInducedRealReducedHyperfield_unitPart`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22435

/-! ### Section 1: Local Two-Squares Obstruction in `ZMod p` -/

/-- For every prime `p`, there exist nonzero residues `u, v : ZMod p` such that `u ^ 2 + v ^ 2`
is not the square of any nonzero residue in `ZMod p`. -/
theorem exists_sq_add_sq_not_nonzero_sq {p : ℕ} (hp : Nat.Prime p) :
    ∃ u v : ZMod p, u ≠ 0 ∧ v ≠ 0 ∧ ¬ ∃ w : ZMod p, w ≠ 0 ∧ w ^ 2 = u ^ 2 + v ^ 2 := by
  classical
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let Q : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x)
  have h1Q : (1 : ZMod p) ∈ Q := by
    simp [Q, one_ne_zero, IsSquare.one]
  have hnot : ¬ ∀ x ∈ Q, 1 + x ∈ Q := by
    intro hclosed
    have himg_sub : Q.image (1 + ·) ⊆ Q := Finset.image_subset_iff.mpr hclosed
    have hcard : Q.card ≤ (Q.image (1 + ·)).card := by
      rw [Finset.card_image_of_injective Q (add_right_injective 1)]
    have himg_eq : Q.image (1 + ·) = Q := Finset.eq_of_subset_of_card_le himg_sub hcard
    have h1_img : (1 : ZMod p) ∈ Q.image (1 + ·) := by rw [himg_eq]; exact h1Q
    rcases Finset.mem_image.mp h1_img with ⟨x, hxQ, hx1⟩
    have hx0 : x = 0 := add_eq_left.mp hx1
    have h0Q : (0 : ZMod p) ∈ Q := hx0 ▸ hxQ
    simp [Q] at h0Q
  push Not at hnot
  rcases hnot with ⟨x, hxQ, hx1Q⟩
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hxQ hx1Q
  rcases hxQ with ⟨hx0, hx_sq⟩
  obtain ⟨v, rfl⟩ := (isSquare_iff_exists_sq x).mp hx_sq
  have hv0 : v ≠ 0 := fun h ↦ hx0 (by simp [h])
  refine ⟨1, v, one_ne_zero, hv0, ?_⟩
  rintro ⟨w, hw0, hw2⟩
  apply hx1Q
  rw [one_pow] at hw2
  rw [← hw2]
  exact ⟨pow_ne_zero 2 hw0, ⟨w, sq w⟩⟩

/-- Equivalent `IsSquare` formulation of `exists_sq_add_sq_not_nonzero_sq`: for every prime `p`,
there exist nonzero `u, v : ZMod p` such that `u ^ 2 + v ^ 2 = 0` or
`¬ IsSquare (u ^ 2 + v ^ 2)`. -/
theorem exists_sq_add_sq_eq_zero_or_not_isSquare {p : ℕ} (hp : Nat.Prime p) :
    ∃ u v : ZMod p, u ≠ 0 ∧ v ≠ 0 ∧ (u ^ 2 + v ^ 2 = 0 ∨ ¬ IsSquare (u ^ 2 + v ^ 2)) := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, hu, hv, huv⟩ := exists_sq_add_sq_not_nonzero_sq hp
  refine ⟨u, v, hu, hv, ?_⟩
  by_cases hzero : u ^ 2 + v ^ 2 = 0
  · exact .inl hzero
  · refine .inr fun hsq ↦ ?_
    obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq (u ^ 2 + v ^ 2)).mp hsq
    have hw0 : w ≠ 0 := fun h ↦ hzero (by rw [hw, h, zero_pow (by decide)])
    exact huv ⟨w, hw0, hw.symm⟩

namespace MarshallQuotient

/-! ### Section 2: Failure of Real Reducedness and Formal Reality on `M(n)` -/

private lemma exists_prime_sq_dvd_of_not_squarefree {n : ℕ} (hn0 : n ≠ 0)
    (hnsqf : ¬ Squarefree n) : ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ∣ n := by
  have hnot : ¬ ∀ x : ℕ, x * x ∣ n → IsUnit x := hnsqf
  push Not at hnot
  rcases hnot with ⟨x, hxx, hx_not_unit⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_dvd_iff] at hxx
    exact hn0 hxx
  have hx1 : x ≠ 1 := fun h ↦ hx_not_unit (h ▸ isUnit_one)
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
  exact ⟨p, hp, by rw [sq]; exact (mul_dvd_mul hpx hpx).trans hxx⟩

private lemma exists_mem_hadd_one_one_ne_one_of_prime {p : ℕ} (hp : Nat.Prime p) :
    ∃ q : MarshallQuotient p, q ∈ HyperAdd.hadd (1 : MarshallQuotient p) 1 ∧ q ≠ 1 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, hu, hv, huv⟩ := exists_sq_add_sq_not_nonzero_sq hp
  have hu_unit : IsUnit u := hu.isUnit
  have hv_unit : IsUnit v := hv.isUnit
  refine ⟨mk p (u ^ 2 + v ^ 2), ?_, ?_⟩
  · exact mem_hadd_mk_iff.mpr ⟨hu_unit.unit, hv_unit.unit, 1, by simp⟩
  · intro hmk
    rw [← mk_one p, mk_eq_mk_iff] at hmk
    obtain ⟨w, hw⟩ := hmk
    exact huv ⟨(w : ZMod p), w.isUnit.ne_zero, by simpa only [one_mul] using hw.symm⟩

/-- For every positive integer `n`, the Marshall quotient `MarshallQuotient n` is not a real
reduced multiring. -/
theorem not_isRealReduced (n : ℕ) [NeZero n] : ¬ Multiring.IsRealReduced (MarshallQuotient n) := by
  intro hRR
  rcases hRR with ⟨h10, hcube, hadd_sq, _⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hsub : Subsingleton (MarshallQuotient 1) := subsingleton_iff.mpr rfl
    exact h10 (Subsingleton.elim 1 0)
  · have hn0 : n ≠ 0 := NeZero.ne n
    by_cases hsqf : Squarefree n
    · by_cases h2n : 2 ∣ n
      · have hmem : mk n (2 : ZMod n) ∈ HyperAdd.hadd (1 : MarshallQuotient n) 1 := by
          simpa only [one_add_one_eq_two, mk_one] using mk_add_mem_hadd n 1 1
        have heq1 : mk n (2 : ZMod n) = mk n 1 :=
          hadd_sq 1 1 (mk n (2 : ZMod n)) (by simpa only [one_pow, mul_one] using hmem)
        have hgcd : Nat.gcd (2 : ZMod n).val n = Nat.gcd (1 : ZMod n).val n :=
          gcd_val_eq_of_mk_eq heq1
        have hgcd2 : Nat.gcd (2 : ZMod n).val n = 2 := by
          rw [← Nat.cast_two, ZMod.val_natCast, ← Nat.gcd_rec n 2, Nat.gcd_comm,
            Nat.gcd_eq_left h2n]
        have hgcd1 : Nat.gcd (1 : ZMod n).val n = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, ← Nat.gcd_rec n 1, Nat.gcd_comm,
            Nat.gcd_one_left]
        omega
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨u, v, hu, hv, huv⟩ := exists_sq_add_sq_not_nonzero_sq hp
        have hp_fact : Fact p.Prime := ⟨hp⟩
        let m : ℕ := n / p
        have hpm : p * m = n := Nat.mul_div_cancel' hpn
        have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun hdiv ↦
          hp.not_isUnit (hsqf p (by rw [← hpm]; exact mul_dvd_mul_left p hdiv))
        let e : ZMod n ≃+* ZMod p × ZMod m :=
          (ZMod.ringEquivCongr hpm).symm.trans (ZMod.chineseRemainder hcop)
        have ha₀ : IsUnit (e.symm (u, (1 : ZMod m))) :=
          (Prod.isUnit_iff.mpr ⟨hu.isUnit, isUnit_one⟩).map e.symm.toRingHom
        have hb₀ : IsUnit (e.symm (v, (1 : ZMod m))) :=
          (Prod.isUnit_iff.mpr ⟨hv.isUnit, isUnit_one⟩).map e.symm.toRingHom
        let a : (ZMod n)ˣ := ha₀.unit
        let b : (ZMod n)ˣ := hb₀.unit
        let c : ZMod n := (a : ZMod n) ^ 2 + (b : ZMod n) ^ 2
        have hmem : mk n c ∈ HyperAdd.hadd (1 : MarshallQuotient n) 1 :=
          mem_hadd_mk_iff.mpr ⟨a, b, 1, by simp [c]⟩
        have heq1 : mk n c = mk n 1 :=
          hadd_sq 1 1 (mk n c) (by simpa only [one_pow, mul_one] using hmem)
        obtain ⟨w, hw⟩ := mk_eq_mk_iff.mp heq1
        have hec : (e c).1 = u ^ 2 + v ^ 2 := by
          have ha_val : (a : ZMod n) = e.symm (u, (1 : ZMod m)) := rfl
          have hb_val : (b : ZMod n) = e.symm (v, (1 : ZMod m)) := rfl
          simp [c, ha_val, hb_val]
        have hew : (e (1 * (w : ZMod n) ^ 2)).1 = ((e (w : ZMod n)).1) ^ 2 := by
          simp
        have hw1_unit : IsUnit (e (w : ZMod n)).1 :=
          (Prod.isUnit_iff.mp (w.isUnit.map e.toRingHom)).1
        refine huv ⟨(e (w : ZMod n)).1, hw1_unit.ne_zero, ?_⟩
        rw [← hew, ← hw, hec]
    · obtain ⟨p, hp, hp2n⟩ := exists_prime_sq_dvd_of_not_squarefree hn0 hsqf
      have hpow3 : mk n ((p : ZMod n) ^ 3) = mk n (p : ZMod n) := by
        simpa only [mk_pow] using hcube (mk n (p : ZMod n))
      have hgcd : Nat.gcd ((p : ZMod n) ^ 3).val n = Nat.gcd (p : ZMod n).val n :=
        gcd_val_eq_of_mk_eq hpow3
      have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2n
      have hgcd_p : Nat.gcd (p : ZMod n).val n = p := by
        rw [ZMod.val_natCast, ← Nat.gcd_rec n p, Nat.gcd_comm, Nat.gcd_eq_left hpn]
      have hgcd_p3 : Nat.gcd ((p : ZMod n) ^ 3).val n = Nat.gcd (p ^ 3) n := by
        rw [← Nat.cast_pow, ZMod.val_natCast, ← Nat.gcd_rec n (p ^ 3), Nat.gcd_comm]
      have hp2_dvd : p ^ 2 ∣ Nat.gcd (p ^ 3) n :=
        Nat.dvd_gcd (pow_dvd_pow p (by decide : 2 ≤ 3)) hp2n
      rw [← hgcd_p3, hgcd, hgcd_p] at hp2_dvd
      have hp2_le : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2_dvd
      have hp_lt : p < p ^ 2 := by
        simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
      exact absurd hp2_le (not_le_of_gt hp_lt)

/-- For every integer `n ≥ 2`, the Marshall quotient `MarshallQuotient n` is not formally real. -/
theorem not_isFormallyReal {n : ℕ} (hn : 2 ≤ n) : ¬ Multiring.IsFormallyReal (MarshallQuotient n) :=
  fun hFR ↦ by
  obtain ⟨x₁, x₂, x₃, x₄, hsum⟩ := Nat.sum_four_squares (n - 1)
  let a₁ : ZMod n := (x₁ : ZMod n) ^ 2
  let a₂ : ZMod n := (x₂ : ZMod n) ^ 2
  let a₃ : ZMod n := (x₃ : ZMod n) ^ 2
  let a₄ : ZMod n := (x₄ : ZMod n) ^ 2
  have hcast : a₁ + (a₂ + (a₃ + a₄)) = (-1 : ZMod n) := by
    have hnat : ((x₁ ^ 2 + (x₂ ^ 2 + (x₃ ^ 2 + x₄ ^ 2)) : ℕ) : ZMod n) =
        ((n - 1 : ℕ) : ZMod n) := by
      congr 1
      omega
    have hsub : ((n - 1 : ℕ) : ZMod n) = (-1 : ZMod n) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
    simpa only [a₁, a₂, a₃, a₄, Nat.cast_add, Nat.cast_pow] using hnat.trans hsub
  have h34 : mk n (a₃ + a₄) ∈ HyperAdd.hadd (mk n a₃) (mk n a₄) := mk_add_mem_hadd n a₃ a₄
  have h234 : mk n (a₂ + (a₃ + a₄)) ∈ haddLeft (mk n a₂) (HyperAdd.hadd (mk n a₃) (mk n a₄)) :=
    mem_haddLeft_iff.mpr ⟨mk n (a₃ + a₄), h34, mk_add_mem_hadd n a₂ (a₃ + a₄)⟩
  have h1234 : mk n (a₁ + (a₂ + (a₃ + a₄))) ∈
      haddList [mk n a₁, mk n a₂, mk n a₃, mk n a₄] := by
    rw [haddList_cons_cons, haddList_cons_cons, haddList_cons_cons, haddList_singleton,
      haddLeft_singleton]
    exact mem_haddLeft_iff.mpr
      ⟨mk n (a₂ + (a₃ + a₄)), h234, mk_add_mem_hadd n a₁ (a₂ + (a₃ + a₄))⟩
  rw [hcast, ← neg_mk, mk_one] at h1234
  refine Multiring.isFormallyReal_iff.mp hFR [mk n a₁, mk n a₂, mk n a₃, mk n a₄] ?_ h1234
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨mk n x₁, (mk_pow n x₁ 2).symm⟩
  · exact ⟨mk n x₂, (mk_pow n x₂ 2).symm⟩
  · exact ⟨mk n x₃, (mk_pow n x₃ 2).symm⟩
  · exact ⟨mk n x₄, (mk_pow n x₄ 2).symm⟩

/-! ### Section 3: Invertible Part `U(n)` as a Submultiring and Hyperfield -/

private lemma unitPart_eq_univ_of_eq_one_or_prime {n : ℕ} (hn : n = 1 ∨ Nat.Prime n) :
    unitPart n = Set.univ := by
  rcases hn with rfl | hp
  · refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
    have hsub : Subsingleton (MarshallQuotient 1) := subsingleton_iff.mpr rfl
    rw [Subsingleton.elim q 0]
    exact zero_mem_unitPart 1
  · have hp_fact : Fact n.Prime := ⟨hp⟩
    refine Set.eq_univ_iff_forall.mpr (MarshallQuotient.ind fun a ↦ ?_)
    rw [mem_unitPart_mk_iff]
    rcases eq_or_ne a 0 with rfl | ha
    · exact .inr rfl
    · exact .inl ha.isUnit

/-- The invertible-plus-zero subset `MarshallQuotient.unitPart n` (`n ≠ 0`) is a submultiring of
`MarshallQuotient n` if and only if `n = 1` or `n` is prime. -/
theorem isSubmultiring_unitPart_iff (n : ℕ) [NeZero n] :
    Multiring.IsSubmultiring (unitPart n) ↔ n = 1 ∨ Nat.Prime n := by
  constructor
  · intro hS
    by_contra hn_not
    have hn0 : n ≠ 0 := NeZero.ne n
    have hn1 : n ≠ 1 := fun h ↦ hn_not (.inl h)
    have hn_not_prime : ¬ Nat.Prime n := fun h ↦ hn_not (.inr h)
    by_cases h2n : 2 ∣ n
    · have h2le : 2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2n
      have h2lt : 2 < n := lt_of_le_of_ne h2le fun h ↦ hn_not_prime (h ▸ Nat.prime_two)
      have hmem : mk n (2 : ZMod n) ∈ HyperAdd.hadd (1 : MarshallQuotient n) 1 := by
        simpa only [one_add_one_eq_two, mk_one] using mk_add_mem_hadd n 1 1
      have h2U : mk n (2 : ZMod n) ∈ unitPart n :=
        hS.2.2.2.2 (one_mem_unitPart n) (one_mem_unitPart n) hmem
      rcases mem_unitPart_mk_iff.mp h2U with hunit | hzero
      · have hcop : Nat.Coprime 2 n := (ZMod.isUnit_iff_coprime 2 n).mp hunit
        have h2dvd1 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2n
        omega
      · have hn_dvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp hzero
        have hn_le : n ≤ 2 := Nat.le_of_dvd (by decide) hn_dvd
        omega
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      let α : ℕ := n.factorization p
      have hα : 1 ≤ α := (hp.dvd_iff_one_le_factorization hn0).mp hpn
      let q : ℕ := p ^ α
      let m : ℕ := n / p ^ α
      have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : q.Coprime m :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0)).pow_left α
      let e : ZMod n ≃+* ZMod q × ZMod m :=
        (ZMod.ringEquivCongr hqm).symm.trans (ZMod.chineseRemainder hcop)
      have hpm1_cop : (p - 1).Coprime p := Nat.coprime_comm.mp <| hp.coprime_iff_not_dvd.mpr <|
        Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos Nat.one_pos)
      have hpm1_unit : IsUnit ((p - 1 : ℕ) : ZMod q) :=
        (ZMod.isUnit_iff_coprime (p - 1) q).mpr (hpm1_cop.pow_right α)
      let b : ZMod n := e.symm (((p - 1 : ℕ) : ZMod q), (1 : ZMod m))
      have hb_unit : IsUnit b :=
        (Prod.isUnit_iff.mpr ⟨hpm1_unit, isUnit_one⟩).map e.symm.toRingHom
      have hbU : mk n b ∈ unitPart n := mem_unitPart_mk_iff.mpr (.inl hb_unit)
      let c : ZMod n := 1 + b
      have hcU : mk n c ∈ unitPart n :=
        hS.2.2.2.2 (one_mem_unitPart n) hbU (mk_add_mem_hadd n 1 b)
      have hec : e c = ((p : ZMod q), (2 : ZMod m)) := by
        have h1pm1 : (1 : ZMod q) + ((p - 1 : ℕ) : ZMod q) = (p : ZMod q) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hp.pos]
        ext
        · simp [c, b, h1pm1]
        · simp [c, b, one_add_one_eq_two]
      rcases mem_unitPart_mk_iff.mp hcU with hunit | hzero
      · have hp_unit : IsUnit (p : ZMod q) := by
          have hprod := Prod.isUnit_iff.mp (hunit.map e.toRingHom)
          change IsUnit (e c).1 ∧ IsUnit (e c).2 at hprod
          rw [hec] at hprod
          exact hprod.1
        have hcop_pq : p.Coprime q := (ZMod.isUnit_iff_coprime p q).mp hp_unit
        have hpdvd1 : p ∣ 1 :=
          hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))
        exact hp.not_dvd_one hpdvd1
      · have hec0 : e c = 0 := by rw [hzero, map_zero]
        rw [hec] at hec0
        have hpq0 : (p : ZMod q) = 0 := congrArg Prod.fst hec0
        have h2m0 : (2 : ZMod m) = 0 := congrArg Prod.snd hec0
        by_cases hm1 : m = 1
        · have hnq : n = q := by rw [← hqm, hm1, mul_one]
          have hα_ne1 : α ≠ 1 := fun h ↦ hn_not_prime (by simpa [hnq, q, h] using hp)
          have h2α : 2 ≤ α := by omega
          have hqdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hpq0
          have hqle : p ^ α ≤ p := Nat.le_of_dvd hp.pos hqdvd
          have hplt : p < p ^ α := by
            simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < α)
          exact absurd hqle (not_le_of_gt hplt)
        · have hm0 : m ≠ 0 := fun h ↦ hn0 (by rw [← hqm, h, mul_zero])
          have hmdvdn : m ∣ n := ⟨q, by rw [mul_comm, hqm]⟩
          have hm_not_2 : m ≠ 2 := fun h ↦ h2n (h ▸ hmdvdn)
          have hm2 : 2 ≤ m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
          have h2ltm : 2 < m := lt_of_le_of_ne hm2 hm_not_2.symm
          have hmdvd2 : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2m0
          have hmle2 : m ≤ 2 := Nat.le_of_dvd (by decide) hmdvd2
          exact absurd hmle2 (not_le_of_gt h2ltm)
  · intro hn
    rw [unitPart_eq_univ_of_eq_one_or_prime hn]
    exact Multiring.IsSubmultiring.univ

/-- The invertible-plus-zero subset `MarshallQuotient.unitPart n` (`n ≠ 0`) is an induced hyperfield
inside `MarshallQuotient n` if and only if `n` is prime. -/
theorem isInducedHyperfield_unitPart_iff (n : ℕ) [NeZero n] :
    Multiring.IsInducedHyperfield (unitPart n) ↔ Nat.Prime n := by
  rw [Multiring.isInducedHyperfield_iff, isSubmultiring_unitPart_iff n]
  constructor
  · rintro ⟨rfl | hp, h10, _⟩
    · have hsub : Subsingleton (MarshallQuotient 1) := subsingleton_iff.mpr rfl
      exact absurd (Subsingleton.elim (1 : MarshallQuotient 1) 0) h10
    · exact hp
  · intro hp
    have hnontriv : Nontrivial (MarshallQuotient n) := nontrivial_of_two_le hp.two_le
    refine ⟨.inr hp, one_ne_zero, fun x hx hx0 ↦ ?_⟩
    rcases mem_unitPart_iff.mp hx with hunit | rfl
    · obtain ⟨u, rfl⟩ := hunit
      exact ⟨((u⁻¹ : (MarshallQuotient n)ˣ) : MarshallQuotient n),
        mem_unitPart_iff.mpr (.inl (Units.isUnit u⁻¹)), Units.mul_inv u⟩
    · exact absurd rfl hx0

/-- The invertible-plus-zero subset `MarshallQuotient.unitPart n` (`n ≠ 0`) is a submultiring
carrying a `KrasnerHyperfield` structure extending the induced submultiring operations if and only
if `n` is prime. -/
theorem isHyperfieldSubmultiring_unitPart_iff (n : ℕ) [NeZero n] :
    (∃ hS : Multiring.IsSubmultiring (unitPart n),
      ∃ hK : KrasnerHyperfield hS.toSubmultiring,
        hK.toHyperAdd = (inferInstance : HyperAdd hS.toSubmultiring) ∧
          hK.toZero = (inferInstance : Zero hS.toSubmultiring) ∧
          hK.toOne = (inferInstance : One hS.toSubmultiring) ∧
          hK.toNeg = (inferInstance : Neg hS.toSubmultiring) ∧
          hK.toMul = (inferInstance : Mul hS.toSubmultiring)) ↔
      Nat.Prime n :=
  Multiring.isInducedHyperfield_iff_exists_krasnerHyperfield.symm.trans
    (isInducedHyperfield_unitPart_iff n)

/-- Whenever `MarshallQuotient.unitPart n` (`n ≠ 0`) is a submultiring, it is not a real reduced
multiring. -/
theorem not_isRealReduced_unitPart (n : ℕ) [NeZero n]
    (hS : Multiring.IsSubmultiring (unitPart n)) :
    ¬ Multiring.IsRealReduced hS.toSubmultiring := by
  intro hRR
  have hn : n = 1 ∨ Nat.Prime n := (isSubmultiring_unitPart_iff n).mp hS
  have huniv : unitPart n = Set.univ := unitPart_eq_univ_of_eq_one_or_prime hn
  let S := hS.toSubmultiring
  have hmem : ∀ q : MarshallQuotient n, q ∈ S := fun q ↦ by
    change q ∈ unitPart n
    rw [huniv]
    exact Set.mem_univ q
  let e : KrasnerEquiv S (MarshallQuotient n) :=
    { toFun := Subtype.val
      invFun := fun q ↦ ⟨q, hmem q⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_zero' := rfl
      image_hadd' := fun x y ↦ by
        have hcoe : (Subtype.val : S → MarshallQuotient n) = ⇑S.subtypeHom := rfl
        rw [hcoe, S.subtypeHom.image_hadd, S.subtypeHom_apply, S.subtypeHom_apply]
      map_mul' := fun _ _ ↦ rfl }
  exact not_isRealReduced n ((KrasnerEquiv.isRealReduced_iff e).mp hRR)

/-- For every positive integer `n`, the invertible-plus-zero subset `MarshallQuotient.unitPart n`
does not carry an induced real reduced `KrasnerHyperfield` structure. -/
theorem not_isInducedRealReducedHyperfield_unitPart (n : ℕ) [NeZero n] :
    ¬ ∃ hS : Multiring.IsSubmultiring (unitPart n),
      ∃ hK : KrasnerHyperfield hS.toSubmultiring,
        hK.toHyperAdd = (inferInstance : HyperAdd hS.toSubmultiring) ∧
          hK.toZero = (inferInstance : Zero hS.toSubmultiring) ∧
          hK.toOne = (inferInstance : One hS.toSubmultiring) ∧
          hK.toNeg = (inferInstance : Neg hS.toSubmultiring) ∧
          hK.toMul = (inferInstance : Mul hS.toSubmultiring) ∧
          @KrasnerHyperfield.IsRealReduced hS.toSubmultiring hK := by
  rintro ⟨hS, hK, hadd_eq, hzero_eq, hone_eq, hneg_eq, hmul_eq, hKRR⟩
  have hp : Nat.Prime n := (isHyperfieldSubmultiring_unitPart_iff n).mp
    ⟨hS, hK, hadd_eq, hzero_eq, hone_eq, hneg_eq, hmul_eq⟩
  obtain ⟨q, hq_mem, hq_ne⟩ := exists_mem_hadd_one_one_ne_one_of_prime hp
  have huniv : unitPart n = Set.univ := unitPart_eq_univ_of_eq_one_or_prime (.inr hp)
  have hqS : q ∈ hS.toSubmultiring := by
    change q ∈ unitPart n
    rw [huniv]
    exact Set.mem_univ q
  let q' : hS.toSubmultiring := ⟨q, hqS⟩
  have hq'_mem :
      q' ∈ @HyperAdd.hadd _ hK.toHyperAdd (@One.one _ hK.toOne) (@One.one _ hK.toOne) := by
    rw [hadd_eq, hone_eq]
    exact hq_mem
  have h11 := ((@KrasnerHyperfield.isRealReduced_iff hS.toSubmultiring hK).mp hKRR).2
  have hq'_eq : q' = @One.one _ hK.toOne := h11 q' hq'_mem
  rw [hone_eq] at hq'_eq
  exact hq_ne (congrArg Subtype.val hq'_eq)

end MarshallQuotient
end Papers.arxiv_2608_22435

end
