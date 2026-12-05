module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.PowerGaussSum
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Truncated

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities

/-!
# Galois Ring Structure, Valuation Layers, and Conductor Counts

This module constructs the Galois ring $\mathrm{GR}(p^m, p^{mf})$ of characteristic $p^m$ and
cardinality $p^{mf}$ as the ring of length-$m$ truncated Witt vectors over $\mathbb{F}_{p^f}$,
develops its chain of principal ideals $p^s R$, quotient rings $R_s = R / p^s R$, residue-field
homomorphisms, and multiplication-by-$p^t$ module isomorphisms, proves the valuation-layer and
residue-coset decomposition of the set $P = \{x^d : x \in R\} \setminus \{0\}$ of nonzero $d$-th
power values when $p \nmid d$, establishes uniform size and binomial-coefficient bounds for $|P|$
together with the subset-sum count $N_P(n, b)$ and uniform relative error $\rho_n(q)$, and defines
and counts additive characters of $R$ by conductor. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_28837.GaloisRing`, `Papers.arxiv_2610_28837.pPowIdeal`,
  `Papers.arxiv_2610_28837.QuotientRing`: the Galois ring $\mathrm{GR}(p^m, p^{mf})$, its
  principal ideals $p^s R$, and its quotient rings $R_s = R / p^s R$, with cardinality,
  characteristic $p^m$, and Witt-coordinate ideal membership theorems.
- `Papers.arxiv_2610_28837.quotientRingEquivTrunc`,
  `Papers.arxiv_2610_28837.galoisRingOneEquivField`,
  `Papers.arxiv_2610_28837.residueHom`, `Papers.arxiv_2610_28837.residueFieldEquiv`,
  `Papers.arxiv_2610_28837.quotResidueHom`: truncation and residue-field ring isomorphisms and
  surjective reduction homomorphisms characterizing units in $R$ and $R_s$.
- `Papers.arxiv_2610_28837.mem_annihilator_p_pow_iff`,
  `Papers.arxiv_2610_28837.mulPowEquiv`: annihilator identity $\mathrm{Ann}_R(p^t) = p^{m-t} R$
  and $R$-module isomorphism $\mu_t : R_{m-t} \xrightarrow{\sim} p^t R$.
- `Papers.arxiv_2610_28837.subgroupIndex`,
  `Papers.arxiv_2610_28837.mem_nthPowerFinset_quotientRing_iff`,
  `Papers.arxiv_2610_28837.card_nthPowerFinset_quotientRing`: index $g = \gcd(d, p^f - 1)$ and
  the complete unit-power fibre theorem $H_s = \pi_s^{-1}(H)$ of cardinality
  $\frac{p^f - 1}{g} (p^f)^{s - 1}$ when $p \nmid d$.
- `Papers.arxiv_2610_28837.maxLayerIndex`, `Papers.arxiv_2610_28837.powerValues`,
  `Papers.arxiv_2610_28837.numPowerValues`, `Papers.arxiv_2610_28837.layerPowerValues`,
  `Papers.arxiv_2610_28837.idealCoset`: nonzero $d$-th power value set $P$, count $N = |P|$,
  valuation layers $\mu_{jd}(H_{m-jd})$, coset partition modulo $p^{jd+1} R$, and disjoint-union
  decomposition of $P$.
- `Papers.arxiv_2610_28837.subsetSumCount`, `Papers.arxiv_2610_28837.uniformRelError`,
  `Papers.arxiv_2610_28837.numPowerValues_ge`, `Papers.arxiv_2610_28837.numPowerValues_le`,
  `Papers.arxiv_2610_28837.abs_numPowerValues_sub_le`,
  `Papers.arxiv_2610_28837.choose_numPowerValues_ge`: subset-sum count $N_P(n, b)$, uniform
  relative error $\rho_n(q)$, and explicit bounds on $N$ and $\binom{N}{n}$.
- `Papers.arxiv_2610_28837.conductor`, `Papers.arxiv_2610_28837.card_conductor_le`,
  `Papers.arxiv_2610_28837.card_conductor_zero`, `Papers.arxiv_2610_28837.card_conductor_eq`:
  additive character conductor $c(\psi)$ and exact counts of characters of conductor $\le r$ and
  conductor $r$.

## Source correspondence

`manuscript.tex` (`arXiv:2610.28837`):
- Section 2: `card_galoisField`, `GaloisRing`, `card_galoisRing`,
  `instCharPGaloisRing`, `pPowIdeal`, `QuotientRing`, `quotientRingEquivTrunc`,
  `card_quotientRing`, `card_pPowIdeal`, `galoisRingOneEquivField`, `residueHom`,
  `residueFieldEquiv`, `quotResidueHom`, `subgroupIndex`, `maxLayerIndex`, `powerValues`,
  `numPowerValues`, `conductor`.
- Proposition 1 (, `\eqref{eq:annihilator}`, `\eqref{eq:mu}`,
  `\eqref{eq:decomp}`, `\eqref{eq:counts}`): `mem_annihilator_p_pow_iff`, `mulPowEquiv`,
  `mem_nthPowerFinset_quotientRing_iff`, `card_nthPowerFinset_quotientRing`, `layerPowerValues`,
  `card_layerPowerValues`, `mem_layerPowerValues_iff_coset`, `layerPowerValues_eq_biUnion_cosets`,
  `sum_layerPowerValues_eq`, `pairwiseDisjoint_layerPowerValues`,
  `powerValues_eq_biUnion_layerPowerValues`, `numPowerValues_eq_sum`, `card_conductor_le`,
  `card_conductor_zero`, `card_conductor_eq`.
- Section 1 & Section 5: `subsetSumCount`, `sum_subsetSumCount`.
- Section 6 (`\eqref{eq:rho}`, Lemma 4 , `\eqref{eq:binlower}`):
  `uniformRelError`, `uniformRelError_eq_sSup_range`, `numPowerValues_ge`, `numPowerValues_le`,
  `abs_numPowerValues_sub_le`, `two_mul_le_numPowerValues`, `choose_numPowerValues_ge`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2610_28837

/-! ### 1. Galois ring carrier, principal ideals, quotients, and residue homomorphisms -/

/-- Noncomputable `Fintype` instance on `GaloisField p f` from its canonical `Finite` instance. -/
noncomputable scoped instance instFintypeGaloisField (p : ℕ) [Fact p.Prime] (f : ℕ) :
    Fintype (GaloisField p f) :=
  Fintype.ofFinite (GaloisField p f)

/-- For `1 ≤ f`, `GaloisField p f` has cardinality `p ^ f`. -/
theorem card_galoisField (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) :
    Fintype.card (GaloisField p f) = p ^ f := by
  rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]

/-- The Galois ring $\mathrm{GR}(p^m, p^{mf})$ of length `m` and residue degree `f` at prime `p`. -/
abbrev GaloisRing (p : ℕ) [Fact p.Prime] (m f : ℕ) : Type :=
  TruncatedWittVector p m (GaloisField p f)

/-- For `1 ≤ f`, `GaloisRing p m f` has cardinality `(p ^ f) ^ m`. -/
theorem card_galoisRing (p : ℕ) [Fact p.Prime] (m : ℕ) {f : ℕ} (hf : 1 ≤ f) :
    Fintype.card (GaloisRing p m f) = (p ^ f) ^ m := by
  rw [TruncatedWittVector.card, card_galoisField p hf]

/-- In `GaloisRing p m f`, the `m`-th power of `p` vanishes. -/
theorem p_pow_length_eq_zero (p : ℕ) [Fact p.Prime] (m f : ℕ) :
    (p : GaloisRing p m f) ^ m = 0 := by
  have htr : (p : GaloisRing p m f) ^ m =
      WittVector.truncate m ((p : WittVector p (GaloisField p f)) ^ m) := by
    rw [map_pow, map_natCast]
  rw [htr]
  ext i
  rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero,
    WittVector.coeff_p_pow_eq_zero p (GaloisField p f) (ne_of_lt i.isLt)]

/-- In `GaloisRing p m f`, `(p : GaloisRing p m f) ^ s = 0` whenever `m ≤ s`. -/
theorem p_pow_eq_zero_of_ge (p : ℕ) [Fact p.Prime] (m f : ℕ) {s : ℕ} (hs : m ≤ s) :
    (p : GaloisRing p m f) ^ s = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, p_pow_length_eq_zero, zero_mul]

/-- The Galois ring `GaloisRing p m f` has characteristic `p ^ m`. -/
scoped instance instCharPGaloisRing (p : ℕ) [hp : Fact p.Prime] (m f : ℕ) :
    CharP (GaloisRing p m f) (p ^ m) := by
  apply ringChar.of_eq
  have hdvd : ringChar (GaloisRing p m f) ∣ p ^ m := by
    rw [← CharP.cast_eq_zero_iff (GaloisRing p m f)]
    push_cast
    exact p_pow_length_eq_zero p m f
  obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  have hzero : (p : GaloisRing p m f) ^ i = 0 := by
    have hc : ((ringChar (GaloisRing p m f) : ℕ) : GaloisRing p m f) = 0 :=
      (CharP.cast_eq_zero_iff (GaloisRing p m f) _ _).mpr dvd_rfl
    rwa [hci, Nat.cast_pow] at hc
  rw [hci, TruncatedWittVector.eq_of_le_of_cast_pow_eq_zero p m (GaloisField p f) i hi hzero]

/-- When `1 ≤ m`, `GaloisRing p m f` is a nontrivial ring. -/
theorem nontrivial_galoisRing_of_pos {p m f : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    Nontrivial (GaloisRing p m f) :=
  CharP.nontrivial_of_char_ne_one (Nat.one_lt_pow (by omega) hp.out.one_lt).ne'

/-- The principal ideal $p^s R = (p^s)$ in `GaloisRing p m f`. -/
@[expose] noncomputable def pPowIdeal (p : ℕ) [Fact p.Prime] (m f s : ℕ) :
    Ideal (GaloisRing p m f) :=
  Ideal.span {(p : GaloisRing p m f) ^ s}

/-- Noncomputable `Fintype` instance on the ideal subtype `pPowIdeal p m f s`. -/
noncomputable scoped instance instFintypePPowIdeal (p : ℕ) [Fact p.Prime] (m f s : ℕ) :
    Fintype (pPowIdeal p m f s) :=
  Fintype.ofFinite (pPowIdeal p m f s)

/-- Explicit unfolding of `pPowIdeal p m f s`. -/
lemma pPowIdeal_def (p : ℕ) [Fact p.Prime] (m f s : ℕ) :
    pPowIdeal p m f s = Ideal.span {(p : GaloisRing p m f) ^ s} := rfl

@[simp, grind =]
lemma mem_pPowIdeal_iff_dvd {p m f s : ℕ} [Fact p.Prime] {y : GaloisRing p m f} :
    y ∈ pPowIdeal p m f s ↔ (p : GaloisRing p m f) ^ s ∣ y :=
  Ideal.mem_span_singleton

/-- An element `y : GaloisRing p m f` belongs to `pPowIdeal p m f s` if and only if its first `s`
Witt coordinates vanish (`y.coeff i = 0` for all `i : Fin m` with `i.1 < s`). -/
theorem mem_pPowIdeal_iff_coeff_eq_zero {p m f s : ℕ} [Fact p.Prime] {y : GaloisRing p m f} :
    y ∈ pPowIdeal p m f s ↔ ∀ i : Fin m, i.1 < s → y.coeff i = 0 := by
  rw [mem_pPowIdeal_iff_dvd]
  refine ⟨?_, fun hcoeff ↦ ?_⟩
  · rintro ⟨z, rfl⟩ i his
    obtain ⟨z', rfl⟩ := WittVector.truncate_surjective p m (GaloisField p f) z
    have hmul : (p : GaloisRing p m f) ^ s * WittVector.truncate m z' =
        WittVector.truncate m (z' * (p : WittVector p (GaloisField p f)) ^ s) := by
      rw [mul_comm, map_mul, map_pow, map_natCast]
    rw [hmul, WittVector.coeff_truncate]
    exact WittVector.mul_pow_charP_coeff_zero z' his
  · by_cases hy0 : y.out = 0
    · have hy : y = 0 := by
        rw [← TruncatedWittVector.truncateFun_out y, hy0, WittVector.truncateFun_zero]
      exact hy ▸ dvd_zero _
    · obtain ⟨k, b, hb0, hyk⟩ := WittVector.exists_eq_pow_p_mul y.out hy0
      have hk_ne : y.out.coeff k ≠ 0 := by
        have hck : y.out.coeff (0 + k) = b.coeff 0 ^ p ^ k := by
          rw [hyk, mul_comm]; exact WittVector.mul_pow_charP_coeff_succ b
        rw [zero_add] at hck
        exact hck ▸ pow_ne_zero _ hb0
      have hkm : k < m := by
        by_contra! hge
        apply hk_ne
        rw [TruncatedWittVector.out]; dsimp only; rw [dite_eq_right (not_lt.mpr hge)]
      have hsk : s ≤ k := by
        by_contra! hlt
        exact hk_ne (by rw [TruncatedWittVector.coeff_out y ⟨k, hkm⟩, hcoeff ⟨k, hkm⟩ hlt])
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hsk
      refine ⟨WittVector.truncate m ((p : WittVector p (GaloisField p f)) ^ r * b), ?_⟩
      have hy_tr : WittVector.truncate m y.out = y := TruncatedWittVector.truncateFun_out y
      rw [← hy_tr, hyk, pow_add, mul_assoc, map_mul, map_pow, map_natCast]

@[simp, grind =]
lemma pPowIdeal_zero (p : ℕ) [Fact p.Prime] (m f : ℕ) : pPowIdeal p m f 0 = ⊤ := by
  rw [pPowIdeal_def, pow_zero, Ideal.span_singleton_one]

/-- Whenever `m ≤ s`, the ideal `pPowIdeal p m f s` is `⊥`. -/
lemma pPowIdeal_of_ge (p : ℕ) [Fact p.Prime] (m f : ℕ) {s : ℕ} (hs : m ≤ s) :
    pPowIdeal p m f s = ⊥ := by
  rw [pPowIdeal_def, p_pow_eq_zero_of_ge p m f hs, Ideal.span_singleton_eq_bot]

@[simp, grind =]
lemma pPowIdeal_self (p : ℕ) [Fact p.Prime] (m f : ℕ) : pPowIdeal p m f m = ⊥ :=
  pPowIdeal_of_ge p m f le_rfl

/-- The family of ideals `s ↦ pPowIdeal p m f s` is antitone. -/
theorem pPowIdeal_antitone (p : ℕ) [Fact p.Prime] (m f : ℕ) : Antitone (pPowIdeal p m f) :=
  fun _ _ hst _ hy ↦ mem_pPowIdeal_iff_coeff_eq_zero.mpr fun i his ↦
    mem_pPowIdeal_iff_coeff_eq_zero.mp hy i (lt_of_lt_of_le his hst)

/-- On `{0, ..., m}`, the family `s ↦ pPowIdeal p m f s` is strictly antitone. -/
theorem pPowIdeal_strictAntiOn (p : ℕ) [Fact p.Prime] (m f : ℕ) :
    StrictAntiOn (pPowIdeal p m f) (Set.Iic m) := by
  intro s _ t ht hst
  refine lt_of_le_not_ge (pPowIdeal_antitone p m f hst.le) fun hle ↦ ?_
  have hmem := mem_pPowIdeal_iff_coeff_eq_zero.mp (hle (mem_pPowIdeal_iff_dvd.mpr dvd_rfl))
  have h0 := hmem ⟨s, lt_of_lt_of_le hst ht⟩ hst
  have htr : (p : GaloisRing p m f) ^ s =
      WittVector.truncate m ((p : WittVector p (GaloisField p f)) ^ s) := by
    rw [map_pow, map_natCast]
  rw [htr, WittVector.coeff_truncate, Fin.val_mk, WittVector.coeff_p_pow] at h0
  exact one_ne_zero h0

/-- The quotient ring $R_s = R / p^s R$ of `GaloisRing p m f` modulo `pPowIdeal p m f s`. -/
abbrev QuotientRing (p : ℕ) [Fact p.Prime] (m f s : ℕ) : Type :=
  GaloisRing p m f ⧸ pPowIdeal p m f s

/-- For `s ≤ m`, the kernel of Witt truncation `GaloisRing p m f →+* GaloisRing p s f` equals
`pPowIdeal p m f s`. -/
theorem ker_truncate_eq_pPowIdeal {p m f s : ℕ} [Fact p.Prime] (hs : s ≤ m) :
    RingHom.ker (TruncatedWittVector.truncate (p := p) (R := GaloisField p f) hs) =
      pPowIdeal p m f s := by
  ext x
  rw [RingHom.mem_ker, TruncatedWittVector.ext_iff, mem_pPowIdeal_iff_coeff_eq_zero]
  refine ⟨fun h i his ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h ⟨i.1, his⟩
    rwa [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_zero, Fin.castLE_mk] at hj
  · rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h (Fin.castLE hs j) j.isLt

/-- For `s ≤ m`, `QuotientRing p m f s` is isomorphic to `GaloisRing p s f` via Witt truncation. -/
@[expose] noncomputable def quotientRingEquivTrunc {p m f s : ℕ} [Fact p.Prime] (hs : s ≤ m) :
    QuotientRing p m f s ≃+* GaloisRing p s f :=
  (Ideal.quotEquivOfEq (ker_truncate_eq_pPowIdeal hs).symm).trans
    (RingHom.quotientKerEquivOfSurjective (TruncatedWittVector.truncate_surjective hs))

@[simp]
lemma quotientRingEquivTrunc_mk {p m f s : ℕ} [Fact p.Prime] (hs : s ≤ m)
    (x : GaloisRing p m f) :
    quotientRingEquivTrunc hs (Ideal.Quotient.mk (pPowIdeal p m f s) x) =
      TruncatedWittVector.truncate hs x := rfl

@[simp]
lemma quotientRingEquivTrunc_symm_apply {p m f s : ℕ} [Fact p.Prime] (hs : s ≤ m)
    (y : GaloisRing p s f) :
    (quotientRingEquivTrunc hs).symm y =
      Ideal.Quotient.mk (pPowIdeal p m f s) (WittVector.truncate m y.out) := by
  apply (quotientRingEquivTrunc hs).injective
  rw [RingEquiv.apply_symm_apply, quotientRingEquivTrunc_mk,
    TruncatedWittVector.truncate_wittVector_truncate]
  exact (TruncatedWittVector.truncateFun_out y).symm

/-- For `1 ≤ f` and `s ≤ m`, `QuotientRing p m f s` has cardinality `(p ^ f) ^ s`. -/
theorem card_quotientRing {p m f s : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hs : s ≤ m) :
    Fintype.card (QuotientRing p m f s) = (p ^ f) ^ s := by
  rw [Fintype.card_congr (quotientRingEquivTrunc hs).toEquiv, card_galoisRing p s hf]

/-- For `1 ≤ f` and `t ≤ m`, `pPowIdeal p m f t` has cardinality `(p ^ f) ^ (m - t)`. -/
theorem card_pPowIdeal {p m f t : ℕ} [hp : Fact p.Prime] (hf : 1 ≤ f) (ht : t ≤ m) :
    Fintype.card (pPowIdeal p m f t) = (p ^ f) ^ (m - t) := by
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (pPowIdeal p m f t).toAddSubgroup
  change Nat.card (GaloisRing p m f) =
    Nat.card (QuotientRing p m f t) * Nat.card (pPowIdeal p m f t) at hlag
  simp_rw [Nat.card_eq_fintype_card] at hlag
  have hsplit : (p ^ f) ^ m = (p ^ f) ^ t * (p ^ f) ^ (m - t) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [card_galoisRing p m hf, card_quotientRing hf ht, hsplit] at hlag
  exact Nat.mul_left_cancel (pow_pos (pow_pos hp.out.pos f) t) hlag.symm

/-- Ring isomorphism `GaloisRing p 1 f ≃+* GaloisField p f` given by the zeroth Witt coordinate. -/
@[expose] noncomputable def galoisRingOneEquivField (p : ℕ) [Fact p.Prime] (f : ℕ) :
    GaloisRing p 1 f ≃+* GaloisField p f where
  toFun x := x.coeff 0
  invFun a := TruncatedWittVector.mk p fun _ ↦ a
  left_inv x := by ext i; fin_cases i; simp
  right_inv _ := rfl
  map_mul' x y := by
    change (WittVector.truncateFun 1 (x.out * y.out)).coeff 0 = x.coeff 0 * y.coeff 0
    have hx := TruncatedWittVector.coeff_out x 0
    have hy := TruncatedWittVector.coeff_out y 0
    rw [Fin.val_zero] at hx hy
    rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.mul_coeff_zero, hx, hy]
  map_add' x y := by
    change (WittVector.truncateFun 1 (x.out + y.out)).coeff 0 = x.coeff 0 + y.coeff 0
    have hx := TruncatedWittVector.coeff_out x 0
    have hy := TruncatedWittVector.coeff_out y 0
    rw [Fin.val_zero] at hx hy
    rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.add_coeff_zero, hx, hy]

@[simp]
lemma galoisRingOneEquivField_apply (p : ℕ) [Fact p.Prime] (f : ℕ) (x : GaloisRing p 1 f) :
    galoisRingOneEquivField p f x = x.coeff 0 := rfl

@[simp]
lemma coeff_zero_galoisRingOneEquivField_symm (p : ℕ) [Fact p.Prime] (f : ℕ)
    (a : GaloisField p f) : ((galoisRingOneEquivField p f).symm a).coeff 0 = a := rfl

/-- For `1 ≤ m`, the residue homomorphism `GaloisRing p m f →+* GaloisField p f` (`x ↦ x.coeff 0`).
-/
@[expose] noncomputable def residueHom {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    GaloisRing p m f →+* GaloisField p f :=
  (galoisRingOneEquivField p f).toRingHom.comp (TruncatedWittVector.truncate hm)

@[simp]
lemma residueHom_apply {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (x : GaloisRing p m f) :
    residueHom hm x = x.coeff ⟨0, hm⟩ := by
  simp [residueHom, Fin.castLE]

/-- The kernel of `residueHom hm` is `pPowIdeal p m f 1`. -/
theorem ker_residueHom {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    RingHom.ker (residueHom (p := p) (f := f) hm) = pPowIdeal p m f 1 := by
  ext x
  rw [RingHom.mem_ker, residueHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, map_eq_zero_iff _ (galoisRingOneEquivField p f).injective, ← RingHom.mem_ker,
    ker_truncate_eq_pPowIdeal hm]

/-- `residueHom hm : GaloisRing p m f →+* GaloisField p f` is surjective. -/
theorem residueHom_surjective {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    Function.Surjective (residueHom (p := p) (f := f) hm) :=
  (galoisRingOneEquivField p f).surjective.comp (TruncatedWittVector.truncate_surjective hm)

/-- Ring isomorphism `QuotientRing p m f 1 ≃+* GaloisField p f` for `1 ≤ m`. -/
@[expose] noncomputable def residueFieldEquiv {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    QuotientRing p m f 1 ≃+* GaloisField p f :=
  (quotientRingEquivTrunc hm).trans (galoisRingOneEquivField p f)

@[simp]
lemma residueFieldEquiv_mk {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (x : GaloisRing p m f) :
    residueFieldEquiv hm (Ideal.Quotient.mk (pPowIdeal p m f 1) x) = residueHom hm x := rfl

/-- For `1 ≤ m`, `x : GaloisRing p m f` is a unit iff `residueHom hm x ≠ 0`. -/
theorem isUnit_iff_residueHom_ne_zero {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {x : GaloisRing p m f} : IsUnit x ↔ residueHom hm x ≠ 0 := by
  refine ⟨fun hx ↦ ((residueHom hm).isUnit_map hx).ne_zero, fun hx ↦ ?_⟩
  have hx0 : x.out.coeff 0 ≠ 0 := by
    have hco := TruncatedWittVector.coeff_out x ⟨0, hm⟩
    rw [Fin.val_mk] at hco; rw [residueHom_apply] at hx; rwa [hco]
  have hu := (WittVector.truncate m).isUnit_map (WittVector.isUnit_of_coeff_zero_ne_zero x.out hx0)
  have htr : WittVector.truncate m x.out = x := TruncatedWittVector.truncateFun_out x
  rwa [htr] at hu

/-- For `1 ≤ s ≤ m`, the residue homomorphism `QuotientRing p m f s →+* GaloisField p f`. -/
@[expose] noncomputable def quotResidueHom {p m f s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (hsm : s ≤ m) : QuotientRing p m f s →+* GaloisField p f :=
  Ideal.Quotient.lift (pPowIdeal p m f s) (residueHom (hs.trans hsm)) fun _ hx ↦ by
    have hx1 := pPowIdeal_antitone p m f hs hx
    rwa [← ker_residueHom (hs.trans hsm), RingHom.mem_ker] at hx1

@[simp]
lemma quotResidueHom_mk {p m f s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsm : s ≤ m)
    (x : GaloisRing p m f) :
    quotResidueHom hs hsm (Ideal.Quotient.mk (pPowIdeal p m f s) x) =
      residueHom (hs.trans hsm) x := rfl

/-- Compatibility of `quotResidueHom hs hsm` with `quotientRingEquivTrunc hsm` and `residueHom hs`.
-/
lemma quotResidueHom_eq_comp_equiv {p m f s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsm : s ≤ m) :
    quotResidueHom (p := p) (f := f) hs hsm =
      (residueHom hs).comp (quotientRingEquivTrunc hsm).toRingHom := by
  apply Ideal.Quotient.ringHom_ext; ext x; simp [Fin.castLE]

/-- Evaluation of `quotResidueHom hs hsm` via `quotientRingEquivTrunc hsm` and `residueHom hs`. -/
lemma quotResidueHom_apply_eq {p m f s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsm : s ≤ m)
    (v : QuotientRing p m f s) :
    quotResidueHom hs hsm v = residueHom hs (quotientRingEquivTrunc hsm v) := by
  rw [quotResidueHom_eq_comp_equiv, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]

/-- For `1 ≤ s ≤ m`, `quotResidueHom hs hsm` is surjective. -/
theorem quotResidueHom_surjective {p m f s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsm : s ≤ m) :
    Function.Surjective (quotResidueHom (p := p) (f := f) hs hsm) := fun a ↦
  let ⟨x, hx⟩ := residueHom_surjective (hs.trans hsm) a; ⟨Ideal.Quotient.mk _ x, hx⟩

/-- For `1 ≤ s ≤ m`, `v : QuotientRing p m f s` is a unit iff `quotResidueHom hs hsm v ≠ 0`. -/
theorem isUnit_quotientRing_iff {p m f s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsm : s ≤ m)
    {v : QuotientRing p m f s} : IsUnit v ↔ quotResidueHom hs hsm v ≠ 0 := by
  have he : IsUnit v ↔ IsUnit (quotientRingEquivTrunc hsm v) :=
    ⟨fun h ↦ by simpa using (quotientRingEquivTrunc hsm).toRingHom.isUnit_map h,
      fun h ↦ by simpa using (quotientRingEquivTrunc hsm).symm.toRingHom.isUnit_map h⟩
  rw [he, isUnit_iff_residueHom_ne_zero hs, quotResidueHom_apply_eq]

/-! ### 2. Annihilator identity and multiplication-by-$p^t$ module isomorphism -/

/-- For every `t : ℕ`, `(p : GaloisRing p m f) ^ t * x = 0 ↔ x ∈ pPowIdeal p m f (m - t)`. -/
theorem mem_annihilator_p_pow_iff (p : ℕ) [Fact p.Prime] (m f t : ℕ) (x : GaloisRing p m f) :
    (p : GaloisRing p m f) ^ t * x = 0 ↔ x ∈ pPowIdeal p m f (m - t) := by
  refine ⟨fun h0 ↦ mem_pPowIdeal_iff_coeff_eq_zero.mpr fun i hi ↦ ?_, fun hx ↦ ?_⟩
  · have hit : i.1 + t < m := by omega
    have hmul : (p : GaloisRing p m f) ^ t * x =
        WittVector.truncate m (x.out * (p : WittVector p (GaloisField p f)) ^ t) := by
      have hx_tr : WittVector.truncate m x.out = x := TruncatedWittVector.truncateFun_out x
      conv_lhs => rw [← hx_tr]
      rw [mul_comm, map_mul, map_pow, map_natCast]
    have hc : ((p : GaloisRing p m f) ^ t * x).coeff ⟨i.1 + t, hit⟩ = 0 := by
      rw [h0, TruncatedWittVector.coeff_zero]
    rw [hmul, WittVector.coeff_truncate, Fin.val_mk, WittVector.mul_pow_charP_coeff_succ] at hc
    have hco : x.out.coeff i.1 = 0 := (pow_eq_zero_iff'.mp hc).1
    rwa [TruncatedWittVector.coeff_out] at hco
  · obtain ⟨z, rfl⟩ := mem_pPowIdeal_iff_dvd.mp hx
    rw [← mul_assoc, ← pow_add, p_pow_eq_zero_of_ge p m f (by omega), zero_mul]

/-- The $R$-linear isomorphism $\mu_t : R_{m-t} \xrightarrow{\sim} p^t R$ given by $x \mapsto p^t
x$. -/
@[expose] noncomputable def mulPowEquiv (p : ℕ) [Fact p.Prime] (m f t : ℕ) :
    QuotientRing p m f (m - t) ≃ₗ[GaloisRing p m f] pPowIdeal p m f t :=
  let φ : GaloisRing p m f →ₗ[GaloisRing p m f] GaloisRing p m f :=
    LinearMap.mulLeft (GaloisRing p m f) ((p : GaloisRing p m f) ^ t)
  have hker : LinearMap.ker φ = pPowIdeal p m f (m - t) :=
    Submodule.ext fun x ↦ mem_annihilator_p_pow_iff p m f t x
  have hrange : LinearMap.range φ = pPowIdeal p m f t := by
    ext y
    rw [LinearMap.mem_range, mem_pPowIdeal_iff_dvd, dvd_iff_exists_eq_mul_right]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩
  (Submodule.quotEquivOfEq (pPowIdeal p m f (m - t)) (LinearMap.ker φ) hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq (LinearMap.range φ) (pPowIdeal p m f t) hrange))

@[simp]
lemma coe_mulPowEquiv_mk (p : ℕ) [Fact p.Prime] (m f t : ℕ) (x : GaloisRing p m f) :
    (mulPowEquiv p m f t (Ideal.Quotient.mk (pPowIdeal p m f (m - t)) x) : GaloisRing p m f) =
      (p : GaloisRing p m f) ^ t * x := rfl

/-! ### 3. Subgroup index, unit-power fibres, valuation layers, and decomposition of $P$ -/

/-- The index $g = \gcd(d, p^f - 1)$ of the $d$-th power subgroup in $\mathbb{F}_{p^f}^\times$. -/
@[expose] def subgroupIndex (p f d : ℕ) : ℕ := Nat.gcd d (p ^ f - 1)

/-- Explicit unfolding of `subgroupIndex p f d`. -/
lemma subgroupIndex_def (p f d : ℕ) : subgroupIndex p f d = Nat.gcd d (p ^ f - 1) := rfl

/-- For `1 ≤ d`, `0 < subgroupIndex p f d`. -/
lemma subgroupIndex_pos {p f d : ℕ} (hd : 1 ≤ d) : 0 < subgroupIndex p f d :=
  Nat.gcd_pos_of_pos_left _ (by omega)

/-- For `1 ≤ d`, `subgroupIndex p f d ≤ d`. -/
lemma subgroupIndex_le {p f d : ℕ} (hd : 1 ≤ d) : subgroupIndex p f d ≤ d :=
  Nat.gcd_le_left _ (by omega)

/-- `subgroupIndex p f d` divides `p ^ f - 1`. -/
lemma subgroupIndex_dvd_sub_one (p f d : ℕ) : subgroupIndex p f d ∣ p ^ f - 1 :=
  Nat.gcd_dvd_right d (p ^ f - 1)

/-- For `1 ≤ f`, `#(Units.nthPowerFinset (GaloisField p f) d) = (p ^ f - 1) / subgroupIndex p f d`.
-/
theorem card_nthPowerFinset_galoisField (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (d : ℕ) :
    #(Units.nthPowerFinset (GaloisField p f) d) = (p ^ f - 1) / subgroupIndex p f d := by
  rw [Units.card_nthPowerFinset_eq_div_gcd, card_galoisField p hf, Nat.gcd_comm,
    ← subgroupIndex_def]

/-- Bijection between `ker (Units.map (quotResidueHom hs hsm))` and `pPowIdeal p s f 1`. -/
private noncomputable def kerUnitsQuotResidueEquiv {p m f s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (hsm : s ≤ m) :
    MonoidHom.ker (Units.map (quotResidueHom (p := p) (f := f) hs hsm).toMonoidHom) ≃
      pPowIdeal p s f 1 where
  toFun u :=
    ⟨quotientRingEquivTrunc hsm ((u.1 : QuotientRing p m f s) - 1), by
      have hu : quotResidueHom hs hsm (u.1 : QuotientRing p m f s) = 1 :=
        congrArg Units.val (MonoidHom.mem_ker.mp u.2)
      rw [← ker_residueHom hs, RingHom.mem_ker, map_sub, map_sub, map_one, map_one,
        ← quotResidueHom_apply_eq hs hsm, hu, sub_self]⟩
  invFun z :=
    have hz0 : residueHom hs z.1 = 0 := by
      rw [← RingHom.mem_ker, ker_residueHom hs]
      exact z.2
    have h1 : quotResidueHom hs hsm (1 + (quotientRingEquivTrunc hsm).symm z.1) = 1 := by
      rw [quotResidueHom_apply_eq, map_add, map_one, RingEquiv.apply_symm_apply,
        map_add, map_one, hz0, add_zero]
    have hu : IsUnit (1 + (quotientRingEquivTrunc hsm).symm z.1) :=
      (isUnit_quotientRing_iff hs hsm).mpr (h1.symm ▸ one_ne_zero)
    ⟨hu.unit, MonoidHom.mem_ker.mpr (Units.ext h1)⟩
  left_inv u := by
    ext
    change (1 : QuotientRing p m f s) + (quotientRingEquivTrunc hsm).symm
        (quotientRingEquivTrunc hsm ((u.1 : QuotientRing p m f s) - 1)) =
      (u.1 : QuotientRing p m f s)
    rw [RingEquiv.symm_apply_apply, add_sub_cancel]
  right_inv z := by
    apply Subtype.ext
    change quotientRingEquivTrunc hsm ((1 + (quotientRingEquivTrunc hsm).symm z.1) - 1) = z.1
    rw [add_sub_cancel_left, RingEquiv.apply_symm_apply]

/-- Complete unit-power fibre theorem on `QuotientRing p m f s`: for `1 ≤ s ≤ m`, `1 ≤ f`, and
`¬ p ∣ d`, `v ∈ H_s` iff `quotResidueHom hs hsm v ∈ H`. -/
theorem mem_nthPowerFinset_quotientRing_iff {p m f s d : ℕ} [hp : Fact p.Prime]
    (hs : 1 ≤ s) (hsm : s ≤ m) (hf : 1 ≤ f) (hpd : ¬ p ∣ d) {v : QuotientRing p m f s} :
    v ∈ Units.nthPowerFinset (QuotientRing p m f s) d ↔
      quotResidueHom hs hsm v ∈ Units.nthPowerFinset (GaloisField p f) d := by
  refine ⟨?_, fun hv ↦ ?_⟩
  · rw [Units.mem_nthPowerFinset_iff, Units.mem_nthPowerFinset_iff]
    rintro ⟨w, rfl⟩
    exact ⟨Units.map (quotResidueHom hs hsm).toMonoidHom w, by simp [Units.val_pow_eq_pow_val]⟩
  · obtain ⟨u₀, hu₀⟩ := Units.mem_nthPowerFinset_iff.mp hv
    have hv_unit : IsUnit v := (isUnit_quotientRing_iff hs hsm).mpr fun h0 ↦
      Units.zero_notMem_nthPowerFinset d (h0 ▸ hv)
    obtain ⟨w₀, hw₀⟩ := quotResidueHom_surjective hs hsm (u₀ : GaloisField p f)
    have hw_unit : IsUnit w₀ :=
      (isUnit_quotientRing_iff hs hsm).mpr (by rw [hw₀]; exact u₀.ne_zero)
    let vU : (QuotientRing p m f s)ˣ := hv_unit.unit
    let wU : (QuotientRing p m f s)ˣ := hw_unit.unit
    let K := MonoidHom.ker (Units.map (quotResidueHom (p := p) (f := f) hs hsm).toMonoidHom)
    have hk_mem : vU * (wU ^ d)⁻¹ ∈ K := by
      rw [MonoidHom.mem_ker, Units.ext_iff]
      change quotResidueHom hs hsm
        ((vU : QuotientRing p m f s) * (((wU ^ d)⁻¹ : (QuotientRing p m f s)ˣ) :
          QuotientRing p m f s)) = 1
      have hvw : quotResidueHom hs hsm (vU : QuotientRing p m f s) =
          quotResidueHom hs hsm ((wU ^ d : (QuotientRing p m f s)ˣ) : QuotientRing p m f s) := by
        rw [Units.val_pow_eq_pow_val, map_pow]
        change quotResidueHom hs hsm v = (quotResidueHom hs hsm w₀) ^ d
        rw [hw₀, ← Units.val_pow_eq_pow_val, hu₀]
      rw [map_mul, hvw, ← map_mul, Units.mul_inv, map_one]
    have hK_card : Nat.card K = p ^ (f * (s - 1)) := by
      rw [Nat.card_congr (kerUnitsQuotResidueEquiv hs hsm), Nat.card_eq_fintype_card,
        card_pPowIdeal hf hs, pow_mul]
    have hcop : (Nat.card K).Coprime d :=
      hK_card ▸ (hp.out.coprime_iff_not_dvd.mpr hpd).pow_left _
    obtain ⟨z, hz⟩ := (powCoprime hcop).surjective ⟨vU * (wU ^ d)⁻¹, hk_mem⟩
    have hz_val : (z.1 : (QuotientRing p m f s)ˣ) ^ d = vU * (wU ^ d)⁻¹ :=
      congrArg Subtype.val hz
    refine Units.mem_nthPowerFinset_iff.mpr ⟨z.1 * wU, ?_⟩
    have hmul : (z.1 * wU) ^ d = vU := by rw [mul_pow, hz_val, inv_mul_cancel_right]
    rw [hmul]; exact hv_unit.unit_spec

/-- For `1 ≤ s ≤ m`, `1 ≤ f`, and `¬ p ∣ d`, `#(Units.nthPowerFinset (QuotientRing p m f s) d)`
equals `((p ^ f - 1) / subgroupIndex p f d) * (p ^ f) ^ (s - 1)`. -/
theorem card_nthPowerFinset_quotientRing {p m f s d : ℕ} [Fact p.Prime]
    (hs : 1 ≤ s) (hsm : s ≤ m) (hf : 1 ≤ f) (hpd : ¬ p ∣ d) :
    #(Units.nthPowerFinset (QuotientRing p m f s) d) =
      ((p ^ f - 1) / subgroupIndex p f d) * (p ^ f) ^ (s - 1) := by
  classical
  let fib : GaloisField p f → Finset (QuotientRing p m f s) :=
    fun h ↦ Finset.univ.filter fun v ↦ quotResidueHom hs hsm v = h
  have hfib : ∀ h : GaloisField p f, #(fib h) = (p ^ f) ^ (s - 1) := fun h ↦ by
    obtain ⟨v₀, hv₀⟩ := quotResidueHom_surjective hs hsm h
    rw [← card_pPowIdeal (p := p) (m := s) hf hs, ← Finset.card_univ]
    refine Finset.card_bij
      (fun v hv ↦ ⟨quotientRingEquivTrunc hsm (v - v₀), ?_⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ sub_left_inj.mp ((quotientRingEquivTrunc hsm).injective
        (congrArg Subtype.val heq)))
      (fun z _ ↦ ⟨v₀ + (quotientRingEquivTrunc hsm).symm z.1, ?_, by ext; simp⟩)
    · rw [← ker_residueHom hs, RingHom.mem_ker, map_sub, map_sub]
      have hv' : quotResidueHom hs hsm _ = h := (Finset.mem_filter.mp hv).2
      rw [quotResidueHom_apply_eq] at hv' hv₀
      rw [hv', hv₀, sub_self]
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hz0 : residueHom hs z.1 = 0 := by
        rw [← RingHom.mem_ker, ker_residueHom hs]
        exact z.2
      rw [map_add, hv₀, quotResidueHom_apply_eq, RingEquiv.apply_symm_apply, hz0, add_zero]
  have heq : Units.nthPowerFinset (QuotientRing p m f s) d =
      (Units.nthPowerFinset (GaloisField p f) d).biUnion fib := by
    ext v; simp [fib, mem_nthPowerFinset_quotientRing_iff hs hsm hf hpd]
  have hdisj :
      (Units.nthPowerFinset (GaloisField p f) d : Set (GaloisField p f)).PairwiseDisjoint fib :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun h _ ↦ hfib h),
    Finset.sum_const, smul_eq_mul, card_nthPowerFinset_galoisField p hf d]

/-- Maximum valuation-layer index $J = \lfloor (m - 1) / d \rfloor$. -/
@[expose] def maxLayerIndex (m d : ℕ) : ℕ := (m - 1) / d

/-- Explicit unfolding of `maxLayerIndex m d`. -/
lemma maxLayerIndex_def (m d : ℕ) : maxLayerIndex m d = (m - 1) / d := rfl

/-- For `1 ≤ m`, `1 ≤ d`, and `j ≤ maxLayerIndex m d`, `j * d < m`. -/
lemma mul_lt_length_of_le_maxLayerIndex {m d j : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hj : j ≤ maxLayerIndex m d) : j * d < m := by
  have hle : j * d ≤ m - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hj
  omega

/-- The finite set $P = \{x^d : x \in R\} \setminus \{0\}$ of nonzero $d$-th power values. -/
@[expose] noncomputable def powerValues (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    Finset (GaloisRing p m f) :=
  (Set.toFinite {y : GaloisRing p m f | y ≠ 0 ∧ ∃ x : GaloisRing p m f, x ^ d = y}).toFinset

/-- Explicit unfolding of `powerValues p m f d`. -/
lemma powerValues_def (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    powerValues p m f d =
      (Set.toFinite {y : GaloisRing p m f | y ≠ 0 ∧ ∃ x : GaloisRing p m f, x ^ d = y}).toFinset :=
  rfl

@[simp, grind =]
lemma mem_powerValues_iff {p m f d : ℕ} [Fact p.Prime] {y : GaloisRing p m f} :
    y ∈ powerValues p m f d ↔ y ≠ 0 ∧ ∃ x : GaloisRing p m f, x ^ d = y := by
  simp [powerValues_def]

/-- For `1 ≤ m`, `(1 : GaloisRing p m f)` belongs to `powerValues p m f d`. -/
theorem one_mem_powerValues {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (d : ℕ) :
    (1 : GaloisRing p m f) ∈ powerValues p m f d := by
  have : Nontrivial (GaloisRing p m f) := nontrivial_galoisRing_of_pos hm
  exact mem_powerValues_iff.mpr ⟨one_ne_zero, 1, one_pow d⟩

/-- Zero does not belong to `powerValues p m f d`. -/
lemma zero_notMem_powerValues (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    (0 : GaloisRing p m f) ∉ powerValues p m f d := by simp

/-- Cardinality $N = |P|$ of `powerValues p m f d`. -/
@[expose] noncomputable def numPowerValues (p : ℕ) [Fact p.Prime] (m f d : ℕ) : ℕ :=
  #(powerValues p m f d)

/-- Explicit unfolding of `numPowerValues p m f d`. -/
lemma numPowerValues_def (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    numPowerValues p m f d = #(powerValues p m f d) := rfl

/-- For `1 ≤ m`, `1 ≤ numPowerValues p m f d`. -/
theorem one_le_numPowerValues {p m f : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (d : ℕ) :
    1 ≤ numPowerValues p m f d :=
  Finset.card_pos.mpr ⟨1, one_mem_powerValues hm d⟩

/-- The `j`-th valuation layer $\mu_{jd}(H_{m - jd}) \subseteq R$ of $d$-th power values. -/
@[expose] noncomputable def layerPowerValues (p : ℕ) [Fact p.Prime] (m f d j : ℕ) :
    Finset (GaloisRing p m f) :=
  (Set.toFinite
    ((fun z ↦ (mulPowEquiv p m f (j * d) z : GaloisRing p m f)) ''
      (Units.nthPowerFinset (QuotientRing p m f (m - j * d)) d :
        Set (QuotientRing p m f (m - j * d))))).toFinset

/-- Explicit unfolding of `layerPowerValues p m f d j`. -/
lemma layerPowerValues_def (p : ℕ) [Fact p.Prime] (m f d j : ℕ) :
    layerPowerValues p m f d j =
      (Set.toFinite
        ((fun z ↦ (mulPowEquiv p m f (j * d) z : GaloisRing p m f)) ''
          (Units.nthPowerFinset (QuotientRing p m f (m - j * d)) d :
            Set (QuotientRing p m f (m - j * d))))).toFinset := rfl

@[simp, grind =]
lemma mem_layerPowerValues_iff {p m f d j : ℕ} [Fact p.Prime] {y : GaloisRing p m f} :
    y ∈ layerPowerValues p m f d j ↔
      ∃ z ∈ Units.nthPowerFinset (QuotientRing p m f (m - j * d)) d,
        (mulPowEquiv p m f (j * d) z : GaloisRing p m f) = y := by
  simp [layerPowerValues_def]

/-- Exact cardinality of `layerPowerValues p m f d j` for `j ≤ maxLayerIndex m d`. -/
theorem card_layerPowerValues {p m f d j : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 1 ≤ d) (hpd : ¬ p ∣ d) (hj : j ≤ maxLayerIndex m d) :
    #(layerPowerValues p m f d j) =
      ((p ^ f - 1) / subgroupIndex p f d) * (p ^ f) ^ (m - j * d - 1) := by
  have hlt := mul_lt_length_of_le_maxLayerIndex hm hd hj
  have hinj : Function.Injective
      (fun z : QuotientRing p m f (m - j * d) ↦
        (mulPowEquiv p m f (j * d) z : GaloisRing p m f)) :=
    Subtype.val_injective.comp (mulPowEquiv p m f (j * d)).injective
  have hcard : #(layerPowerValues p m f d j) =
      #(Units.nthPowerFinset (QuotientRing p m f (m - j * d)) d) :=
    (Finset.card_bij (fun z _ ↦ (mulPowEquiv p m f (j * d) z : GaloisRing p m f))
      (fun z hz ↦ mem_layerPowerValues_iff.mpr ⟨z, hz, rfl⟩) (fun _ _ _ _ h ↦ hinj h)
      fun _ hy ↦ let ⟨z, hz, hzy⟩ := mem_layerPowerValues_iff.mp hy; ⟨z, hz, hzy⟩).symm
  rw [hcard, card_nthPowerFinset_quotientRing (by omega) (Nat.sub_le m _) hf hpd]

/-- Coset characterization of `layerPowerValues p m f d j` modulo `pPowIdeal p m f (j * d + 1)`. -/
theorem mem_layerPowerValues_iff_coset {p m f d j : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 1 ≤ d) (hpd : ¬ p ∣ d) (hj : j ≤ maxLayerIndex m d)
    {y : GaloisRing p m f} :
    y ∈ layerPowerValues p m f d j ↔
      y ∈ pPowIdeal p m f (j * d) ∧
        ∃ h ∈ Units.nthPowerFinset (GaloisField p f) d,
          ∀ hLift : GaloisRing p m f, residueHom hm hLift = h →
            y - (p : GaloisRing p m f) ^ (j * d) * hLift ∈ pPowIdeal p m f (j * d + 1) := by
  have hlt := mul_lt_length_of_le_maxLayerIndex hm hd hj
  have hs1 : 1 ≤ m - j * d := by omega
  have hsm : m - j * d ≤ m := Nat.sub_le m (j * d)
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_layerPowerValues_iff.mp hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [coe_mulPowEquiv_mk]
    have hxH : residueHom hm x ∈ Units.nthPowerFinset (GaloisField p f) d := by
      simpa using (mem_nthPowerFinset_quotientRing_iff hs1 hsm hf hpd).mp hz
    refine ⟨mem_pPowIdeal_iff_dvd.mpr ⟨x, rfl⟩, residueHom hm x, hxH, fun hLift hhLift ↦ ?_⟩
    have hdiff : x - hLift ∈ pPowIdeal p m f 1 := by
      rw [← ker_residueHom hm, RingHom.mem_ker, map_sub, hhLift, sub_self]
    obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hdiff
    rw [pow_one] at hw
    exact mem_pPowIdeal_iff_dvd.mpr ⟨w, by rw [← mul_sub, hw, pow_succ, mul_assoc]⟩
  · rintro ⟨hy, h, hh, hcoset⟩
    obtain ⟨x, rfl⟩ := mem_pPowIdeal_iff_dvd.mp hy
    obtain ⟨hLift, hhLift⟩ := residueHom_surjective hm h
    obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp (hcoset hLift hhLift)
    have hann :
        (p : GaloisRing p m f) ^ (j * d) * (x - hLift - (p : GaloisRing p m f) * w) = 0 := by
      rw [mul_sub, mul_sub, hw, pow_succ, mul_assoc, sub_self]
    have hmem : x - hLift - (p : GaloisRing p m f) * w ∈ pPowIdeal p m f 1 :=
      pPowIdeal_antitone p m f hs1 ((mem_annihilator_p_pow_iff p m f (j * d) _).mp hann)
    rw [← ker_residueHom hm, RingHom.mem_ker, map_sub, map_sub, map_mul, map_natCast,
      CharP.cast_eq_zero, zero_mul, sub_zero] at hmem
    have hxh : residueHom (hs1.trans hsm) x = h := by rw [sub_eq_zero.mp hmem, hhLift]
    refine mem_layerPowerValues_iff.mpr ⟨Ideal.Quotient.mk (pPowIdeal p m f (m - j * d)) x, ?_, rfl⟩
    rw [mem_nthPowerFinset_quotientRing_iff hs1 hsm hf hpd, quotResidueHom_mk, hxh]
    exact hh

/-- The additive coset `a + pPowIdeal p m f s` in `GaloisRing p m f` as a `Finset`. -/
@[expose] noncomputable def idealCoset (p : ℕ) [Fact p.Prime] (m f s : ℕ)
    (a : GaloisRing p m f) : Finset (GaloisRing p m f) :=
  (Set.toFinite {y : GaloisRing p m f | y - a ∈ pPowIdeal p m f s}).toFinset

/-- Explicit unfolding of `idealCoset p m f s a`. -/
lemma idealCoset_def (p : ℕ) [Fact p.Prime] (m f s : ℕ) (a : GaloisRing p m f) :
    idealCoset p m f s a =
      (Set.toFinite {y : GaloisRing p m f | y - a ∈ pPowIdeal p m f s}).toFinset := rfl

@[simp, grind =]
lemma mem_idealCoset_iff {p m f s : ℕ} [Fact p.Prime] {a y : GaloisRing p m f} :
    y ∈ idealCoset p m f s a ↔ y - a ∈ pPowIdeal p m f s := by simp [idealCoset_def]

/-- Reindexing a finite sum over `idealCoset p m f s a` as a sum over `z : pPowIdeal p m f s`. -/
theorem sum_idealCoset {p m f s : ℕ} [Fact p.Prime] (a : GaloisRing p m f)
    {M : Type*} [AddCommMonoid M] (φ : GaloisRing p m f → M) :
    ∑ y ∈ idealCoset p m f s a, φ y = ∑ z : pPowIdeal p m f s, φ (a + z.1) := by
  refine Finset.sum_bij (fun y hy ↦ (⟨y - a, mem_idealCoset_iff.mp hy⟩ : pPowIdeal p m f s))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ sub_left_inj.mp (congrArg Subtype.val heq))
    (fun z _ ↦ ⟨a + z.1, mem_idealCoset_iff.mpr (by simpa only [add_sub_cancel_left] using z.2),
      Subtype.ext (add_sub_cancel_left a z.1)⟩)
    fun y _ ↦ congrArg φ (add_sub_cancel a y).symm

/-- Pairwise disjointness of the cosets `p ^ (j * d) * lift h + pPowIdeal p m f (j * d + 1)`. -/
theorem pairwiseDisjoint_layerCosets {p m f d j : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hj : j ≤ maxLayerIndex m d)
    {lift : GaloisField p f → GaloisRing p m f}
    (hlift : ∀ h ∈ Units.nthPowerFinset (GaloisField p f) d, residueHom hm (lift h) = h) :
    (Units.nthPowerFinset (GaloisField p f) d : Set (GaloisField p f)).PairwiseDisjoint
      (fun h ↦ idealCoset p m f (j * d + 1) ((p : GaloisRing p m f) ^ (j * d) * lift h)) := by
  have hlt := mul_lt_length_of_le_maxLayerIndex hm hd hj
  intro h₁ hh₁ h₂ hh₂ hne
  refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  rw [mem_idealCoset_iff] at hy₁ hy₂
  have hsub : (p : GaloisRing p m f) ^ (j * d) * (lift h₁ - lift h₂) ∈
      pPowIdeal p m f (j * d + 1) := by
    have heq : (p : GaloisRing p m f) ^ (j * d) * (lift h₁ - lift h₂) =
        (y - (p : GaloisRing p m f) ^ (j * d) * lift h₂) -
          (y - (p : GaloisRing p m f) ^ (j * d) * lift h₁) := by ring
    exact heq ▸ Ideal.sub_mem _ hy₂ hy₁
  obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hsub
  have hann : (p : GaloisRing p m f) ^ (j * d) *
      (lift h₁ - lift h₂ - (p : GaloisRing p m f) * w) = 0 := by
    rw [mul_sub, hw, pow_succ, mul_assoc, sub_self]
  have hmem : lift h₁ - lift h₂ - (p : GaloisRing p m f) * w ∈ pPowIdeal p m f 1 :=
    pPowIdeal_antitone p m f (by omega) ((mem_annihilator_p_pow_iff p m f (j * d) _).mp hann)
  rw [← ker_residueHom hm, RingHom.mem_ker, map_sub, map_sub, map_mul, map_natCast,
    CharP.cast_eq_zero, zero_mul, sub_zero, hlift h₁ hh₁, hlift h₂ hh₂] at hmem
  exact hne (sub_eq_zero.mp hmem)

/-- Disjoint-coset decomposition of `layerPowerValues p m f d j`. -/
theorem layerPowerValues_eq_biUnion_cosets {p m f d j : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 1 ≤ d) (hpd : ¬ p ∣ d) (hj : j ≤ maxLayerIndex m d)
    {lift : GaloisField p f → GaloisRing p m f}
    (hlift : ∀ h ∈ Units.nthPowerFinset (GaloisField p f) d, residueHom hm (lift h) = h) :
    layerPowerValues p m f d j =
      (Units.nthPowerFinset (GaloisField p f) d).disjiUnion
        (fun h ↦ idealCoset p m f (j * d + 1) ((p : GaloisRing p m f) ^ (j * d) * lift h))
        (pairwiseDisjoint_layerCosets hm hd hj hlift) := by
  ext y
  rw [mem_layerPowerValues_iff_coset hm hf hd hpd hj, Finset.mem_disjiUnion]
  refine ⟨fun ⟨_, h, hh, hcoset⟩ ↦
    ⟨h, hh, mem_idealCoset_iff.mpr (hcoset (lift h) (hlift h hh))⟩, ?_⟩
  rintro ⟨h, hh, hyc⟩
  rw [mem_idealCoset_iff] at hyc
  have hyd : y ∈ pPowIdeal p m f (j * d) := by
    have h1 := pPowIdeal_antitone p m f (Nat.le_succ _) hyc
    have h2 : (p : GaloisRing p m f) ^ (j * d) * lift h ∈ pPowIdeal p m f (j * d) :=
      mem_pPowIdeal_iff_dvd.mpr ⟨lift h, rfl⟩
    simpa using Ideal.add_mem _ h1 h2
  refine ⟨hyd, h, hh, fun hLift hhLift ↦ ?_⟩
  have hdiff : lift h - hLift ∈ pPowIdeal p m f 1 := by
    rw [← ker_residueHom hm, RingHom.mem_ker, map_sub, hlift h hh, hhLift, sub_self]
  obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hdiff
  rw [pow_one] at hw
  have hshift : (p : GaloisRing p m f) ^ (j * d) * (lift h - hLift) ∈
      pPowIdeal p m f (j * d + 1) :=
    mem_pPowIdeal_iff_dvd.mpr ⟨w, by rw [hw, pow_succ, mul_assoc]⟩
  have heq : y - (p : GaloisRing p m f) ^ (j * d) * hLift =
      (y - (p : GaloisRing p m f) ^ (j * d) * lift h) +
        (p : GaloisRing p m f) ^ (j * d) * (lift h - hLift) := by ring
  exact heq ▸ Ideal.add_mem _ hyc hshift

/-- Coset sum decomposition over `layerPowerValues p m f d j` for any section `lift`. -/
theorem sum_layerPowerValues_eq {p m f d j : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 1 ≤ d) (hpd : ¬ p ∣ d) (hj : j ≤ maxLayerIndex m d)
    {lift : GaloisField p f → GaloisRing p m f}
    (hlift : ∀ h ∈ Units.nthPowerFinset (GaloisField p f) d, residueHom hm (lift h) = h)
    {M : Type*} [AddCommMonoid M] (φ : GaloisRing p m f → M) :
    ∑ y ∈ layerPowerValues p m f d j, φ y =
      ∑ h ∈ Units.nthPowerFinset (GaloisField p f) d,
        ∑ z : pPowIdeal p m f (j * d + 1),
          φ ((p : GaloisRing p m f) ^ (j * d) * lift h + z.1) := by
  rw [layerPowerValues_eq_biUnion_cosets hm hf hd hpd hj hlift, Finset.sum_disjiUnion]
  exact Finset.sum_congr rfl fun _ _ ↦ sum_idealCoset _ φ

/-- Helper: elements of `layerPowerValues p m f d j` do not belong to `pPowIdeal p m f (j * d + 1)`.
-/
private lemma notMem_succ_pPowIdeal_of_mem_layerPowerValues {p m f d j : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hj : j ≤ maxLayerIndex m d) {y : GaloisRing p m f}
    (hy : y ∈ layerPowerValues p m f d j) : y ∉ pPowIdeal p m f (j * d + 1) := by
  have hlt := mul_lt_length_of_le_maxLayerIndex hm hd hj
  obtain ⟨z, hz, rfl⟩ := mem_layerPowerValues_iff.mp hy
  obtain ⟨v, hv⟩ := Units.mem_nthPowerFinset_iff.mp hz
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z
  rw [← hx, coe_mulPowEquiv_mk]
  intro hmem
  obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hmem
  have hann : (p : GaloisRing p m f) ^ (j * d) * (x - (p : GaloisRing p m f) * w) = 0 := by
    rw [mul_sub, hw, pow_succ, mul_assoc, sub_self]
  have hx1 : x - (p : GaloisRing p m f) * w ∈ pPowIdeal p m f 1 :=
    pPowIdeal_antitone p m f (by omega) ((mem_annihilator_p_pow_iff p m f (j * d) _).mp hann)
  rw [← ker_residueHom hm, RingHom.mem_ker, map_sub, map_mul, map_natCast,
    CharP.cast_eq_zero, zero_mul, sub_zero] at hx1
  have hne := (isUnit_quotientRing_iff (by omega) (Nat.sub_le m (j * d))).mp (hv ▸ (v ^ d).isUnit)
  rw [← hx, quotResidueHom_mk] at hne
  exact hne hx1

/-- Pairwise disjointness of `layerPowerValues p m f d j` over `j ∈ Finset.Icc 0 (maxLayerIndex m
d)`. -/
theorem pairwiseDisjoint_layerPowerValues {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 2 ≤ d) :
    (Finset.Icc 0 (maxLayerIndex m d) : Set ℕ).PairwiseDisjoint (layerPowerValues p m f d) := by
  have haux : ∀ {j₁ j₂ : ℕ}, j₁ ≤ maxLayerIndex m d → j₁ < j₂ →
      Disjoint (layerPowerValues p m f d j₁) (layerPowerValues p m f d j₂) := by
    intro j₁ j₂ hj₁ hlt
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨z₂, _, rfl⟩ := mem_layerPowerValues_iff.mp hy₂
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    rw [coe_mulPowEquiv_mk] at hy₁
    have hle : j₁ * d + 1 ≤ j₂ * d := by
      have hstep : (j₁ + 1) * d ≤ j₂ * d := Nat.mul_le_mul_right d hlt
      nlinarith
    exact notMem_succ_pPowIdeal_of_mem_layerPowerValues hm (by omega) hj₁ hy₁
      (pPowIdeal_antitone p m f hle (mem_pPowIdeal_iff_dvd.mpr ⟨x₂, rfl⟩))
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact haux hj₁.2 hlt
  · exact (hne rfl).elim
  · exact (haux hj₂.2 hgt).symm

/-- Valuation-layer decomposition of `powerValues p m f d` as a disjoint union over
`0 ≤ j ≤ maxLayerIndex m d`. -/
theorem powerValues_eq_biUnion_layerPowerValues {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 2 ≤ d) :
    powerValues p m f d =
      (Finset.Icc 0 (maxLayerIndex m d)).disjiUnion (layerPowerValues p m f d)
        (pairwiseDisjoint_layerPowerValues hm hd) := by
  ext y
  rw [mem_powerValues_iff, Finset.mem_disjiUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨hy0, x, rfl⟩
    have hx_out_ne : x.out ≠ 0 := fun h0 ↦ hy0 <| by
      have hx0 : x = 0 := by
        rw [← TruncatedWittVector.truncateFun_out x, h0, WittVector.truncateFun_zero]
      rw [hx0, zero_pow (by omega)]
    obtain ⟨j, u₀, hx_out⟩ := WittVector.exists_eq_pow_p_mul' x.out hx_out_ne
    let u : (GaloisRing p m f)ˣ := Units.map (WittVector.truncate m).toMonoidHom u₀
    have hxu : x = (p : GaloisRing p m f) ^ j * (u : GaloisRing p m f) := by
      have htr : WittVector.truncate m x.out = x := TruncatedWittVector.truncateFun_out x
      rw [← htr, hx_out, map_mul, map_pow, map_natCast]; rfl
    have hpow : x ^ d =
        (p : GaloisRing p m f) ^ (j * d) * ((u ^ d : (GaloisRing p m f)ˣ) : GaloisRing p m f) := by
      rw [hxu, mul_pow, ← pow_mul, Units.val_pow_eq_pow_val]
    have hlt : j * d < m := by
      by_contra! hge; exact hy0 (by rw [hpow, p_pow_eq_zero_of_ge p m f hge, zero_mul])
    have hj : j ≤ maxLayerIndex m d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩, mem_layerPowerValues_iff.mpr ?_⟩
    let v : (QuotientRing p m f (m - j * d))ˣ :=
      Units.map (Ideal.Quotient.mk (pPowIdeal p m f (m - j * d))).toMonoidHom u
    refine ⟨((v ^ d : (QuotientRing p m f (m - j * d))ˣ) : QuotientRing p m f (m - j * d)),
      Units.mem_nthPowerFinset_iff.mpr ⟨v, rfl⟩, ?_⟩
    have hv_eq : ((v ^ d : (QuotientRing p m f (m - j * d))ˣ) : QuotientRing p m f (m - j * d)) =
        Ideal.Quotient.mk (pPowIdeal p m f (m - j * d))
          ((u ^ d : (GaloisRing p m f)ˣ) : GaloisRing p m f) := by
      simp [v, Units.val_pow_eq_pow_val]
    rw [hv_eq, coe_mulPowEquiv_mk, ← hpow]
  · rintro ⟨j, hj_mem, hy⟩
    have hj : j ≤ maxLayerIndex m d := (Finset.mem_Icc.mp hj_mem).2
    have hlt := mul_lt_length_of_le_maxLayerIndex hm (by omega) hj
    have hy0 : y ≠ 0 := fun h0 ↦
      notMem_succ_pPowIdeal_of_mem_layerPowerValues hm (by omega) hj hy (h0 ▸ Ideal.zero_mem _)
    obtain ⟨z, hz, rfl⟩ := mem_layerPowerValues_iff.mp hy
    obtain ⟨v, hv⟩ := Units.mem_nthPowerFinset_iff.mp hz
    obtain ⟨w₀, hw₀⟩ := Ideal.Quotient.mk_surjective (v : QuotientRing p m f (m - j * d))
    have hz_mk : z = Ideal.Quotient.mk (pPowIdeal p m f (m - j * d)) (w₀ ^ d) := by
      rw [← hv, Units.val_pow_eq_pow_val, ← hw₀, map_pow]
    exact ⟨hy0, (p : GaloisRing p m f) ^ j * w₀,
      by rw [hz_mk, coe_mulPowEquiv_mk, mul_pow, pow_mul]⟩

/-- Sum decomposition over `powerValues p m f d` across valuation layers `0 ≤ j ≤ maxLayerIndex m
d`. -/
theorem sum_powerValues_eq_sum_layerPowerValues {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 2 ≤ d) {M : Type*} [AddCommMonoid M] (φ : GaloisRing p m f → M) :
    ∑ y ∈ powerValues p m f d, φ y =
      ∑ j ∈ Finset.Icc 0 (maxLayerIndex m d), ∑ y ∈ layerPowerValues p m f d j, φ y := by
  rw [powerValues_eq_biUnion_layerPowerValues hm hd, Finset.sum_disjiUnion]

/-- Exact formula for $N = |P|$ over valuation layers when `1 ≤ m`, `1 ≤ f`, `2 ≤ d`, `¬ p ∣ d`. -/
theorem numPowerValues_eq_sum {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    numPowerValues p m f d =
      ((p ^ f - 1) / subgroupIndex p f d) *
        ∑ j ∈ Finset.Icc 0 (maxLayerIndex m d), (p ^ f) ^ (m - j * d - 1) := by
  rw [numPowerValues_def, powerValues_eq_biUnion_layerPowerValues hm hd, Finset.card_disjiUnion]
  have hcongr : ∑ j ∈ Finset.Icc 0 (maxLayerIndex m d), #(layerPowerValues p m f d j) =
      ∑ j ∈ Finset.Icc 0 (maxLayerIndex m d),
        ((p ^ f - 1) / subgroupIndex p f d) * (p ^ f) ^ (m - j * d - 1) :=
    Finset.sum_congr rfl fun _ hj ↦
      card_layerPowerValues hm hf (by omega) hpd (Finset.mem_Icc.mp hj).2
  rw [hcongr, ← Finset.mul_sum]

/-! ### 4. Subset-sum counts, uniform relative error, and size/binomial bounds -/

/-- Number $N_P(n, b)$ of `n`-element subsets $S \subseteq P$ summing to `b : GaloisRing p m f`. -/
@[expose] noncomputable def subsetSumCount (p : ℕ) [Fact p.Prime] (m f d n : ℕ)
    (b : GaloisRing p m f) : ℕ :=
  #(Set.toFinite
    {S : Finset (GaloisRing p m f) | S ⊆ powerValues p m f d ∧ #S = n ∧ ∑ x ∈ S, x = b}).toFinset

/-- Explicit unfolding of `subsetSumCount p m f d n b`. -/
lemma subsetSumCount_def (p : ℕ) [Fact p.Prime] (m f d n : ℕ) (b : GaloisRing p m f) :
    subsetSumCount p m f d n b =
      #(Set.toFinite {S : Finset (GaloisRing p m f) |
        S ⊆ powerValues p m f d ∧ #S = n ∧ ∑ x ∈ S, x = b}).toFinset := rfl

/-- Equivalence of `subsetSumCount` with filtering `(powerValues p m f d).powersetCard n`. -/
theorem subsetSumCount_eq_card_filter_powersetCard (p : ℕ) [Fact p.Prime] (m f d n : ℕ)
    [DecidableEq (GaloisRing p m f)] (b : GaloisRing p m f) :
    subsetSumCount p m f d n b =
      #{S ∈ (powerValues p m f d).powersetCard n | ∑ x ∈ S, x = b} := by
  rw [subsetSumCount_def]; congr 1; ext S; simp [Finset.mem_powersetCard, and_assoc]

/-- At subset size `0`, `subsetSumCount p m f d 0 b` is `1` if `b = 0` and `0` otherwise. -/
theorem subsetSumCount_zero (p : ℕ) [Fact p.Prime] (m f d : ℕ) [DecidableEq (GaloisRing p m f)]
    (b : GaloisRing p m f) :
    subsetSumCount p m f d 0 b = if b = 0 then 1 else 0 := by
  rw [subsetSumCount_eq_card_filter_powersetCard, Finset.powersetCard_zero]
  split_ifs with hb
  · subst hb
    rw [Finset.filter_true_of_mem (fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; rfl),
      Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_singleton.mp hS, Finset.sum_empty]
    exact Ne.symm hb

/-- Whenever `numPowerValues p m f d < n`, `subsetSumCount p m f d n b = 0`. -/
theorem subsetSumCount_eq_zero_of_gt {p m f d n : ℕ} [Fact p.Prime]
    (hn : numPowerValues p m f d < n) (b : GaloisRing p m f) :
    subsetSumCount p m f d n b = 0 := by
  classical
  rw [subsetSumCount_eq_card_filter_powersetCard,
    Finset.powersetCard_eq_empty.mpr hn, Finset.filter_empty, Finset.card_empty]

/-- Summing `subsetSumCount p m f d n b` over all `b` yields `(numPowerValues p m f d).choose n`. -/
theorem sum_subsetSumCount (p : ℕ) [Fact p.Prime] (m f d n : ℕ) :
    ∑ b : GaloisRing p m f, subsetSumCount p m f d n b =
      (numPowerValues p m f d).choose n := by
  classical
  simp_rw [subsetSumCount_eq_card_filter_powersetCard]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    ((powerValues p m f d).powersetCard n) (Finset.univ : Finset (GaloisRing p m f))
    (fun S ↦ ∑ x ∈ S, x)
  rw [hsum, Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_powersetCard, numPowerValues_def]

/-- Uniform relative error $\rho_n(q) = \max_{b \in R} \left|\frac{N_P(n, b)}{q^{-m}\binom{N}{n}} -
1\right|$. -/
@[expose] noncomputable def uniformRelError (p : ℕ) [Fact p.Prime] (m f d n : ℕ) : ℝ :=
  (Finset.univ : Finset (GaloisRing p m f)).sup' Finset.univ_nonempty fun b ↦
    |(subsetSumCount p m f d n b : ℝ) /
      (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) - 1|

/-- Explicit unfolding of `uniformRelError p m f d n`. -/
lemma uniformRelError_def (p : ℕ) [Fact p.Prime] (m f d n : ℕ) :
    uniformRelError p m f d n =
      (Finset.univ : Finset (GaloisRing p m f)).sup' Finset.univ_nonempty fun b ↦
        |(subsetSumCount p m f d n b : ℝ) /
          (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) - 1| := rfl

/-- Pointwise bound by `uniformRelError p m f d n` at every target `b : GaloisRing p m f`. -/
theorem le_uniformRelError (p : ℕ) [Fact p.Prime] (m f d n : ℕ) (b : GaloisRing p m f) :
    |(subsetSumCount p m f d n b : ℝ) /
        (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) - 1| ≤
      uniformRelError p m f d n := by
  rw [uniformRelError_def]
  exact Finset.le_sup' (fun b : GaloisRing p m f ↦
    |(subsetSumCount p m f d n b : ℝ) /
      (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) - 1|) (Finset.mem_univ b)

/-- Upper-bound characterization for `uniformRelError p m f d n`. -/
theorem uniformRelError_le_iff {p m f d n : ℕ} [Fact p.Prime] {c : ℝ} :
    uniformRelError p m f d n ≤ c ↔
      ∀ b : GaloisRing p m f,
        |(subsetSumCount p m f d n b : ℝ) /
            (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) - 1| ≤ c := by
  rw [uniformRelError_def, Finset.sup'_le_iff]; simp

/-- `uniformRelError p m f d n` is nonnegative. -/
theorem uniformRelError_nonneg (p : ℕ) [Fact p.Prime] (m f d n : ℕ) :
    0 ≤ uniformRelError p m f d n :=
  (abs_nonneg _).trans (le_uniformRelError p m f d n 0)

/-- `uniformRelError p m f d n` agrees with `sSup` over the range of target relative errors. -/
theorem uniformRelError_eq_sSup_range (p : ℕ) [Fact p.Prime] (m f d n : ℕ) :
    uniformRelError p m f d n =
      sSup (Set.range fun b : GaloisRing p m f ↦
        |(subsetSumCount p m f d n b : ℝ) /
          (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) - 1|) := by
  refine le_antisymm
    (uniformRelError_le_iff.mpr fun b ↦
      le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self b))
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨b, rfl⟩
  exact le_uniformRelError p m f d n b

/-- Helper: first-layer lower bound for `numPowerValues p m f d` in `ℝ`. -/
private lemma first_layer_le_numPowerValues_real {p m f d : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    (((p ^ f : ℝ) ^ m) / subgroupIndex p f d) * (1 - (p ^ f : ℝ)⁻¹) ≤
      (numPowerValues p m f d : ℝ) := by
  have hq_ge : 2 ≤ p ^ f := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by
    have : (2 : ℝ) ≤ (p ^ f : ℝ) := by exact_mod_cast hq_ge
    linarith
  have h0_mem : 0 ∈ Finset.Icc 0 (maxLayerIndex m d) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
  have hle_nat : ((p ^ f - 1) / subgroupIndex p f d) * (p ^ f) ^ (m - 1) ≤
      numPowerValues p m f d := by
    rw [numPowerValues_eq_sum hm hf hd hpd]
    refine Nat.mul_le_mul_left _ ?_
    have h0 := Finset.single_le_sum
      (f := fun j : ℕ ↦ (p ^ f) ^ (m - j * d - 1)) (fun _ _ ↦ Nat.zero_le _) h0_mem
    simpa using h0
  have hcast : (((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℝ) =
      ((p ^ f : ℝ) - 1) / subgroupIndex p f d := by
    rw [Nat.cast_div (subgroupIndex_dvd_sub_one p f d) hg_pos.ne',
      Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hpow : ((p ^ f : ℝ) - 1) * (p ^ f : ℝ) ^ (m - 1) =
      ((p ^ f : ℝ) ^ m) * (1 - (p ^ f : ℝ)⁻¹) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, add_comm 1 k, pow_succ]
    field_simp [hq_pos.ne']
  have hle_real : (((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℝ) * ((p ^ f : ℝ) ^ (m - 1)) ≤
      (numPowerValues p m f d : ℝ) := by exact_mod_cast hle_nat
  calc
    (((p ^ f : ℝ) ^ m) / subgroupIndex p f d) * (1 - (p ^ f : ℝ)⁻¹) =
        (((p ^ f : ℝ) - 1) / subgroupIndex p f d) * (p ^ f : ℝ) ^ (m - 1) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hpow]
    _ ≤ (numPowerValues p m f d : ℝ) := by rwa [← hcast]

/-- Uniform lower bound $\frac{q^m}{2g} \le N$ on `numPowerValues p m f d`. -/
theorem numPowerValues_ge {p m f d : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    ((p ^ f : ℝ) ^ m) / (2 * subgroupIndex p f d) ≤ (numPowerValues p m f d : ℝ) := by
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := by
    exact_mod_cast le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hhalf : (2 : ℝ)⁻¹ ≤ 1 - (p ^ f : ℝ)⁻¹ := by
    have hinv : (p ^ f : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq_ge
    linarith
  have hQm_nn : 0 ≤ ((p ^ f : ℝ) ^ m) / subgroupIndex p f d := div_nonneg (by positivity) hg_pos.le
  calc
    ((p ^ f : ℝ) ^ m) / (2 * subgroupIndex p f d) =
        (((p ^ f : ℝ) ^ m) / subgroupIndex p f d) * (2 : ℝ)⁻¹ := by ring
    _ ≤ (((p ^ f : ℝ) ^ m) / subgroupIndex p f d) * (1 - (p ^ f : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hhalf hQm_nn
    _ ≤ (numPowerValues p m f d : ℝ) := first_layer_le_numPowerValues_real hm hf hd hpd

/-- Uniform upper bound $N \le \frac{q^m}{g}$ on `numPowerValues p m f d`. -/
theorem numPowerValues_le {p m f d : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    (numPowerValues p m f d : ℝ) ≤ ((p ^ f : ℝ) ^ m) / subgroupIndex p f d := by
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := by
    exact_mod_cast le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hcast : (((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℝ) =
      ((p ^ f : ℝ) - 1) / subgroupIndex p f d := by
    rw [Nat.cast_div (subgroupIndex_dvd_sub_one p f d) hg_pos.ne',
      Nat.cast_sub (by exact_mod_cast le_trans (by norm_num : (1 : ℝ) ≤ 2) hq_ge),
      Nat.cast_pow, Nat.cast_one]
  have hsum_eq :
      (∑ j ∈ Finset.Icc 0 (maxLayerIndex m d),
        (((p ^ f) ^ (m - j * d - 1) : ℕ) : ℝ)) =
      (p ^ f : ℝ) ^ (m - 1) *
        ∑ j ∈ Finset.range (maxLayerIndex m d + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ j := by
    rw [← Nat.range_succ_eq_Icc_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ maxLayerIndex m d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt := mul_lt_length_of_le_maxLayerIndex hm (by omega) hj_le
    have hsplit : m - 1 = (m - j * d - 1) + d * j := by rw [mul_comm d j]; omega
    calc
      (((p ^ f) ^ (m - j * d - 1) : ℕ) : ℝ) = (p ^ f : ℝ) ^ (m - j * d - 1) := by push_cast; rfl
      _ = (p ^ f : ℝ) ^ (m - j * d - 1) *
            (((p ^ f : ℝ) ^ (d * j)) * (((p ^ f : ℝ) ^ (d * j))⁻¹)) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hq_pos.ne'), mul_one]
      _ = ((p ^ f : ℝ) ^ (m - j * d - 1) * (p ^ f : ℝ) ^ (d * j)) *
            ((((p ^ f : ℝ) ^ d)⁻¹) ^ j) := by
          rw [← mul_assoc, pow_mul, inv_pow]
      _ = (p ^ f : ℝ) ^ (m - 1) * ((((p ^ f : ℝ) ^ d)⁻¹) ^ j) := by
          rw [← pow_add, ← hsplit]
  have hqd_ge_q : (p ^ f : ℝ) ≤ (p ^ f : ℝ) ^ d := le_self_pow₀ (by linarith) (by omega)
  have hinv_le : ((p ^ f : ℝ) ^ d)⁻¹ ≤ (p ^ f : ℝ)⁻¹ := inv_anti₀ hq_pos hqd_ge_q
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (maxLayerIndex m d + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr (pow_nonneg hq_pos.le d)) _
  have hgm := geom_sum_mul (((p ^ f : ℝ) ^ d)⁻¹) (maxLayerIndex m d + 1)
  have hr_pow_nn : 0 ≤ (((p ^ f : ℝ) ^ d)⁻¹) ^ (maxLayerIndex m d + 1) :=
    pow_nonneg (inv_nonneg.mpr (pow_nonneg hq_pos.le d)) _
  have hprod_le : (1 - (p ^ f : ℝ)⁻¹) *
      ∑ j ∈ Finset.range (maxLayerIndex m d + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ j ≤ 1 := by
    calc
      (1 - (p ^ f : ℝ)⁻¹) *
          ∑ j ∈ Finset.range (maxLayerIndex m d + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ j ≤
          (1 - ((p ^ f : ℝ) ^ d)⁻¹) *
            ∑ j ∈ Finset.range (maxLayerIndex m d + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ j :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nn
      _ = 1 - (((p ^ f : ℝ) ^ d)⁻¹) ^ (maxLayerIndex m d + 1) := by linarith
      _ ≤ 1 := by linarith
  have hN_eq : (numPowerValues p m f d : ℝ) =
      (((p ^ f : ℝ) ^ m) / subgroupIndex p f d) *
        ((1 - (p ^ f : ℝ)⁻¹) *
          ∑ j ∈ Finset.range (maxLayerIndex m d + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ j) := by
    rw [numPowerValues_eq_sum hm hf hd hpd, Nat.cast_mul, hcast, Nat.cast_sum, hsum_eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, add_comm 1 k, pow_succ]
    field_simp [hq_pos.ne', hg_pos.ne']
  have hQm_nn : 0 ≤ ((p ^ f : ℝ) ^ m) / subgroupIndex p f d := div_nonneg (by positivity) hg_pos.le
  rw [hN_eq]
  exact mul_le_of_le_one_right hQm_nn hprod_le

/-- Explicit $O(q^{-1})$ comparison $\left|N - \frac{q^m}{g}\right| \le \frac{q^m}{g} q^{-1}$. -/
theorem abs_numPowerValues_sub_le {p m f d : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    |(numPowerValues p m f d : ℝ) - ((p ^ f : ℝ) ^ m) / subgroupIndex p f d| ≤
      (((p ^ f : ℝ) ^ m) / subgroupIndex p f d) * (p ^ f : ℝ)⁻¹ := by
  have hlow := first_layer_le_numPowerValues_real hm hf hd hpd
  have hhigh := numPowerValues_le hm hf hd hpd
  rw [abs_le]
  constructor <;> linarith

/-- Under `4 * g * n ≤ q ^ m`, `2 * n ≤ numPowerValues p m f d`. -/
theorem two_mul_le_numPowerValues {p m f d n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (hq : 4 * (subgroupIndex p f d : ℝ) * n ≤ (p ^ f : ℝ) ^ m) :
    2 * n ≤ numPowerValues p m f d := by
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have h2g_pos : (0 : ℝ) < 2 * subgroupIndex p f d := by positivity
  have hle_real : ((2 * n : ℕ) : ℝ) ≤ (numPowerValues p m f d : ℝ) := by
    calc
      ((2 * n : ℕ) : ℝ) = (4 * (subgroupIndex p f d : ℝ) * n) / (2 * subgroupIndex p f d) := by
        push_cast; field_simp [hg_pos.ne']; ring
      _ ≤ ((p ^ f : ℝ) ^ m) / (2 * subgroupIndex p f d) := div_le_div_of_nonneg_right hq h2g_pos.le
      _ ≤ (numPowerValues p m f d : ℝ) := numPowerValues_ge hm hf hd hpd
  exact_mod_cast hle_real

/-- Binomial lower bound $\binom{N}{n} \ge \frac{q^{mn}}{(4g)^n n!}$ under `4 * g * n ≤ q ^ m`. -/
theorem choose_numPowerValues_ge {p m f d n : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (hq : 4 * (subgroupIndex p f d : ℝ) * n ≤ (p ^ f : ℝ) ^ m) :
    ((p ^ f : ℝ) ^ (m * n)) / ((4 * (subgroupIndex p f d : ℝ)) ^ n * (n.factorial : ℝ)) ≤
      ((numPowerValues p m f d).choose n : ℝ) := by
  have h2n := two_mul_le_numPowerValues hm hf hd hpd hq
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by
    have : (2 : ℝ) ≤ (p ^ f : ℝ) := by
      exact_mod_cast le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
    linarith
  have hN_ge := numPowerValues_ge hm hf hd hpd
  have hterm : ∀ i ∈ Finset.range n,
      ((p ^ f : ℝ) ^ m) / (4 * (subgroupIndex p f d : ℝ)) ≤
        ((numPowerValues p m f d - i : ℕ) : ℝ) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hsub_nat : numPowerValues p m f d ≤ 2 * (numPowerValues p m f d - i) := by omega
    have hcast : (numPowerValues p m f d : ℝ) ≤
        2 * ((numPowerValues p m f d - i : ℕ) : ℝ) := by exact_mod_cast hsub_nat
    calc
      ((p ^ f : ℝ) ^ m) / (4 * (subgroupIndex p f d : ℝ)) =
          (((p ^ f : ℝ) ^ m) / (2 * subgroupIndex p f d)) / 2 := by ring
      _ ≤ (numPowerValues p m f d : ℝ) / 2 := by linarith
      _ ≤ ((numPowerValues p m f d - i : ℕ) : ℝ) := by linarith
  have hbase_nn : 0 ≤ ((p ^ f : ℝ) ^ m) / (4 * (subgroupIndex p f d : ℝ)) :=
    div_nonneg (pow_nonneg hq_pos.le m) (by positivity)
  have hprod : (((p ^ f : ℝ) ^ m) / (4 * (subgroupIndex p f d : ℝ))) ^ n ≤
      ∏ i ∈ Finset.range n, ((numPowerValues p m f d - i : ℕ) : ℝ) := by
    have hc : (((p ^ f : ℝ) ^ m) / (4 * (subgroupIndex p f d : ℝ))) ^ n =
        ∏ _ ∈ Finset.range n, (((p ^ f : ℝ) ^ m) / (4 * (subgroupIndex p f d : ℝ))) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hc]
    gcongr with i hi
    exact hterm i hi
  have hdesc_nat : (numPowerValues p m f d).choose n * n.factorial =
      ∏ i ∈ Finset.range n, (numPowerValues p m f d - i) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hdesc_real : (((numPowerValues p m f d).choose n : ℝ) * (n.factorial : ℝ)) =
      ∏ i ∈ Finset.range n, ((numPowerValues p m f d - i : ℕ) : ℝ) := by
    exact_mod_cast hdesc_nat
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_pow, ← pow_mul] at hprod
  rw [div_le_iff₀ (mul_pos (pow_pos (by positivity) n) hfac_pos)]
  calc
    (p ^ f : ℝ) ^ (m * n) ≤
        (((numPowerValues p m f d).choose n : ℝ) * (n.factorial : ℝ)) *
          (4 * (subgroupIndex p f d : ℝ)) ^ n := by
      rw [hdesc_real]
      exact (div_le_iff₀ (pow_pos (by positivity) n)).mp hprod
    _ = ((numPowerValues p m f d).choose n : ℝ) *
        ((4 * (subgroupIndex p f d : ℝ)) ^ n * (n.factorial : ℝ)) := by ring

/-! ### 5. Additive character conductor and conductor counts -/

/-- Existence witness showing that every additive character `ψ` is trivial on `pPowIdeal p m f m`.
-/
lemma conductor_exists {p m f : ℕ} [Fact p.Prime] (ψ : AddChar (GaloisRing p m f) ℂ) :
    ∃ r ≤ m, ∀ x ∈ pPowIdeal p m f r, ψ x = 1 :=
  ⟨m, le_rfl, fun x hx ↦ by rw [pPowIdeal_self, Ideal.mem_bot] at hx; rw [hx, ψ.map_zero_eq_one]⟩

/-- Conductor $c(\psi) = \min \{r \le m : \psi|_{p^r R} = 1\}$ of `ψ : AddChar (GaloisRing p m f)
ℂ`. -/
@[expose] noncomputable def conductor {p m f : ℕ} [Fact p.Prime]
    (ψ : AddChar (GaloisRing p m f) ℂ) : ℕ :=
  @Nat.find (fun r ↦ r ≤ m ∧ ∀ x ∈ pPowIdeal p m f r, ψ x = 1) (Classical.decPred _)
    (conductor_exists ψ)

/-- Explicit unfolding of `conductor ψ`. -/
lemma conductor_def {p m f : ℕ} [Fact p.Prime] (ψ : AddChar (GaloisRing p m f) ℂ) :
    conductor ψ =
      @Nat.find (fun r ↦ r ≤ m ∧ ∀ x ∈ pPowIdeal p m f r, ψ x = 1) (Classical.decPred _)
        (conductor_exists ψ) := rfl

/-- The conductor `conductor ψ` never exceeds `m`. -/
theorem conductor_le_length {p m f : ℕ} [Fact p.Prime] (ψ : AddChar (GaloisRing p m f) ℂ) :
    conductor ψ ≤ m :=
  (@Nat.find_spec (fun r ↦ r ≤ m ∧ ∀ x ∈ pPowIdeal p m f r, ψ x = 1) (Classical.decPred _)
    (conductor_exists ψ)).1

@[simp, grind =]
theorem conductor_le_iff {p m f r : ℕ} [Fact p.Prime] {ψ : AddChar (GaloisRing p m f) ℂ} :
    conductor ψ ≤ r ↔ ∀ x ∈ pPowIdeal p m f r, ψ x = 1 := by
  refine ⟨fun hle x hx ↦ ?_, fun hr ↦ ?_⟩
  · exact (@Nat.find_spec (fun s ↦ s ≤ m ∧ ∀ y ∈ pPowIdeal p m f s, ψ y = 1)
      (Classical.decPred _) (conductor_exists ψ)).2 x (pPowIdeal_antitone p m f hle hx)
  · by_cases hrm : r ≤ m
    · exact @Nat.find_min' (fun s ↦ s ≤ m ∧ ∀ y ∈ pPowIdeal p m f s, ψ y = 1)
        (Classical.decPred _) (conductor_exists ψ) r ⟨hrm, hr⟩
    · exact (conductor_le_length ψ).trans (by omega)

/-- If `r < conductor ψ`, then `ψ` is nontrivial on `pPowIdeal p m f r`. -/
theorem exists_ne_one_of_lt_conductor {p m f r : ℕ} [Fact p.Prime]
    {ψ : AddChar (GaloisRing p m f) ℂ} (hr : r < conductor ψ) :
    ∃ x ∈ pPowIdeal p m f r, ψ x ≠ 1 := by
  have hnot : ¬ conductor ψ ≤ r := not_le.mpr hr
  rw [conductor_le_iff] at hnot; push Not at hnot; exact hnot

@[simp, grind =]
theorem conductor_eq_zero_iff {p m f : ℕ} [Fact p.Prime] {ψ : AddChar (GaloisRing p m f) ℂ} :
    conductor ψ = 0 ↔ ψ = 1 := by
  rw [← Nat.le_zero, conductor_le_iff, pPowIdeal_zero, DFunLike.ext_iff]; simp

/-- The trivial additive character `1` has conductor `0`. -/
theorem conductor_one (p : ℕ) [Fact p.Prime] (m f : ℕ) :
    conductor (1 : AddChar (GaloisRing p m f) ℂ) = 0 :=
  conductor_eq_zero_iff.mpr rfl

/-- Equivalence between characters of conductor `≤ r` and `AddChar (QuotientRing p m f r) ℂ`. -/
private noncomputable def conductorLeEquivAddCharQuotient (p : ℕ) [Fact p.Prime] (m f r : ℕ) :
    {ψ : AddChar (GaloisRing p m f) ℂ // conductor ψ ≤ r} ≃
      AddChar (QuotientRing p m f r) ℂ where
  toFun ψ :=
    { toFun := fun z ↦ Quotient.liftOn' z (fun x ↦ ψ.1 x) fun x y hxy ↦ by
        have hmem : x - y ∈ pPowIdeal p m f r :=
          (Submodule.quotientRel_def (pPowIdeal p m f r)).mp hxy
        have h1 : ψ.1 (x - y) = 1 := conductor_le_iff.mp ψ.2 (x - y) hmem
        calc
          ψ.1 x = ψ.1 (x - y + y) := by rw [sub_add_cancel]
          _ = ψ.1 (x - y) * ψ.1 y := ψ.1.map_add_eq_mul (x - y) y
          _ = ψ.1 y := by rw [h1, one_mul]
      map_zero_eq_one' := ψ.1.map_zero_eq_one
      map_add_eq_mul' := fun z₁ z₂ ↦ by
        obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
        obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
        exact ψ.1.map_add_eq_mul x₁ x₂ }
  invFun χ :=
    ⟨χ.compAddMonoidHom (Ideal.Quotient.mk (pPowIdeal p m f r)).toAddMonoidHom,
      conductor_le_iff.mpr fun x hx ↦ by
        change χ (Ideal.Quotient.mk (pPowIdeal p m f r) x) = 1
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, χ.map_zero_eq_one]⟩
  left_inv _ := by ext; rfl
  right_inv χ := by ext z; obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl

/-- For `1 ≤ f` and `r ≤ m`, the number of additive characters with `conductor ψ ≤ r` is
`(p ^ f) ^ r`. -/
theorem card_conductor_le {p m f r : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hr : r ≤ m) :
    #(Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ ≤ r}).toFinset =
      (p ^ f) ^ r := by
  rw [← card_quotientRing (p := p) hf hr, ← AddChar.card_eq, ← Finset.card_univ]
  refine Finset.card_bij
    (fun ψ hψ ↦ conductorLeEquivAddCharQuotient p m f r ⟨ψ, (Set.Finite.mem_toFinset _).mp hψ⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦
      congrArg Subtype.val ((conductorLeEquivAddCharQuotient p m f r).injective heq))
    fun χ _ ↦
      let ψ := (conductorLeEquivAddCharQuotient p m f r).symm χ
      ⟨ψ.1, (Set.Finite.mem_toFinset _).mpr ψ.2,
        (conductorLeEquivAddCharQuotient p m f r).apply_symm_apply χ⟩

/-- Exactly `1` additive character of `GaloisRing p m f` has conductor `0`. -/
theorem card_conductor_zero (p : ℕ) [Fact p.Prime] (m f : ℕ) :
    #(Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ = 0}).toFinset = 1 := by
  have heq : (Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ = 0}).toFinset =
      {(1 : AddChar (GaloisRing p m f) ℂ)} := by
    ext ψ
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact conductor_eq_zero_iff
  rw [heq, Finset.card_singleton]

/-- For `1 ≤ f` and `1 ≤ r ≤ m`, the number of additive characters with `conductor ψ = r` is
`(p ^ f) ^ r - (p ^ f) ^ (r - 1)`. -/
theorem card_conductor_eq {p m f r : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hr1 : 1 ≤ r)
    (hrm : r ≤ m) :
    #(Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ = r}).toFinset =
      (p ^ f) ^ r - (p ^ f) ^ (r - 1) := by
  classical
  let hf_le := Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ ≤ r}
  let hf_prev := Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ ≤ r - 1}
  let hf_eq := Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ = r}
  have hunion : hf_le.toFinset = hf_prev.toFinset ∪ hf_eq.toFinset := by
    ext ψ
    rw [Finset.mem_union, hf_le.mem_toFinset, hf_prev.mem_toFinset, hf_eq.mem_toFinset]
    change conductor ψ ≤ r ↔ conductor ψ ≤ r - 1 ∨ conductor ψ = r
    omega
  have hdisj : Disjoint hf_prev.toFinset hf_eq.toFinset :=
    Finset.disjoint_left.mpr fun ψ h₁ h₂ ↦ by
      have h₁' : conductor ψ ≤ r - 1 := hf_prev.mem_toFinset.mp h₁
      have h₂' : conductor ψ = r := hf_eq.mem_toFinset.mp h₂
      omega
  have hcard : #hf_le.toFinset = #hf_prev.toFinset + #hf_eq.toFinset := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hle_r : #hf_le.toFinset = (p ^ f) ^ r := card_conductor_le hf hrm
  have hle_prev : #hf_prev.toFinset = (p ^ f) ^ (r - 1) := card_conductor_le hf (by omega)
  change #hf_eq.toFinset = (p ^ f) ^ r - (p ^ f) ^ (r - 1)
  omega

end Papers.arxiv_2610_28837
