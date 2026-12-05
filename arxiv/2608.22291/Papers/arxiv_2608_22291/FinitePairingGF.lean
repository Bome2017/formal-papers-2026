module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2608_22291.Defs

import Mathlib.Algebra.Polynomial.Laurent

/-!
# Finite Bivariate Pairing Recurrence and Double-Sum Formula

This module formalizes the four-term recurrence, $q$-Pascal combination, and finite double-sum
representation for the finite bivariate pairing generating function `finitePairingGF N y z` and
its series-weighted counterpart `finitePairingGFSeries N y z`.

## Main declarations

- `finitePairingGF_recurrence`: four-term recurrence expressing `finitePairingGF (N + 1) y z`
  in terms of `finitePairingGF N y z`, `finitePairingGF N y z⁻¹`, `finitePairingGF N 1 z`, and
  `finitePairingGF N 1 z⁻¹` for units `z : Rˣ`.
- `finite_gf_first_pair`: $q$-Pascal combination of the first two terms in the finite
  recurrence.
- `finite_pairing_gf_formula`: universal double-sum formula for `finitePairingGF N y z` over any
  commutative ring `R` and arbitrary weights `y z : R`.
- `finitePairingGFSeries_formula`: series-weighted double-sum formula for
  `finitePairingGFSeries N y z` with `y z : R⟦X⟧`.

## Source correspondence

Formalizes the finite generating-function lemma and its recurrence from Section "The partition
pairing theorem" of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2608_22291

/-! ### Private Helpers -/

private theorem isUnit_one_sub_X_pow {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d) :
    IsUnit (1 - PowerSeries.X ^ d : R⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hd.ne'])

private theorem map_invQPochSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) :
    PowerSeries.map φ (PowerSeries.invQPochSeries R d hd m) =
      PowerSeries.invQPochSeries S d hd m := by
  have hmR := PowerSeries.qPochhammer_mul_invQPochSeries R d hd (Int.natCast_nonneg m)
  have hmS := PowerSeries.invQPochSeries_mul_qPochhammer S d hd (Int.natCast_nonneg m)
  rw [Int.toNat_natCast] at hmR hmS
  have h1 : TauCeti.qPochhammer (PowerSeries.X ^ d : S⟦X⟧) (PowerSeries.X ^ d : S⟦X⟧) m *
      PowerSeries.map φ (PowerSeries.invQPochSeries R d hd m) = 1 := by
    have hmap : PowerSeries.map φ
        (TauCeti.qPochhammer (PowerSeries.X ^ d : R⟦X⟧) (PowerSeries.X ^ d : R⟦X⟧) m) =
        TauCeti.qPochhammer (PowerSeries.X ^ d : S⟦X⟧) (PowerSeries.X ^ d : S⟦X⟧) m := by
      rw [TauCeti.map_qPochhammer]; simp
    rw [← hmap, ← map_mul, hmR, map_one]
  have hm := congrArg (PowerSeries.invQPochSeries S d hd m * ·) h1
  rwa [← mul_assoc, hmS, one_mul, mul_one] at hm

private theorem map_qBinom_X_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d N t : ℕ) :
    PowerSeries.map φ (QAnalogue.qBinom (PowerSeries.X ^ d : R⟦X⟧) N t) =
      QAnalogue.qBinom (PowerSeries.X ^ d : S⟦X⟧) N t := by
  rw [QAnalogue.map_qBinom]; simp

private theorem invQPochSeries_two_sub_prev {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.X ^ (2 * (k + 1)) * PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) -
        PowerSeries.invQPochSeries R 2 (by decide) k := by
  have hk1 := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide)
    (Int.natCast_nonneg (k + 1))
  have hk := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide) (Int.natCast_nonneg k)
  simp only [Int.toNat_natCast] at hk1 hk
  have hsucc : TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (k + 1) =
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
        (1 - PowerSeries.X ^ (2 * (k + 1))) := by
    rw [TauCeti.qPochhammer_succ, show (PowerSeries.X ^ 2 : R⟦X⟧) * (PowerSeries.X ^ 2) ^ k =
      PowerSeries.X ^ (2 * (k + 1)) by ring]
  have hmul : (1 - PowerSeries.X ^ (2 * (k + 1))) *
      PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 (by decide) k := by
    calc (1 - PowerSeries.X ^ (2 * (k + 1))) *
          PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ)
        = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
              PowerSeries.invQPochSeries R 2 (by decide) k) *
            (1 - PowerSeries.X ^ (2 * (k + 1))) *
            PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) := by rw [hk, one_mul]
      _ = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (k + 1) *
              PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ)) *
            PowerSeries.invQPochSeries R 2 (by decide) k := by rw [hsucc]; ring
      _ = PowerSeries.invQPochSeries R 2 (by decide) k := by rw [hk1, one_mul]
  rw [sub_mul, one_mul] at hmul
  rw [← hmul]; ring

private theorem sum_X_pow_mul_invQPochSeries_two (R : Type*) [CommRing R] (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        PowerSeries.X ^ (2 * m) * PowerSeries.invQPochSeries R 2 (by decide) m =
      PowerSeries.invQPochSeries R 2 (by decide) N := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, mul_zero, pow_zero, one_mul, Nat.cast_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, ← Nat.cast_add_one N,
      invQPochSeries_two_sub_prev, add_sub_cancel]

private theorem ringInverse_mul_invQPochSeries_two (R : Type*) [CommRing R] (N : ℕ) :
    Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1)) : R⟦X⟧) *
        PowerSeries.invQPochSeries R 2 (by decide) N =
      PowerSeries.invQPochSeries R 2 (by decide) (N + 1 : ℕ) := by
  have hu := isUnit_one_sub_X_pow (R := R) (show 0 < 2 * (N + 1) by omega)
  have hrel : (1 - PowerSeries.X ^ (2 * (N + 1))) *
      PowerSeries.invQPochSeries R 2 (by decide) (N + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 (by decide) N := by
    have h := invQPochSeries_two_sub_prev (R := R) N
    rw [sub_mul, one_mul, h]; ring
  calc Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1)) : R⟦X⟧) *
        PowerSeries.invQPochSeries R 2 (by decide) N
      = Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1)) : R⟦X⟧) *
          ((1 - PowerSeries.X ^ (2 * (N + 1))) *
            PowerSeries.invQPochSeries R 2 (by decide) (N + 1 : ℕ)) := by rw [hrel]
    _ = PowerSeries.invQPochSeries R 2 (by decide) (N + 1 : ℕ) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

private theorem unit_pow_sub_eq_mul_inv {R : Type*} [CommRing R] (z : Rˣ) {a b : ℕ}
    (hab : b ≤ a) :
    (z : R) ^ (a - b) = (z : R) ^ a * ((z⁻¹ : Rˣ) : R) ^ b := by
  have h : (z : R) ^ a * ((z⁻¹ : Rˣ) : R) ^ b =
      (z : R) ^ (a - b) * ((z : R) * ((z⁻¹ : Rˣ) : R)) ^ b := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
  rw [h, Units.mul_inv, one_pow, mul_one]

private theorem pairingS_le_of_mem_restricted {n N : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.restricted n (· ≤ N)) : pairingS p ≤ N := by
  by_cases hne : (unpairedFinset p).Nonempty
  · exact (pairingS_le_max_unpaired hne).trans
      ((Finset.mem_filter.mp hp).2 _ (mem_parts_of_mem_unpairedFinset (Finset.max'_mem _ hne)))
  · rw [pairingS_eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]; exact Nat.zero_le N

section EvalAtX
open scoped Polynomial

private noncomputable def evalAtX {R : Type*} [CommRing R] : (R⟦X⟧)⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun k ↦
    ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff (k - n) (PowerSeries.coeff n f)
  map_one' := PowerSeries.ext fun k ↦ by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro n _ hn; simp [PowerSeries.coeff_one, hn]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  map_mul' f g := PowerSeries.ext fun k ↦ by
    have coeff_eval_trunc : ∀ (h : (R⟦X⟧)⟦X⟧) (m : ℕ), m ≤ k →
        (Polynomial.eval (PowerSeries.X : R⟦X⟧) (PowerSeries.trunc (k + 1) h)).coeff m =
          ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff (m - n) (PowerSeries.coeff n h) := by
      intro h m hm
      have hdeg_lt : (PowerSeries.trunc (k + 1) h).natDegree < k + 1 :=
        lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦
          by rw [PowerSeries.coeff_trunc, ite_eq_right (Nat.not_lt.mpr hn)])
          (Nat.lt_succ_self k)
      rw [Polynomial.eval_eq_sum_range' hdeg_lt, map_sum]
      have hterm : ∀ n ∈ Finset.range (k + 1),
          ((PowerSeries.trunc (k + 1) h).coeff n * (PowerSeries.X : R⟦X⟧) ^ n).coeff m =
            if n ≤ m then PowerSeries.coeff (m - n) (PowerSeries.coeff n h) else 0 := by
        intro n hn
        rw [PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.mp hn),
          PowerSeries.coeff_mul_X_pow']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hprod_trunc :
        (Polynomial.eval (PowerSeries.X : R⟦X⟧) (PowerSeries.trunc (k + 1) (f * g))).coeff k =
          (Polynomial.eval (PowerSeries.X : R⟦X⟧)
            (PowerSeries.trunc (k + 1) f * PowerSeries.trunc (k + 1) g)).coeff k := by
      have hdeg : ∀ (P : (R⟦X⟧)[X]),
          (Polynomial.eval (PowerSeries.X : R⟦X⟧) P).coeff k =
            ∑ n ∈ Finset.range (k + 1), (P.coeff n).coeff (k - n) := by
        intro P
        by_cases hPk : P.natDegree < k + 1
        · rw [Polynomial.eval_eq_sum_range' hPk, map_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [PowerSeries.coeff_mul_X_pow',
            ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
        · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree), map_sum,
            ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ P.natDegree.succ))]
          · refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [PowerSeries.coeff_mul_X_pow',
              ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
          · intro n _ hnk
            rw [PowerSeries.coeff_mul_X_pow',
              ite_eq_right (by rw [Finset.mem_range] at hnk; omega)]
      rw [hdeg, hdeg]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnlt : n < k + 1 := Finset.mem_range.mp hn
      rw [PowerSeries.coeff_trunc, ite_eq_left hnlt, Polynomial.coeff_mul, PowerSeries.coeff_mul]
      congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hfst : x.1 < k + 1 := by rw [Finset.mem_antidiagonal] at hx; omega
      have hsnd : x.2 < k + 1 := by rw [Finset.mem_antidiagonal] at hx; omega
      rw [PowerSeries.coeff_trunc, ite_eq_left hfst, PowerSeries.coeff_trunc, ite_eq_left hsnd]
    rw [PowerSeries.coeff_mk, ← coeff_eval_trunc (f * g) k le_rfl, hprod_trunc, Polynomial.eval_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h1 : x.1 ≤ k := by rw [Finset.mem_antidiagonal] at hx; omega
    have h2 : x.2 ≤ k := by rw [Finset.mem_antidiagonal] at hx; omega
    rw [coeff_eval_trunc f x.1 h1, coeff_eval_trunc g x.2 h2, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
  map_zero' := PowerSeries.ext fun k ↦ by simp
  map_add' f g := PowerSeries.ext fun k ↦ by
    simp only [PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib]

end EvalAtX

@[simp] private theorem evalAtX_C {R : Type*} [CommRing R] (a : R⟦X⟧) :
    evalAtX (PowerSeries.C a) = a := by
  ext k; rw [evalAtX, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [PowerSeries.coeff_C_of_ne_zero hn]
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

@[simp] private theorem evalAtX_X {R : Type*} [CommRing R] :
    evalAtX (PowerSeries.X : (R⟦X⟧)⟦X⟧) = (PowerSeries.X : R⟦X⟧) := by
  ext k; rw [evalAtX, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_X]
  rcases k with _ | k
  · simp
  · rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_one]
    · intro n _ hn; simp [PowerSeries.coeff_X, hn]
    · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))

@[simp] private theorem evalAtX_map_C {R : Type*} [CommRing R] (h : R⟦X⟧) :
    evalAtX (PowerSeries.map (PowerSeries.C : R →+* R⟦X⟧) h) = h := by
  ext k; rw [evalAtX, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    Finset.sum_eq_single k]
  · simp
  · intro n hn _
    have hne : k - n ≠ 0 := by rw [Finset.mem_range] at hn; omega
    simp [PowerSeries.coeff_C_of_ne_zero hne]
  · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-! ### Finite Pairing Recurrence and Double-Sum Formula -/

private theorem finitePairingGF_succ_master {R : Type*} [CommRing R] (N : ℕ) (y : R) (z : Rˣ) :
    finitePairingGF (N + 1) y (z : R) =
      finitePairingGF N y (z : R) +
      PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
        finitePairingGF N y ((z⁻¹ : Rˣ) : R) +
      PowerSeries.C (y ^ (N + 1)) * PowerSeries.X ^ (2 * (N + 1)) *
        finitePairingGF (N + 1) 1 (z : R) := by
  ext n
  rw [coeff_finitePairingGF, map_add, map_add]
  set S := Nat.Partition.restricted n (· ≤ N + 1)
  set P₀ := S.filter fun p ↦ p.parts.count (N + 1) = 0
  set P₁ := S.filter fun p ↦ p.parts.count (N + 1) = 1
  set P₂ := S.filter fun p ↦ 2 ≤ p.parts.count (N + 1)
  have hS012 : S = (P₀ ∪ P₁) ∪ P₂ := by
    ext p; simp only [Finset.mem_union, P₀, P₁, P₂, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
    · rcases Nat.lt_trichotomy (p.parts.count (N + 1)) 1 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hp, by omega⟩)
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h2⟩
    · rcases h with (⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩ <;> exact hp
  have hd01 : Disjoint P₀ P₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hd012 : Disjoint (P₀ ∪ P₁) P₂ := Finset.disjoint_left.mpr fun p hp01 hp2 ↦ by
    simp only [Finset.mem_union, P₀, P₁, P₂, Finset.mem_filter] at hp01 hp2
    rcases hp01 with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
  rw [hS012, Finset.sum_union hd012, Finset.sum_union hd01]
  have hP0_eq : P₀ = Nat.Partition.restricted n (· ≤ N) := by
    ext p; simp only [P₀, S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hle, h0⟩ a ha ↦ ?_, fun hle ↦ ⟨fun a ha ↦ (hle a ha).trans (Nat.le_succ N), ?_⟩⟩
    · have hne : a ≠ N + 1 := fun heq ↦ by
        rw [heq] at ha; exact (Multiset.count_pos.mpr ha).ne' h0
      have := hle a ha; omega
    · exact Multiset.count_eq_zero.mpr fun hm ↦ by have := hle (N + 1) hm; omega
  have hsum0 : ∑ p ∈ P₀, y ^ pairingR p * (z : R) ^ pairingS p =
      (finitePairingGF N y (z : R)).coeff n := by
    rw [hP0_eq, coeff_finitePairingGF]
  have hsum1 : ∑ p ∈ P₁, y ^ pairingR p * (z : R) ^ pairingS p =
      (PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
        finitePairingGF N y ((z⁻¹ : Rˣ) : R)).coeff n := by
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hn : N + 1 ≤ n
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hn, coeff_finitePairingGF, Finset.mul_sum]
      refine Finset.sum_nbij'
        (fun p ↦ if hp : p ∈ P₁ then
          ⟨p.parts.erase (N + 1),
            fun {_} ha ↦ p.parts_pos (Multiset.erase_subset _ _ ha),
            by
              have hmem : N + 1 ∈ p.parts := Multiset.count_pos.mp
                (by rw [(Finset.mem_filter.mp hp).2]; omega)
              have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
              rw [p.parts_sum, Multiset.sum_cons] at hs; omega⟩
          else Nat.Partition.indiscrete (n - (N + 1)))
        (fun q ↦ ⟨(N + 1) ::ₘ q.parts,
          fun {a} ha ↦ (Multiset.mem_cons.mp ha).elim
            (fun h ↦ by rw [h]; exact Nat.succ_pos N) fun h ↦ q.parts_pos h,
          by rw [Multiset.sum_cons, q.parts_sum]; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp; rw [dite_eq_left hp]
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        have hmem := Multiset.erase_subset (N + 1) p.parts ha
        have hle := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 a hmem
        have hc := (Finset.mem_filter.mp hp).2
        have hne : a ≠ N + 1 := fun heq ↦ by
          subst heq; have := Multiset.count_erase_self (N + 1) p.parts
          have hpos := Multiset.count_pos.mpr ha; omega
        omega
      · intro q hq
        simp only [P₁, S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          at hq ⊢
        refine ⟨fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h.le)
          fun h ↦ (hq a h).trans (Nat.le_succ N), ?_⟩
        rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr fun hm ↦ by have := hq _ hm; omega]
      · intro p hp; rw [dite_eq_left hp]; apply Nat.Partition.ext; dsimp only
        exact Multiset.cons_erase (Multiset.count_pos.mp
          (by rw [(Finset.mem_filter.mp hp).2]; omega))
      · intro q hq
        have hcons_mem : (⟨(N + 1) ::ₘ q.parts,
            fun {a} ha ↦ (Multiset.mem_cons.mp ha).elim
              (fun h ↦ by rw [h]; exact Nat.succ_pos N) fun h ↦ q.parts_pos h,
            by rw [Multiset.sum_cons, q.parts_sum]; omega⟩ : Nat.Partition n) ∈ P₁ := by
          simp only [P₁, S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
            at hq ⊢
          refine ⟨fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h.le)
            fun h ↦ (hq a h).trans (Nat.le_succ N), ?_⟩
          rw [Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr fun hm ↦ by have := hq _ hm; omega]
        rw [dite_eq_left hcons_mem]; apply Nat.Partition.ext; exact Multiset.erase_cons_head _ _
      · intro p hp; rw [dite_eq_left hp]
        set q : Nat.Partition (n - (N + 1)) := ⟨p.parts.erase (N + 1),
          fun {_} ha ↦ p.parts_pos (Multiset.erase_subset _ _ ha),
          by
            have hmem : N + 1 ∈ p.parts := Multiset.count_pos.mp
              (by rw [(Finset.mem_filter.mp hp).2]; omega)
            have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
            rw [p.parts_sum, Multiset.sum_cons] at hs; omega⟩
        have hq_rest : q ∈ Nat.Partition.restricted (n - (N + 1)) (· ≤ N) := by
          simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have hmem := Multiset.erase_subset (N + 1) p.parts ha
          have hle := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 a hmem
          have hc := (Finset.mem_filter.mp hp).2
          have hne : a ≠ N + 1 := fun heq ↦ by
            subst heq; have := Multiset.count_erase_self (N + 1) p.parts
            have hpos : 0 < (p.parts.erase (N + 1)).count (N + 1) := Multiset.count_pos.mpr ha
            omega
          omega
        have hmem : N + 1 ∈ p.parts := Multiset.count_pos.mp
          (by rw [(Finset.mem_filter.mp hp).2]; omega)
        have hcons : p.parts = (N + 1) ::ₘ q.parts := (Multiset.cons_erase hmem).symm
        have hlt_parts : ∀ a ∈ q.parts, a < N + 1 := fun a ha ↦
          Nat.lt_succ_of_le ((Finset.mem_filter.mp hq_rest).2 a ha)
        have hlt_unp : ∀ u ∈ unpairedFinset q, u < N + 1 := fun u hu ↦
          hlt_parts u (mem_parts_of_mem_unpairedFinset hu)
        have hR : pairingR p = pairingR q := pairingR_insert_largest_of_one hcons hlt_parts
        have hS : pairingS p = (N + 1) - pairingS q := pairingS_insert_largest hcons hlt_unp
        have hsle : pairingS q ≤ N + 1 :=
          (pairingS_le_of_mem_restricted hq_rest).trans (Nat.le_succ N)
        rw [hR, hS, unit_pow_sub_eq_mul_inv z hsle]; ring
    · have hn' : n < N + 1 := Nat.lt_of_not_le hn
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hn'), mul_zero,
        Finset.sum_eq_zero]
      intro p hp
      have hmem : N + 1 ∈ p.parts := Multiset.count_pos.mp
        (by rw [(Finset.mem_filter.mp hp).2]; omega)
      have hle := Multiset.le_sum_of_mem hmem
      rw [p.parts_sum] at hle; omega
  have hsum2 : ∑ p ∈ P₂, y ^ pairingR p * (z : R) ^ pairingS p =
      (PowerSeries.C (y ^ (N + 1)) * PowerSeries.X ^ (2 * (N + 1)) *
        finitePairingGF (N + 1) 1 (z : R)).coeff n := by
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hn : 2 * (N + 1) ≤ n
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hn, coeff_finitePairingGF, Finset.mul_sum]
      refine Finset.sum_nbij'
        (fun p ↦ if hp : p ∈ P₂ then
          ⟨p.parts - Multiset.replicate 2 (N + 1),
            fun {_} ha ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha),
            by
              have hle_rep : Multiset.replicate 2 (N + 1) ≤ p.parts := Multiset.le_iff_count.mpr
                fun a ↦ by
                  rw [Multiset.count_replicate]; split_ifs with h
                  · rw [← h]; exact (Finset.mem_filter.mp hp).2
                  · exact Nat.zero_le _
              have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hle_rep)
              rw [Multiset.sum_add, p.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hs; omega⟩
          else Nat.Partition.indiscrete (n - 2 * (N + 1)))
        (fun q ↦ ⟨Multiset.replicate 2 (N + 1) + q.parts,
          fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
            (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; exact Nat.succ_pos N)
            fun h ↦ q.parts_pos h,
          by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum]; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp; rw [dite_eq_left hp]
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 a
          (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
      · intro q hq
        simp only [P₂, S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          at hq ⊢
        refine ⟨fun a ha ↦ (Multiset.mem_add.mp ha).elim
          (fun h ↦ (Multiset.eq_of_mem_replicate h).le) (hq a), ?_⟩
        rw [Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl]; omega
      · intro p hp; rw [dite_eq_left hp]; apply Nat.Partition.ext; dsimp only
        have hle_rep : Multiset.replicate 2 (N + 1) ≤ p.parts := Multiset.le_iff_count.mpr
          fun a ↦ by
            rw [Multiset.count_replicate]; split_ifs with h
            · rw [← h]; exact (Finset.mem_filter.mp hp).2
            · exact Nat.zero_le _
        rw [add_comm]; exact Multiset.sub_add_cancel hle_rep
      · intro q hq
        have hmem_p2 : (⟨Multiset.replicate 2 (N + 1) + q.parts,
            fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
              (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; exact Nat.succ_pos N)
              fun h ↦ q.parts_pos h,
            by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum]; omega⟩ :
            Nat.Partition n) ∈ P₂ := by
          simp only [P₂, S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
            at hq ⊢
          refine ⟨fun a ha ↦ (Multiset.mem_add.mp ha).elim
            (fun h ↦ (Multiset.eq_of_mem_replicate h).le) (hq a), ?_⟩
          rw [Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl]; omega
        rw [dite_eq_left hmem_p2]; apply Nat.Partition.ext; dsimp only
        rw [add_comm, Multiset.add_sub_cancel_right]
      · intro p hp; rw [dite_eq_left hp]
        set q : Nat.Partition (n - 2 * (N + 1)) := ⟨p.parts - Multiset.replicate 2 (N + 1),
          fun {_} ha ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha),
          by
            have hle_rep : Multiset.replicate 2 (N + 1) ≤ p.parts := Multiset.le_iff_count.mpr
              fun a ↦ by
                rw [Multiset.count_replicate]; split_ifs with h
                · rw [← h]; exact (Finset.mem_filter.mp hp).2
                · exact Nat.zero_le _
            have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hle_rep)
            rw [Multiset.sum_add, p.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hs; omega⟩
        have hR : pairingR p = N + 1 := by
          rw [pairingR_eq_iff (Nat.succ_pos N)]
          refine ⟨(Finset.mem_filter.mp hp).2, fun a ha ↦ ?_⟩
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 a
            (Multiset.count_pos.mp (by omega))
        have hle_rep : Multiset.replicate 2 (N + 1) ≤ p.parts := Multiset.le_iff_count.mpr
          fun a ↦ by
            rw [Multiset.count_replicate]; split_ifs with h
            · rw [← h]; exact (Finset.mem_filter.mp hp).2
            · exact Nat.zero_le _
        have hp_eq : p.parts = Multiset.replicate 2 (N + 1) + q.parts :=
          (Multiset.sub_add_cancel hle_rep).symm.trans (add_comm _ _)
        have hunp : unpairedFinset p = unpairedFinset q := by
          ext a; rw [mem_unpairedFinset_iff, mem_unpairedFinset_iff, hp_eq, Multiset.count_add,
            Multiset.count_replicate]
          split_ifs with ha
          · simp only [Nat.odd_iff]; omega
          · simp
        have hS : pairingS p = pairingS q := by
          rw [pairingS_def, pairingS_def, unpairedPartsList_def, unpairedPartsList_def, hunp]
        rw [hR, hS, one_pow, one_mul]
    · have hn' : n < 2 * (N + 1) := Nat.lt_of_not_le hn
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hn'), mul_zero,
        Finset.sum_eq_zero]
      intro p hp
      have hle_rep : Multiset.replicate 2 (N + 1) ≤ p.parts := Multiset.le_iff_count.mpr fun a ↦ by
        rw [Multiset.count_replicate]; split_ifs with h
        · rw [← h]; exact (Finset.mem_filter.mp hp).2
        · exact Nat.zero_le _
      have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle_rep)
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum; omega
  rw [hsum0, hsum1, hsum2]

/-- Four-term recurrence for the finite pairing generating function `finitePairingGF`. -/
theorem finitePairingGF_recurrence {R : Type*} [CommRing R] (N : ℕ) (y : R) (z : Rˣ) :
    finitePairingGF (N + 1) y (z : R) =
      finitePairingGF N y (z : R) +
      PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
        finitePairingGF N y ((z⁻¹ : Rˣ) : R) +
      Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (2 * (N + 1)) *
        PowerSeries.C (y ^ (N + 1)) * finitePairingGF N 1 (z : R) +
      Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (3 * (N + 1)) *
        PowerSeries.C (y ^ (N + 1) * (z : R) ^ (N + 1)) *
        finitePairingGF N 1 ((z⁻¹ : Rˣ) : R) := by
  have hm := finitePairingGF_succ_master N y z
  have hm1 := finitePairingGF_succ_master N (1 : R) z
  simp only [one_pow, map_one, one_mul] at hm1
  have hu := isUnit_one_sub_X_pow (R := R) (show 0 < 2 * (N + 1) by omega)
  have h1z_eq : (1 - PowerSeries.X ^ (2 * (N + 1))) * finitePairingGF (N + 1) 1 (z : R) =
      finitePairingGF N 1 (z : R) +
        PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
          finitePairingGF N 1 ((z⁻¹ : Rˣ) : R) := by
    rw [sub_mul, one_mul]
    conv_lhs => lhs; rw [hm1]
    ring
  have hA1 : finitePairingGF (N + 1) 1 (z : R) =
      Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1)) : R⟦X⟧) *
        (finitePairingGF N 1 (z : R) +
          PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
            finitePairingGF N 1 ((z⁻¹ : Rˣ) : R)) := by
    calc finitePairingGF (N + 1) 1 (z : R)
        = (Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1)) : R⟦X⟧) *
            (1 - PowerSeries.X ^ (2 * (N + 1)))) * finitePairingGF (N + 1) 1 (z : R) := by
          rw [Ring.inverse_mul_cancel _ hu, one_mul]
      _ = Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1)) : R⟦X⟧) *
            ((1 - PowerSeries.X ^ (2 * (N + 1))) * finitePairingGF (N + 1) 1 (z : R)) := by
          rw [mul_assoc]
      _ = _ := by rw [h1z_eq]
  rw [hA1] at hm
  rw [hm]
  have hpow3 : (PowerSeries.X : R⟦X⟧) ^ (2 * (N + 1)) * PowerSeries.X ^ (N + 1) =
      PowerSeries.X ^ (3 * (N + 1)) := by
    rw [← pow_add, show 2 * (N + 1) + (N + 1) = 3 * (N + 1) by omega]
  have hC : PowerSeries.C (y ^ (N + 1)) * PowerSeries.C ((z : R) ^ (N + 1)) =
      PowerSeries.C (y ^ (N + 1) * (z : R) ^ (N + 1)) := (map_mul _ _ _).symm
  calc finitePairingGF N y (z : R) +
        PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
          finitePairingGF N y ((z⁻¹ : Rˣ) : R) +
        PowerSeries.C (y ^ (N + 1)) * PowerSeries.X ^ (2 * (N + 1)) *
          (Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) *
            (finitePairingGF N 1 (z : R) +
              PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
                finitePairingGF N 1 ((z⁻¹ : Rˣ) : R)))
      = finitePairingGF N y (z : R) +
          PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
            finitePairingGF N y ((z⁻¹ : Rˣ) : R) +
          Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (2 * (N + 1)) *
            PowerSeries.C (y ^ (N + 1)) * finitePairingGF N 1 (z : R) +
          Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) *
            (PowerSeries.X ^ (2 * (N + 1)) * PowerSeries.X ^ (N + 1)) *
            (PowerSeries.C (y ^ (N + 1)) * PowerSeries.C ((z : R) ^ (N + 1))) *
            finitePairingGF N 1 ((z⁻¹ : Rˣ) : R) := by ring
    _ = _ := by rw [hpow3, hC]

/-- Combining the first two terms of the finite recurrence via the $q$-Pascal identity. -/
theorem finite_gf_first_pair {R : Type*} [CommRing R] (N : ℕ) (y : R) (z : Rˣ) :
    (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
        PowerSeries.C (y ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
          PowerSeries.invQPochSeries R 2 (by decide) m *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) +
      PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
        (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
          PowerSeries.C (y ^ m * ((z⁻¹ : Rˣ) : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) =
    ∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 2),
      PowerSeries.C (y ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
        PowerSeries.invQPochSeries R 2 (by decide) m *
        QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) t := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  have hsecond :
      ∑ t ∈ Finset.range (N + 1), PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
          (PowerSeries.C (y ^ m * ((z⁻¹ : Rˣ) : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) =
        ∑ s ∈ Finset.range (N + 1),
          PowerSeries.C (y ^ m * (z : R) ^ (s + 1)) * PowerSeries.X ^ (2 * m + (s + 1)) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            ((PowerSeries.X ^ 2 : R⟦X⟧) ^ (N - s) *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N s) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsle : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : N - s ≤ N + 1 := by omega
    have hz : (z : R) ^ (N + 1) * ((z⁻¹ : Rˣ) : R) ^ (N - s) = (z : R) ^ (s + 1) := by
      rw [← unit_pow_sub_eq_mul_inv z hsub, show N + 1 - (N - s) = s + 1 by omega]
    have hq : QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N (N - s) =
        QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N s := QAnalogue.qBinom_sub_self _ hsle
    have hx : (PowerSeries.X : R⟦X⟧) ^ (N + 1) * PowerSeries.X ^ (2 * m + (N - s)) =
        PowerSeries.X ^ (2 * m + (s + 1)) * (PowerSeries.X ^ 2) ^ (N - s) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    calc PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
          (PowerSeries.C (y ^ m * ((z⁻¹ : Rˣ) : R) ^ (N - s)) *
            PowerSeries.X ^ (2 * m + (N - s)) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N (N - s))
        = PowerSeries.C (y ^ m * ((z : R) ^ (N + 1) * ((z⁻¹ : Rˣ) : R) ^ (N - s))) *
            (PowerSeries.X ^ (N + 1) * PowerSeries.X ^ (2 * m + (N - s))) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N (N - s) := by
          simp only [map_mul]; ring
      _ = _ := by rw [hz, hx, hq]; ring
  have hfirst :
      ∑ t ∈ Finset.range (N + 1),
          PowerSeries.C (y ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t =
        PowerSeries.C (y ^ m * (z : R) ^ 0) * PowerSeries.X ^ (2 * m + 0) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) 0 +
          ∑ s ∈ Finset.range (N + 1),
            PowerSeries.C (y ^ m * (z : R) ^ (s + 1)) * PowerSeries.X ^ (2 * m + (s + 1)) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N (s + 1) := by
    have hext :
        ∑ t ∈ Finset.range (N + 2),
            PowerSeries.C (y ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t =
          ∑ t ∈ Finset.range (N + 1),
            PowerSeries.C (y ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t := by
      rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self N),
        mul_zero, add_zero]
    rw [← hext, Finset.sum_range_succ', QAnalogue.qBinom_zero_right, QAnalogue.qBinom_zero_right,
      add_comm]
  rw [hfirst, hsecond, add_assoc, ← Finset.sum_add_distrib]
  have hcomb :
      ∑ s ∈ Finset.range (N + 1),
          (PowerSeries.C (y ^ m * (z : R) ^ (s + 1)) * PowerSeries.X ^ (2 * m + (s + 1)) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N (s + 1) +
            PowerSeries.C (y ^ m * (z : R) ^ (s + 1)) * PowerSeries.X ^ (2 * m + (s + 1)) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              ((PowerSeries.X ^ 2 : R⟦X⟧) ^ (N - s) *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N s)) =
        ∑ s ∈ Finset.range (N + 1),
          PowerSeries.C (y ^ m * (z : R) ^ (s + 1)) * PowerSeries.X ^ (2 * m + (s + 1)) *
            PowerSeries.invQPochSeries R 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) (s + 1) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_add, QAnalogue.qBinom_succ_succ']
  rw [hcomb]
  symm
  rw [Finset.sum_range_succ', add_comm]

private theorem finite_pairing_gf_formula_unit {R : Type*} [CommRing R] (N : ℕ) (y : R)
    (z : Rˣ) :
    finitePairingGF N y (z : R) =
      ∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
        PowerSeries.C (y ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
          PowerSeries.invQPochSeries R 2 (by decide) m *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t := by
  induction N generalizing y z with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, pow_zero, mul_one, mul_zero,
      add_zero, pow_zero, map_one, one_mul, one_mul, QAnalogue.qBinom_zero_right, mul_one,
      Nat.cast_zero, PowerSeries.invQPochSeries_zero, finitePairingGF_zero]
  | succ N ih =>
    rw [finitePairingGF_recurrence, ih y z, ih y z⁻¹, ih 1 z, ih 1 z⁻¹, finite_gf_first_pair]
    have h34 :
        Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (2 * (N + 1)) *
            PowerSeries.C (y ^ (N + 1)) *
            (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
              PowerSeries.C ((1 : R) ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
                PowerSeries.invQPochSeries R 2 (by decide) m *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) +
          Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (3 * (N + 1)) *
            PowerSeries.C (y ^ (N + 1) * (z : R) ^ (N + 1)) *
            (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
              PowerSeries.C ((1 : R) ^ m * ((z⁻¹ : Rˣ) : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
                PowerSeries.invQPochSeries R 2 (by decide) m *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) =
          ∑ t ∈ Finset.range (N + 2),
            PowerSeries.C (y ^ (N + 1) * (z : R) ^ t) * PowerSeries.X ^ (2 * (N + 1) + t) *
              PowerSeries.invQPochSeries R 2 (by decide) (N + 1 : ℕ) *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) t := by
      have hpow3 : (PowerSeries.X : R⟦X⟧) ^ (3 * (N + 1)) =
          PowerSeries.X ^ (2 * (N + 1)) * PowerSeries.X ^ (N + 1) := by
        rw [← pow_add, show 2 * (N + 1) + (N + 1) = 3 * (N + 1) by omega]
      have hC : PowerSeries.C (y ^ (N + 1) * (z : R) ^ (N + 1)) =
          PowerSeries.C (y ^ (N + 1)) * PowerSeries.C ((z : R) ^ (N + 1)) := map_mul _ _ _
      have hfactor :
          Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (2 * (N + 1)) *
              PowerSeries.C (y ^ (N + 1)) *
              (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
                PowerSeries.C ((1 : R) ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
                  PowerSeries.invQPochSeries R 2 (by decide) m *
                  QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) +
            Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (3 * (N + 1)) *
              PowerSeries.C (y ^ (N + 1) * (z : R) ^ (N + 1)) *
              (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
                PowerSeries.C ((1 : R) ^ m * ((z⁻¹ : Rˣ) : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
                  PowerSeries.invQPochSeries R 2 (by decide) m *
                  QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) =
            Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (2 * (N + 1)) *
              PowerSeries.C (y ^ (N + 1)) *
              ((∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
                  PowerSeries.C ((1 : R) ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
                    PowerSeries.invQPochSeries R 2 (by decide) m *
                    QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t) +
                PowerSeries.C ((z : R) ^ (N + 1)) * PowerSeries.X ^ (N + 1) *
                  (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
                    PowerSeries.C ((1 : R) ^ m * ((z⁻¹ : Rˣ) : R) ^ t) *
                      PowerSeries.X ^ (2 * m + t) *
                      PowerSeries.invQPochSeries R 2 (by decide) m *
                      QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t)) := by
        rw [hpow3, hC]; ring
      rw [hfactor, finite_gf_first_pair N (1 : R) z]
      have hsep :
          ∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 2),
              PowerSeries.C ((1 : R) ^ m * (z : R) ^ t) * PowerSeries.X ^ (2 * m + t) *
                PowerSeries.invQPochSeries R 2 (by decide) m *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) t =
            (∑ m ∈ Finset.range (N + 1),
                PowerSeries.X ^ (2 * m) * PowerSeries.invQPochSeries R 2 (by decide) m) *
              (∑ t ∈ Finset.range (N + 2),
                PowerSeries.C ((z : R) ^ t) * PowerSeries.X ^ t *
                  QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [one_pow, one_mul, pow_add]; ring
      rw [hsep, sum_X_pow_mul_invQPochSeries_two R N,
        show Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) * PowerSeries.X ^ (2 * (N + 1)) *
            PowerSeries.C (y ^ (N + 1)) *
            (PowerSeries.invQPochSeries R 2 (by decide) N *
              ∑ t ∈ Finset.range (N + 2),
                PowerSeries.C ((z : R) ^ t) * PowerSeries.X ^ t *
                  QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) t) =
          (PowerSeries.C (y ^ (N + 1)) * PowerSeries.X ^ (2 * (N + 1)) *
            (Ring.inverse (1 - PowerSeries.X ^ (2 * (N + 1))) *
              PowerSeries.invQPochSeries R 2 (by decide) N)) *
            ∑ t ∈ Finset.range (N + 2),
              PowerSeries.C ((z : R) ^ t) * PowerSeries.X ^ t *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (N + 1) t by ring,
        ringInverse_mul_invQPochSeries_two R N, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_mul, pow_add]; ring
    rw [add_assoc, h34, ← Finset.sum_range_succ]

/-- Double-sum formula for `finitePairingGF N y z` over an arbitrary commutative ring `R`. -/
theorem finite_pairing_gf_formula {R : Type*} [CommRing R] (N : ℕ) (y z : R) :
    finitePairingGF N y z =
      ∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
        PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
          PowerSeries.invQPochSeries R 2 (by decide) m *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t := by
  let φ : Polynomial (Polynomial ℤ) →+* LaurentPolynomial (Polynomial ℤ) := Polynomial.toLaurent
  let yB : LaurentPolynomial (Polynomial ℤ) := LaurentPolynomial.C (Polynomial.X : Polynomial ℤ)
  let zB : (LaurentPolynomial (Polynomial ℤ))ˣ :=
    (LaurentPolynomial.isUnit_T (R := Polynomial ℤ) 1).unit
  have hL := finite_pairing_gf_formula_unit (R := LaurentPolynomial (Polynomial ℤ)) N yB zB
  have hzB : (zB : LaurentPolynomial (Polynomial ℤ)) = LaurentPolynomial.T 1 := rfl
  rw [hzB] at hL
  have hmap_lhs : PowerSeries.map φ
      (finitePairingGF N (Polynomial.C (Polynomial.X : Polynomial ℤ)) Polynomial.X) =
      finitePairingGF N yB (LaurentPolynomial.T 1) := by
    rw [map_finitePairingGF, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
  have hmap_rhs : PowerSeries.map φ
      (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
        PowerSeries.C ((Polynomial.C (Polynomial.X : Polynomial ℤ)) ^ m * Polynomial.X ^ t) *
          PowerSeries.X ^ (2 * m + t) *
          PowerSeries.invQPochSeries (Polynomial (Polynomial ℤ)) 2 (by decide) m *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : (Polynomial (Polynomial ℤ))⟦X⟧) N t) =
      ∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
        PowerSeries.C (yB ^ m * (LaurentPolynomial.T (R := Polynomial ℤ) 1) ^ t) *
          PowerSeries.X ^ (2 * m + t) *
          PowerSeries.invQPochSeries (LaurentPolynomial (Polynomial ℤ)) 2 (by decide) m *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : (LaurentPolynomial (Polynomial ℤ))⟦X⟧) N t := by
    dsimp only [φ, yB]
    simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X, map_invQPochSeries, map_qBinom_X_pow]
  have heqA : finitePairingGF N (Polynomial.C (Polynomial.X : Polynomial ℤ)) Polynomial.X =
      ∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
        PowerSeries.C ((Polynomial.C (Polynomial.X : Polynomial ℤ)) ^ m * Polynomial.X ^ t) *
          PowerSeries.X ^ (2 * m + t) *
          PowerSeries.invQPochSeries (Polynomial (Polynomial ℤ)) 2 (by decide) m *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : (Polynomial (Polynomial ℤ))⟦X⟧) N t := by
    apply PowerSeries.ext; intro n
    apply Polynomial.toLaurent_injective
    rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, hmap_lhs, hmap_rhs]
    exact congrArg (PowerSeries.coeff n) hL
  let evalY : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) y
  let ψ : Polynomial (Polynomial ℤ) →+* R := Polynomial.eval₂RingHom evalY z
  have hψy : ψ (Polynomial.C (Polynomial.X : Polynomial ℤ)) = y := by simp [ψ, evalY]
  have hψz : ψ Polynomial.X = z := by simp [ψ]
  have hfinal := congrArg (PowerSeries.map ψ) heqA
  simpa only [map_finitePairingGF, hψy, hψz, map_sum, map_mul, map_pow, PowerSeries.map_C,
    PowerSeries.map_X, map_invQPochSeries, map_qBinom_X_pow] using hfinal

/-- Double-sum formula for `finitePairingGFSeries N y z` with series weights `y z : R⟦X⟧`. -/
theorem finitePairingGFSeries_formula {R : Type*} [CommRing R] (N : ℕ) (y z : R⟦X⟧) :
    finitePairingGFSeries N y z =
      ∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N + 1),
        y ^ m * z ^ t * PowerSeries.X ^ (2 * m + t) *
          PowerSeries.invQPochSeries R 2 (by decide) m *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t := by
  have hev := congrArg evalAtX (finite_pairing_gf_formula (R := R⟦X⟧) N y z)
  have hlhs : evalAtX (finitePairingGF N y z) = finitePairingGFSeries N y z := by
    ext k
    rw [coeff_finitePairingGFSeries, evalAtX, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_finitePairingGF]
  rw [hlhs] at hev
  simpa only [map_sum, map_mul, map_pow, evalAtX_C, evalAtX_X,
    ← map_invQPochSeries (PowerSeries.C : R →+* R⟦X⟧),
    ← map_qBinom_X_pow (PowerSeries.C : R →+* R⟦X⟧), evalAtX_map_C] using hev

end Papers.arxiv_2608_22291
