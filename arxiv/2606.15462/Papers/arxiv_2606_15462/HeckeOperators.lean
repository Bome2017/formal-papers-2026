module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.FrickeIdentities

import Mathlib.Algebra.Field.ZMod
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Prime-Power Hecke Operators on Formal Laurent Series and `Γ₀(3)` Invariance

This module develops prime-power Hecke operators `T_{p^a}` on formal Laurent series and proves
weight-`k` `Γ₀(3)` equivariance with character `χ₃`.

## Main definitions

* `Papers.«arxiv-2606.15462».heckePrimeLaurent`: prime Hecke operator `T_p = Λ_p + χ₃(p) p^4 V_p`
  on `R⸨X⸩`.
* `Papers.«arxiv-2606.15462».heckePrimePowerLaurent`: prime-power Hecke operator
  `T_{p^a} = ∑_{i=0}^a χ₃(p)^i p^{4i} V_p^i Λ_p^{a-i}` on `R⸨X⸩`.
* `Papers.«arxiv-2606.15462».heckeAlpha`, `Papers.«arxiv-2606.15462».heckeBeta`: double-coset
  representatives `[[1, b], [0, p]]` and `[[p, 0], [0, 1]]` in `GL₂⁺(ℝ)`.

## Main results

* `Papers.«arxiv-2606.15462».heckePrimePowerLaurent_succ_succ`: formal Hecke recurrence from
  `Λ_p V_p = 1`.
* `Papers.«arxiv-2606.15462».heckePrimePowerLaurent_order_estimate` and
  `Papers.«arxiv-2606.15462».heckePrimePowerLaurent_order_estimate_ceil`: `q`-adic order estimate
  `ord_∞(T_{p^a} g) ≥ ⌈N / p^a⌉`.
* `Papers.«arxiv-2606.15462».isPAdicLaurent_heckePrimePowerLaurent` and
  `Papers.«arxiv-2606.15462».laurentCongrMod_verschiebungOp_pow`: preservation of `ℤ_{(p)}((q))`
  and `p`-adic congruences.
* `Papers.«arxiv-2606.15462».heckePrime_slash_gamma0` and
  `Papers.«arxiv-2606.15462».heckePrimePower_slash_gamma0`: `Γ₀(3)` equivariance of `T_{p^a}` in
  weight `k` with character `χ₃`.

## Source correspondence

* Section 5 (`sec:hecke`, `lem:order-estimate`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries
open Matrix.SpecialLinearGroup (mapGL)
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Formal Laurent Series Prime-Power Hecke Operators -/

/-- The prime Hecke operator `T_p = Λ_p + χ₃(p) p^4 V_p` in weight `5` on formal Laurent
series. -/
def heckePrimeLaurent {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (g : R⸨X⸩) : R⸨X⸩ :=
  cartierOp p hp g + (chi3Int p * (p : R) ^ 4) • verschiebungOp p hp g

/-- Unfolded definition of `heckePrimeLaurent`. -/
theorem heckePrimeLaurent_def {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (g : R⸨X⸩) :
    heckePrimeLaurent p hp g =
      cartierOp p hp g + (chi3Int p * (p : R) ^ 4) • verschiebungOp p hp g := by
  rw [heckePrimeLaurent]

/-- Additivity of `heckePrimeLaurent`. -/
theorem heckePrimeLaurent_add {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (f g : R⸨X⸩) :
    heckePrimeLaurent p hp (f + g) = heckePrimeLaurent p hp f + heckePrimeLaurent p hp g := by
  simp only [heckePrimeLaurent_def, cartierOp_add, verschiebungOp_add, smul_add]; abel

/-- Subtractivity of `heckePrimeLaurent`. -/
theorem heckePrimeLaurent_sub {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (f g : R⸨X⸩) :
    heckePrimeLaurent p hp (f - g) = heckePrimeLaurent p hp f - heckePrimeLaurent p hp g := by
  simp only [heckePrimeLaurent_def, cartierOp_sub, verschiebungOp_sub, smul_sub]; abel

/-- Scalar homogeneity of `heckePrimeLaurent`. -/
theorem heckePrimeLaurent_smul {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (c : R)
    (g : R⸨X⸩) :
    heckePrimeLaurent p hp (c • g) = c • heckePrimeLaurent p hp g := by
  simp only [heckePrimeLaurent_def, cartierOp_smul, verschiebungOp_smul, smul_add, smul_smul,
    mul_comm c]

/-- Additivity of `cartierOp` over finite sums. -/
theorem cartierOp_sum {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 0 < p) {ι : Type*}
    (s : Finset ι) (f : ι → R⸨X⸩) :
    cartierOp p hp (∑ i ∈ s, f i) = ∑ i ∈ s, cartierOp p hp (f i) := by
  ext n; simp [HahnSeries.coeff_sum]

/-- Additivity of `verschiebungOp` over finite sums. -/
theorem verschiebungOp_sum {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 0 < p) {ι : Type*}
    (s : Finset ι) (f : ι → R⸨X⸩) :
    verschiebungOp p hp (∑ i ∈ s, f i) = ∑ i ∈ s, verschiebungOp p hp (f i) := by
  ext n; simp only [coeff_verschiebungOp, HahnSeries.coeff_sum]; split_ifs <;> simp

/-- The prime-power Hecke operator `T_{p^a} = ∑_{i=0}^a χ₃(p)^i p^{4i} V_p^i Λ_p^{a-i}` in weight
`5` on formal Laurent series. -/
def heckePrimePowerLaurent {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (a : ℕ)
    (g : R⸨X⸩) : R⸨X⸩ :=
  ∑ i ∈ Finset.range (a + 1),
    (chi3Int p ^ i * (p : R) ^ (4 * i)) •
      ((verschiebungOp p hp)^[i] ((cartierOp p hp)^[a - i] g))

/-- Unfolded definition of `heckePrimePowerLaurent`. -/
theorem heckePrimePowerLaurent_def {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (a : ℕ)
    (g : R⸨X⸩) :
    heckePrimePowerLaurent p hp a g =
      ∑ i ∈ Finset.range (a + 1),
        (chi3Int p ^ i * (p : R) ^ (4 * i)) •
          ((verschiebungOp p hp)^[i] ((cartierOp p hp)^[a - i] g)) := by
  rw [heckePrimePowerLaurent]

/-- Base case `a = 0` for `heckePrimePowerLaurent`. -/
@[simp]
theorem heckePrimePowerLaurent_zero {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p)
    (g : R⸨X⸩) :
    heckePrimePowerLaurent p hp 0 g = g := by
  simp [heckePrimePowerLaurent_def]

/-- Case `a = 1` for `heckePrimePowerLaurent`. -/
@[simp]
theorem heckePrimePowerLaurent_one {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p)
    (g : R⸨X⸩) :
    heckePrimePowerLaurent p hp 1 g = heckePrimeLaurent p hp g := by
  rw [heckePrimePowerLaurent_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [heckePrimeLaurent_def]

/-- Prime-power Hecke recurrence `T_p S_{a+1} = S_{a+2} + χ₃(p) p^4 S_a` on formal Laurent
series, proved solely from `Λ_p V_p = 1`. -/
theorem heckePrimePowerLaurent_succ_succ {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (a : ℕ)
    (g : R⸨X⸩) :
    heckePrimeLaurent p hp (heckePrimePowerLaurent p hp (a + 1) g) =
      heckePrimePowerLaurent p hp (a + 2) g +
        (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g := by
  set c : R := (chi3Int p : R) * (p : R) ^ 4
  have hS : ∀ k : ℕ, heckePrimePowerLaurent p hp k g = ∑ i ∈ Finset.range (k + 1),
      c ^ i • ((verschiebungOp p hp)^[i] ((cartierOp p hp)^[k - i] g)) := fun k ↦ by
    refine heckePrimePowerLaurent_def p hp k g ▸ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show c ^ i = (chi3Int p : R) ^ i * (p : R) ^ (4 * i) by simp [c, mul_pow, ← pow_mul]]
  rw [heckePrimeLaurent_def, hS (a + 1), hS (a + 2), hS a, cartierOp_sum, verschiebungOp_sum,
    Finset.smul_sum]
  have h1 :
      (∑ i ∈ Finset.range (a + 2),
        cartierOp p hp (c ^ i • (verschiebungOp p hp)^[i] ((cartierOp p hp)^[a + 1 - i] g))) =
      (cartierOp p hp)^[a + 2] g + c • ∑ j ∈ Finset.range (a + 1),
        c ^ j • (verschiebungOp p hp)^[j] ((cartierOp p hp)^[a - j] g) := by
    rw [Finset.sum_range_succ', add_comm, Finset.smul_sum]
    simp only [Nat.sub_zero, Function.iterate_zero, id_eq, pow_zero, one_smul, cartierOp_smul,
      ← Function.iterate_succ_apply' (cartierOp p hp)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Function.iterate_succ_apply' (verschiebungOp p hp), cartierOp_verschiebungOp,
      Nat.add_sub_add_right, pow_succ', smul_smul]
  have h2 :
      (∑ i ∈ Finset.range (a + 2), c • verschiebungOp p hp
        (c ^ i • (verschiebungOp p hp)^[i] ((cartierOp p hp)^[a + 1 - i] g))) =
      ∑ i ∈ Finset.range (a + 2),
        c ^ (i + 1) • (verschiebungOp p hp)^[i + 1] ((cartierOp p hp)^[a + 2 - (i + 1)] g) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [verschiebungOp_smul, smul_smul, ← pow_succ',
        ← Function.iterate_succ_apply' (verschiebungOp p hp), Nat.succ_sub_succ (a + 1) i]
  rw [h1, h2, Finset.sum_range_succ' _ (a + 2)]
  simp only [Nat.sub_zero, Function.iterate_zero, id_eq, pow_zero, one_smul]; abel

/-! ### 2. `q`-Adic Valuation Order Estimate -/

/-- Coefficient formula for iterated Cartier operator `(Λ_p)^s g`. -/
theorem coeff_iterate_cartierOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (s : ℕ)
    (g : R⸨X⸩) (n : ℤ) :
    ((cartierOp p hp)^[s] g).coeff n = g.coeff (n * (p : ℤ) ^ s) := by
  induction s generalizing n with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', coeff_cartierOp, ih, pow_succ']; ring_nf

/-- Coefficient formula for iterated Verschiebung operator `(V_p)^s g`. -/
theorem coeff_iterate_verschiebungOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (s : ℕ)
    (g : R⸨X⸩) (m : ℤ) :
    ((verschiebungOp p hp)^[s] g).coeff m =
      if (p : ℤ) ^ s ∣ m then g.coeff (m / (p : ℤ) ^ s) else 0 := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    have hpZ : (0 : ℤ) < p := Int.natCast_pos.mpr hp
    rw [Function.iterate_succ_apply', coeff_verschiebungOp]
    by_cases h1 : (p : ℤ) ^ (s + 1) ∣ m
    · obtain ⟨q, rfl⟩ := h1
      have hpm : (p : ℤ) ∣ (p : ℤ) ^ (s + 1) * q := ⟨(p : ℤ) ^ s * q, by ring⟩
      have hdiv : ((p : ℤ) ^ (s + 1) * q) / (p : ℤ) = (p : ℤ) ^ s * q := by
        rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ hpZ.ne']
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpm h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨q, rfl⟩ h), ih, hdiv,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨q, rfl⟩ h),
        Int.mul_ediv_cancel_left _ (pow_ne_zero s hpZ.ne'),
        Int.mul_ediv_cancel_left _ (pow_ne_zero _ hpZ.ne')]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      split_ifs with hpm
      · rw [ih, ite_eq_right_iff.mpr (fun h ↦ absurd (by
          obtain ⟨q, hq⟩ := h
          exact ⟨q, by rw [← Int.mul_ediv_cancel' hpm, hq, pow_succ', mul_assoc]⟩) h1)]
      · rfl

/-- Order estimate: if `g(q) = ∑_{n ≥ N} a_n q^n` (`N ≥ 0`), then every coefficient of
`T_{p^a} g` at exponent `m` with `m * p^a < N` vanishes. -/
theorem heckePrimePowerLaurent_order_estimate {R : Type*} [CommRing R] {p : ℕ} (hp2 : 2 ≤ p)
    (a N : ℕ) {g : R⸨X⸩} (hg : ∀ n : ℤ, n < (N : ℤ) → g.coeff n = 0) {m : ℤ}
    (hm : m * (p : ℤ) ^ a < (N : ℤ)) :
    (heckePrimePowerLaurent p (by omega) a g).coeff m = 0 := by
  have hp : 0 < p := by omega
  rw [heckePrimePowerLaurent_def, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [HahnSeries.coeff_smul, coeff_iterate_verschiebungOp, smul_eq_mul]
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    rw [Int.mul_ediv_cancel_left _ (pow_ne_zero i (Int.natCast_ne_zero.mpr hp.ne')),
      coeff_iterate_cartierOp]
    refine mul_eq_zero_of_right _ (hg _ ?_)
    have hpai_pos : (0 : ℤ) < (p : ℤ) ^ (a - i) := pow_pos (Int.natCast_pos.mpr hp) _
    by_cases hk0 : k < 0
    · have := mul_neg_of_neg_of_pos hk0 hpai_pos; omega
    · have hk0' : 0 ≤ k := not_lt.mp hk0
      have hpow_le : (p : ℤ) ^ (a - i) ≤ (p : ℤ) ^ a := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ p) (Nat.sub_le a i)
      have h1 : k * (p : ℤ) ^ (a - i) ≤ k * (p : ℤ) ^ a :=
        Int.mul_le_mul_of_nonneg_left hpow_le hk0'
      have h2 : k * (p : ℤ) ^ a ≤ (p : ℤ) ^ i * (k * (p : ℤ) ^ a) :=
        le_mul_of_one_le_left (mul_nonneg hk0' (pow_nonneg (by omega) a))
          (by exact_mod_cast Nat.one_le_pow i p hp)
      linarith [mul_assoc ((p : ℤ) ^ i) k ((p : ℤ) ^ a)]
  · simp

/-- Ceiling form of `heckePrimePowerLaurent_order_estimate`: `m < ⌈(N : ℚ) / p^a⌉` implies the
`m`-th coefficient of `T_{p^a} g` vanishes. -/
theorem heckePrimePowerLaurent_order_estimate_ceil {R : Type*} [CommRing R] {p : ℕ} (hp2 : 2 ≤ p)
    (a N : ℕ) {g : R⸨X⸩} (hg : ∀ n : ℤ, n < (N : ℤ) → g.coeff n = 0) {m : ℤ}
    (hm : m < Int.ceil ((N : ℚ) / (p : ℚ) ^ a)) :
    (heckePrimePowerLaurent p (by omega) a g).coeff m = 0 := by
  refine heckePrimePowerLaurent_order_estimate hp2 a N hg ?_
  rw [Int.lt_ceil] at hm
  exact_mod_cast (lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega) : (0 : ℚ) < p) a)).mp hm

/-! ### 3. `ℤ_{(p)}`-Integrality and Congruence Preservation for Laurent Operators -/

/-- `0` belongs to `ℤ_{(p)}`. -/
theorem isPAdicRat_zero {p : ℕ} (hp : Nat.Prime p) : IsPAdicRat p 0 := by
  rw [isPAdicRat_def, Rat.den_zero]; exact hp.not_dvd_one

/-- `1` belongs to `ℤ_{(p)}`. -/
theorem isPAdicRat_one {p : ℕ} (hp : Nat.Prime p) : IsPAdicRat p 1 := by
  rw [isPAdicRat_def, Rat.den_one]; exact hp.not_dvd_one

/-- Every integer belongs to `ℤ_{(p)}`. -/
theorem isPAdicRat_intCast {p : ℕ} (hp : Nat.Prime p) (n : ℤ) : IsPAdicRat p n := by
  rw [isPAdicRat_def, Rat.den_intCast]; exact hp.not_dvd_one

/-- Every natural number belongs to `ℤ_{(p)}`. -/
theorem isPAdicRat_natCast {p : ℕ} (hp : Nat.Prime p) (n : ℕ) : IsPAdicRat p n := by
  simpa using isPAdicRat_intCast hp (n : ℤ)

/-- Closure of `ℤ_{(p)}` under negation. -/
theorem isPAdicRat_neg {p : ℕ} {q : ℚ} (hq : IsPAdicRat p q) : IsPAdicRat p (-q) := by
  rw [isPAdicRat_def, Rat.den_neg_eq_den]; exact (isPAdicRat_def p q).mp hq

/-- Closure of `ℤ_{(p)}` under addition. -/
theorem isPAdicRat_add {p : ℕ} (hp : Nat.Prime p) {a b : ℚ} (ha : IsPAdicRat p a)
    (hb : IsPAdicRat p b) : IsPAdicRat p (a + b) := by
  rw [isPAdicRat_def] at ha hb ⊢
  exact fun h ↦ (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

/-- Closure of `ℤ_{(p)}` under subtraction. -/
theorem isPAdicRat_sub {p : ℕ} (hp : Nat.Prime p) {a b : ℚ} (ha : IsPAdicRat p a)
    (hb : IsPAdicRat p b) : IsPAdicRat p (a - b) := by
  rw [isPAdicRat_def] at ha hb ⊢
  exact fun h ↦ (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd a b))).elim ha hb

/-- Closure of `ℤ_{(p)}` under multiplication. -/
theorem isPAdicRat_mul {p : ℕ} (hp : Nat.Prime p) {a b : ℚ} (ha : IsPAdicRat p a)
    (hb : IsPAdicRat p b) : IsPAdicRat p (a * b) := by
  rw [isPAdicRat_def] at ha hb ⊢
  exact fun h ↦ (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

/-- Closure of `ℤ_{(p)}` under natural powers. -/
theorem isPAdicRat_pow {p : ℕ} (hp : Nat.Prime p) {a : ℚ} (ha : IsPAdicRat p a) (k : ℕ) :
    IsPAdicRat p (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isPAdicRat_one hp
  | succ k ih => rw [pow_succ]; exact isPAdicRat_mul hp ih ha

/-- Closure of `ℤ_{(p)}` under finite sums. -/
theorem isPAdicRat_sum {p : ℕ} (hp : Nat.Prime p) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPAdicRat p (f i)) : IsPAdicRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPAdicRat_zero hp]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isPAdicRat_add hp (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `0 ∈ ℤ_{(p)}((q))`. -/
theorem isPAdicLaurent_zero {p : ℕ} (hp : Nat.Prime p) : IsPAdicLaurent p 0 :=
  (isPAdicLaurent_def p 0).mpr fun _ ↦ by simpa using isPAdicRat_zero hp

/-- Closure of `ℤ_{(p)}((q))` under addition. -/
theorem isPAdicLaurent_add {p : ℕ} (hp : Nat.Prime p) {f g : ℚ⸨X⸩} (hf : IsPAdicLaurent p f)
    (hg : IsPAdicLaurent p g) : IsPAdicLaurent p (f + g) :=
  (isPAdicLaurent_def _ _).mpr fun n ↦ by
    simpa using isPAdicRat_add hp ((isPAdicLaurent_def _ _).mp hf n)
      ((isPAdicLaurent_def _ _).mp hg n)

/-- Closure of `ℤ_{(p)}((q))` under subtraction. -/
theorem isPAdicLaurent_sub {p : ℕ} (hp : Nat.Prime p) {f g : ℚ⸨X⸩} (hf : IsPAdicLaurent p f)
    (hg : IsPAdicLaurent p g) : IsPAdicLaurent p (f - g) :=
  (isPAdicLaurent_def _ _).mpr fun n ↦ by
    simpa using isPAdicRat_sub hp ((isPAdicLaurent_def _ _).mp hf n)
      ((isPAdicLaurent_def _ _).mp hg n)

/-- Closure of `ℤ_{(p)}((q))` under scalar multiplication by `ℤ_{(p)}`. -/
theorem isPAdicLaurent_smul {p : ℕ} (hp : Nat.Prime p) {c : ℚ} (hc : IsPAdicRat p c)
    {f : ℚ⸨X⸩} (hf : IsPAdicLaurent p f) : IsPAdicLaurent p (c • f) :=
  (isPAdicLaurent_def _ _).mpr fun n ↦ by
    simpa [smul_eq_mul] using isPAdicRat_mul hp hc ((isPAdicLaurent_def _ _).mp hf n)

/-- Closure of `ℤ_{(p)}((q))` under finite sums. -/
theorem isPAdicLaurent_sum {p : ℕ} (hp : Nat.Prime p) {ι : Type*} (s : Finset ι)
    (f : ι → ℚ⸨X⸩) (hf : ∀ i ∈ s, IsPAdicLaurent p (f i)) :
    IsPAdicLaurent p (∑ i ∈ s, f i) :=
  (isPAdicLaurent_def _ _).mpr fun n ↦ by
    rw [HahnSeries.coeff_sum]
    exact isPAdicRat_sum hp s _ fun i hi ↦ (isPAdicLaurent_def _ _).mp (hf i hi) n

/-- The Cartier operator `Λ_p` preserves `ℤ_{(p)}((q))`. -/
theorem isPAdicLaurent_cartierOp {p : ℕ} {hp0 : 0 < p} {g : ℚ⸨X⸩}
    (hg : IsPAdicLaurent p g) : IsPAdicLaurent p (cartierOp p hp0 g) :=
  (isPAdicLaurent_def _ _).mpr fun n ↦ by
    rw [coeff_cartierOp]; exact (isPAdicLaurent_def _ _).mp hg _

/-- Iterated Cartier operators `Λ_p^s` preserve `ℤ_{(p)}((q))`. -/
theorem isPAdicLaurent_iterate_cartierOp {p : ℕ} {hp0 : 0 < p} (s : ℕ) {g : ℚ⸨X⸩}
    (hg : IsPAdicLaurent p g) : IsPAdicLaurent p ((cartierOp p hp0)^[s] g) := by
  induction s generalizing g with
  | zero => exact hg
  | succ s ih => rw [Function.iterate_succ_apply']; exact isPAdicLaurent_cartierOp (ih hg)

/-- The Verschiebung operator `V_p` preserves `ℤ_{(p)}((q))` for primes `p`. -/
theorem isPAdicLaurent_verschiebungOp {p : ℕ} (hp : Nat.Prime p) {hp0 : 0 < p} {g : ℚ⸨X⸩}
    (hg : IsPAdicLaurent p g) : IsPAdicLaurent p (verschiebungOp p hp0 g) :=
  (isPAdicLaurent_def _ _).mpr fun n ↦ by
    rw [coeff_verschiebungOp]; split_ifs
    · exact (isPAdicLaurent_def _ _).mp hg _
    · exact isPAdicRat_zero hp

/-- Iterated Verschiebung operators `V_p^s` preserve `ℤ_{(p)}((q))` for primes `p`. -/
theorem isPAdicLaurent_iterate_verschiebungOp {p : ℕ} (hp : Nat.Prime p) {hp0 : 0 < p} (s : ℕ)
    {g : ℚ⸨X⸩} (hg : IsPAdicLaurent p g) : IsPAdicLaurent p ((verschiebungOp p hp0)^[s] g) := by
  induction s generalizing g with
  | zero => exact hg
  | succ s ih => rw [Function.iterate_succ_apply']; exact isPAdicLaurent_verschiebungOp hp (ih hg)

/-- Prime-power Hecke operators `T_{p^a}` on Laurent series preserve `ℤ_{(p)}((q))`. -/
theorem isPAdicLaurent_heckePrimePowerLaurent {p : ℕ} (hp : Nat.Prime p) {hp0 : 0 < p} (a : ℕ)
    {g : ℚ⸨X⸩} (hg : IsPAdicLaurent p g) :
    IsPAdicLaurent p (heckePrimePowerLaurent p hp0 a g) := by
  rw [heckePrimePowerLaurent_def]
  refine isPAdicLaurent_sum hp _ _ fun i _ ↦ isPAdicLaurent_smul hp ?_ ?_
  · exact isPAdicRat_mul hp (isPAdicRat_pow hp (isPAdicRat_intCast hp _) i)
      (isPAdicRat_pow hp (isPAdicRat_natCast hp p) (4 * i))
  · exact isPAdicLaurent_iterate_verschiebungOp hp i (isPAdicLaurent_iterate_cartierOp _ hg)

/-- Reflexivity of `LaurentCongrMod`. -/
theorem laurentCongrMod_refl {p : ℕ} (hp : Nat.Prime p) (k : ℕ) (f : ℚ⸨X⸩) :
    LaurentCongrMod p k f f :=
  (laurentCongrMod_def _ _ _ _).mpr fun _ ↦ ⟨0, isPAdicRat_zero hp, by simp⟩

/-- Symmetry of `LaurentCongrMod`. -/
theorem laurentCongrMod_symm {p k : ℕ} {f g : ℚ⸨X⸩} (h : LaurentCongrMod p k f g) :
    LaurentCongrMod p k g f :=
  (laurentCongrMod_def _ _ _ _).mpr fun n ↦ by
    obtain ⟨c, hc, hdiff⟩ := (laurentCongrMod_def _ _ _ _).mp h n
    exact ⟨-c, isPAdicRat_neg hc, by linear_combination -hdiff⟩

/-- Transitivity of `LaurentCongrMod`. -/
theorem laurentCongrMod_trans {p : ℕ} (hp : Nat.Prime p) {k : ℕ} {f g h : ℚ⸨X⸩}
    (h1 : LaurentCongrMod p k f g) (h2 : LaurentCongrMod p k g h) : LaurentCongrMod p k f h :=
  (laurentCongrMod_def _ _ _ _).mpr fun n ↦ by
    obtain ⟨c₁, hc₁, hd₁⟩ := (laurentCongrMod_def _ _ _ _).mp h1 n
    obtain ⟨c₂, hc₂, hd₂⟩ := (laurentCongrMod_def _ _ _ _).mp h2 n
    exact ⟨c₁ + c₂, isPAdicRat_add hp hc₁ hc₂, by linear_combination hd₁ + hd₂⟩

/-- Additivity of `LaurentCongrMod`. -/
theorem laurentCongrMod_add {p : ℕ} (hp : Nat.Prime p) {k : ℕ} {f₁ f₂ g₁ g₂ : ℚ⸨X⸩}
    (h1 : LaurentCongrMod p k f₁ g₁) (h2 : LaurentCongrMod p k f₂ g₂) :
    LaurentCongrMod p k (f₁ + f₂) (g₁ + g₂) :=
  (laurentCongrMod_def _ _ _ _).mpr fun n ↦ by
    obtain ⟨c₁, hc₁, hd₁⟩ := (laurentCongrMod_def _ _ _ _).mp h1 n
    obtain ⟨c₂, hc₂, hd₂⟩ := (laurentCongrMod_def _ _ _ _).mp h2 n
    exact ⟨c₁ + c₂, isPAdicRat_add hp hc₁ hc₂, by simp only [HahnSeries.coeff_add]; linarith⟩

/-- Subtractivity of `LaurentCongrMod`. -/
theorem laurentCongrMod_sub {p : ℕ} (hp : Nat.Prime p) {k : ℕ} {f₁ f₂ g₁ g₂ : ℚ⸨X⸩}
    (h1 : LaurentCongrMod p k f₁ g₁) (h2 : LaurentCongrMod p k f₂ g₂) :
    LaurentCongrMod p k (f₁ - f₂) (g₁ - g₂) :=
  (laurentCongrMod_def _ _ _ _).mpr fun n ↦ by
    obtain ⟨c₁, hc₁, hd₁⟩ := (laurentCongrMod_def _ _ _ _).mp h1 n
    obtain ⟨c₂, hc₂, hd₂⟩ := (laurentCongrMod_def _ _ _ _).mp h2 n
    exact ⟨c₁ - c₂, isPAdicRat_sub hp hc₁ hc₂, by simp only [HahnSeries.coeff_sub]; linarith⟩

/-- Finite sums preserve `LaurentCongrMod p k · 0`. -/
theorem laurentCongrMod_sum_zero {p : ℕ} (hp : Nat.Prime p) {k : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → ℚ⸨X⸩) (hf : ∀ i ∈ s, LaurentCongrMod p k (f i) 0) :
    LaurentCongrMod p k (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using laurentCongrMod_refl hp k 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using laurentCongrMod_add hp (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `ℤ_{(p)}`-scaling by `p^m` upgrades congruence modulo `p^k` to modulo `p^{m+k}`. -/
theorem laurentCongrMod_smul_pow_add {p : ℕ} (hp : Nat.Prime p) {m k : ℕ} {a : ℚ}
    (ha : IsPAdicRat p a) {f : ℚ⸨X⸩} (hf : LaurentCongrMod p k f 0) :
    LaurentCongrMod p (m + k) ((a * (p : ℚ) ^ m) • f) 0 :=
  (laurentCongrMod_def _ _ _ _).mpr fun n ↦ by
    obtain ⟨c, hc, hdiff⟩ := (laurentCongrMod_def _ _ _ _).mp hf n
    refine ⟨a * c, isPAdicRat_mul hp ha hc, ?_⟩
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_zero, smul_eq_mul, sub_zero] at hdiff ⊢
    rw [hdiff, pow_add]; ring

/-- Scaling a `ℤ_{(p)}((q))`-series by `p^k` yields a series congruent to `0` modulo `p^k`. -/
theorem laurentCongrMod_pow_smul {p : ℕ} (k : ℕ) {f : ℚ⸨X⸩} (hf : IsPAdicLaurent p f) :
    LaurentCongrMod p k ((p : ℚ) ^ k • f) 0 :=
  (laurentCongrMod_def _ _ _ _).mpr fun n ↦
    ⟨f.coeff n, (isPAdicLaurent_def _ _).mp hf n, by simp [smul_eq_mul]⟩

/-- The Verschiebung operator `V_p` preserves `LaurentCongrMod`. -/
theorem laurentCongrMod_verschiebungOp {p : ℕ} (hp : Nat.Prime p) {hp0 : 0 < p} {k : ℕ}
    {f g : ℚ⸨X⸩} (h : LaurentCongrMod p k f g) :
    LaurentCongrMod p k (verschiebungOp p hp0 f) (verschiebungOp p hp0 g) :=
  (laurentCongrMod_def _ _ _ _).mpr fun n ↦ by
    rw [coeff_verschiebungOp, coeff_verschiebungOp]; split_ifs
    · exact (laurentCongrMod_def _ _ _ _).mp h (n / (p : ℤ))
    · exact ⟨0, isPAdicRat_zero hp, by simp⟩

/-- Iterated Verschiebung operators `V_p^i` preserve `LaurentCongrMod`. -/
theorem laurentCongrMod_iterate_verschiebungOp {p : ℕ} (hp : Nat.Prime p) {hp0 : 0 < p} (i : ℕ)
    {k : ℕ} {f g : ℚ⸨X⸩} (h : LaurentCongrMod p k f g) :
    LaurentCongrMod p k ((verschiebungOp p hp0)^[i] f) ((verschiebungOp p hp0)^[i] g) := by
  induction i generalizing f g with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact laurentCongrMod_verschiebungOp hp (ih h)

/-- Scaling `V_p^i h` by `χ₃(p)^i p^{4i}` is congruent to `0` modulo `p^{4i}` when
`h ∈ ℤ_{(p)}((q))`. -/
theorem laurentCongrMod_verschiebungOp_pow {p : ℕ} (hp : Nat.Prime p) {hp0 : 0 < p} (i : ℕ)
    {h : ℚ⸨X⸩} (hh : IsPAdicLaurent p h) :
    LaurentCongrMod p (4 * i)
      ((chi3Int p ^ i * (p : ℚ) ^ (4 * i)) • ((verschiebungOp p hp0)^[i] h)) 0 := by
  have h0 : LaurentCongrMod p 0 ((verschiebungOp p hp0)^[i] h) 0 :=
    (laurentCongrMod_def _ _ _ _).mpr fun n ↦
      ⟨((verschiebungOp p hp0)^[i] h).coeff n,
        (isPAdicLaurent_def _ _).mp (isPAdicLaurent_iterate_verschiebungOp hp i hh) n, by simp⟩
  have hχ : IsPAdicRat p ((chi3Int p : ℚ) ^ i) := isPAdicRat_pow hp (isPAdicRat_intCast hp _) i
  simpa only [add_zero] using laurentCongrMod_smul_pow_add hp (m := 4 * i) hχ h0

/-! ### 4. Basic Calculus for `detSlash`, Double-Coset Reps, and `Γ₀(3)` Invariance -/

/-- Additivity of `detSlash`. -/
theorem detSlash_add (k : ℤ) (g : GL (Fin 2) ℝ) (f₁ f₂ : ℍ → ℂ) :
    detSlash k g (f₁ + f₂) = detSlash k g f₁ + detSlash k g f₂ :=
  funext (detSlash_add_apply f₁ f₂)

/-- Subtraction law for `detSlash`. -/
theorem detSlash_sub (k : ℤ) (g : GL (Fin 2) ℝ) (f₁ f₂ : ℍ → ℂ) :
    detSlash k g (f₁ - f₂) = detSlash k g f₁ - detSlash k g f₂ :=
  funext (detSlash_sub_apply f₁ f₂)

/-- Scalar multiplication law for `detSlash`. -/
theorem detSlash_smul (k : ℤ) (g : GL (Fin 2) ℝ) (c : ℂ) (f : ℍ → ℂ) :
    detSlash k g (c • f) = c • detSlash k g f :=
  funext (detSlash_smul_apply c f)

/-- Holomorphy preservation under `detSlash` for positive-determinant matrices. -/
theorem detSlash_mdifferentiable {k : ℤ} {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (detSlash k g f) := by
  rw [show detSlash k g f = fun τ : ℍ ↦ ((g.det : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
      (UpperHalfPlane.denom g τ) ^ (-k) * f (g • τ) from funext (detSlash_def k g f)]
  exact (mdifferentiable_const.mul (UpperHalfPlane.mdifferentiable_denom_zpow g (-k))).mul
    (hf.comp (UpperHalfPlane.mdifferentiable_smul hg))

/-- Double-coset representative `α_b = [[1, b], [0, p]]` in `GL₂⁺(ℝ)`. -/
noncomputable def heckeAlpha (p : ℕ) (hp : 0 < p) (b : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), (b : ℝ); 0, (p : ℝ)] (by
    simp only [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
    exact hp.ne')

/-- Double-coset representative `β = [[p, 0], [0, 1]]` in `GL₂⁺(ℝ)`. -/
noncomputable def heckeBeta (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, (1 : ℝ)] (by
    simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
    exact hp.ne')

/-- Determinant of `heckeAlpha p hp b` is `p`. -/
theorem val_det_heckeAlpha (p : ℕ) (hp : 0 < p) (b : ℕ) :
    (heckeAlpha p hp b).det.val = (p : ℝ) := by
  simp [heckeAlpha, Matrix.det_fin_two_of]

/-- Determinant of `heckeBeta p hp` is `p`. -/
theorem val_det_heckeBeta (p : ℕ) (hp : 0 < p) :
    (heckeBeta p hp).det.val = (p : ℝ) := by
  simp [heckeBeta, Matrix.det_fin_two_of]

/-- Underlying `2 × 2` matrix of `heckeAlpha p hp b`. -/
@[simp]
theorem coe_heckeAlpha (p : ℕ) (hp : 0 < p) (b : ℕ) :
    ((heckeAlpha p hp b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(1 : ℝ), (b : ℝ); 0, (p : ℝ)] := by
  rw [heckeAlpha]; simp

/-- Underlying `2 × 2` matrix of `heckeBeta p hp`. -/
@[simp]
theorem coe_heckeBeta (p : ℕ) (hp : 0 < p) :
    ((heckeBeta p hp : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(p : ℝ), 0; 0, (1 : ℝ)] := by
  rw [heckeBeta]; simp

/-- Numerator of the Möbius action of `heckeAlpha p hp b` on `τ`. -/
theorem num_heckeAlpha (p : ℕ) (hp : 0 < p) (b : ℕ) (τ : ℍ) :
    UpperHalfPlane.num (heckeAlpha p hp b) τ = (τ : ℂ) + (b : ℂ) := by
  simp [UpperHalfPlane.num, heckeAlpha]

/-- Denominator of the Möbius action of `heckeAlpha p hp b` on `τ`. -/
theorem denom_heckeAlpha (p : ℕ) (hp : 0 < p) (b : ℕ) (τ : ℍ) :
    UpperHalfPlane.denom (heckeAlpha p hp b) τ = (p : ℂ) := by
  simp [UpperHalfPlane.denom, heckeAlpha]

/-- Numerator of the Möbius action of `heckeBeta p hp` on `τ`. -/
theorem num_heckeBeta (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    UpperHalfPlane.num (heckeBeta p hp) τ = (p : ℂ) * (τ : ℂ) := by
  simp [UpperHalfPlane.num, heckeBeta]

/-- Denominator of the Möbius action of `heckeBeta p hp` on `τ`. -/
theorem denom_heckeBeta (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    UpperHalfPlane.denom (heckeBeta p hp) τ = 1 := by
  simp [UpperHalfPlane.denom, heckeBeta]

private theorem val_det_mapGL (γ : SL(2, ℤ)) : (mapGL ℝ γ).det.val = 1 := by simp

/-- Underlying `2 × 2` real matrix of `mapGL ℝ γ`. -/
theorem coe_mapGL_fin_two (γ : SL(2, ℤ)) :
    ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((γ 0 0 : ℤ) : ℝ), ((γ 0 1 : ℤ) : ℝ);
        ((γ 1 0 : ℤ) : ℝ), ((γ 1 1 : ℤ) : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Underlying `2 × 2` real matrix of `mapGL ℝ` applied to an explicit `SL(2, ℤ)` matrix. -/
theorem coe_mapGL_mk (a b c d : ℤ) (h : !![a, b; c, d].det = 1) :
    ((mapGL ℝ ⟨!![a, b; c, d], h⟩ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(a : ℝ), (b : ℝ); (c : ℝ), (d : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `2 × 2` matrix multiplication formula. -/
theorem mul_fin_two {R : Type*} [CommRing R] (a b c d e f g h : R) :
    !![a, b; c, d] * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Expansion of `heckePrime` in terms of `heckeAlpha` and `heckeBeta`. -/
theorem heckePrime_eq_alpha_beta (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    heckePrime p hp k f = ((p : ℂ) ^ ((k : ℂ) / 2 - 1)) •
      ((∑ b ∈ Finset.range p, detSlash k (heckeAlpha p hp b) f) +
        (chi3 (p : ZMod 3)) • detSlash k (heckeBeta p hp) f) := by
  simp only [heckePrime_def, heckeAlpha, heckeBeta]

/-- Scalar homogeneity of `heckePrime`. -/
theorem heckePrime_smul (p : ℕ) (hp : 0 < p) (k : ℤ) (c : ℂ) (f : ℍ → ℂ) :
    heckePrime p hp k (c • f) = c • heckePrime p hp k f := by
  rw [heckePrime_eq_alpha_beta, heckePrime_eq_alpha_beta]
  simp only [detSlash_smul, ← Finset.smul_sum, smul_add, smul_smul]; ring_nf

/-- Equality of `chi3` at integers congruent modulo `3`. -/
theorem chi3_intCast_mod3_eq {x y : ℤ} (h : (3 : ℤ) ∣ x - y) :
    chi3 (x : ZMod 3) = chi3 (y : ZMod 3) := by
  have hz : (x : ZMod 3) = (y : ZMod 3) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h
  rw [hz]

/-- A prime `p ≠ 3` is not divisible by `3` in `ℤ`. -/
theorem not_three_dvd_of_prime_ne {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) :
    ¬ (3 : ℤ) ∣ (p : ℤ) := fun h ↦
  hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Int.ofNat_dvd.mp h)).symm

private theorem mkAlphaTwist_slash {p : ℕ} (hp : Nat.Prime p) (k : ℤ) {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash k (mapGL ℝ γ) f = (chi3 (γ 1 1 : ZMod 3)) • f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 3) (b b' : ℕ)
    (hdvd : (p : ℤ) ∣ ((γ 0 1 : ℤ) + (b : ℤ) * (γ 1 1 : ℤ)) -
      ((γ 0 0 : ℤ) + (b : ℤ) * (γ 1 0 : ℤ)) * (b' : ℤ)) :
    detSlash k (heckeAlpha p hp.pos b * mapGL ℝ γ) f =
      (chi3 ((γ 1 1 : ℤ) : ZMod 3)) • detSlash k (heckeAlpha p hp.pos b') f := by
  set A : ℤ := γ 0 0; set B : ℤ := γ 0 1; set C : ℤ := γ 1 0; set D : ℤ := γ 1 1
  have hdet : A * D - B * C = 1 := by have hd := γ.det_coe; rwa [Matrix.det_fin_two] at hd
  have h3C : (3 : ℤ) ∣ C := by simpa using CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
  let δ : SL(2, ℤ) :=
    ⟨!![A + b * C, ((B + b * D) - (A + b * C) * b') / p; p * C, D - C * b'], by
      simp only [Matrix.det_fin_two_of]
      rw [← mul_assoc, Int.ediv_mul_cancel hdvd]; linear_combination hdet⟩
  have hmat : heckeAlpha p hp.pos b * mapGL ℝ γ = mapGL ℝ δ * heckeAlpha p hp.pos b' := by
    have hmulR : ((((B + b * D) - (A + b * C) * b') / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) =
        (B : ℝ) + (b : ℝ) * (D : ℝ) - ((A : ℝ) + (b : ℝ) * (C : ℝ)) * (b' : ℝ) := by
      have h := congrArg (Int.cast : ℤ → ℝ) (Int.ediv_mul_cancel hdvd)
      push_cast at h
      exact h
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_mapGL_fin_two γ]
    simp only [coe_heckeAlpha]
    dsimp only [δ]; rw [coe_mapGL_mk, mul_fin_two, mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [A, B, C, D] at hmulR ⊢ <;> push_cast
    · ring
    · linarith [hmulR]
    · ring
    · ring
  have hδ_pos : (0 : ℝ) < (mapGL ℝ δ).det.val := by rw [val_det_mapGL]; norm_num
  have hα_pos : (0 : ℝ) < (heckeAlpha p hp.pos b').det.val := by
    rw [val_det_heckeAlpha]; exact Nat.cast_pos.mpr hp.pos
  have h3 : (3 : ℤ) ∣ (δ 1 1 : ℤ) - D := by
    obtain ⟨c, hc⟩ := h3C; exact ⟨-c * b', by change D - C * b' - D = _; rw [hc]; ring⟩
  have hδ_mem : δ ∈ CongruenceSubgroup.Gamma0 3 :=
    CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (by simpa [δ] using dvd_mul_of_dvd_right h3C (p : ℤ))
  rw [hmat, detSlash_mul_of_det_pos hδ_pos hα_pos, hf δ hδ_mem,
    chi3_intCast_mod3_eq h3, detSlash_smul]

/-- `T_p` preserves weight-`k` modularity with character `χ₃` on `Γ₀(3)` for primes `p ≠ 3`. -/
theorem heckePrime_slash_gamma0 {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℤ)
    {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash k (mapGL ℝ γ) f = (chi3 (γ 1 1 : ZMod 3)) • f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 3) :
    detSlash k (mapGL ℝ γ) (heckePrime p hp.pos k f) =
      (chi3 (γ 1 1 : ZMod 3)) • heckePrime p hp.pos k f := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos := hp.pos
  have hγ_pos : (0 : ℝ) < (mapGL ℝ γ).det.val := by rw [val_det_mapGL]; norm_num
  have hβ_pos : (0 : ℝ) < (heckeBeta p hp_pos).det.val := by
    rw [val_det_heckeBeta]; exact Nat.cast_pos.mpr hp_pos
  have hα_pos : ∀ b, (0 : ℝ) < (heckeAlpha p hp_pos b).det.val := fun b ↦ by
    rw [val_det_heckeAlpha]; exact Nat.cast_pos.mpr hp_pos
  set A : ℤ := γ 0 0; set B : ℤ := γ 0 1; set C : ℤ := γ 1 0; set D : ℤ := γ 1 1
  let aZ : ZMod p := A; let bZ : ZMod p := B; let cZ : ZMod p := C; let dZ : ZMod p := D
  have hdet : A * D - B * C = 1 := by have hd := γ.det_coe; rwa [Matrix.det_fin_two] at hd
  have h3C : (3 : ℤ) ∣ C := by simpa using CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
  have h_slash_sum :
      detSlash k (mapGL ℝ γ) (∑ b ∈ Finset.range p, detSlash k (heckeAlpha p hp_pos b) f) =
        ∑ b ∈ Finset.range p, detSlash k (heckeAlpha p hp_pos b * mapGL ℝ γ) f := by
    have hlin : detSlash k (mapGL ℝ γ)
        (∑ b ∈ Finset.range p, detSlash k (heckeAlpha p hp_pos b) f) =
        ∑ b ∈ Finset.range p, detSlash k (mapGL ℝ γ) (detSlash k (heckeAlpha p hp_pos b) f) := by
      ext τ; simp [detSlash_def, Finset.mul_sum]
    rw [hlin]
    exact Finset.sum_congr rfl fun b _ ↦ (detSlash_mul_of_det_pos (hα_pos b) hγ_pos f).symm
  by_cases hpC : (p : ℤ) ∣ C
  · have hCZ : cZ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mpr hpC
    have hADZ : aZ * dZ = 1 := by
      have h1 : ((A * D - B * C : ℤ) : ZMod p) = 1 := by rw [hdet]; simp
      simpa [aZ, bZ, cZ, dZ, hCZ] using h1
    have hAZ : aZ ≠ 0 := left_ne_zero_of_mul_eq_one hADZ
    have hDZ : dZ ≠ 0 := right_ne_zero_of_mul_eq_one hADZ
    let σ₁ : ℕ → ℕ := fun b ↦ (aZ⁻¹ * (bZ + b * dZ)).val
    let τ₁ : ℕ → ℕ := fun b' ↦ (dZ⁻¹ * (aZ * b' - bZ)).val
    have hσ₁_dvd : ∀ b : ℕ, (p : ℤ) ∣ (B + b * D) - (A + b * C) * (σ₁ b : ℤ) := fun b ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      change (bZ + b * dZ) - (aZ + b * cZ) * ((σ₁ b : ℕ) : ZMod p) = 0
      rw [hCZ, mul_zero, add_zero, ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hAZ,
        one_mul, sub_self]
    have hσ₁_τ₁ : ∀ b' ∈ Finset.range p, σ₁ (τ₁ b') = b' := fun b' hb' ↦ by
      have hc : aZ⁻¹ * (bZ + ((τ₁ b' : ℕ) : ZMod p) * dZ) = b' := by
        rw [ZMod.natCast_zmod_val, mul_comm dZ⁻¹ _, mul_assoc, inv_mul_cancel₀ hDZ, mul_one,
          add_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hAZ, one_mul]
      simp only [σ₁, hc, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb')]
    have hτ₁_σ₁ : ∀ b ∈ Finset.range p, τ₁ (σ₁ b) = b := fun b hb ↦ by
      have hc : dZ⁻¹ * (aZ * ((σ₁ b : ℕ) : ZMod p) - bZ) = b := by
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hAZ, one_mul,
          add_sub_cancel_left, mul_comm (b : ZMod p) dZ, ← mul_assoc, inv_mul_cancel₀ hDZ, one_mul]
      simp only [τ₁, hc, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)]
    obtain ⟨C', hC'⟩ := hpC
    let δβ : SL(2, ℤ) := ⟨!![A, p * B; C', D], by
      simp only [Matrix.det_fin_two_of]; rw [hC'] at hdet; linear_combination hdet⟩
    have hδβ_mem : δβ ∈ CongruenceSubgroup.Gamma0 3 := by
      rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
      exact (Int.Prime.dvd_mul' (by decide) (hC' ▸ h3C)).resolve_left
        (not_three_dvd_of_prime_ne hp hp3)
    have hδβ_mat : heckeBeta p hp_pos * mapGL ℝ γ = mapGL ℝ δβ * heckeBeta p hp_pos := by
      have hC'R : (C : ℝ) = (p : ℝ) * (C' : ℝ) := by exact_mod_cast hC'
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_mapGL_fin_two γ]
      simp only [coe_heckeBeta]
      dsimp only [δβ]; rw [coe_mapGL_mk, mul_fin_two, mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> dsimp [A, B, C, D] at hC'R ⊢ <;> push_cast
      · ring
      · ring
      · rw [hC'R]; ring
      · ring
    have h_beta_term : detSlash k (mapGL ℝ γ) (detSlash k (heckeBeta p hp_pos) f) =
        (chi3 (D : ZMod 3)) • detSlash k (heckeBeta p hp_pos) f := by
      have hδβ_pos : (0 : ℝ) < (mapGL ℝ δβ).det.val := by rw [val_det_mapGL]; norm_num
      rw [← detSlash_mul_of_det_pos hβ_pos hγ_pos, hδβ_mat, detSlash_mul_of_det_pos hδβ_pos hβ_pos,
        hf δβ hδβ_mem, detSlash_smul]; rfl
    have h_bij :
        (∑ b ∈ Finset.range p, detSlash k (heckeAlpha p hp_pos (σ₁ b)) f) =
          ∑ b ∈ Finset.range p, detSlash k (heckeAlpha p hp_pos b) f :=
      Finset.sum_nbij' σ₁ τ₁ (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
        (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _)) hτ₁_σ₁ hσ₁_τ₁ fun _ _ ↦ rfl
    rw [heckePrime_eq_alpha_beta, detSlash_smul, detSlash_add, h_slash_sum,
      Finset.sum_congr rfl (fun b _ ↦ mkAlphaTwist_slash hp k hf hγ b (σ₁ b) (hσ₁_dvd b)),
      ← Finset.smul_sum, h_bij, detSlash_smul, h_beta_term,
      smul_comm (chi3 (p : ZMod 3)) (chi3 (D : ZMod 3)), ← smul_add,
      smul_comm ((p : ℂ) ^ ((k : ℂ) / 2 - 1))]
  · have hCZ : cZ ≠ 0 := fun h0 ↦ hpC ((ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp h0)
    let b₀ : ℕ := (-aZ * cZ⁻¹).val
    let bInf : ℕ := (dZ * cZ⁻¹).val
    have hb₀_mem : b₀ ∈ Finset.range p := Finset.mem_range.mpr (ZMod.val_lt _)
    have hbInf_mem : bInf ∈ Finset.range p := Finset.mem_range.mpr (ZMod.val_lt _)
    have hb₀_cast : ((b₀ : ℕ) : ZMod p) = -aZ * cZ⁻¹ := ZMod.natCast_zmod_val _
    have hbInf_cast : ((bInf : ℕ) : ZMod p) = dZ * cZ⁻¹ := ZMod.natCast_zmod_val _
    have hb₀_dvd : (p : ℤ) ∣ A + b₀ * C := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      change aZ + ((b₀ : ℕ) : ZMod p) * cZ = 0
      rw [hb₀_cast, mul_assoc, inv_mul_cancel₀ hCZ, mul_one, add_neg_cancel]
    have hbInf_dvd : (p : ℤ) ∣ D - C * bInf := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      change dZ - cZ * ((bInf : ℕ) : ZMod p) = 0
      rw [hbInf_cast, mul_comm cZ, mul_assoc, inv_mul_cancel₀ hCZ, mul_one, sub_self]
    let δ₀ : SL(2, ℤ) := ⟨!![(A + b₀ * C) / p, B + b₀ * D; C, p * D], by
      simp only [Matrix.det_fin_two_of]; rw [← mul_assoc, Int.ediv_mul_cancel hb₀_dvd]
      linear_combination hdet⟩
    have h_b₀_term : detSlash k (heckeAlpha p hp_pos b₀ * mapGL ℝ γ) f =
        (chi3 (D : ZMod 3)) • ((chi3 (p : ZMod 3)) • detSlash k (heckeBeta p hp_pos) f) := by
      have hmat : heckeAlpha p hp_pos b₀ * mapGL ℝ γ = mapGL ℝ δ₀ * heckeBeta p hp_pos := by
        have hmulR : (((A + b₀ * C) / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) =
            (A : ℝ) + (b₀ : ℝ) * (C : ℝ) := by
          have h := congrArg (Int.cast : ℤ → ℝ) (Int.ediv_mul_cancel hb₀_dvd)
          push_cast at h
          exact h
        apply Units.ext
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
          coe_heckeAlpha, coe_heckeBeta, coe_mapGL_fin_two γ]
        dsimp only [δ₀]; rw [coe_mapGL_mk, mul_fin_two, mul_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> dsimp [A, B, C, D] at hmulR ⊢ <;> push_cast
        · linarith [hmulR]
        · ring
        · ring
        · ring
      have hδ₀_pos : (0 : ℝ) < (mapGL ℝ δ₀).det.val := by rw [val_det_mapGL]; norm_num
      have hδ₀_mem : δ₀ ∈ CongruenceSubgroup.Gamma0 3 :=
        CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (by simpa [δ₀] using h3C)
      rw [hmat, detSlash_mul_of_det_pos hδ₀_pos hβ_pos, hf δ₀ hδ₀_mem, detSlash_smul,
        smul_smul, show (δ₀ 1 1 : ℤ) = (p : ℤ) * D from rfl, Int.cast_mul, map_mul,
        Int.cast_natCast, mul_comm]
    let δInf : SL(2, ℤ) := ⟨!![p * A, B - A * bInf; C, (D - C * bInf) / p], by
      simp only [Matrix.det_fin_two_of]
      rw [mul_comm (p : ℤ) A, mul_assoc, Int.mul_ediv_cancel' hbInf_dvd]; linear_combination hdet⟩
    have h_beta_term : (chi3 (p : ZMod 3)) •
        detSlash k (mapGL ℝ γ) (detSlash k (heckeBeta p hp_pos) f) =
        (chi3 (D : ZMod 3)) • detSlash k (heckeAlpha p hp_pos bInf) f := by
      have hmat : heckeBeta p hp_pos * mapGL ℝ γ = mapGL ℝ δInf * heckeAlpha p hp_pos bInf := by
        have hmulR : (((D - C * bInf) / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) =
            (D : ℝ) - (C : ℝ) * (bInf : ℝ) := by
          have h := congrArg (Int.cast : ℤ → ℝ) (Int.ediv_mul_cancel hbInf_dvd)
          push_cast at h
          exact h
        apply Units.ext
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
          coe_heckeBeta, coe_heckeAlpha, coe_mapGL_fin_two γ]
        dsimp only [δInf]; rw [coe_mapGL_mk, mul_fin_two, mul_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> dsimp [A, B, C, D] at hmulR ⊢ <;> push_cast
        · ring
        · ring
        · ring
        · linarith [hmulR]
      have hδInf_pos : (0 : ℝ) < (mapGL ℝ δInf).det.val := by rw [val_det_mapGL]; norm_num
      have hδInf_mem : δInf ∈ CongruenceSubgroup.Gamma0 3 :=
        CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (by simpa [δInf] using h3C)
      rw [← detSlash_mul_of_det_pos hβ_pos hγ_pos, hmat,
        detSlash_mul_of_det_pos hδInf_pos (hα_pos bInf), hf δInf hδInf_mem, detSlash_smul,
        smul_smul]
      have h3 : (3 : ℤ) ∣ (p : ℤ) * (δInf 1 1 : ℤ) - D := by
        obtain ⟨c, hc⟩ := h3C
        exact ⟨-c * bInf, by
          change (p : ℤ) * ((D - C * bInf) / p) - D = _
          rw [Int.mul_ediv_cancel' hbInf_dvd, hc]; ring⟩
      have hchi := chi3_intCast_mod3_eq h3
      rw [Int.cast_mul, map_mul, Int.cast_natCast] at hchi; rw [hchi]
    let σ₂ : ℕ → ℕ := fun b ↦ ((aZ + b * cZ)⁻¹ * (bZ + b * dZ)).val
    let τ₂ : ℕ → ℕ := fun b' ↦ ((cZ * b' - dZ)⁻¹ * (bZ - aZ * b')).val
    have hdetZ : aZ * dZ - bZ * cZ = 1 := by
      have h1 : ((A * D - B * C : ℤ) : ZMod p) = 1 := by rw [hdet]; simp
      simpa [aZ, bZ, cZ, dZ] using h1
    have hdb_ne : ∀ b ∈ (Finset.range p).erase b₀, aZ + b * cZ ≠ 0 := fun b hb h0 ↦ by
      have hb1 : (b : ZMod p) * cZ = -aZ := eq_neg_of_add_eq_zero_right h0
      have heq : (b : ZMod p) = -aZ * cZ⁻¹ := by
        rw [← mul_one (b : ZMod p), ← mul_inv_cancel₀ hCZ, ← mul_assoc, hb1]
      exact (Finset.mem_erase.mp hb).1
        (by rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_erase.mp hb).2), heq])
    have hdb'_ne : ∀ b' ∈ (Finset.range p).erase bInf, cZ * b' - dZ ≠ 0 := fun b' hb' h0 ↦ by
      have hb1 : cZ * (b' : ZMod p) = dZ := sub_eq_zero.mp h0
      have heq : (b' : ZMod p) = dZ * cZ⁻¹ := by
        rw [← mul_one (b' : ZMod p), ← mul_inv_cancel₀ hCZ, ← mul_assoc,
          mul_comm (b' : ZMod p), hb1]
      exact (Finset.mem_erase.mp hb').1
        (by rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_erase.mp hb').2), heq])
    have hσ₂_eq : ∀ b ∈ (Finset.range p).erase b₀,
        (aZ + b * cZ) * (σ₂ b : ℕ) = bZ + b * dZ := fun b hb ↦ by
      rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ (hdb_ne b hb), one_mul]
    have hτ₂_eq : ∀ b' ∈ (Finset.range p).erase bInf,
        (cZ * b' - dZ) * (τ₂ b' : ℕ) = bZ - aZ * b' := fun b' hb' ↦ by
      rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ (hdb'_ne b' hb'), one_mul]
    have hσ₂_mem : ∀ b ∈ (Finset.range p).erase b₀, σ₂ b ∈ (Finset.range p).erase bInf :=
      fun b hb ↦ Finset.mem_erase.mpr ⟨fun heq ↦ one_ne_zero (by
        have h0 : cZ * (σ₂ b : ℕ) - dZ = 0 := by
          rw [heq, hbInf_cast, mul_comm cZ, mul_assoc, inv_mul_cancel₀ hCZ, mul_one, sub_self]
        linear_combination -hdetZ + cZ * hσ₂_eq b hb - (aZ + b * cZ) * h0 : (1 : ZMod p) = 0),
        Finset.mem_range.mpr (ZMod.val_lt _)⟩
    have hτ₂_mem : ∀ b' ∈ (Finset.range p).erase bInf, τ₂ b' ∈ (Finset.range p).erase b₀ :=
      fun b' hb' ↦ Finset.mem_erase.mpr ⟨fun heq ↦ one_ne_zero (by
        have h0 : aZ + (τ₂ b' : ℕ) * cZ = 0 := by
          rw [heq, hb₀_cast, mul_assoc, inv_mul_cancel₀ hCZ, mul_one, add_neg_cancel]
        linear_combination -hdetZ + cZ * hτ₂_eq b' hb' - (cZ * b' - dZ) * h0 : (1 : ZMod p) = 0),
        Finset.mem_range.mpr (ZMod.val_lt _)⟩
    have hσ₂_dvd : ∀ b ∈ (Finset.range p).erase b₀,
        (p : ℤ) ∣ (B + b * D) - (A + b * C) * (σ₂ b : ℤ) := fun b hb ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      change (bZ + b * dZ) - (aZ + b * cZ) * (σ₂ b : ℕ) = 0; rw [hσ₂_eq b hb, sub_self]
    have hτ₂_σ₂ : ∀ b ∈ (Finset.range p).erase b₀, τ₂ (σ₂ b) = b := fun b hb ↦ by
      have hrel : (cZ * (σ₂ b : ℕ) - dZ) * b = bZ - aZ * (σ₂ b : ℕ) := by
        linear_combination hσ₂_eq b hb
      have hc : (cZ * (σ₂ b : ℕ) - dZ)⁻¹ * (bZ - aZ * (σ₂ b : ℕ)) = b := by
        rw [← hrel, ← mul_assoc, inv_mul_cancel₀ (hdb'_ne (σ₂ b) (hσ₂_mem b hb)), one_mul]
      simp only [τ₂, hc, ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_erase.mp hb).2)]
    have hσ₂_τ₂ : ∀ b' ∈ (Finset.range p).erase bInf, σ₂ (τ₂ b') = b' := fun b' hb' ↦ by
      have hrel : (aZ + (τ₂ b' : ℕ) * cZ) * b' = bZ + (τ₂ b' : ℕ) * dZ := by
        linear_combination hτ₂_eq b' hb'
      have hc : (aZ + (τ₂ b' : ℕ) * cZ)⁻¹ * (bZ + (τ₂ b' : ℕ) * dZ) = b' := by
        rw [← hrel, ← mul_assoc, inv_mul_cancel₀ (hdb_ne (τ₂ b') (hτ₂_mem b' hb')), one_mul]
      simp only [σ₂, hc, ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_erase.mp hb').2)]
    have h_bij :
        (∑ b ∈ (Finset.range p).erase b₀, detSlash k (heckeAlpha p hp_pos (σ₂ b)) f) =
          ∑ b' ∈ (Finset.range p).erase bInf, detSlash k (heckeAlpha p hp_pos b') f :=
      Finset.sum_nbij' σ₂ τ₂ hσ₂_mem hτ₂_mem hτ₂_σ₂ hσ₂_τ₂ fun _ _ ↦ rfl
    have hsum_erase_inf : detSlash k (heckeAlpha p hp_pos bInf) f +
        ∑ x ∈ (Finset.range p).erase bInf, detSlash k (heckeAlpha p hp_pos x) f =
          ∑ x ∈ Finset.range p, detSlash k (heckeAlpha p hp_pos x) f :=
      Finset.add_sum_erase (Finset.range p)
        (fun x ↦ detSlash k (heckeAlpha p hp_pos x) f) hbInf_mem
    rw [heckePrime_eq_alpha_beta, detSlash_smul, detSlash_add, h_slash_sum,
      ← Finset.add_sum_erase _ _ hb₀_mem, h_b₀_term,
      Finset.sum_congr rfl (fun b hb ↦ mkAlphaTwist_slash hp k hf hγ b (σ₂ b) (hσ₂_dvd b hb)),
      ← Finset.smul_sum, h_bij, detSlash_smul, h_beta_term, ← hsum_erase_inf]
    ext τ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; dsimp only [D]; ring

/-- `T_{p^a}` preserves weight-`k` modularity with character `χ₃` on `Γ₀(3)` for primes
`p ≠ 3`. -/
theorem heckePrimePower_slash_gamma0 {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℤ)
    {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash k (mapGL ℝ γ) f = (chi3 (γ 1 1 : ZMod 3)) • f)
    (a : ℕ) :
    ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash k (mapGL ℝ γ) (heckePrimePower p hp.pos k a f) =
        (chi3 (γ 1 1 : ZMod 3)) • heckePrimePower p hp.pos k a f := by
  induction a using Nat.twoStepInduction with
  | zero => simpa only [heckePrimePower_zero] using hf
  | one =>
    exact fun γ hγ ↦ by rw [heckePrimePower_one]; exact heckePrime_slash_gamma0 hp hp3 k hf hγ
  | more a ih0 ih1 =>
    intro γ hγ
    rw [heckePrimePower_succ_succ, detSlash_sub, detSlash_smul, ih0 γ hγ,
      heckePrime_slash_gamma0 hp hp3 k ih1 hγ]
    ext τ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

end Papers.arxiv_2606_15462
