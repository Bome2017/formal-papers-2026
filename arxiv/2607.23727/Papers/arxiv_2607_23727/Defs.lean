module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso, Colomán Samprón, Jacobo
   Veiga, Andrés Gómez, "Can PCE solve the factorisation problem via optimisation?",
   arXiv:2607.23727, https://arxiv.org/abs/2607.23727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming
public import Mathlib.NumberTheory.AlmostPrime

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for PCE Factorisation Formulations

This module defines the shared mathematical objects used across the binary optimisation
formulations of semiprime integer factorisation in Alonso, Samprón, Veiga, and Gómez,
*Can PCE solve the factorisation problem via optimisation?* (`arXiv:2607.23727`), building
directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`Nat.IsSemiprime`,
`Cslib.BitString`, `Cslib.BitString.equivFin`, and `hammingDist`).

## Main definitions

* `Papers.arxiv_2607_23727.bitLength`: Binary bit-length `⌊log₂ N⌋ + 1` (§2.1, §4.1,
  `main.tex:416`).
* `Papers.arxiv_2607_23727.natToBitString`, `Papers.arxiv_2607_23727.bitStringToNat`:
  Little-endian fixed-width binary conversion via `Cslib.BitString.equivFin` (`main.tex:218-223`).
* `Papers.arxiv_2607_23727.binaryHammingDist`, `Papers.arxiv_2607_23727.eqIndicator`:
  Fixed-width binary Hamming distance `d_H(u, v)` and equality indicator `𝕀(u, v)`
  (`main.tex:451-468`).
* `Papers.arxiv_2607_23727.basicNumVars`, `Papers.arxiv_2607_23727.basicCandidateP`,
  `Papers.arxiv_2607_23727.basicCandidateQ`, `Papers.arxiv_2607_23727.basicLoss`:
  Decision variables, odd candidate reconstruction, and cost function for the Basic approach
  (§4.1, `main.tex:425-479`).
* `Papers.arxiv_2607_23727.dotsNumVars`, `Papers.arxiv_2607_23727.dotsCandidateA`,
  `Papers.arxiv_2607_23727.dotsCandidateB`, `Papers.arxiv_2607_23727.dotsFactorP`,
  `Papers.arxiv_2607_23727.dotsFactorQ`, `Papers.arxiv_2607_23727.dotsLossAB`,
  `Papers.arxiv_2607_23727.dotsLossPQ`, `Papers.arxiv_2607_23727.dotsLoss`:
  Decision variables, GCD factor recovery, and cost function for the DoTS approach
  (§4.2, `main.tex:558-670`).
-/

public section

namespace Papers.arxiv_2607_23727

open Cslib

/-! ### Semiprimes and Fundamental Theorem of Arithmetic (§1, `main.tex:154-168`) -/

/-- Fundamental Theorem of Arithmetic (`main.tex:154-167`): every positive integer `N > 1` is the
product of its prime factors raised to their multiplicities in `N.factorization`. -/
theorem fundamental_theorem_of_arithmetic {N : ℕ} (hN : 1 < N) :
    (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) = N ∧
      ∀ p ∈ N.primeFactors, p.Prime ∧ 0 < N.factorization p := by
  have h0 : N ≠ 0 := by omega
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [← Nat.prod_factorization_eq_prod_primeFactors (f := fun p k ↦ p ^ k)]
    exact Nat.prod_factorization_pow_eq_self h0
  · rw [Nat.mem_primeFactors] at hp
    exact ⟨hp.1, Nat.Prime.factorization_pos_of_dvd hp.1 h0 hp.2.1⟩

/-- Uniqueness of prime-power factorisations (`main.tex:154-167`): two finitely supported functions
from primes to exponents with the same product coincide. -/
theorem prime_factorization_unique {f g : ℕ →₀ ℕ}
    (hf : ∀ p ∈ f.support, p.Prime) (hg : ∀ p ∈ g.support, p.Prime)
    (hprod : f.prod (· ^ ·) = g.prod (· ^ ·)) : f = g := by
  have h1 : (f.prod (· ^ ·)).factorization = f := Nat.factorization_prod_pow_eq_self hf
  have h2 : (g.prod (· ^ ·)).factorization = g := Nat.factorization_prod_pow_eq_self hg
  rw [← h1, hprod, h2]

/-- Characterization of `Nat.IsSemiprime N` (`main.tex:168`): `N` is semiprime iff `N = p * q` for
two prime numbers `p` and `q`. -/
theorem isSemiprime_iff_exists_prime_mul {N : ℕ} :
    N.IsSemiprime ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p * q := by
  constructor
  · rintro ⟨hN, hΩ⟩
    have hlen : N.primeFactorsList.length = 2 := by
      simpa [ArithmeticFunction.cardFactors_apply] using hΩ
    match hlist : N.primeFactorsList with
    | [p, q] =>
      have hp_mem : p ∈ N.primeFactorsList := by rw [hlist]; simp
      have hq_mem : q ∈ N.primeFactorsList := by rw [hlist]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
      have hprod : N = p * q := by
        have := Nat.prod_primeFactorsList hN
        rw [hlist] at this
        simpa using this.symm
      exact ⟨p, q, hp, hq, hprod⟩
    | [] => simp [hlist] at hlen
    | [_] => simp [hlist] at hlen
    | _ :: _ :: _ :: _ => simp [hlist] at hlen
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact hp.mul_isAlmostPrime_two hq

/-- Ordered characterization of `Nat.IsSemiprime N` (`main.tex:224`): `N` is semiprime iff
`N = p * q` for primes `p` and `q` with `q ≤ p`. -/
theorem isSemiprime_iff_exists_prime_mul_ge {N : ℕ} :
    N.IsSemiprime ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ p ∧ N = p * q := by
  rw [isSemiprime_iff_exists_prime_mul]
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    rcases le_total q p with hqp | hpq
    · exact ⟨p, q, hp, hq, hqp, rfl⟩
    · exact ⟨q, p, hq, hp, hpq, mul_comm p q⟩
  · rintro ⟨p, q, hp, hq, _, rfl⟩
    exact ⟨p, q, hp, hq, rfl⟩

/-- Every semiprime integer is composite (`1 < N` and `¬ N.Prime`, `main.tex:168`). -/
theorem isSemiprime_composite {N : ℕ} (hN : N.IsSemiprime) : 1 < N ∧ ¬ N.Prime := by
  rcases isSemiprime_iff_exists_prime_mul.mp hN with ⟨p, q, hp, hq, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  refine ⟨by nlinarith, ?_⟩
  intro hprime
  rcases (Nat.prime_mul_iff.mp hprime) with ⟨_, hq1⟩ | ⟨_, hp1⟩ <;> omega

/-! ### Bit-length and Binary Representations (§2.1 `main.tex:218-224`, §4.1 `main.tex:415-417`) -/

/-- Number of binary digits required to represent a positive integer `N`:
`l_N = ⌊log₂(N)⌋ + 1` (`main.tex:416`). -/
def bitLength (N : ℕ) : ℕ :=
  Nat.log 2 N + 1

/-- For nonzero `N`, `bitLength N` coincides with `N.size`. -/
theorem bitLength_eq_size {N : ℕ} (hN : N ≠ 0) : bitLength N = N.size :=
  (Nat.size_eq_log_two_add_one hN).symm

/-- `bitLength N` is always strictly positive. -/
theorem bitLength_pos (N : ℕ) : 0 < bitLength N :=
  Nat.succ_pos _

/-- Every natural number satisfies `N < 2 ^ bitLength N`. -/
theorem lt_two_pow_bitLength (N : ℕ) : N < 2 ^ bitLength N :=
  Nat.lt_pow_succ_log_self (by decide) N

/-- Every positive integer satisfies `2 ^ (bitLength N - 1) ≤ N`. -/
theorem two_pow_bitLength_sub_one_le {N : ℕ} (hN : 0 < N) :
    2 ^ (bitLength N - 1) ≤ N := by
  simpa [bitLength] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)

/-- `bitLength` is monotone. -/
@[gcongr]
theorem bitLength_mono {a b : ℕ} (h : a ≤ b) : bitLength a ≤ bitLength b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- For `N ≠ 0`, `bitLength N ≤ k ↔ N < 2 ^ k`. -/
theorem bitLength_le_iff {N k : ℕ} (hN : N ≠ 0) : bitLength N ≤ k ↔ N < 2 ^ k := by
  rw [bitLength_eq_size hN, Nat.size_le]

/-- Little-endian length-`s` binary representation `(n_0, ..., n_{s-1})` of a natural number `n`
(`main.tex:218-223, 452-456`). -/
def natToBitString (s n : ℕ) : BitString s :=
  fun i ↦ n.testBit i.1

/-- Evaluation of `natToBitString` at bit position `i`. -/
@[simp]
theorem natToBitString_apply (s n : ℕ) (i : Fin s) :
    natToBitString s n i = n.testBit i.1 := by rfl

/-- Integer value of a little-endian bit string `x : BitString s`, defined via
`Cslib.BitString.equivFin`. -/
def bitStringToNat {s : ℕ} (x : BitString s) : ℕ :=
  (BitString.equivFin s x : ℕ)

/-- Positional base-2 sum formula `bitStringToNat x = ∑ i : Fin s, (x i).toNat * 2 ^ i`
(`main.tex:218-223`). -/
theorem bitStringToNat_eq_sum {s : ℕ} (x : BitString s) :
    bitStringToNat x = ∑ i : Fin s, (x i).toNat * 2 ^ (i : ℕ) :=
  BitString.val_equivFin_eq_sum x

/-- Every length-`s` bit string represents a natural number strictly less than `2 ^ s`. -/
theorem bitStringToNat_lt {s : ℕ} (x : BitString s) : bitStringToNat x < 2 ^ s :=
  (BitString.equivFin s x).isLt

/-- Testing bit `i < s` of `bitStringToNat x` recovers `x i`. -/
@[simp]
theorem testBit_bitStringToNat {s : ℕ} (x : BitString s) (i : Fin s) :
    (bitStringToNat x).testBit i.1 = x i :=
  BitString.testBit_equivFin x i

/-- `natToBitString s` is a left inverse to `bitStringToNat`. -/
@[simp]
theorem natToBitString_bitStringToNat {s : ℕ} (x : BitString s) :
    natToBitString s (bitStringToNat x) = x := by
  ext i
  exact testBit_bitStringToNat x i

/-- `bitStringToNat` is a left inverse to `natToBitString s` for numbers `< 2 ^ s`. -/
theorem bitStringToNat_natToBitString {s n : ℕ} (hn : n < 2 ^ s) :
    bitStringToNat (natToBitString s n) = n := by
  have heq : natToBitString s n = (BitString.equivFin s).symm ⟨n, hn⟩ := by
    ext i
    rw [natToBitString_apply, BitString.equivFin_symm_apply]
  rw [bitStringToNat, heq, Equiv.apply_symm_apply]

/-- Exact base-2 representation `N = ∑_{i=0}^{l_N - 1} N_i 2^i` (`main.tex:219`). -/
theorem nat_eq_sum_bitLength (N : ℕ) :
    N = ∑ i : Fin (bitLength N), (N.testBit i.1).toNat * 2 ^ (i : ℕ) := by
  have h := bitStringToNat_natToBitString (lt_two_pow_bitLength N)
  rw [bitStringToNat_eq_sum] at h
  exact h.symm

/-- Injectivity of `bitStringToNat`. -/
theorem bitStringToNat_injective (s : ℕ) : Function.Injective (@bitStringToNat s) := by
  intro x y hxy
  rw [← natToBitString_bitStringToNat x, ← natToBitString_bitStringToNat y, hxy]

/-! ### Binary Hamming Distance and Indicator Function (§4.1 `main.tex:451-468`) -/

/-- Fixed-width binary Hamming distance `d_H(u, v)` on bit strings of common length `s`, defined via
Mathlib's `hammingDist` (`main.tex:451-460`). -/
def binaryHammingDist (s u v : ℕ) : ℕ :=
  hammingDist (natToBitString s u) (natToBitString s v)

/-- `binaryHammingDist s u u = 0`. -/
@[simp]
theorem binaryHammingDist_self (s u : ℕ) : binaryHammingDist s u u = 0 :=
  hammingDist_self _

/-- Symmetry of `binaryHammingDist`. -/
theorem binaryHammingDist_comm (s u v : ℕ) :
    binaryHammingDist s u v = binaryHammingDist s v u :=
  hammingDist_comm _ _

/-- Triangle inequality for `binaryHammingDist`. -/
theorem binaryHammingDist_triangle (s u v w : ℕ) :
    binaryHammingDist s u w ≤ binaryHammingDist s u v + binaryHammingDist s v w :=
  hammingDist_triangle _ _ _

/-- Exact agreement with the paper's sum-of-absolute-differences formula
`d_H(u, v) = ∑_{i=0}^{s-1} |u_i - v_i|` (`main.tex:459`). -/
theorem binaryHammingDist_eq_sum_abs (s u v : ℕ) :
    (binaryHammingDist s u v : ℤ) =
      ∑ i : Fin s, |((u.testBit i.1).toNat : ℤ) - ((v.testBit i.1).toNat : ℤ)| := by
  unfold binaryHammingDist
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [natToBitString_apply]
  cases u.testBit i.1 <;> cases v.testBit i.1 <;> simp

/-- For integers `u, v < 2 ^ s`, `binaryHammingDist s u v = 0 ↔ u = v`. -/
theorem binaryHammingDist_eq_zero_iff {s u v : ℕ} (hu : u < 2 ^ s) (hv : v < 2 ^ s) :
    binaryHammingDist s u v = 0 ↔ u = v := by
  unfold binaryHammingDist
  rw [hammingDist_eq_zero]
  constructor
  · intro h
    have := congrArg bitStringToNat h
    rwa [bitStringToNat_natToBitString hu, bitStringToNat_natToBitString hv] at this
  · rintro rfl
    rfl

/-- Padding the common bit-width beyond `s₁` leaves `binaryHammingDist` unchanged when
`u, v < 2 ^ s₁`. -/
theorem binaryHammingDist_eq_of_lt {s₁ s₂ u v : ℕ} (hu : u < 2 ^ s₁) (hv : v < 2 ^ s₁)
    (hs : s₁ ≤ s₂) : binaryHammingDist s₂ u v = binaryHammingDist s₁ u v := by
  unfold binaryHammingDist
  simp only [hammingDist, Finset.card_filter, natToBitString_apply]
  have hsub :
      (∑ i : Fin s₂, if u.testBit i.1 ≠ v.testBit i.1 then 1 else 0) =
        ∑ i ∈ Finset.univ.map (Fin.castLEEmb hs),
          if u.testBit i.1 ≠ v.testBit i.1 then 1 else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hi' : s₁ ≤ i.1 := by
      by_contra hlt
      exact hi (Finset.mem_map.mpr ⟨⟨i.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
    have hpow : 2 ^ s₁ ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by omega) hi'
    have hu0 : u.testBit i.1 = false := Nat.testBit_eq_false_of_lt (hu.trans_le hpow)
    have hv0 : v.testBit i.1 = false := Nat.testBit_eq_false_of_lt (hv.trans_le hpow)
    simp [hu0, hv0]
  rw [hsub, Finset.sum_map]
  rfl

/-- Equality indicator function `𝕀(u, v)` returning `1` when `u = v` and `0` otherwise
(`main.tex:463-467`). -/
def eqIndicator {α : Type*} [DecidableEq α] (u v : α) : ℕ :=
  if u = v then 1 else 0

/-- `eqIndicator u u = 1`. -/
@[simp]
theorem eqIndicator_self {α : Type*} [DecidableEq α] (u : α) : eqIndicator u u = 1 := by
  simp [eqIndicator]

/-- `eqIndicator u v = 0` when `u ≠ v`. -/
theorem eqIndicator_of_ne {α : Type*} [DecidableEq α] {u v : α} (h : u ≠ v) :
    eqIndicator u v = 0 := by
  simp [eqIndicator, h]

/-- `eqIndicator u v = 0 ↔ u ≠ v`. -/
theorem eqIndicator_eq_zero_iff {α : Type*} [DecidableEq α] {u v : α} :
    eqIndicator u v = 0 ↔ u ≠ v := by
  unfold eqIndicator
  split_ifs with h <;> simp [h]

/-- `eqIndicator u v = 1 ↔ u = v`. -/
theorem eqIndicator_eq_one_iff {α : Type*} [DecidableEq α] {u v : α} :
    eqIndicator u v = 1 ↔ u = v := by
  unfold eqIndicator
  split_ifs with h <;> simp [h]

/-- Symmetry of `eqIndicator`. -/
theorem eqIndicator_comm {α : Type*} [DecidableEq α] (u v : α) :
    eqIndicator u v = eqIndicator v u := by
  unfold eqIndicator
  by_cases h : u = v
  · subst h; rfl
  · simp [h, Ne.symm h]

/-! ### Basic Approach Encoding & Cost Function (§4.1, `main.tex:410-484`) -/

/-- Upper-bound bit-length `l_p = l_N` for the larger candidate factor (`main.tex:226, 418`). -/
def basicFactorBitsP (N : ℕ) : ℕ :=
  bitLength N

/-- Upper-bound bit-length `l_q = ⌈l_N / 2⌉` for the smaller candidate factor
(`main.tex:228, 418`). -/
def basicFactorBitsQ (N : ℕ) : ℕ :=
  bitLength N ⌈/⌉ 2

/-- `basicFactorBitsP N = bitLength N`. -/
theorem basicFactorBitsP_eq (N : ℕ) : basicFactorBitsP N = bitLength N := by rfl

/-- `basicFactorBitsQ N = bitLength N ⌈/⌉ 2`. -/
theorem basicFactorBitsQ_eq (N : ℕ) : basicFactorBitsQ N = bitLength N ⌈/⌉ 2 := by rfl

/-- `basicFactorBitsP N` is strictly positive. -/
theorem basicFactorBitsP_pos (N : ℕ) : 0 < basicFactorBitsP N :=
  bitLength_pos N

/-- `basicFactorBitsQ N` is strictly positive. -/
theorem basicFactorBitsQ_pos (N : ℕ) : 0 < basicFactorBitsQ N := by
  have h1 : 1 ≤ bitLength N := bitLength_pos N
  have h2 : bitLength N ≤ basicFactorBitsQ N * 2 := Nat.le_ceilDiv_mul (by decide)
  omega

/-- Number of binary decision variables `m = (l_p - 1) + (l_q - 1)` in the Basic approach
(`main.tex:434-436`). -/
@[expose]
def basicNumVars (N : ℕ) : ℕ :=
  (basicFactorBitsP N - 1) + (basicFactorBitsQ N - 1)

/-- Canonical common bit-width `s = l_p + l_q` for comparing `N` and `x_p · x_q` in the Basic
approach. -/
def basicBitWidth (N : ℕ) : ℕ :=
  basicFactorBitsP N + basicFactorBitsQ N

/-- `basicBitWidth N = basicFactorBitsP N + basicFactorBitsQ N`. -/
theorem basicBitWidth_eq (N : ℕ) :
    basicBitWidth N = basicFactorBitsP N + basicFactorBitsQ N := by rfl

/-- Odd integer reconstructed from `k` free high-order bits with least significant bit fixed to `1`:
`1 + ∑_{i=1}^{k} x_i 2^i` (`main.tex:427-429, 441-443`). -/
def oddBitStringToNat {k : ℕ} (x : BitString k) : ℕ :=
  bitStringToNat (Fin.cons true x)

/-- Formula `oddBitStringToNat x = 1 + 2 * bitStringToNat x`. -/
theorem oddBitStringToNat_eq {k : ℕ} (x : BitString k) :
    oddBitStringToNat x = 1 + 2 * bitStringToNat x := by
  unfold oddBitStringToNat bitStringToNat
  simpa using BitString.val_equivFin_cons true x

/-- Sum representation `oddBitStringToNat x = 1 + ∑_{i=0}^{k-1} x_i · 2^{i + 1}` matching
`main.tex:441-443`. -/
theorem oddBitStringToNat_eq_one_add_sum {k : ℕ} (x : BitString k) :
    oddBitStringToNat x = 1 + ∑ i : Fin k, (x i).toNat * 2 ^ (i.1 + 1) := by
  rw [oddBitStringToNat_eq, bitStringToNat_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']
  ring

/-- Every integer reconstructed by `oddBitStringToNat` is odd. -/
theorem oddBitStringToNat_odd {k : ℕ} (x : BitString k) : Odd (oddBitStringToNat x) := by
  rw [oddBitStringToNat_eq]
  exact ⟨bitStringToNat x, by ring⟩

/-- Every integer reconstructed by `oddBitStringToNat` is positive. -/
theorem oddBitStringToNat_pos {k : ℕ} (x : BitString k) : 0 < oddBitStringToNat x := by
  rw [oddBitStringToNat_eq]
  omega

/-- Every integer reconstructed from `k` free high-order bits satisfies
`oddBitStringToNat x < 2 ^ (k + 1)`. -/
theorem oddBitStringToNat_lt {k : ℕ} (x : BitString k) : oddBitStringToNat x < 2 ^ (k + 1) :=
  bitStringToNat_lt (Fin.cons true x)

/-- Injectivity of `oddBitStringToNat`. -/
theorem oddBitStringToNat_injective (k : ℕ) : Function.Injective (@oddBitStringToNat k) := by
  intro x y hxy
  rw [oddBitStringToNat_eq, oddBitStringToNat_eq] at hxy
  exact bitStringToNat_injective k (by omega)

/-- Every odd natural number strictly less than `2 ^ (k + 1)` is uniquely represented by a
`k`-bit string under `oddBitStringToNat`. -/
theorem existsUnique_oddBitStringToNat_eq {k n : ℕ} (hodd : Odd n) (hlt : n < 2 ^ (k + 1)) :
    ∃! x : BitString k, oddBitStringToNat x = n := by
  rcases hodd with ⟨m, rfl⟩
  have hm : m < 2 ^ k := by
    rw [pow_succ'] at hlt
    omega
  refine ⟨natToBitString k m, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [oddBitStringToNat_eq, bitStringToNat_natToBitString hm]
    ring
  · dsimp only at hy
    apply oddBitStringToNat_injective k
    rw [hy, oddBitStringToNat_eq, bitStringToNat_natToBitString hm]
    ring

/-- First candidate odd factor `x_p` extracted from a Basic-approach assignment
(`main.tex:427, 441`). -/
def basicCandidateP (N : ℕ) (x : BitString (basicNumVars N)) : ℕ :=
  oddBitStringToNat (BitString.fstBits x)

/-- Second candidate odd factor `x_q` extracted from a Basic-approach assignment
(`main.tex:429, 443`). -/
def basicCandidateQ (N : ℕ) (x : BitString (basicNumVars N)) : ℕ :=
  oddBitStringToNat (BitString.sndBits x)

/-- `basicCandidateP` on concatenated bit blocks. -/
@[simp]
theorem basicCandidateP_append (N : ℕ)
    (u : BitString (basicFactorBitsP N - 1)) (v : BitString (basicFactorBitsQ N - 1)) :
    basicCandidateP N (Fin.append u v) = oddBitStringToNat u := by
  unfold basicCandidateP
  rw [BitString.fstBits_append]

/-- `basicCandidateQ` on concatenated bit blocks. -/
@[simp]
theorem basicCandidateQ_append (N : ℕ)
    (u : BitString (basicFactorBitsP N - 1)) (v : BitString (basicFactorBitsQ N - 1)) :
    basicCandidateQ N (Fin.append u v) = oddBitStringToNat v := by
  unfold basicCandidateQ
  rw [BitString.sndBits_append]

/-- Upper bound `basicCandidateP N x < 2 ^ basicFactorBitsP N`. -/
theorem basicCandidateP_lt (N : ℕ) (x : BitString (basicNumVars N)) :
    basicCandidateP N x < 2 ^ basicFactorBitsP N := by
  have hpos : 0 < basicFactorBitsP N := basicFactorBitsP_pos N
  have hlt := oddBitStringToNat_lt (BitString.fstBits (a := basicFactorBitsP N - 1)
    (b := basicFactorBitsQ N - 1) x)
  rwa [Nat.sub_add_cancel hpos] at hlt

/-- Upper bound `basicCandidateQ N x < 2 ^ basicFactorBitsQ N`. -/
theorem basicCandidateQ_lt (N : ℕ) (x : BitString (basicNumVars N)) :
    basicCandidateQ N x < 2 ^ basicFactorBitsQ N := by
  have hpos : 0 < basicFactorBitsQ N := basicFactorBitsQ_pos N
  have hlt := oddBitStringToNat_lt (BitString.sndBits (a := basicFactorBitsP N - 1)
    (b := basicFactorBitsQ N - 1) x)
  rwa [Nat.sub_add_cancel hpos] at hlt

/-- Every Basic candidate pair uniquely determines the underlying bit assignment. -/
theorem basicCandidate_injective (N : ℕ) {x y : BitString (basicNumVars N)}
    (hp : basicCandidateP N x = basicCandidateP N y)
    (hq : basicCandidateQ N x = basicCandidateQ N y) : x = y := by
  have hf : BitString.fstBits (a := basicFactorBitsP N - 1) (b := basicFactorBitsQ N - 1) x =
      BitString.fstBits y := oddBitStringToNat_injective _ hp
  have hs : BitString.sndBits (a := basicFactorBitsP N - 1) (b := basicFactorBitsQ N - 1) x =
      BitString.sndBits y := oddBitStringToNat_injective _ hq
  rw [← BitString.append_fstBits_sndBits x, ← BitString.append_fstBits_sndBits y, hf, hs]

/-- Cost function for the Basic approach (`main.tex:471-478`):
`ℒ(x_p, x_q) = d_H(N, x_p · x_q)^2 + λ · (𝕀(N, x_p) + 𝕀(1, x_p) + 𝕀(1, x_q))`. -/
def basicLoss (s N lam xp xq : ℕ) : ℕ :=
  (binaryHammingDist s N (xp * xq)) ^ 2 +
    lam * (eqIndicator N xp + eqIndicator 1 xp + eqIndicator 1 xq)

/-- Evaluation formula for `basicLoss`. -/
theorem basicLoss_eq (s N lam xp xq : ℕ) :
    basicLoss s N lam xp xq =
      (binaryHammingDist s N (xp * xq)) ^ 2 +
        lam * (eqIndicator N xp + eqIndicator 1 xp + eqIndicator 1 xq) := by rfl

/-- Vanishing characterization of `basicLoss` in terms of its summands for `0 < lam`. -/
theorem basicLoss_eq_zero_iff_parts {s N lam xp xq : ℕ} (hlam : 0 < lam) :
    basicLoss s N lam xp xq = 0 ↔
      binaryHammingDist s N (xp * xq) = 0 ∧ N ≠ xp ∧ 1 ≠ xp ∧ 1 ≠ xq := by
  rw [basicLoss_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ⟨hd, hpen⟩
    have hsum : eqIndicator N xp + eqIndicator 1 xp + eqIndicator 1 xq = 0 :=
      hpen.resolve_left (Nat.ne_of_gt hlam)
    rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff] at hsum
    exact ⟨hd, eqIndicator_eq_zero_iff.mp hsum.1.1, eqIndicator_eq_zero_iff.mp hsum.1.2,
      eqIndicator_eq_zero_iff.mp hsum.2⟩
  · rintro ⟨hd, h1, h2, h3⟩
    refine ⟨hd, Or.inr ?_⟩
    simp [eqIndicator_of_ne h1, eqIndicator_of_ne h2, eqIndicator_of_ne h3]

/-! ### DoTS Approach Encoding & Cost Function (§4.2, `main.tex:541-670`) -/

/-- Number of binary decision variables `m = l_a + l_b = 2 l_N` in the DoTS approach
(`main.tex:627`). -/
@[expose]
def dotsNumVars (N : ℕ) : ℕ :=
  bitLength N + bitLength N

/-- Canonical common bit-width `s = 2 l_N` for comparing `N` and `x_p · x_q` in the DoTS approach.
-/
def dotsBitWidth (N : ℕ) : ℕ :=
  2 * bitLength N

/-- `dotsBitWidth N = 2 * bitLength N`. -/
theorem dotsBitWidth_eq (N : ℕ) : dotsBitWidth N = 2 * bitLength N := by rfl

/-- Candidate integer `x_a` decoded from the first `l_N` bits of a DoTS assignment
(`main.tex:620, 631`). -/
def dotsCandidateA (N : ℕ) (x : BitString (dotsNumVars N)) : ℕ :=
  bitStringToNat (BitString.fstBits x)

/-- Candidate integer `x_b` decoded from the second `l_N` bits of a DoTS assignment
(`main.tex:622, 631`). -/
def dotsCandidateB (N : ℕ) (x : BitString (dotsNumVars N)) : ℕ :=
  bitStringToNat (BitString.sndBits x)

/-- `dotsCandidateA` on concatenated bit blocks. -/
@[simp]
theorem dotsCandidateA_append (N : ℕ) (u v : BitString (bitLength N)) :
    dotsCandidateA N (Fin.append u v) = bitStringToNat u := by
  unfold dotsCandidateA
  rw [BitString.fstBits_append]

/-- `dotsCandidateB` on concatenated bit blocks. -/
@[simp]
theorem dotsCandidateB_append (N : ℕ) (u v : BitString (bitLength N)) :
    dotsCandidateB N (Fin.append u v) = bitStringToNat v := by
  unfold dotsCandidateB
  rw [BitString.sndBits_append]

/-- Upper bound `dotsCandidateA N x < 2 ^ bitLength N`. -/
theorem dotsCandidateA_lt (N : ℕ) (x : BitString (dotsNumVars N)) :
    dotsCandidateA N x < 2 ^ bitLength N :=
  bitStringToNat_lt _

/-- Upper bound `dotsCandidateB N x < 2 ^ bitLength N`. -/
theorem dotsCandidateB_lt (N : ℕ) (x : BitString (dotsNumVars N)) :
    dotsCandidateB N x < 2 ^ bitLength N :=
  bitStringToNat_lt _

/-- First candidate factor `x_p = gcd(a - b, N)` recovered from a DoTS pair `(a, b)`
(`main.tex:558, 633`). -/
def dotsFactorP (N : ℕ) (a b : ℤ) : ℕ :=
  Int.gcd (a - b) (N : ℤ)

/-- Second candidate factor `x_q = gcd(a + b, N)` recovered from a DoTS pair `(a, b)`
(`main.tex:560, 635`). -/
def dotsFactorQ (N : ℕ) (a b : ℤ) : ℕ :=
  Int.gcd (a + b) (N : ℤ)

/-- `dotsFactorP N a b = Int.gcd (a - b) N`. -/
theorem dotsFactorP_eq (N : ℕ) (a b : ℤ) :
    dotsFactorP N a b = Int.gcd (a - b) (N : ℤ) := by rfl

/-- `dotsFactorQ N a b = Int.gcd (a + b) N`. -/
theorem dotsFactorQ_eq (N : ℕ) (a b : ℤ) :
    dotsFactorQ N a b = Int.gcd (a + b) (N : ℤ) := by rfl

/-- `dotsFactorP N a b` always divides `N`. -/
theorem dotsFactorP_dvd (N : ℕ) (a b : ℤ) : dotsFactorP N a b ∣ N := by
  simpa [dotsFactorP, Int.gcd] using Nat.gcd_dvd_right (a - b).natAbs N

/-- `dotsFactorQ N a b` always divides `N`. -/
theorem dotsFactorQ_dvd (N : ℕ) (a b : ℤ) : dotsFactorQ N a b ∣ N := by
  simpa [dotsFactorQ, Int.gcd] using Nat.gcd_dvd_right (a + b).natAbs N

/-- `dotsFactorP N a b ≤ N` whenever `0 < N`. -/
theorem dotsFactorP_le {N : ℕ} (hN : 0 < N) (a b : ℤ) : dotsFactorP N a b ≤ N :=
  Nat.le_of_dvd hN (dotsFactorP_dvd N a b)

/-- `dotsFactorQ N a b ≤ N` whenever `0 < N`. -/
theorem dotsFactorQ_le {N : ℕ} (hN : 0 < N) (a b : ℤ) : dotsFactorQ N a b ≤ N :=
  Nat.le_of_dvd hN (dotsFactorQ_dvd N a b)

/-- First term `ℒ_{ab}` of the DoTS cost function (`main.tex:647-654`):
`([a^2 - b^2] mod N)^2 + λ · (𝕀(a, b) + 𝕀(a, -b) + 𝕀(a^2 - b^2, 0) + 𝕀([a - b] mod N, 0))`. -/
def dotsLossAB (N lam : ℕ) (a b : ℤ) : ℕ :=
  ((a ^ 2 - b ^ 2) % (N : ℤ)).natAbs ^ 2 +
    lam * (eqIndicator a b + eqIndicator a (-b) +
      eqIndicator (a ^ 2 - b ^ 2) 0 + eqIndicator ((a - b) % (N : ℤ)) 0)

/-- Second term `ℒ_{pq}` of the DoTS cost function (`main.tex:657-664`), evaluating the Basic
factorisation criterion on `x_p = gcd(a - b, N)` and `x_q = gcd(a + b, N)`. -/
def dotsLossPQ (s N lam : ℕ) (a b : ℤ) : ℕ :=
  basicLoss s N lam (dotsFactorP N a b) (dotsFactorQ N a b)

/-- Total DoTS cost function `ℒ = ℒ_{ab} + ℒ_{pq}` (`main.tex:667`). -/
def dotsLoss (s N lam : ℕ) (a b : ℤ) : ℕ :=
  dotsLossAB N lam a b + dotsLossPQ s N lam a b

/-- `dotsLossPQ` equals `basicLoss` on `(dotsFactorP N a b, dotsFactorQ N a b)`. -/
theorem dotsLossPQ_eq (s N lam : ℕ) (a b : ℤ) :
    dotsLossPQ s N lam a b = basicLoss s N lam (dotsFactorP N a b) (dotsFactorQ N a b) := by rfl

/-- `dotsLoss` equals `dotsLossAB + dotsLossPQ`. -/
theorem dotsLoss_eq_add (s N lam : ℕ) (a b : ℤ) :
    dotsLoss s N lam a b = dotsLossAB N lam a b + dotsLossPQ s N lam a b := by rfl

/-- Vanishing characterization of `dotsLossAB` for `0 < lam`. -/
theorem dotsLossAB_eq_zero_iff {N lam : ℕ} (hlam : 0 < lam) (a b : ℤ) :
    dotsLossAB N lam a b = 0 ↔
      (a ^ 2 - b ^ 2) % (N : ℤ) = 0 ∧
        a ≠ b ∧ a ≠ -b ∧ a ^ 2 - b ^ 2 ≠ 0 ∧ (a - b) % (N : ℤ) ≠ 0 := by
  unfold dotsLossAB
  rw [Nat.add_eq_zero_iff, sq_eq_zero_iff, Int.natAbs_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨hmod, hpen⟩
    have hsum := hpen.resolve_left (Nat.ne_of_gt hlam)
    rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff] at hsum
    exact ⟨hmod, eqIndicator_eq_zero_iff.mp hsum.1.1.1, eqIndicator_eq_zero_iff.mp hsum.1.1.2,
      eqIndicator_eq_zero_iff.mp hsum.1.2, eqIndicator_eq_zero_iff.mp hsum.2⟩
  · rintro ⟨hmod, h1, h2, h3, h4⟩
    refine ⟨hmod, Or.inr ?_⟩
    simp [eqIndicator_of_ne h1, eqIndicator_of_ne h2, eqIndicator_of_ne h3, eqIndicator_of_ne h4]

/-- Vanishing characterization of `dotsLoss` as the conjunction of `dotsLossAB = 0` and
`dotsLossPQ = 0`. -/
theorem dotsLoss_eq_zero_iff_parts {s N lam : ℕ} (a b : ℤ) :
    dotsLoss s N lam a b = 0 ↔ dotsLossAB N lam a b = 0 ∧ dotsLossPQ s N lam a b = 0 := by
  rw [dotsLoss_eq_add, Nat.add_eq_zero_iff]

end Papers.arxiv_2607_23727
