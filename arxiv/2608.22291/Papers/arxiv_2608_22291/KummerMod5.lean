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

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2608_22291.Defs
public import Papers.arxiv_2608_22291.PairingIndexWidth

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Pairing Form of Kummer's Theorem and Unpaired-Part Congruence Modulo 5

This module formalizes the cyclotomic factorization proof of the pairing-theoretic Kummer carry
theorem for total pairing counts `N_{a,b}(n)` and the modulo-5 congruence for the unpaired
modulo-4 excess `δ(λ) = c₁(λ) - c₃(λ)` on partitions of `5n + 4`.

## Main declarations

- `cyclotomicExp`, `carryBase`: the cyclotomic exponent `⌊(r+s)/d⌋ - ⌊r/d⌋ - ⌊s/d⌋` and base-`p`
  grade-school addition carries, together with `polyQBinom_eq_prod_cyclotomic` factoring Gaussian
  `q`-binomial polynomials into cyclotomic polynomials over any commutative ring.
- `pairingCountTotal`, `pairingCountTotal_eq_choose`,
  `multiplicity_pairingCountTotal_eq_sum_carries`,
  `multiplicity_pairingCountTotal_eq_card_carries`: total count
  `∑ n, N_{a,b}(n) = binom(a+b-2, a-1)` and the pairing form of Kummer's theorem equating its
  `p`-adic valuation to the number of base-`p` carries when adding `a - 1` and `b - 1`.
- `expand_two_pentagonalSeries_cube`, `unpairedMod4GF`, `unpairedMod4GF_mul_expand_two_sq`,
  `coeff_unpairedMod4GF_zmod5_five_mul_add_four`: Jacobi's cube identity at `q^2`, the bivariate
  generating function `F(z, q) = ∑_λ z^{δ(λ)} q^{|λ|}` in `(R[T; T⁻¹])⟦X⟧`, its Jacobi triple
  product formula, and vanishing of `[q^{5n+4}] F(z, q)` modulo `5`.
- `five_dvd_card_filter_unpairedMod4Diff`, `five_dvd_sum_unpairedMod4Diff`,
  `five_dvd_sum_unpairedMod4Count1_sub_count3`, `five_dvd_card_partition_five_mul_add_four`:
  the stronger coefficientwise mod-5 divisibility `#{λ ⊢ 5n+4 : δ(λ) = j} ≡ 0 (mod 5)`, the
  summed mod-5 congruence for `c₁(λ) - c₃(λ)`, and Ramanujan's congruence `p(5n+4) ≡ 0 (mod 5)`.
- Non-vacuity and sharpness witnesses (`kummer_witness_6_8`, `unpaired_mod5_witnesses`).

## Source correspondence

Formalizes Corollary `cor:kummer` (including `\eqref{eq:width-total-binomial}` and
`\eqref{eq:cyclotomic-exponent}`), Jacobi's cube identity at `q^2`, Theorem `thm:unpaired-mod5`, and
its concluding remark from Section "The partition pairing theorem" of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

/-! ### Cyclotomic Factorization and Pairing Form of Kummer's Theorem -/

/-- The cyclotomic exponent `⌊(r + s) / d⌋ - ⌊r / d⌋ - ⌊s / d⌋` for `Φ_d` in `qBinom q (r + s) r`.
-/
def cyclotomicExp (r s d : ℕ) : ℕ := (r + s) / d - r / d - s / d

/-- Definitional unfolding of `cyclotomicExp`. -/
theorem cyclotomicExp_def (r s d : ℕ) : cyclotomicExp r s d = (r + s) / d - r / d - s / d := rfl

/-- Reduction of `cyclotomicExp` to `⌊(r % d + s % d) / d⌋` for `0 < d`. -/
theorem cyclotomicExp_eq_mod_add_mod_div (r s : ℕ) {d : ℕ} (hd : 0 < d) :
    cyclotomicExp r s d = (r % d + s % d) / d := by
  have hr := Nat.div_add_mod r d
  have hs := Nat.div_add_mod s d
  have hsum : r + s = d * (r / d + s / d) + (r % d + s % d) := by rw [mul_add]; omega
  rw [cyclotomicExp_def, hsum, Nat.mul_add_div hd, add_assoc (r / d) (s / d),
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- For `0 < d`, `cyclotomicExp r s d` is either `0` or `1`. -/
theorem cyclotomicExp_eq_zero_or_one (r s : ℕ) {d : ℕ} (hd : 0 < d) :
    cyclotomicExp r s d = 0 ∨ cyclotomicExp r s d = 1 := by
  rw [cyclotomicExp_eq_mod_add_mod_div r s hd]
  have hr : r % d < d := Nat.mod_lt r hd
  have hs : s % d < d := Nat.mod_lt s hd
  have hlt : (r % d + s % d) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  rcases Nat.eq_zero_or_pos ((r % d + s % d) / d) with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hlt) hpos)

/-- For `0 < d`, `cyclotomicExp r s d = 1` holds iff `(r % d) + (s % d) ≥ d`. -/
theorem cyclotomicExp_eq_one_iff (r s : ℕ) {d : ℕ} (hd : 0 < d) :
    cyclotomicExp r s d = 1 ↔ d ≤ r % d + s % d := by
  rw [cyclotomicExp_eq_mod_add_mod_div r s hd]
  have hr : r % d < d := Nat.mod_lt r hd
  have hs : s % d < d := Nat.mod_lt s hd
  constructor
  · intro h; by_contra! hlt; rw [Nat.div_eq_of_lt hlt] at h; omega
  · intro hle
    have h1 : 1 ≤ (r % d + s % d) / d := Nat.div_pos hle hd
    have h2 : (r % d + s % d) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    omega

/-- `cyclotomicExp r s d = 0` whenever `r + s < d`. -/
theorem cyclotomicExp_eq_zero_of_lt {r s d : ℕ} (h : r + s < d) : cyclotomicExp r s d = 0 := by
  simp [cyclotomicExp_def, Nat.div_eq_of_lt h]

/-- `(r + s) / d = r / d + s / d + cyclotomicExp r s d` for `0 < d`. -/
theorem add_div_eq_add_add_cyclotomicExp (r s : ℕ) {d : ℕ} (hd : 0 < d) :
    (r + s) / d = r / d + s / d + cyclotomicExp r s d := by
  have h := cyclotomicExp_eq_mod_add_mod_div r s hd
  rw [cyclotomicExp_def] at h ⊢
  have hle : r / d + s / d ≤ (r + s) / d := Nat.div_add_div_le_add_div
  omega

/-- The carry into the `p ^ j`-place when adding `r` and `s` in base `p`, starting with
`carryBase p r s 0 = 0`. -/
def carryBase (p r s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ((r / p ^ j) % p + (s / p ^ j) % p + carryBase p r s j) / p

/-- Definitional unfolding of `carryBase` at `0`. -/
@[simp, grind =] theorem carryBase_zero (p r s : ℕ) : carryBase p r s 0 = 0 := rfl

/-- Definitional recurrence for `carryBase` at `j + 1`. -/
@[simp, grind =] theorem carryBase_succ (p r s j : ℕ) :
    carryBase p r s (j + 1) = ((r / p ^ j) % p + (s / p ^ j) % p + carryBase p r s j) / p := rfl

private theorem mod_pow_succ_eq (p n j : ℕ) (hp : 0 < p) :
    n % p ^ (j + 1) = p ^ j * ((n / p ^ j) % p) + n % p ^ j := by
  have h1 := Nat.div_add_mod n (p ^ j)
  have h2 := Nat.div_add_mod (n / p ^ j) p
  have hpow : p ^ (j + 1) = p ^ j * p := pow_succ p j
  have hlt1 : (n / p ^ j) % p < p := Nat.mod_lt _ hp
  have hlt2 : n % p ^ j < p ^ j := Nat.mod_lt _ (pow_pos hp j)
  have hbound : p ^ j * ((n / p ^ j) % p) + n % p ^ j < p ^ (j + 1) := by
    have hmul : p ^ j * ((n / p ^ j) % p) + p ^ j ≤ p ^ j * p := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt1
    omega
  have hdiv : n = p ^ (j + 1) * (n / p ^ j / p) + (p ^ j * ((n / p ^ j) % p) + n % p ^ j) := by
    calc n = p ^ j * (n / p ^ j) + n % p ^ j := h1.symm
      _ = p ^ j * (p * (n / p ^ j / p) + (n / p ^ j) % p) + n % p ^ j := by rw [h2]
      _ = p ^ (j + 1) * (n / p ^ j / p) + (p ^ j * ((n / p ^ j) % p) + n % p ^ j) := by
          rw [hpow]; ring
  conv_lhs => rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]

/-- Closed form `carryBase p r s j = (r % p ^ j + s % p ^ j) / p ^ j` for `0 < p`. -/
theorem carryBase_eq_div {p : ℕ} (hp : 0 < p) (r s j : ℕ) :
    carryBase p r s j = (r % p ^ j + s % p ^ j) / p ^ j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [carryBase_succ, ih, mod_pow_succ_eq p r j hp, mod_pow_succ_eq p s j hp]
    set dr := (r / p ^ j) % p
    set ds := (s / p ^ j) % p
    set rem := r % p ^ j + s % p ^ j
    have hrem := Nat.div_add_mod rem (p ^ j)
    have hlt : rem % p ^ j < p ^ j := Nat.mod_lt rem (pow_pos hp j)
    have hsum : (p ^ j * dr + r % p ^ j) + (p ^ j * ds + s % p ^ j) =
        p ^ j * (dr + ds + rem / p ^ j) + rem % p ^ j := by
      have : r % p ^ j + s % p ^ j = rem := rfl
      nlinarith
    rw [hsum, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (pow_pos hp j),
      Nat.div_eq_of_lt hlt, add_zero]

/-- For `0 < p`, `carryBase p r s j` equals `cyclotomicExp r s (p ^ j)`. -/
theorem carryBase_eq_cyclotomicExp {p : ℕ} (hp : 0 < p) (r s j : ℕ) :
    carryBase p r s j = cyclotomicExp r s (p ^ j) := by
  rw [carryBase_eq_div hp, cyclotomicExp_eq_mod_add_mod_div r s (pow_pos hp j)]

/-- For `0 < p`, `carryBase p r s j` is either `0` or `1`. -/
theorem carryBase_eq_zero_or_one {p : ℕ} (hp : 0 < p) (r s j : ℕ) :
    carryBase p r s j = 0 ∨ carryBase p r s j = 1 := by
  rw [carryBase_eq_cyclotomicExp hp]
  exact cyclotomicExp_eq_zero_or_one r s (pow_pos hp j)

/-- For `0 < p`, a carry occurs into the `p ^ j`-place iff `p ^ j ≤ r % p ^ j + s % p ^ j`. -/
theorem carryBase_eq_one_iff {p : ℕ} (hp : 0 < p) (r s j : ℕ) :
    carryBase p r s j = 1 ↔ p ^ j ≤ r % p ^ j + s % p ^ j := by
  rw [carryBase_eq_cyclotomicExp hp]
  exact cyclotomicExp_eq_one_iff r s (pow_pos hp j)

/-- No carry occurs into the `p ^ j`-place when `r + s < p ^ j`. -/
theorem carryBase_eq_zero_of_lt {p : ℕ} (hp : 0 < p) {r s j : ℕ} (h : r + s < p ^ j) :
    carryBase p r s j = 0 := by
  rw [carryBase_eq_cyclotomicExp hp]
  exact cyclotomicExp_eq_zero_of_lt h

/-- Cyclotomic factorization of `QAnalogue.polyQInt R k` for `0 < k`. -/
theorem polyQInt_eq_prod_cyclotomic (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    QAnalogue.polyQInt R k = ∏ d ∈ k.divisors.erase 1, Polynomial.cyclotomic d R := by
  rw [QAnalogue.polyQInt_def, QAnalogue.qInt_def]
  exact (Polynomial.prod_cyclotomic_eq_geom_sum hk R).symm

/-- Cyclotomic factorization of `QAnalogue.polyQFactorial R n` over any commutative ring `R`. -/
theorem polyQFactorial_eq_prod_cyclotomic (R : Type*) [CommRing R] (n : ℕ) :
    QAnalogue.polyQFactorial R n = ∏ d ∈ Finset.Icc 2 n, (Polynomial.cyclotomic d R) ^ (n / d) := by
  rw [QAnalogue.polyQFactorial_def, QAnalogue.qFactorial_eq_prod_Icc]
  have hq : ∀ k ∈ Finset.Icc 1 n, QAnalogue.qInt (Polynomial.X : R[X]) k =
      ∏ d ∈ k.divisors.erase 1, Polynomial.cyclotomic d R := fun k hk ↦
    (Polynomial.prod_cyclotomic_eq_geom_sum (Finset.mem_Icc.mp hk).1 R).symm
  rw [Finset.prod_congr rfl hq]
  have hext : ∀ k ∈ Finset.Icc 1 n,
      (∏ d ∈ k.divisors.erase 1, Polynomial.cyclotomic d R) =
        ∏ d ∈ Finset.Icc 2 n, if d ∣ k then Polynomial.cyclotomic d R else 1 := fun k hk ↦ by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (Finset.ext fun d ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    constructor
    · rintro ⟨hd1, hd_dvd, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk1
      have hd_le : d ≤ n := (Nat.le_of_dvd hk1 hd_dvd).trans hk2
      exact ⟨⟨by omega, hd_le⟩, hd_dvd⟩
    · rintro ⟨⟨hd2, _⟩, hd_dvd⟩
      exact ⟨by omega, hd_dvd, by omega⟩
  rw [Finset.prod_congr rfl hext, Finset.prod_comm]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [← Finset.card_range (n / d)]
  refine Finset.card_bij (fun k _ ↦ k / d - 1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
    obtain ⟨⟨hk1, hkn⟩, ⟨q, rfl⟩⟩ := hk
    have hq1 : 1 ≤ q := by nlinarith
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hqd : q ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hkn)
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    obtain ⟨q₁, rfl⟩ := hk₁.2
    obtain ⟨q₂, rfl⟩ := hk₂.2
    have h1 : 1 ≤ q₁ := by nlinarith
    have h2 : 1 ≤ q₂ := by nlinarith
    rw [Nat.mul_div_cancel_left q₁ (by omega), Nat.mul_div_cancel_left q₂ (by omega)] at heq
    have hq : q₁ = q₂ := by omega
    rw [hq]
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨d * (r + 1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      have hr1 : r + 1 ≤ n / d := hr
      have hmul : (r + 1) * d ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hr1
      rw [mul_comm] at hmul
      exact ⟨⟨by nlinarith, hmul⟩, dvd_mul_right d _⟩
    · rw [Nat.mul_div_cancel_left _ (by omega)]; omega

/-- Extending the product range of `polyQFactorial_eq_prod_cyclotomic` to `M ≥ n`. -/
theorem polyQFactorial_eq_prod_cyclotomic_of_le (R : Type*) [CommRing R] {n M : ℕ} (hnM : n ≤ M) :
    QAnalogue.polyQFactorial R n = ∏ d ∈ Finset.Icc 2 M, (Polynomial.cyclotomic d R) ^ (n / d) := by
  rw [polyQFactorial_eq_prod_cyclotomic]
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hnM) fun d hd hnot ↦ ?_
  rw [Finset.mem_Icc] at hd hnot
  rw [Nat.div_eq_of_lt (by omega : n < d), pow_zero]

/-- **Cyclotomic factorization of Gaussian `q`-binomial polynomials**: over any commutative ring
`R`, `polyQBinom R (r + s) r = ∏ d ∈ Icc 2 (r + s), (cyclotomic d R) ^ cyclotomicExp r s d`. -/
theorem polyQBinom_eq_prod_cyclotomic (R : Type*) [CommRing R] (r s : ℕ) :
    QAnalogue.polyQBinom R (r + s) r =
      ∏ d ∈ Finset.Icc 2 (r + s), (Polynomial.cyclotomic d R) ^ cyclotomicExp r s d := by
  have hreg : IsRegular (QAnalogue.polyQFactorial R r * QAnalogue.polyQFactorial R s) :=
    (QAnalogue.isRegular_polyQFactorial R r).mul (QAnalogue.isRegular_polyQFactorial R s)
  refine hreg.right (by
    dsimp only
    have hmul : QAnalogue.polyQBinom R (r + s) r *
        (QAnalogue.polyQFactorial R r * QAnalogue.polyQFactorial R s) =
        QAnalogue.polyQFactorial R (r + s) := by
      rw [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def, QAnalogue.polyQFactorial_def,
        QAnalogue.polyQFactorial_def]
      simpa [Nat.add_sub_cancel_left] using
        QAnalogue.qBinom_mul_qFactorial (Polynomial.X : R[X]) (Nat.le_add_right r s)
    rw [hmul, polyQFactorial_eq_prod_cyclotomic R (r + s),
      polyQFactorial_eq_prod_cyclotomic_of_le R (Nat.le_add_right r s),
      polyQFactorial_eq_prod_cyclotomic_of_le R (Nat.le_add_left s r),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    rw [← pow_add, ← pow_add, add_comm (cyclotomicExp r s d),
      ← add_div_eq_add_add_cyclotomicExp r s hd_pos])

/-- The total number `∑ n ≥ 0, N_{a,b}(n)` of partitions of all sizes with pairing index `a` and
pairing width `b`. -/
def pairingCountTotal (a b : ℕ) : ℕ := ∑ n ∈ Finset.range (a * b + 1), pairingCountN a b n

/-- Definitional unfolding of `pairingCountTotal`. -/
theorem pairingCountTotal_def (a b : ℕ) :
    pairingCountTotal a b = ∑ n ∈ Finset.range (a * b + 1), pairingCountN a b n := rfl

/-- `pairingCountN a b n = 0` whenever `a * b < n`. -/
theorem pairingCountN_eq_zero_of_mul_lt {a b n : ℕ} (hn : a * b < n) :
    pairingCountN a b n = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pairingCountN_zero_left, ite_eq_right]; intro h; omega
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [pairingCountN_zero_right, ite_eq_right]; intro h; omega
  rw [card_filter_pairingIndex_pairingWidth, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hsum := p.parts_sum
  have hle : p.parts.sum ≤ p.parts.card * b := by
    have := Multiset.sum_le_card_nsmul p.parts b fun x hx ↦ by
      have := Nat.Partition.le_largestPart_of_mem hx
      omega
    simpa [smul_eq_mul] using this
  rw [hp.1] at hle
  omega

/-- `pairingCountTotal a b` equals the unrestricted `finsum` `∑ᶠ n : ℕ, pairingCountN a b n`. -/
theorem pairingCountTotal_eq_finsum (a b : ℕ) :
    pairingCountTotal a b = ∑ᶠ n : ℕ, pairingCountN a b n :=
  (Int.finsum_eq_sum_range fun _ hk ↦ pairingCountN_eq_zero_of_mul_lt (by omega)).symm

/-- Any truncation of `∑ n, pairingCountN a b n` at `M ≥ a * b` equals `pairingCountTotal a b`. -/
theorem pairingCountTotal_eq_sum_range {a b M : ℕ} (hM : a * b ≤ M) :
    ∑ n ∈ Finset.range (M + 1), pairingCountN a b n = pairingCountTotal a b := by
  rw [pairingCountTotal_def]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n hn hnot ↦ ?_).symm
  rw [Finset.mem_range] at hn hnot
  exact pairingCountN_eq_zero_of_mul_lt (by omega)

/-- For `1 ≤ a` and `1 ≤ b`, truncating the generating function of `N_{a,b}(n)` at `a * b + 1`
gives the polynomial `X ^ (a + b - 1) * polyQBinom R (a + b - 2) (a - 1)`. -/
theorem trunc_pairing_width_gaussian_gf (R : Type*) [CommRing R] {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    PowerSeries.trunc (a * b + 1) (PowerSeries.mk fun n ↦ (pairingCountN a b n : R)) =
      Polynomial.X ^ (a + b - 1) * QAnalogue.polyQBinom R (a + b - 2) (a - 1) := by
  have hgf := pairing_width_gaussian_gf (R := R) a b ha hb
  have hpoly : ((Polynomial.X ^ (a + b - 1) * QAnalogue.polyQBinom R (a + b - 2) (a - 1) : R[X]) :
      R⟦X⟧) = (PowerSeries.X : R⟦X⟧) ^ (a + b - 1) *
        QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b - 2) (a - 1) := by
    rw [QAnalogue.polyQBinom_def]
    have hq : ((QAnalogue.qBinom (Polynomial.X : R[X]) (a + b - 2) (a - 1) : R[X]) : R⟦X⟧) =
        QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b - 2) (a - 1) := by
      simpa [Polynomial.coeToPowerSeries.ringHom_apply] using
        QAnalogue.map_qBinom (Polynomial.coeToPowerSeries.ringHom (R := R)) (Polynomial.X : R[X])
          (a + b - 2) (a - 1)
    push_cast [hq]
    rfl
  ext n
  rw [PowerSeries.coeff_trunc]
  split_ifs with hn
  · rw [PowerSeries.coeff_mk, ← Polynomial.coeff_coe (R := R), hpoly, ← hgf, PowerSeries.coeff_mk]
  · have hzero : (pairingCountN a b n : R) = 0 := by
      rw [pairingCountN_eq_zero_of_mul_lt (by omega), Nat.cast_zero]
    rw [← PowerSeries.coeff_mk n (fun n ↦ (pairingCountN a b n : R)), hgf, ← hpoly,
      Polynomial.coeff_coe] at hzero
    exact hzero.symm

/-- **Total pairing count identity**: for `1 ≤ a` and `1 ≤ b`,
`∑ n ≥ 0, N_{a,b}(n) = (a + b - 2).choose (a - 1)`. -/
theorem pairingCountTotal_eq_choose {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    pairingCountTotal a b = (a + b - 2).choose (a - 1) := by
  have htrunc := congrArg (Polynomial.eval (1 : ℤ)) (trunc_pairing_width_gaussian_gf ℤ ha hb)
  have heval : (PowerSeries.trunc (a * b + 1)
      (PowerSeries.mk fun n ↦ (pairingCountN a b n : ℤ))).eval 1 = (pairingCountTotal a b : ℤ) := by
    change (PowerSeries.trunc (a * b + 1)
      (PowerSeries.mk fun n ↦ (pairingCountN a b n : ℤ))).eval₂ (RingHom.id ℤ) 1 = _
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    simp [pairingCountTotal_def]
  rw [heval, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
    QAnalogue.polyQBinom_eval_one] at htrunc
  exact_mod_cast htrunc

/-- `finsum` form of `pairingCountTotal_eq_choose`. -/
theorem finsum_pairingCountN_eq_choose {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∑ᶠ n : ℕ, pairingCountN a b n) = (a + b - 2).choose (a - 1) := by
  rw [← pairingCountTotal_eq_finsum, pairingCountTotal_eq_choose ha hb]

private theorem prime_not_dvd_prod_of_forall {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {g : ℕ → ℕ}
    (hg : ∀ d ∈ s, ¬ p ∣ g d) : ¬ p ∣ ∏ d ∈ s, g d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hg a (Finset.mem_insert_self a s) h1
    · exact ih (fun d hd ↦ hg d (Finset.mem_insert_of_mem hd)) h2

private theorem multiplicity_choose_add_eq_sum_cyclotomicExp {p : ℕ} (hp : p.Prime) (r s : ℕ) :
    multiplicity p ((r + s).choose r) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (r + s)), cyclotomicExp r s (p ^ j) := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hq := congrArg (Polynomial.eval (1 : ℤ)) (polyQBinom_eq_prod_cyclotomic ℤ r s)
  rw [QAnalogue.polyQBinom_eval_one, Polynomial.eval_prod] at hq
  simp_rw [Polynomial.eval_pow] at hq
  let F : ℕ → ℕ := fun d ↦
    if IsPrimePow d ∧ d.minFac = p then p ^ cyclotomicExp r s d else 1
  let G : ℕ → ℕ := fun d ↦
    if IsPrimePow d ∧ d.minFac ≠ p then d.minFac ^ cyclotomicExp r s d else 1
  have heval_pos : ∀ d ∈ Finset.Icc 2 (r + s),
      (Polynomial.eval 1 (Polynomial.cyclotomic d ℤ)) ^ cyclotomicExp r s d =
        ((F d * G d : ℕ) : ℤ) := fun d hd ↦ by
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    by_cases hpp : IsPrimePow d
    · obtain ⟨q, k, hq_prime, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hqFact : Fact q.Prime := ⟨hq_prime⟩
      have hmin : (q ^ (j + 1)).minFac = q := hq_prime.pow_minFac hk.ne'
      rw [Polynomial.eval_one_cyclotomic_prime_pow]
      by_cases hqp : q = p
      · subst hqp; simp [F, G, hpp, hmin]
      · simp [F, G, hpp, hmin, hqp]
    · have hnot : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ d := fun {q} hq k hqk ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [pow_zero] at hqk; omega
        · exact hpp (hqk ▸ hq.isPrimePow.pow hk.ne')
      rw [Polynomial.eval_one_cyclotomic_not_prime_pow hnot, one_pow]
      simp [F, G, hpp]
  have hnat_FG : (r + s).choose r =
      (∏ d ∈ Finset.Icc 2 (r + s), F d) * (∏ d ∈ Finset.Icc 2 (r + s), G d) := by
    exact_mod_cast (by
      rw [hq, Finset.prod_congr rfl heval_pos, Nat.cast_prod, Nat.cast_prod,
        ← Finset.prod_mul_distrib]
      push_cast; rfl : ((r + s).choose r : ℤ) =
        ((∏ d ∈ Finset.Icc 2 (r + s), F d : ℕ) : ℤ) *
          ((∏ d ∈ Finset.Icc 2 (r + s), G d : ℕ) : ℤ))
  have hnotdvd_G : ¬ p ∣ ∏ d ∈ Finset.Icc 2 (r + s), G d := by
    refine prime_not_dvd_prod_of_forall hp fun d hd hdvd ↦ ?_
    dsimp only [G] at hdvd
    split_ifs at hdvd with h
    · have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      have hmin_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
      exact h.2 ((Nat.prime_dvd_prime_iff_eq hp hmin_prime).mp (hp.dvd_of_dvd_pow hdvd)).symm
    · exact hp.ne_one (Nat.dvd_one.mp hdvd)
  have hprod_F : ∏ d ∈ Finset.Icc 2 (r + s), F d =
      p ^ ∑ j ∈ Finset.Icc 1 (Nat.log p (r + s)), cyclotomicExp r s (p ^ j) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 (r + s))
      (fun d ↦ IsPrimePow d ∧ d.minFac = p)]
    have hother : ∏ d ∈ (Finset.Icc 2 (r + s)).filter
        (fun d ↦ ¬ (IsPrimePow d ∧ d.minFac = p)), F d = 1 :=
      Finset.prod_eq_one fun d hd ↦ by
        simp [F, (Finset.mem_filter.mp hd).2]
    rw [hother, mul_one, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_bij (fun d _ ↦ multiplicity p d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_icc, hpp, hmin⟩ := Finset.mem_filter.mp hd
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hqeq : q = p := by rw [← hmin, hq.pow_minFac hk.ne']
      subst hqeq
      rw [Nat.multiplicity_prime_pow]
      exact Finset.mem_Icc.mpr ⟨hk, (Nat.le_log_iff_pow_le hp.one_lt (by
        have := (Finset.mem_Icc.mp hd_icc).1; have := (Finset.mem_Icc.mp hd_icc).2; omega)).mpr
        (Finset.mem_Icc.mp hd_icc).2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      obtain ⟨_, hpp₁, hmin₁⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨_, hpp₂, hmin₂⟩ := Finset.mem_filter.mp hd₂
      obtain ⟨q₁, k₁, hq₁, hk₁, rfl⟩ := (isPrimePow_nat_iff d₁).mp hpp₁
      obtain ⟨q₂, k₂, hq₂, hk₂, rfl⟩ := (isPrimePow_nat_iff d₂).mp hpp₂
      have hq1 : q₁ = p := by rw [← hmin₁, hq₁.pow_minFac hk₁.ne']
      have hq2 : q₂ = p := by rw [← hmin₂, hq₂.pow_minFac hk₂.ne']
      subst hq1 hq2
      rw [Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow] at heq
      rw [heq]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hrs_pos : 0 < r + s := by
        by_contra! h0; have h0' : r + s = 0 := by omega
        rw [h0', Nat.log_zero_right] at hj; omega
      have hpj_le : p ^ j ≤ r + s := (Nat.le_log_iff_pow_le hp.one_lt hrs_pos.ne').mp hj.2
      have hpj_2 : 2 ≤ p ^ j := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
      refine ⟨p ^ j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpj_2, hpj_le⟩,
        hp.isPrimePow.pow (by omega), hp.pow_minFac (by omega)⟩, Nat.multiplicity_prime_pow j⟩
    · intro d hd
      obtain ⟨_, hpp, hmin⟩ := Finset.mem_filter.mp hd
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hqeq : q = p := by rw [← hmin, hq.pow_minFac hk.ne']
      subst hqeq
      rw [Nat.multiplicity_prime_pow]
      simp [F, hp.isPrimePow.pow hk.ne', hp.pow_minFac hk.ne']
  rw [hnat_FG, hprod_F, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero)
    (fun h0 ↦ hnotdvd_G (by rw [h0]; exact dvd_zero p)), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hnotdvd_G, add_zero]

/-- **Pairing form of Kummer's theorem (carry-sum form)**: for any prime `p` and `a, b ≥ 1`,
`multiplicity p (pairingCountTotal a b)` equals the number of base-`p` carries when adding `a - 1`
and `b - 1`. -/
theorem multiplicity_pairingCountTotal_eq_sum_carries {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    multiplicity p (pairingCountTotal a b) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (a + b - 2)), carryBase p (a - 1) (b - 1) j := by
  rw [pairingCountTotal_eq_choose ha hb, show a + b - 2 = (a - 1) + (b - 1) by omega,
    multiplicity_choose_add_eq_sum_cyclotomicExp hp]
  refine Finset.sum_congr rfl fun j _ ↦ (carryBase_eq_cyclotomicExp hp.pos (a - 1) (b - 1) j).symm

/-- **Pairing form of Kummer's theorem (modular carry-count form)**: for any prime `p`, `a, b ≥ 1`,
and `K > Nat.log p (a + b - 2)`, `multiplicity p (pairingCountTotal a b)` equals
`#{j ∈ Finset.Ico 1 K | p ^ j ≤ (a - 1) % p ^ j + (b - 1) % p ^ j}`. -/
theorem multiplicity_pairingCountTotal_eq_card_carries {p a b K : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hK : Nat.log p (a + b - 2) < K) :
    multiplicity p (pairingCountTotal a b) =
      #{j ∈ Finset.Ico 1 K | p ^ j ≤ (a - 1) % p ^ j + (b - 1) % p ^ j} := by
  rw [multiplicity_pairingCountTotal_eq_sum_carries hp ha hb, Finset.card_filter]
  have hsub : Finset.Icc 1 (Nat.log p (a + b - 2)) ⊆ Finset.Ico 1 K :=
    Finset.Icc_subset_Ico_right hK
  rw [← Finset.sum_subset hsub fun j hj hnot ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases carryBase_eq_zero_or_one hp.pos (a - 1) (b - 1) j with h0 | h1
    · have hnot' : ¬ p ^ j ≤ (a - 1) % p ^ j + (b - 1) % p ^ j := by
        rw [← carryBase_eq_one_iff hp.pos]; omega
      rw [h0, ite_eq_right hnot']
    · have hle : p ^ j ≤ (a - 1) % p ^ j + (b - 1) % p ^ j :=
        (carryBase_eq_one_iff hp.pos _ _ _).mp h1
      rw [h1, ite_eq_left hle]
  · rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc] at hnot
    have hgt : Nat.log p (a + b - 2) < j := by omega
    have hlt : a + b - 2 < p ^ j := Nat.lt_pow_of_log_lt hp.one_lt hgt
    have hnot_le : ¬ p ^ j ≤ (a - 1) % p ^ j + (b - 1) % p ^ j := by
      have := Nat.mod_le (a - 1) (p ^ j)
      have := Nat.mod_le (b - 1) (p ^ j)
      omega
    exact ite_eq_right hnot_le

/-- `finsum` form of `multiplicity_pairingCountTotal_eq_sum_carries`. -/
theorem multiplicity_finsum_pairingCountN_eq_sum_carries {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    multiplicity p (∑ᶠ n : ℕ, pairingCountN a b n) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (a + b - 2)), carryBase p (a - 1) (b - 1) j := by
  rw [← pairingCountTotal_eq_finsum, multiplicity_pairingCountTotal_eq_sum_carries hp ha hb]

/-- `padicValInt` form of `multiplicity_pairingCountTotal_eq_sum_carries`. -/
theorem padicValInt_pairingCountTotal_eq_sum_carries {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    padicValInt p (pairingCountTotal a b : ℤ) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (a + b - 2)), carryBase p (a - 1) (b - 1) j := by
  rw [padicValInt.of_nat, multiplicity_pairingCountTotal_eq_sum_carries hp ha hb]

/-! ### Jacobi's Cube Identity at `q^2` and Unpaired-Part Generating Function -/

private lemma two_mul_tri_div_two (m : ℕ) : 2 * (m * (m + 1) / 2) = m ^ 2 + m := by
  have h := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  linarith [show m * (m + 1) = m ^ 2 + m by ring]

/-- **Jacobi's cube identity at `q^2`**: over any commutative ring `R`,
`((q^2; q^2)_∞)^3 = ∑_{m=0}^∞ (-1)^m (2m + 1) q^{m^2 + m}`. -/
theorem expand_two_pentagonalSeries_cube (R : Type*) [CommRing R] :
    (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) ^ 3 =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries R) := by
  rw [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- Coefficient of `expand 2 (jacobiCubeSeries R)` at `m ^ 2 + m`. -/
@[simp, grind =] theorem coeff_expand_two_jacobiCubeSeries (R : Type*) [CommRing R] (m : ℕ) :
    (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries R)).coeff (m ^ 2 + m) =
      (-1 : R) ^ m * (2 * m + 1 : R) := by
  rw [← two_mul_tri_div_two m, PowerSeries.coeff_expand_mul, PowerSeries.coeff_jacobiCubeSeries_tri]

/-- Vanishing of coefficients of `expand 2 (jacobiCubeSeries R)` away from `{m^2 + m}`. -/
theorem coeff_expand_two_jacobiCubeSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : ∀ m : ℕ, m ^ 2 + m ≠ n) :
    (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries R)).coeff n = 0 := by
  rw [PowerSeries.coeff_expand]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by decide)]
    refine PowerSeries.coeff_jacobiCubeSeries_eq_zero R fun m hm ↦ hn m ?_
    rw [← two_mul_tri_div_two m, hm]
  · rfl

/-- The bivariate generating function `F(z, q) = ∑_λ z^{δ(λ)} q^{|λ|}` in `(R[T; T⁻¹])⟦X⟧`,
where `LaurentPolynomial.T 1` plays the role of `z` and `PowerSeries.X` plays the role of `q`. -/
noncomputable def unpairedMod4GF (R : Type*) [CommRing R] : (LaurentPolynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : Nat.Partition n, LaurentPolynomial.T (unpairedMod4Diff p)

/-- Definitional unfolding of `unpairedMod4GF`. -/
theorem unpairedMod4GF_def (R : Type*) [CommRing R] :
    unpairedMod4GF R =
      PowerSeries.mk fun n ↦ ∑ p : Nat.Partition n, LaurentPolynomial.T (unpairedMod4Diff p) :=
  rfl

/-- Coefficient extraction for `unpairedMod4GF`. -/
@[simp, grind =] theorem coeff_unpairedMod4GF (R : Type*) [CommRing R] (n : ℕ) :
    (unpairedMod4GF R).coeff n =
      ∑ p : Nat.Partition n, LaurentPolynomial.T (unpairedMod4Diff p) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `unpairedMod4GF R` is `1`. -/
@[simp] theorem constantCoeff_unpairedMod4GF (R : Type*) [CommRing R] :
    (unpairedMod4GF R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_unpairedMod4GF, Fintype.sum_unique]
  simp

/-- Ring homomorphisms `φ : R →+* S` commute with `unpairedMod4GF`. -/
@[simp] theorem map_unpairedMod4GF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ φ) (unpairedMod4GF R) = unpairedMod4GF S := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, coeff_unpairedMod4GF, coeff_unpairedMod4GF, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]; rfl

/-- Extracting the `T^j`-coefficient of `[q^n] unpairedMod4GF R` counts partitions of `n` with
`unpairedMod4Diff p = j`. -/
theorem coeff_coeff_unpairedMod4GF (R : Type*) [CommRing R] (n : ℕ) (j : ℤ) :
    ((unpairedMod4GF R).coeff n).coeff j =
      (#{p : Nat.Partition n | unpairedMod4Diff p = j} : R) := by
  classical
  rw [coeff_unpairedMod4GF, AddMonoidAlgebra.coeff_sum]
  change Finsupp.applyAddHom j
      (∑ p : Nat.Partition n, (LaurentPolynomial.T (unpairedMod4Diff p)).coeff) =
    (#{p : Nat.Partition n | unpairedMod4Diff p = j} : R)
  rw [map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (LaurentPolynomial.T (unpairedMod4Diff p)).coeff j = _
  rw [LaurentPolynomial.T_apply]
  split_ifs with h <;> simp

/-! ### Product and Jacobi Triple Product Formulas for `F(z, q)` -/

private noncomputable def mod4Char (R : Type*) [CommRing R] (i c : ℕ) : LaurentPolynomial R :=
  if Odd c then
    if i % 4 = 1 then LaurentPolynomial.T 1
    else if i % 4 = 3 then LaurentPolynomial.T (-1)
    else 1
  else 1

private theorem prod_mod4Char_eq_T {R : Type*} [CommRing R] {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (mod4Char R) = LaurentPolynomial.T (unpairedMod4Diff p) := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]
  have hterm : ∀ i ∈ p.parts.toFinset,
      mod4Char R i (p.parts.count i) =
        LaurentPolynomial.T (if Odd (p.parts.count i) then
          if i % 4 = 1 then (1 : ℤ) else if i % 4 = 3 then -1 else 0 else 0) := fun i _ ↦ by
    dsimp only [mod4Char]
    split_ifs <;> rfl
  rw [Finset.prod_congr rfl hterm]
  have hprod_T : ∀ (s : Finset ℕ) (g : ℕ → ℤ),
      ∏ i ∈ s, (LaurentPolynomial.T (g i) : LaurentPolynomial R) =
        LaurentPolynomial.T (∑ i ∈ s, g i) := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, LaurentPolynomial.T_add]
  rw [hprod_T, unpairedMod4Diff_eq_sum]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ Odd (p.parts.count i))]
  · refine Finset.sum_congr (Finset.ext fun a ↦ ?_) fun a ha ↦ ?_
    · simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_unpairedFinset_iff,
        and_iff_right_iff_imp]
      intro ha
      by_contra hnot
      rw [Multiset.count_eq_zero.mpr hnot] at ha
      exact Nat.not_odd_zero ha
    · rw [ite_eq_left (Finset.mem_filter.mp ha).2]
  · intro i _ hne
    by_contra hnot
    exact hne (ite_eq_right hnot)

private theorem genFun_mod4Char_eq (R : Type*) [CommRing R] :
    Nat.Partition.genFun (mod4Char R) = unpairedMod4GF R := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [Nat.Partition.coeff_genFun, coeff_unpairedMod4GF]
  exact Finset.sum_congr rfl fun p _ ↦ prod_mod4Char_eq_T p

private theorem one_sub_X_pow_two_mul_factor (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] (i : ℕ) :
    (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * (i + 1))) *
        (1 + ∑' j : ℕ, mod4Char R (i + 1) (j + 1) •
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ ((i + 1) * (j + 1))) =
      1 + (PowerSeries.C (if (i + 1) % 4 = 1 then (LaurentPolynomial.T 1 : LaurentPolynomial R)
            else if (i + 1) % 4 = 3 then LaurentPolynomial.T (-1) else 1)) *
          PowerSeries.X ^ (i + 1) := by
  let F : (LaurentPolynomial R)⟦X⟧ :=
    1 + ∑' j : ℕ, mod4Char R (i + 1) (j + 1) •
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ ((i + 1) * (j + 1))
  have hsum : Summable fun j : ℕ ↦ mod4Char R (i + 1) (j + 1) •
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ ((i + 1) * (j + 1)) :=
    Nat.Partition.summable_genFun_term (mod4Char R) i
  have hcoeffF : ∀ d : ℕ, F.coeff d =
      if d = 0 then 1
      else if (i + 1) ∣ d then mod4Char R (i + 1) (d / (i + 1)) else 0 := fun d ↦ by
    dsimp only [F]
    rw [map_add, PowerSeries.coeff_one,
      hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff _ d)]
    have hterm : ∀ j : ℕ, (mod4Char R (i + 1) (j + 1) •
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ ((i + 1) * (j + 1))).coeff d =
        if (i + 1) * (j + 1) = d then mod4Char R (i + 1) (j + 1) else 0 := fun j ↦ by
      rw [PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul_X_pow]
      by_cases hj : d = (i + 1) * (j + 1) <;> simp [hj, eq_comm]
    simp_rw [hterm]
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : ∀ j : ℕ, ¬ (i + 1) * (j + 1) = 0 := fun j ↦ by positivity
      simp [h0]
    · simp only [hd0, ↓reduceIte, zero_add]
      by_cases hdvd : (i + 1) ∣ d
      · obtain ⟨r, rfl⟩ := hdvd
        have hr0 : 0 < r := Nat.pos_of_ne_zero fun hr ↦ hd0 (by simp [hr])
        obtain ⟨j₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
        rw [tsum_eq_single j₀ fun j hj ↦ ?_]
        · simp only [Nat.succ_eq_add_one, dvd_mul_right, ↓reduceIte,
            Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
        · have hne : (i + 1) * (j + 1) ≠ (i + 1) * (j₀ + 1) :=
            fun heq ↦ hj (by have := Nat.mul_left_cancel (Nat.succ_pos i) heq; omega)
          exact ite_eq_right hne
      · have hnone : ∀ j : ℕ, ¬ (i + 1) * (j + 1) = d := fun j hj ↦ hdvd ⟨j + 1, hj.symm⟩
        simp [hnone, hdvd]
  refine PowerSeries.ext fun d ↦ ?_
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  conv_rhs => rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  by_cases hle : 2 * (i + 1) ≤ d
  · rw [ite_eq_left hle, hcoeffF d, hcoeffF (d - 2 * (i + 1))]
    have hd0 : d ≠ 0 := by omega
    have hdi : d ≠ i + 1 := by omega
    rw [ite_eq_right hd0, ite_eq_right hdi, ite_eq_right hd0, add_zero]
    by_cases hsub0 : d - 2 * (i + 1) = 0
    · have hd2 : d = 2 * (i + 1) := by omega
      subst hd2
      rw [Nat.sub_self, ite_eq_left rfl, ite_eq_left ⟨2, by ring⟩,
        Nat.mul_div_cancel 2 (Nat.succ_pos i)]
      simp [mod4Char, show ¬ Odd 2 by decide]
    · rw [ite_eq_right hsub0]
      by_cases hdvd : (i + 1) ∣ d
      · have hdvd2 : (i + 1) ∣ d - 2 * (i + 1) := Nat.dvd_sub hdvd ⟨2, by ring⟩
        rw [ite_eq_left hdvd, ite_eq_left hdvd2]
        obtain ⟨r, rfl⟩ := hdvd
        have hr3 : 3 ≤ r := by
          by_contra! hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega
        have hsub_eq : (i + 1) * r - 2 * (i + 1) = (i + 1) * (r - 2) := by
          rw [mul_comm 2 (i + 1), ← Nat.mul_sub_left_distrib]
        rw [Nat.mul_div_cancel_left _ (Nat.succ_pos i), hsub_eq,
          Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
        have hpar : Odd r ↔ Odd (r - 2) := by
          rw [show r = (r - 2) + 2 by omega, Nat.odd_add]; simp
        dsimp only [mod4Char]
        simp only [hpar, sub_self]
      · have hndvd2 : ¬ (i + 1) ∣ d - 2 * (i + 1) := fun h ↦
          hdvd ((Nat.dvd_sub_iff_left hle ⟨2, by ring⟩).mp h)
        rw [ite_eq_right hdvd, ite_eq_right hndvd2, sub_self]
  · rw [ite_eq_right hle, sub_zero, hcoeffF d]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [ite_eq_right hd0]
      by_cases hdi : d = i + 1
      · subst hdi
        simp [mod4Char]
      · have hndvd : ¬ (i + 1) ∣ d := fun ⟨r, hr⟩ ↦ by
          rcases r with _ | _ | r
          · omega
          · omega
          · nlinarith
        simp [hd0, hdi, hndvd]

private theorem mod4_factor_eq_of_even (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)]
    {i : ℕ} (hi : Even (i + 1)) :
    (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1)) *
        (1 + ∑' j : ℕ, mod4Char R (i + 1) (j + 1) •
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
  have h1 := one_sub_X_pow_two_mul_factor R i
  obtain ⟨k, hk⟩ := hi
  have hmod1 : (i + 1) % 4 ≠ 1 := by omega
  have hmod3 : (i + 1) % 4 ≠ 3 := by omega
  rw [ite_eq_right hmod1, ite_eq_right hmod3, map_one, one_mul] at h1
  have hsq : (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * (i + 1))) =
      (1 + PowerSeries.X ^ (i + 1)) * (1 - PowerSeries.X ^ (i + 1)) := by
    rw [two_mul, pow_add]; ring
  rw [hsq, mul_assoc] at h1
  have hu : IsUnit (1 + (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  exact hu.mul_left_cancel (h1.trans (mul_one _).symm)

private theorem jacobiTerm_T_X_eq (R : Type*) [CommRing R] (r : ℤ) :
    QAnalogue.jacobiTerm
        (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) * PowerSeries.X)
        (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * PowerSeries.X ^ 3) r =
      PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
        PowerSeries.X ^ (2 * r ^ 2 - r).toNat := by
  have hC_pow : ∀ (a : ℤ) (k : ℕ),
      (PowerSeries.C (LaurentPolynomial.T a : LaurentPolynomial R)) ^ k =
        PowerSeries.C (LaurentPolynomial.T ((k : ℤ) * a)) := fun a k ↦ by
    rw [← map_pow, LaurentPolynomial.T_pow]
  have h_tri : ∀ n : ℕ, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n ↦
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have h_tri_pred : ∀ n : ℕ, 2 * (n * (n - 1) / 2) = n * (n - 1) := fun n ↦ by
    rcases n with _ | m
    · rfl
    · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact h_tri m
  have hT_sub : ∀ a b : ℤ, (LaurentPolynomial.T (a - b) : LaurentPolynomial R) =
      LaurentPolynomial.T a * LaurentPolynomial.T (-b) := fun a b ↦ by
    rw [sub_eq_add_neg, LaurentPolynomial.T_add]
  cases r with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, mul_pow, mul_pow, hC_pow, hC_pow,
      ← pow_mul]
    rw [show PowerSeries.C (LaurentPolynomial.T ((n * (n + 1) / 2 : ℕ) * 1 : ℤ)) *
          PowerSeries.X ^ (n * (n + 1) / 2) *
          (PowerSeries.C (LaurentPolynomial.T ((n * (n - 1) / 2 : ℕ) * (-1) : ℤ)) *
            PowerSeries.X ^ (3 * (n * (n - 1) / 2))) =
        PowerSeries.C (LaurentPolynomial.T (((n * (n + 1) / 2 : ℕ) : ℤ) -
          ((n * (n - 1) / 2 : ℕ) : ℤ))) *
          PowerSeries.X ^ (n * (n + 1) / 2 + 3 * (n * (n - 1) / 2)) by
      rw [hT_sub, map_mul]; simp only [mul_one, mul_neg]; ring]
    have hT : ((n * (n + 1) / 2 : ℕ) : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
      refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
      have h1 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast h_tri n
      have h2 : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        rcases n with _ | m
        · simp
        · have h2a : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          have h2b : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
            simpa [h2a] using h_tri_pred (m + 1)
          rw [h2a]
          have h2z : (2 : ℤ) * (((m + 1) * m / 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
            exact_mod_cast h2b
          rw [h2z]; push_cast; ring
      rw [mul_sub, h1, h2]; ring
    have hX : n * (n + 1) / 2 + 3 * (n * (n - 1) / 2) = (2 * (n : ℤ) ^ 2 - (n : ℤ)).toNat := by
      rcases n with _ | m
      · simp
      · have hsq : m + 1 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        have hnat : 2 * (((m + 1 : ℕ) : ℤ) ^ 2) - ((m + 1 : ℕ) : ℤ) =
            ((2 * (m + 1) ^ 2 - (m + 1) : ℕ) : ℤ) := by
          zify [hsq]
        rw [hnat, Int.toNat_natCast]
        refine Nat.eq_of_mul_eq_mul_left two_pos ?_
        have h1' := h_tri (m + 1)
        have h2' := h_tri_pred (m + 1)
        rw [Nat.add_sub_cancel] at h2' ⊢
        zify [hsq] at h1' h2' ⊢
        linarith
    rw [hT, hX]
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, mul_pow, mul_pow, hC_pow, hC_pow, ← pow_mul]
    rw [show PowerSeries.C (LaurentPolynomial.T ((n * (n + 1) / 2 : ℕ) * 1 : ℤ)) *
          PowerSeries.X ^ (n * (n + 1) / 2) *
          (PowerSeries.C (LaurentPolynomial.T (((n + 1) * (n + 2) / 2 : ℕ) * (-1) : ℤ)) *
            PowerSeries.X ^ (3 * ((n + 1) * (n + 2) / 2))) =
        PowerSeries.C (LaurentPolynomial.T (((n * (n + 1) / 2 : ℕ) : ℤ) -
          (((n + 1) * (n + 2) / 2 : ℕ) : ℤ))) *
          PowerSeries.X ^ (n * (n + 1) / 2 + 3 * ((n + 1) * (n + 2) / 2)) by
      rw [hT_sub, map_mul]; simp only [mul_one, mul_neg]; ring]
    have hT : ((n * (n + 1) / 2 : ℕ) : ℤ) - (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
        Int.negSucc n := by
      refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
      have h1 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast h_tri n
      have h2 : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
        exact_mod_cast h_tri (n + 1)
      rw [mul_sub, h1, h2, Int.negSucc_eq]; ring
    have hX : n * (n + 1) / 2 + 3 * ((n + 1) * (n + 2) / 2) =
        (2 * (Int.negSucc n) ^ 2 - Int.negSucc n).toNat := by
      have hnat : 2 * (Int.negSucc n) ^ 2 - Int.negSucc n =
          ((2 * (n + 1) ^ 2 + (n + 1) : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hnat, Int.toNat_natCast]
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      have h1 := h_tri n
      have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := h_tri (n + 1)
      nlinarith
    rw [hT, hX]

/-- **Infinite product formula for `F(z, q)`**: over any commutative ring `R` with Hausdorff
topology on `LaurentPolynomial R`,
`F(z, q) * (q^2; q^2)_∞ * (q^2; q^4)_∞ = (-z q; q^4)_∞ * (-z^{-1} q^3; q^4)_∞`. -/
theorem unpairedMod4GF_mul_tprod_denoms (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    unpairedMod4GF R *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.pentagonalSeries (LaurentPolynomial R)) *
        (∏' j : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (4 * j + 2))) =
      (∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
          PowerSeries.X ^ (4 * j + 1))) *
        (∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
          PowerSeries.X ^ (4 * j + 3))) := by
  let M : ℕ → (LaurentPolynomial R)⟦X⟧ := fun i ↦
    if Odd (i + 1) then 1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * (i + 1))
    else 1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1)
  let F : ℕ → (LaurentPolynomial R)⟦X⟧ := fun i ↦
    1 + ∑' j : ℕ, mod4Char R (i + 1) (j + 1) •
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ ((i + 1) * (j + 1))
  have hM_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (d + 1) ∣ M i - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      dsimp only [M]; split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow PowerSeries.X (by omega))
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow PowerSeries.X (by omega))⟩
  have hF_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (d + 1) ∣ F i - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      dsimp only [F]; rw [add_sub_cancel_left, PowerSeries.X_pow_dvd_iff]
      intro k hk
      have hsum := Nat.Partition.summable_genFun_term (mod4Char R) i
      rw [hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff _ k)]
      have h0 : ∀ j : ℕ, (mod4Char R (i + 1) (j + 1) •
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ ((i + 1) * (j + 1))).coeff k = 0 := by
        intro j
        rw [PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
        have : 1 ≤ j + 1 := Nat.succ_pos j
        nlinarith
      simp_rw [h0, _root_.tsum_zero]⟩
  have hprod_mul := PowerSeries.tprod_mul_tprod hM_dvd hF_dvd
  have hF_eval : ∏' i : ℕ, F i = unpairedMod4GF R := by
    rw [← genFun_mod4Char_eq R, Nat.Partition.genFun_eq_tprod]
  have hM_split : ∏' i : ℕ, M i =
      (∏' j : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (4 * j + 2))) *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.pentagonalSeries (LaurentPolynomial R)) := by
    have hs := PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2) hM_dvd
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hs
    rw [hs, PowerSeries.expand_pentagonalSeries_eq_tprod]
    congr 1
    · congr 1; funext j
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      dsimp only [M]; rw [ite_eq_left hodd, show 2 * (2 * j + 1) = 4 * j + 2 by ring]
    · congr 1; funext j
      have hev : ¬ Odd (2 * j + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨j + 1, by ring⟩
      dsimp only [M]; rw [ite_eq_right hev, show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
  have hMF_term : ∀ i : ℕ, M i * F i =
      if Odd (i + 1) then
        1 + (PowerSeries.C (if (i + 1) % 4 = 1 then LaurentPolynomial.T 1
          else if (i + 1) % 4 = 3 then LaurentPolynomial.T (-1) else 1 :
            LaurentPolynomial R)) * PowerSeries.X ^ (i + 1)
      else 1 := fun i ↦ by
    dsimp only [M, F]; by_cases hodd : Odd (i + 1)
    · simp only [hodd, ↓reduceIte]; exact one_sub_X_pow_two_mul_factor R i
    · simp only [hodd, ↓reduceIte]; exact mod4_factor_eq_of_even R (Nat.not_odd_iff_even.mp hodd)
  have hMF_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (d + 1) ∣ M i * F i - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      rw [hMF_term]; by_cases hodd : Odd (i + 1)
      · simp only [hodd, ↓reduceIte, add_sub_cancel_left]
        exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _
      · simp only [hodd, ↓reduceIte, sub_self]; exact dvd_zero _⟩
  have hMF_split := PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2) hMF_dvd
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hMF_split
  have hMF_odd : ∏' k : ℕ, M (2 * k + 1) * F (2 * k + 1) = 1 := by
    have h1 : ∀ k : ℕ, M (2 * k + 1) * F (2 * k + 1) = 1 := fun k ↦ by
      rw [hMF_term, ite_eq_right (Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩)]
    simp_rw [h1, tprod_one]
  rw [hMF_odd, mul_one] at hMF_split
  let G : ℕ → (LaurentPolynomial R)⟦X⟧ := fun k ↦ M (2 * k) * F (2 * k)
  have hG_dvd : ∀ d, ∃ B, ∀ k, B ≤ k →
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (d + 1) ∣ G k - 1 := fun d ↦ by
    obtain ⟨B, hB⟩ := hMF_dvd d
    exact ⟨B, fun k hk ↦ hB (2 * k) (by omega)⟩
  have hG_split := PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2) hG_dvd
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hG_split
  rw [hF_eval] at hprod_mul
  rw [show unpairedMod4GF R *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (LaurentPolynomial R)) *
      (∏' j : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (4 * j + 2))) =
    ((∏' j : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (4 * j + 2))) *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (LaurentPolynomial R))) *
      unpairedMod4GF R by ring]
  rw [← hM_split, hprod_mul, hMF_split]
  change ∏' k : ℕ, G k = _
  rw [hG_split]; congr 1
  · congr 1; funext j
    dsimp only [G]; rw [hMF_term, ite_eq_left ⟨2 * j, by ring⟩]
    rw [add_zero, show 2 * (2 * j) + 1 = 4 * j + 1 by ring,
      ite_eq_left (by omega : (4 * j + 1) % 4 = 1)]
  · congr 1; funext j
    dsimp only [G]; rw [hMF_term, ite_eq_left ⟨2 * j + 1, by ring⟩]
    rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring,
      ite_eq_right (by omega : (4 * j + 3) % 4 ≠ 1),
      ite_eq_left (by omega : (4 * j + 3) % 4 = 3)]

/-- **Jacobi triple product evaluation of `F(z, q)`**: over any commutative ring `R` with
Hausdorff topology on `LaurentPolynomial R`,
`F(z, q) * (q^2; q^2)_∞^2 = ∑'_{r ∈ ℤ} z^r q^{2r^2 - r}`. -/
theorem unpairedMod4GF_mul_expand_two_sq (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    unpairedMod4GF R *
        (PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.pentagonalSeries (LaurentPolynomial R))) ^ 2 =
      ∑' r : ℤ, PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
        PowerSeries.X ^ (2 * r ^ 2 - r).toNat := by
  have h1 := congrArg
    (· * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (LaurentPolynomial R)))
    (unpairedMod4GF_mul_tprod_denoms R)
  have hlhs :
      unpairedMod4GF R *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (LaurentPolynomial R)) *
          (∏' j : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (4 * j + 2))) *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (LaurentPolynomial R)) =
        unpairedMod4GF R *
          (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.pentagonalSeries (LaurentPolynomial R))) ^ 2 := by
    have hsplit := PowerSeries.tprod_one_sub_four_add_two_mul_expand_four (R := LaurentPolynomial R)
    calc unpairedMod4GF R *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (LaurentPolynomial R)) *
          (∏' j : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (4 * j + 2))) *
          PowerSeries.expand 4 (NeZero.ne 4)
            (PowerSeries.pentagonalSeries (LaurentPolynomial R))
        = unpairedMod4GF R *
            PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.pentagonalSeries (LaurentPolynomial R)) *
            ((∏' j : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (4 * j + 2))) *
              PowerSeries.expand 4 (NeZero.ne 4)
                (PowerSeries.pentagonalSeries (LaurentPolynomial R))) := by ring
      _ = unpairedMod4GF R *
            (PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.pentagonalSeries (LaurentPolynomial R))) ^ 2 := by
          rw [hsplit, sq]; ring
  have ha : PowerSeries.constantCoeff
      (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) * PowerSeries.X) = 0 := by simp
  have hb : PowerSeries.constantCoeff
      (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * PowerSeries.X ^ 3) = 0 := by
    simp
  have hjtp := PowerSeries.jacobi_triple_product ha hb
  have hab : (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) * PowerSeries.X) *
      (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * PowerSeries.X ^ 3) =
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 4 := by
    rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, map_one, one_mul, ← pow_succ']
  have hexp4 : (∏' n : ℕ, (1 - ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 4) ^ (n + 1))) =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (LaurentPolynomial R)) := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
    congr 1; funext n; rw [← pow_mul]
  have hp1 : (∏' n : ℕ, (1 + (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
        PowerSeries.X) * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 4) ^ n)) =
      ∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
        PowerSeries.X ^ (4 * j + 1)) := by
    congr 1; funext n; rw [← pow_mul, mul_assoc, ← pow_succ']
  have hp2 : (∏' n : ℕ, (1 + (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
        PowerSeries.X ^ 3) * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 4) ^ n)) =
      ∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
        PowerSeries.X ^ (4 * j + 3)) := by
    congr 1; funext n; rw [← pow_mul, mul_assoc, ← pow_add, add_comm 3 (4 * n)]
  rw [hab, hexp4, hp1, hp2] at hjtp
  have hrhs :
      (∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
            PowerSeries.X ^ (4 * j + 1))) *
          (∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
            PowerSeries.X ^ (4 * j + 3))) *
          PowerSeries.expand 4 (NeZero.ne 4)
            (PowerSeries.pentagonalSeries (LaurentPolynomial R)) =
        ∑' r : ℤ, PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
          PowerSeries.X ^ (2 * r ^ 2 - r).toNat := by
    rw [mul_comm _ (PowerSeries.expand 4 _ _), ← mul_assoc, hjtp]
    exact tsum_congr fun r ↦ jacobiTerm_T_X_eq R r
  rw [hlhs, hrhs] at h1
  exact h1

/-- **Multiplying by Jacobi's cube**: over any commutative ring `R` with Hausdorff topology on
`LaurentPolynomial R`,
`F(z, q) * (q^2; q^2)_∞^5 = (∑'_{r ∈ ℤ} z^r q^{2r^2 - r}) * (∑_{m ≥ 0} (-1)^m (2m + 1) q^{m^2+m})`.
-/
theorem unpairedMod4GF_mul_expand_two_pow_five (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    unpairedMod4GF R *
        (PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.pentagonalSeries (LaurentPolynomial R))) ^ 5 =
      (∑' r : ℤ, PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
          PowerSeries.X ^ (2 * r ^ 2 - r).toNat) *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.jacobiCubeSeries (LaurentPolynomial R)) := by
  have h2 := unpairedMod4GF_mul_expand_two_sq R
  have h3 := expand_two_pentagonalSeries_cube (LaurentPolynomial R)
  calc unpairedMod4GF R *
        (PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.pentagonalSeries (LaurentPolynomial R))) ^ 5
      = (unpairedMod4GF R *
          (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.pentagonalSeries (LaurentPolynomial R))) ^ 2) *
          (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.pentagonalSeries (LaurentPolynomial R))) ^ 3 := by ring
    _ = _ := by rw [h2, h3]

/-! ### Residue-Class Analysis Modulo 5, `thm:unpaired-mod5`, and Remark -/

private theorem expand_two_pentagonalSeries_pow_five_zmod5 :
    (PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.pentagonalSeries (LaurentPolynomial (ZMod 5)))) ^ 5 =
      PowerSeries.expand 10 (NeZero.ne 10)
        (PowerSeries.pentagonalSeries (LaurentPolynomial (ZMod 5))) := by
  have hCinj : Function.Injective (LaurentPolynomial.C : ZMod 5 →+* LaurentPolynomial (ZMod 5)) :=
    fun a b hab ↦ by simpa using congrArg (fun p : LaurentPolynomial (ZMod 5) ↦ p.coeff 0) hab
  have hchar : CharP (LaurentPolynomial (ZMod 5)) 5 := charP_of_injective_ringHom hCinj 5
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hexp : ExpChar (LaurentPolynomial (ZMod 5)) 5 := @expChar_prime _ _ 5 hchar hp5
  have hpent : (PowerSeries.pentagonalSeries (LaurentPolynomial (ZMod 5))).map
        (frobenius (LaurentPolynomial (ZMod 5)) 5) =
      PowerSeries.pentagonalSeries (LaurentPolynomial (ZMod 5)) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, frobenius_def]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
      rcases Int.units_eq_one_or k.negOnePow with hk | hk <;> rw [hk] <;> norm_num
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn, zero_pow (by decide)]
  have h5 := PowerSeries.map_frobenius_expand (p := 5) (hp := NeZero.ne 5)
    (f := PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.pentagonalSeries (LaurentPolynomial (ZMod 5))))
  rw [PowerSeries.map_expand, PowerSeries.map_expand, hpent, ← PowerSeries.expand_mul] at h5
  simpa using h5.symm

private theorem mod5_two_r_sq_sub_r_ne (r : ℤ) :
    (2 * r ^ 2 - r) % 5 = 0 ∨ (2 * r ^ 2 - r) % 5 = 1 ∨ (2 * r ^ 2 - r) % 5 = 3 := by
  have h : (2 * r ^ 2 - r) % 5 = (2 * (r % 5) ^ 2 - (r % 5)) % 5 := by
    simp only [Int.sub_emod, Int.mul_emod, sq, Int.emod_emod]
  rw [h]
  rcases (by omega : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4) with
    hr | hr | hr | hr | hr <;> rw [hr] <;> decide

private theorem mod5_m_sq_add_m_cases (m : ℕ) :
    ((m ^ 2 + m) % 5 = 0 ∨ (m ^ 2 + m) % 5 = 2) ∨ ((m ^ 2 + m) % 5 = 1 ∧ m % 5 = 2) := by
  have h : (m ^ 2 + m) % 5 = ((m % 5) ^ 2 + (m % 5)) % 5 := by
    simp only [Nat.add_mod, sq, Nat.mul_mod, Nat.mod_mod]
  rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with
    hm | hm | hm | hm | hm
  · left; left; rw [h, hm]; decide
  · left; right; rw [h, hm]; decide
  · right; exact ⟨by rw [h, hm]; decide, hm⟩
  · left; right; rw [h, hm]; decide
  · left; left; rw [h, hm]; decide

private theorem zmod5_two_mul_add_one_eq_zero {m : ℕ} (hm : m % 5 = 2) :
    ((2 * m + 1 : ℕ) : ZMod 5) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  omega

/-- **Modulo-5 vanishing of `[q^{5n+4}] F(z, q)`**: over `ZMod 5`, every `5n + 4`-th coefficient
of `unpairedMod4GF (ZMod 5)` vanishes identically as a Laurent polynomial in `z`. -/
theorem coeff_unpairedMod4GF_zmod5_five_mul_add_four (n : ℕ) :
    (unpairedMod4GF (ZMod 5)).coeff (5 * n + 4) = 0 := by
  let _ : TopologicalSpace (LaurentPolynomial (ZMod 5)) := ⊥
  have _ : DiscreteTopology (LaurentPolynomial (ZMod 5)) := ⟨rfl⟩
  let E2 := PowerSeries.expand 2 (NeZero.ne 2)
    (PowerSeries.pentagonalSeries (LaurentPolynomial (ZMod 5)))
  let A : (LaurentPolynomial (ZMod 5))⟦X⟧ := ∑' r : ℤ,
    PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial (ZMod 5)) *
      PowerSeries.X ^ (2 * r ^ 2 - r).toNat
  let B : (LaurentPolynomial (ZMod 5))⟦X⟧ :=
    PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.jacobiCubeSeries (LaurentPolynomial (ZMod 5)))
  have hmain : unpairedMod4GF (ZMod 5) * E2 ^ 5 = A * B :=
    unpairedMod4GF_mul_expand_two_pow_five (ZMod 5)
  rw [expand_two_pentagonalSeries_pow_five_zmod5] at hmain
  have hE10 : PowerSeries.expand 10 (NeZero.ne 10)
        (PowerSeries.pentagonalSeries (LaurentPolynomial (ZMod 5))) =
      PowerSeries.expand 5 (NeZero.ne 5) E2 := by
    dsimp only [E2]
    rw [← PowerSeries.expand_mul]
  rw [hE10] at hmain
  have huE2 : IsUnit E2 :=
    PowerSeries.isUnit_expand_pentagonalSeries (LaurentPolynomial (ZMod 5)) (NeZero.ne 2)
  set uInv := Ring.inverse E2
  have hinv_mul : PowerSeries.expand 5 (NeZero.ne 5) uInv *
      PowerSeries.expand 5 (NeZero.ne 5) E2 = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ huE2, map_one]
  have hF_eq : unpairedMod4GF (ZMod 5) = PowerSeries.expand 5 (NeZero.ne 5) uInv * (A * B) := by
    calc unpairedMod4GF (ZMod 5)
        = unpairedMod4GF (ZMod 5) * (PowerSeries.expand 5 (NeZero.ne 5) E2 *
            PowerSeries.expand 5 (NeZero.ne 5) uInv) := by
          rw [mul_comm (PowerSeries.expand 5 _ E2), hinv_mul, mul_one]
      _ = PowerSeries.expand 5 (NeZero.ne 5) uInv * (unpairedMod4GF (ZMod 5) *
            PowerSeries.expand 5 (NeZero.ne 5) E2) := by ring
      _ = PowerSeries.expand 5 (NeZero.ne 5) uInv * (A * B) := by rw [hmain]
  have hdisj : PowerSeries.dissect 5 4 (A * B) = 0 := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_mul, Finset.sum_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases hA : A.coeff a = 0
    · rw [hA, zero_mul]
    · by_cases hB : B.coeff b = 0
      · rw [hB, mul_zero]
      · exfalso
        have ha_ex : ∃ r : ℤ, a = (2 * r ^ 2 - r).toNat := by
          by_contra! hnone
          apply hA
          have hsum_A : Summable fun r : ℤ ↦
              PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial (ZMod 5)) *
                (PowerSeries.X : (LaurentPolynomial (ZMod 5))⟦X⟧) ^ (2 * r ^ 2 - r).toNat := by
            have ha0 : PowerSeries.constantCoeff
                (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial (ZMod 5)) *
                  PowerSeries.X) = 0 := by simp
            have hb0 : PowerSeries.constantCoeff
                (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial (ZMod 5)) *
                  PowerSeries.X ^ 3) = 0 := by simp
            exact (PowerSeries.summable_jacobiTerm ha0 hb0).congr fun r ↦
              jacobiTerm_T_X_eq (ZMod 5) r
          dsimp only [A]
          rw [hsum_A.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff _ a)]
          simp_rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (hnone _), _root_.tsum_zero]
        have hb_ex : ∃ m : ℕ, b = m ^ 2 + m ∧
            (-1 : LaurentPolynomial (ZMod 5)) ^ m *
              (2 * m + 1 : LaurentPolynomial (ZMod 5)) ≠ 0 := by
          by_cases h2 : 2 ∣ b
          · obtain ⟨j, rfl⟩ := h2
            dsimp only [B] at hB
            rw [PowerSeries.coeff_expand_mul] at hB
            have hm_ex : ∃ m : ℕ, m * (m + 1) / 2 = j := by
              by_contra! hnone
              exact hB (PowerSeries.coeff_jacobiCubeSeries_eq_zero _ hnone)
            obtain ⟨m, hm⟩ := hm_ex
            refine ⟨m, by rw [← hm, two_mul_tri_div_two m], ?_⟩
            rwa [← hm, PowerSeries.coeff_jacobiCubeSeries_tri] at hB
          · exact absurd (PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2) hB
        obtain ⟨r, rfl⟩ := ha_ex
        obtain ⟨m, rfl, hm_ne⟩ := hb_ex
        have hnonneg : 0 ≤ 2 * r ^ 2 - r := by
          rcases le_or_gt r 0 with hr | hr <;> nlinarith
        have ha_mod : ((2 * r ^ 2 - r).toNat % 5 : ℤ) = (2 * r ^ 2 - r) % 5 := by
          have := Int.toNat_of_nonneg hnonneg
          omega
        have hm_not2 : m % 5 ≠ 2 := fun hm2 ↦ by
          apply hm_ne
          have hz : ((2 * m + 1 : ℕ) : LaurentPolynomial (ZMod 5)) = 0 := by
            have := zmod5_two_mul_add_one_eq_zero hm2
            rw [← map_natCast LaurentPolynomial.C, this, map_zero]
          push_cast at hz
          rw [hz, mul_zero]
        have ha5 : (2 * r ^ 2 - r).toNat % 5 = 0 ∨ (2 * r ^ 2 - r).toNat % 5 = 1 ∨
            (2 * r ^ 2 - r).toNat % 5 = 3 := by
          rcases mod5_two_r_sq_sub_r_ne r with h | h | h <;> omega
        have hb5 : (m ^ 2 + m) % 5 = 0 ∨ (m ^ 2 + m) % 5 = 2 := by
          rcases mod5_m_sq_add_m_cases m with h | ⟨_, h2⟩
          · exact h
          · exact absurd h2 hm_not2
        omega
  have hdisj_F : PowerSeries.dissect 5 4 (unpairedMod4GF (ZMod 5)) = 0 := by
    rw [hF_eq, PowerSeries.dissect_expand_mul (NeZero.ne 5) (by decide), hdisj, mul_zero]
  simpa [PowerSeries.coeff_dissect] using congrArg (PowerSeries.coeff n) hdisj_F

/-- **Stronger coefficientwise mod-5 congruence (Remark after Theorem `thm:unpaired-mod5`)**:
for all `n : ℕ` and `j : ℤ`, `#{λ ⊢ 5n + 4 : δ(λ) = j}` is divisible by `5`. -/
theorem five_dvd_card_filter_unpairedMod4Diff (n : ℕ) (j : ℤ) :
    5 ∣ #{p : Nat.Partition (5 * n + 4) | unpairedMod4Diff p = j} := by
  have h0 := congrArg (fun p : LaurentPolynomial (ZMod 5) ↦ p.coeff j)
    (coeff_unpairedMod4GF_zmod5_five_mul_add_four n)
  rw [coeff_coeff_unpairedMod4GF, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    ZMod.natCast_eq_zero_iff] at h0
  exact h0

/-- The differential evaluation `[z · ∂/∂z f]|_{z=1}` on `LaurentPolynomial R`, sending `∑ c_j T^j`
to `∑ j * c_j`. -/
def laurentZDerivEvalOne {R : Type*} [CommRing R] (f : LaurentPolynomial R) : R :=
  f.coeff.sum fun j c ↦ (j : R) * c

/-- Definitional unfolding of `laurentZDerivEvalOne`. -/
theorem laurentZDerivEvalOne_def {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    laurentZDerivEvalOne f = f.coeff.sum fun j c ↦ (j : R) * c := rfl

/-- Evaluation of `laurentZDerivEvalOne` on `LaurentPolynomial.T j` equals `j`. -/
@[simp, grind =] theorem laurentZDerivEvalOne_T {R : Type*} [CommRing R] (j : ℤ) :
    laurentZDerivEvalOne (LaurentPolynomial.T j : LaurentPolynomial R) = (j : R) := by
  rw [laurentZDerivEvalOne_def, LaurentPolynomial.T]
  change (Finsupp.single j (1 : R)).sum (fun k c ↦ (k : R) * c) = (j : R)
  simp

/-- `laurentZDerivEvalOne` is additive. -/
@[simp] theorem laurentZDerivEvalOne_add {R : Type*} [CommRing R] (f g : LaurentPolynomial R) :
    laurentZDerivEvalOne (f + g) = laurentZDerivEvalOne f + laurentZDerivEvalOne g := by
  simp only [laurentZDerivEvalOne_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])

/-- `laurentZDerivEvalOne 0 = 0`. -/
@[simp] theorem laurentZDerivEvalOne_zero {R : Type*} [CommRing R] :
    laurentZDerivEvalOne (0 : LaurentPolynomial R) = 0 := by
  simp [laurentZDerivEvalOne_def]

/-- `laurentZDerivEvalOne` maps finite sums to sums. -/
theorem laurentZDerivEvalOne_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) :
    laurentZDerivEvalOne (∑ i ∈ s, f i) = ∑ i ∈ s, laurentZDerivEvalOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentZDerivEvalOne_add, ih]

/-- Applying `z ∂/∂z |_{z=1}` to `[q^m] F(z, q)` recovers `∑_{λ ⊢ m} δ(λ)`. -/
theorem laurentZDerivEvalOne_unpairedMod4GF_coeff (R : Type*) [CommRing R] (m : ℕ) :
    laurentZDerivEvalOne ((unpairedMod4GF R).coeff m) =
      ∑ p : Nat.Partition m, (unpairedMod4Diff p : R) := by
  rw [coeff_unpairedMod4GF, laurentZDerivEvalOne_sum]
  exact Finset.sum_congr rfl fun p _ ↦ laurentZDerivEvalOne_T (unpairedMod4Diff p)

/-- **Unpaired modulo-4 excess congruence modulo 5**: for every `n : ℕ`,
`∑_{λ ⊢ 5n+4} δ(λ) ≡ 0 (mod 5)`. -/
theorem five_dvd_sum_unpairedMod4Diff (n : ℕ) :
    (5 : ℤ) ∣ ∑ p : Nat.Partition (5 * n + 4), unpairedMod4Diff p := by
  have h1 := laurentZDerivEvalOne_unpairedMod4GF_coeff (ZMod 5) (5 * n + 4)
  rw [coeff_unpairedMod4GF_zmod5_five_mul_add_four, laurentZDerivEvalOne_zero] at h1
  have hcast : ((∑ p : Nat.Partition (5 * n + 4), unpairedMod4Diff p : ℤ) : ZMod 5) = 0 := by
    push_cast; exact h1.symm
  exact (CharP.intCast_eq_zero_iff (ZMod 5) 5 _).mp hcast

/-- **Theorem (`thm:unpaired-mod5`)**: among all partitions of `5n + 4`, the total number of
unpaired parts congruent to `1` modulo `4` minus the total number of unpaired parts congruent to `3`
modulo `4` is divisible by `5`. -/
theorem five_dvd_sum_unpairedMod4Count1_sub_count3 (n : ℕ) :
    (5 : ℤ) ∣
      ((∑ p : Nat.Partition (5 * n + 4), unpairedMod4Count1 p : ℕ) : ℤ) -
        ((∑ p : Nat.Partition (5 * n + 4), unpairedMod4Count3 p : ℕ) : ℤ) := by
  have heq :
      ((∑ p : Nat.Partition (5 * n + 4), unpairedMod4Count1 p : ℕ) : ℤ) -
          ((∑ p : Nat.Partition (5 * n + 4), unpairedMod4Count3 p : ℕ) : ℤ) =
        ∑ p : Nat.Partition (5 * n + 4), unpairedMod4Diff p := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (unpairedMod4Diff_def p).symm
  rw [heq]
  exact five_dvd_sum_unpairedMod4Diff n

/-- **Ramanujan's congruence `p(5n + 4) ≡ 0 (mod 5)`** obtained by evaluating
`[q^{5n+4}] F(z, q) ≡ 0 (mod 5)` at `z = 1`. -/
theorem five_dvd_card_partition_five_mul_add_four (n : ℕ) :
    5 ∣ Fintype.card (Nat.Partition (5 * n + 4)) := by
  have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id (ZMod 5)) (1 : (ZMod 5)ˣ))
    (coeff_unpairedMod4GF_zmod5_five_mul_add_four n)
  rw [coeff_unpairedMod4GF, map_sum, map_zero] at hev
  have hsum : (∑ p : Nat.Partition (5 * n + 4),
      LaurentPolynomial.eval₂ (RingHom.id (ZMod 5)) (1 : (ZMod 5)ˣ)
        (LaurentPolynomial.T (unpairedMod4Diff p))) =
      (Fintype.card (Nat.Partition (5 * n + 4)) : ZMod 5) := by
    simp [LaurentPolynomial.eval₂_T]
  rw [hsum] at hev
  exact (ZMod.natCast_eq_zero_iff _ 5).mp hev

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for Kummer's pairing theorem at `(a, b) = (6, 8)` (`r = 5, s = 7`) and
`p = 2`: `pairingCountTotal 6 8 = 792` has `2`-adic valuation `3`, matching the `3` base-2 carries
when adding `5` and `7`. -/
theorem kummer_witness_6_8 :
    pairingCountTotal 6 8 = 792 ∧
      multiplicity 2 (pairingCountTotal 6 8) = 3 ∧
      (∑ j ∈ Finset.Icc 1 (Nat.log 2 (6 + 8 - 2)), carryBase 2 (6 - 1) (8 - 1) j) = 3 := by
  have htot : pairingCountTotal 6 8 = 792 := by
    rw [pairingCountTotal_eq_choose (by omega) (by omega)]
    decide
  have hmult : multiplicity 2 (pairingCountTotal 6 8) = 3 := by
    rw [multiplicity_pairingCountTotal_eq_sum_carries (by decide : Nat.Prime 2) (by omega)
      (by omega)]
    decide
  exact ⟨htot, hmult, by decide⟩

/-- Non-vacuity and sharpness witnesses for the unpaired mod-4/mod-5 theorems:
at `5 * 0 + 4 = 4`, the `j = 0` fiber has cardinality `5` (a nonzero multiple of `5`) and the
sum of `δ` is `0`; at `m = 1` (not of the form `5n + 4`), `∑_{λ ⊢ 1} δ(λ) = 1` and the `j = 1`
fiber has cardinality `1`, neither divisible by `5`. -/
theorem unpaired_mod5_witnesses :
    #{p : Nat.Partition 4 | unpairedMod4Diff p = 0} = 5 ∧
      (∑ p : Nat.Partition 4, unpairedMod4Diff p) = 0 ∧
      #{p : Nat.Partition 1 | unpairedMod4Diff p = 1} = 1 ∧
      (∑ p : Nat.Partition 1, unpairedMod4Diff p) = 1 := by
  have h1_part : ∀ p : Nat.Partition 1, unpairedMod4Diff p = 1 := fun p ↦ by
    have hp : p = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
    subst hp
    have hunp : unpairedFinset (Nat.Partition.indiscrete 1) = {1} := by
      ext a
      rw [mem_unpairedFinset_iff, Nat.Partition.indiscrete_parts one_ne_zero]
      by_cases ha : a = 1
      · subst ha; simp
      · simp [ha]
    rw [unpairedMod4Diff_eq_sum, hunp, Finset.sum_singleton]
    decide
  have h4_part : ∀ p : Nat.Partition 4, unpairedMod4Diff p = 0 := fun p ↦ by
    have hp_sum := two_mul_pairedParts_sum_add_unpaired_sum p
    have heven : Even (∑ a ∈ unpairedFinset p, a) :=
      ⟨2 - (pairedParts p).sum, by omega⟩
    have hsub : unpairedFinset p ⊆ Finset.Icc 1 4 := fun a ha ↦
      Finset.mem_Icc.mpr ⟨pos_of_mem_unpairedFinset ha,
        p.le_of_mem_parts (mem_parts_of_mem_unpairedFinset ha)⟩
    have hsum_mod : (∑ a ∈ unpairedFinset p, a) % 2 =
        (∑ a ∈ Finset.Icc 1 4, if a ∈ unpairedFinset p then a else 0) % 2 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have hmod0 : (∑ a ∈ unpairedFinset p, a) % 2 = 0 := Nat.even_iff.mp heven
    rw [hsum_mod] at hmod0
    have hIcc : Finset.Icc 1 4 = insert 1 (insert 2 (insert 3 {4})) := by decide
    have h13 : 1 ∈ unpairedFinset p ↔ 3 ∈ unpairedFinset p := by
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at hmod0
      split_ifs at hmod0 <;> first
        | exact iff_of_true ‹_› ‹_›
        | exact iff_of_false ‹_› ‹_›
    have hunp_eq : unpairedMod4Diff p =
        (if 1 ∈ unpairedFinset p then 1 else 0) - (if 3 ∈ unpairedFinset p then 1 else 0) := by
      conv_lhs =>
        rw [unpairedMod4Diff_eq_sum, ← Finset.inter_eq_right.mpr hsub,
          ← Finset.filter_mem_eq_inter, Finset.sum_filter, hIcc,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, ite_self,
        add_zero, zero_add]
      split_ifs <;> ring
    rw [hunp_eq]
    by_cases h1 : 1 ∈ unpairedFinset p
    · have h3 := h13.mp h1; simp only [h1, h3, ↓reduceIte, sub_self]
    · have h3 : 3 ∉ unpairedFinset p := fun h ↦ h1 (h13.mpr h)
      simp only [h1, h3, ↓reduceIte, sub_self]
  have hp0 : Fintype.card (Nat.Partition 0) = 1 := by simp
  have hp1 : Fintype.card (Nat.Partition 1) = 1 := by simp
  have hneg :
      ((-5 : ℤ).negOnePow : ℤ) = -1 ∧ ((-4 : ℤ).negOnePow : ℤ) = 1 ∧
      ((-3 : ℤ).negOnePow : ℤ) = -1 ∧ ((-2 : ℤ).negOnePow : ℤ) = 1 ∧
      ((-1 : ℤ).negOnePow : ℤ) = -1 ∧ ((0 : ℤ).negOnePow : ℤ) = 1 ∧
      ((1 : ℤ).negOnePow : ℤ) = -1 ∧ ((2 : ℤ).negOnePow : ℤ) = 1 ∧
      ((3 : ℤ).negOnePow : ℤ) = -1 := by decide
  have hp2 : Fintype.card (Nat.Partition 2) = 2 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 2) (by decide)
    push_cast at h
    rw [Finset.sum_filter, show Finset.Icc (-2 : ℤ) 2 =
      insert (-2) (insert (-1) (insert 0 (insert 1 {2}))) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    norm_num [pentagonal_def] at h
    simp only [hneg] at h
    omega
  have hp3 : Fintype.card (Nat.Partition 3) = 3 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 3) (by decide)
    push_cast at h
    rw [Finset.sum_filter, show Finset.Icc (-3 : ℤ) 3 =
      insert (-3) (insert (-2) (insert (-1) (insert 0 (insert 1 (insert 2 {3}))))) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    norm_num [pentagonal_def] at h
    simp only [hneg] at h
    omega
  have hcard4 : Fintype.card (Nat.Partition 4) = 5 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 4) (by decide)
    push_cast at h
    rw [Finset.sum_filter, show Finset.Icc (-4 : ℤ) 4 =
      insert (-4) (insert (-3) (insert (-2) (insert (-1) (insert 0 (insert 1 (insert 2
        (insert 3 {4}))))))) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    norm_num [pentagonal_def] at h
    simp only [hneg] at h
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hflt : (Finset.univ.filter fun p : Nat.Partition 4 ↦ unpairedMod4Diff p = 0) =
        Finset.univ := by
      ext p; simp [h4_part p]
    rw [hflt, Finset.card_univ, hcard4]
  · simp [h4_part]
  · have hflt : (Finset.univ.filter fun p : Nat.Partition 1 ↦ unpairedMod4Diff p = 1) =
        Finset.univ := by
      ext p; simp [h1_part p]
    rw [hflt, Finset.card_univ, Fintype.card_unique]
  · simp [h1_part]

end Papers.arxiv_2608_22291
