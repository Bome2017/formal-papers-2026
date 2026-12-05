module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Arithmetic Identities for Pell Straight-Line Programs

Exact integer and natural-number arithmetic identities underlying the subroutines for Pell
straight-line programs: closed floor formulas for polynomially weighted geometric progressions
(`momentSum`) of degrees `0`, `2`, and `4`; arithmetic expressions for binary Hamming weight via
central binomial coefficients, base-power digit extraction, greatest common divisors, and `2`-adic
valuation extraction; and closed moment evaluations of the signed and squared cell packings over
`{0, ..., K - 1} ^ 2`.

## Main declarations

* `momentSum`, `momentSum_def`: the `i`-th weighted geometric progression
  `∑ j ∈ Finset.range (t + 1), j ^ i * Q ^ j`.
* `momentSum_zero_mul_int`, `momentSum_two_mul_int`, `momentSum_four_mul_int`:
  exact polynomial identities in `ℤ` for `(Q - 1) ^ (i + 1) * momentSum i Q (K - 1)` when
  `i ∈ {0, 2, 4}` and `1 ≤ K`.
* `momentSum_zero_eq_div`, `momentSum_two_eq_div`, `momentSum_four_eq_div`:
  exact natural-number floor-division formulas for `momentSum i Q (K - 1)` matching the
  straight-line subroutines, including exactness of every truncated subtraction.
* `momentSum_le_pow_mul_zero`, `momentSum_zero_lt`: upper bounds on `momentSum`.
* `popcount_eq_factorization_choose_two`: central-binomial Kummer identity
  `m.popcount = (Nat.choose (2 * m) m).factorization 2`.
* `choose_two_mul_eq_div_mod`, `choose_two_mul_mod_eq_div_mod`: base-`p` digit
  extraction of `Nat.choose (2 * k) k` and its residues modulo divisors `π ∣ p`.
* `gcd_choose_mod_two_pow`: isolation of `2 ^ m.popcount` as
  `Nat.gcd (Nat.choose (2 * m) m % 2 ^ e) (2 ^ e)` for `m.popcount < e`.
* `gcd_eq_arith_term`: arithmetic-term formula for `Nat.gcd α β` when `1 ≤ α`, `1 ≤ β`, and
  `2 ≤ α * β`.
* `valuation_extract_eq`: extraction of `ν < e` from `2 ^ ν` via
  `((2 ^ ν) ^ e % (2 ^ e - 1) ^ 2) / (2 ^ e - 1) = ν` for `2 ≤ e`.
* `signedPacking_eq_moments`, `squaredPacking_eq_moments`: closed moment evaluations
  and subtraction-exactness bounds for the signed and squared cell packings.

## Source correspondence

* `mainnew_3.tex`:
  * `\label{lem:moments}`, `\label{eq:moment-four}` —
    `momentSum`, `momentSum_def`, `momentSum_zero_mul_int`,
    `momentSum_two_mul_int`, `momentSum_four_mul_int`, `momentSum_zero_eq_div`,
    `momentSum_two_eq_div`, `momentSum_four_eq_div`, `momentSum_le_pow_mul_zero`,
    `momentSum_zero_lt`.
  * `\label{sec:hw}`, `\label{eq:binomial}` —
    `popcount_eq_factorization_choose_two`, `choose_two_mul_eq_div_mod`,
    `choose_two_mul_mod_eq_div_mod`, `gcd_choose_mod_two_pow`,
    `valuation_extract_eq`.
  * `\label{lem:gcd}`, `\label{eq:gcd}` — `gcd_eq_arith_term`.
  * `\label{sec:packing-formulas}`, `\label{eq:squared-packing}` —
    `signedPacking_eq_moments`, `squaredPacking_eq_moments`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649

/-! ### Generalized geometric progressions -/

/-- The `i`-th polynomially weighted geometric progression
`∑ j ∈ Finset.range (t + 1), j ^ i * Q ^ j` with `0 ^ 0 = 1`. -/
def momentSum (i Q t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), j ^ i * Q ^ j

/-- Definitional expansion of `momentSum`. -/
theorem momentSum_def (i Q t : ℕ) :
    momentSum i Q t = ∑ j ∈ Finset.range (t + 1), j ^ i * Q ^ j :=
  rfl

private theorem momentSum_succ (i Q t : ℕ) :
    momentSum i Q (t + 1) = momentSum i Q t + (t + 1) ^ i * Q ^ (t + 1) := by
  rw [momentSum_def, momentSum_def, Finset.sum_range_succ]

private theorem momentSum_zero_mul_int_aux (Q t : ℕ) :
    ((Q : ℤ) - 1) * (momentSum 0 Q t : ℤ) = (Q : ℤ) ^ (t + 1) - 1 := by
  induction t with
  | zero => simp [momentSum_def]
  | succ t ih => rw [momentSum_succ]; push_cast; rw [mul_add, ih]; ring

private theorem momentSum_two_mul_int_aux (Q t : ℕ) :
    let u : ℤ := (Q : ℤ) - 1
    let v : ℤ := u * (t : ℤ)
    u ^ 3 * (momentSum 2 Q t : ℤ) =
      (Q : ℤ) ^ (t + 1) * (v ^ 2 - 2 * v + (Q : ℤ) + 1) - (Q : ℤ) * ((Q : ℤ) + 1) := by
  induction t with
  | zero => simp [momentSum_def]
  | succ t ih => dsimp only at ih ⊢; rw [momentSum_succ]; push_cast; rw [mul_add, ih]; ring

private theorem momentSum_four_mul_int_aux (Q t : ℕ) :
    let u : ℤ := (Q : ℤ) - 1
    let v : ℤ := u * (t : ℤ)
    let a₄ : ℤ := ((Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + 10 * (Q : ℤ) + 1)
    u ^ 5 * (momentSum 4 Q t : ℤ) =
      (Q : ℤ) ^ (t + 1) *
          (v ^ 4 - 4 * v ^ 3 + 6 * ((Q : ℤ) + 1) * v ^ 2 -
            4 * ((Q : ℤ) ^ 2 + 4 * (Q : ℤ) + 1) * v + a₄) -
        (Q : ℤ) * a₄ := by
  induction t with
  | zero => simp [momentSum_def]
  | succ t ih => dsimp only at ih ⊢; rw [momentSum_succ]; push_cast; rw [mul_add, ih]; ring

/-- Exact geometric-sum identity in `ℤ` for the zeroth moment:
`(Q - 1) * momentSum 0 Q (K - 1) = Q ^ K - 1` whenever `1 ≤ K`. -/
theorem momentSum_zero_mul_int (Q : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ((Q : ℤ) - 1) * (momentSum 0 Q (K - 1) : ℤ) = (Q : ℤ) ^ K - 1 := by
  simpa [Nat.sub_add_cancel hK] using momentSum_zero_mul_int_aux Q (K - 1)

/-- Exact polynomial identity in `ℤ` for the second moment `momentSum 2 Q (K - 1)` when `1 ≤ K`. -/
theorem momentSum_two_mul_int (Q : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    let u : ℤ := (Q : ℤ) - 1
    let v : ℤ := u * ((K - 1 : ℕ) : ℤ)
    u ^ 3 * (momentSum 2 Q (K - 1) : ℤ) =
      (Q : ℤ) ^ K * (v ^ 2 - 2 * v + (Q : ℤ) + 1) - (Q : ℤ) * ((Q : ℤ) + 1) := by
  simpa [Nat.sub_add_cancel hK] using momentSum_two_mul_int_aux Q (K - 1)

/-- Exact polynomial identity in `ℤ` for the fourth moment `momentSum 4 Q (K - 1)` when `1 ≤ K`. -/
theorem momentSum_four_mul_int (Q : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    let u : ℤ := (Q : ℤ) - 1
    let v : ℤ := u * ((K - 1 : ℕ) : ℤ)
    let a₄ : ℤ := ((Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + 10 * (Q : ℤ) + 1)
    u ^ 5 * (momentSum 4 Q (K - 1) : ℤ) =
      (Q : ℤ) ^ K *
          (v ^ 4 - 4 * v ^ 3 + 6 * ((Q : ℤ) + 1) * v ^ 2 -
            4 * ((Q : ℤ) ^ 2 + 4 * (Q : ℤ) + 1) * v + a₄) -
        (Q : ℤ) * a₄ := by
  simpa [Nat.sub_add_cancel hK] using momentSum_four_mul_int_aux Q (K - 1)

/-- Floor-division formula for the zeroth moment: `momentSum 0 Q (K - 1) = Q ^ K / (Q - 1)` for
`4 ≤ Q` and `1 ≤ K`. -/
theorem momentSum_zero_eq_div {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 1 ≤ K) :
    momentSum 0 Q (K - 1) = Q ^ K / (Q - 1) := by
  have hint := momentSum_zero_mul_int Q hK
  have hnat : Q ^ K = (Q - 1) * momentSum 0 Q (K - 1) + 1 := by
    zify [show 1 ≤ Q by omega]
    linarith
  rw [hnat, Nat.mul_add_div (by omega : 0 < Q - 1), Nat.div_eq_of_lt (by omega : 1 < Q - 1),
    add_zero]

/-- Floor-division formula for the second moment, together with exactness of the subtraction
`(Q - 1) * (K - 1) - 2`, for `4 ≤ Q` and `2 ≤ K`. -/
theorem momentSum_two_eq_div {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    2 ≤ (Q - 1) * (K - 1) ∧
      momentSum 2 Q (K - 1) =
        Q ^ K * ((Q - 1) * (K - 1) * ((Q - 1) * (K - 1) - 2) + (Q + 1)) / (Q - 1) ^ 3 := by
  have hsub : 2 ≤ (Q - 1) * (K - 1) := by
    have h1 : 3 ≤ Q - 1 := by omega
    have h2 : 1 ≤ K - 1 := by omega
    nlinarith
  refine ⟨hsub, ?_⟩
  have hint := momentSum_two_mul_int Q (by omega : 1 ≤ K)
  dsimp only at hint
  have hnat :
      Q ^ K * ((Q - 1) * (K - 1) * ((Q - 1) * (K - 1) - 2) + (Q + 1)) =
        (Q - 1) ^ 3 * momentSum 2 Q (K - 1) + Q * (Q + 1) := by
    zify [show 1 ≤ Q by omega, hsub]
    rw [hint]
    ring
  have htail : Q * (Q + 1) < (Q - 1) ^ 3 := by
    zify [show 1 ≤ Q by omega]
    have hdiff : ((Q : ℤ) - 1) ^ 3 - (Q : ℤ) * ((Q : ℤ) + 1) =
        (Q : ℤ) ^ 2 * ((Q : ℤ) - 4) + 2 * (Q : ℤ) - 1 := by ring
    have hQ0 : (0 : ℤ) ≤ (Q : ℤ) - 4 := by omega
    have hpos : (0 : ℤ) < (Q : ℤ) ^ 2 * ((Q : ℤ) - 4) + 2 * (Q : ℤ) - 1 := by nlinarith
    linarith
  have hpos : 0 < (Q - 1) ^ 3 := by
    have : 0 < Q - 1 := by omega
    positivity
  rw [hnat, Nat.mul_add_div hpos, Nat.div_eq_of_lt htail, add_zero]

/-- Floor-division formula for the fourth moment, together with exactness of the subtractions
in the polynomial numerator, for `7 ≤ Q` and `3 ≤ K`. -/
theorem momentSum_four_eq_div {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    Q + 1 ≤ (Q - 1) * (K - 1) - 2 ∧
      let u := Q - 1
      let v := u * (K - 1)
      let Qp := Q + 1
      let z := v - 2
      let g₂ := v * z + Qp
      let h := Qp * (Q + 9)
      let g₄ := g₂ * g₂ + Q * (4 * v * (z - Qp) + h)
      momentSum 4 Q (K - 1) = Q ^ K * g₄ / u ^ 5 := by
  have hsub : Q + 1 ≤ (Q - 1) * (K - 1) - 2 := by
    have : 2 * (Q - 1) ≤ (Q - 1) * (K - 1) :=
      Nat.mul_le_mul_left (Q - 1) (by omega : 2 ≤ K - 1) |> fun h ↦ by rwa [mul_comm] at h
    omega
  refine ⟨hsub, ?_⟩
  dsimp only
  have hv2 : 2 ≤ (Q - 1) * (K - 1) := by omega
  have hint := momentSum_four_mul_int Q (by omega : 1 ≤ K)
  dsimp only at hint
  set u := Q - 1
  set v := u * (K - 1)
  set Qp := Q + 1
  set z := v - 2
  set g₂ := v * z + Qp
  set h := Qp * (Q + 9)
  set g₄ := g₂ * g₂ + Q * (4 * v * (z - Qp) + h)
  set a₄ := (Q + 1) * (Q ^ 2 + 10 * Q + 1)
  have hnat : Q ^ K * g₄ = u ^ 5 * momentSum 4 Q (K - 1) + Q * a₄ := by
    have hu_eq : (u : ℤ) = (Q : ℤ) - 1 := by
      dsimp only [u]; rw [Nat.cast_sub (by omega)]; norm_num
    have hv_eq : (v : ℤ) = ((Q : ℤ) - 1) * ((K - 1 : ℕ) : ℤ) := by
      dsimp only [v]; rw [Nat.cast_mul, hu_eq]
    have hz_eq : (z : ℤ) = ((Q : ℤ) - 1) * ((K - 1 : ℕ) : ℤ) - 2 := by
      dsimp only [z]; rw [Nat.cast_sub hv2, hv_eq]; norm_num
    have hzq_eq : ((z - Qp : ℕ) : ℤ) = (z : ℤ) - ((Q : ℤ) + 1) := by
      rw [Nat.cast_sub hsub]; dsimp only [Qp]; push_cast; rfl
    zify
    rw [hu_eq, hint]
    dsimp only [g₄, h, g₂, Qp, a₄]
    push_cast
    rw [hzq_eq, hz_eq, hv_eq]
    ring
  have htail : Q * a₄ < u ^ 5 := by
    dsimp only [u, a₄]
    zify [show 1 ≤ Q by omega]
    set w : ℤ := (Q : ℤ) - 7
    have hw : 0 ≤ w := by omega
    have hdiff : ((Q : ℤ) - 1) ^ 5 - (Q : ℤ) * (((Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + 10 * (Q : ℤ) + 1)) =
        w ^ 5 + 29 * w ^ 4 + 321 * w ^ 3 + 1624 * w ^ 2 + 3336 * w + 1056 := by
      dsimp only [w]; ring
    have hpos : (0 : ℤ) < w ^ 5 + 29 * w ^ 4 + 321 * w ^ 3 + 1624 * w ^ 2 + 3336 * w + 1056 := by
      positivity
    linarith
  have hpos : 0 < u ^ 5 := by
    have hu : 0 < u := by omega
    positivity
  rw [hnat, Nat.mul_add_div hpos, Nat.div_eq_of_lt htail, add_zero]

/-- Monotonicity upper bound `momentSum i Q t ≤ t ^ i * momentSum 0 Q t`. -/
theorem momentSum_le_pow_mul_zero (i Q t : ℕ) :
    momentSum i Q t ≤ t ^ i * momentSum 0 Q t := by
  rw [momentSum_def, momentSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [pow_zero, one_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) i)

/-- Strict geometric-sum bound `momentSum 0 Q (K - 1) < Q ^ K` for `2 ≤ Q` and `1 ≤ K`. -/
theorem momentSum_zero_lt {Q K : ℕ} (hQ : 2 ≤ Q) (hK : 1 ≤ K) :
    momentSum 0 Q (K - 1) < Q ^ K := by
  have hint := momentSum_zero_mul_int Q hK
  have hle : (momentSum 0 Q (K - 1) : ℤ) ≤ ((Q : ℤ) - 1) * (momentSum 0 Q (K - 1) : ℤ) := by
    have : (1 : ℤ) ≤ (Q : ℤ) - 1 := by omega
    nlinarith
  zify
  linarith

/-! ### Hamming weight, binomial extraction, gcd, and valuation extraction -/

/-- Central-binomial case of Kummer's theorem: the binary Hamming weight of `m` equals the
`2`-adic valuation of `Nat.choose (2 * m) m`. -/
theorem popcount_eq_factorization_choose_two (m : ℕ) :
    m.popcount = (Nat.choose (2 * m) m).factorization 2 := by
  have h := Nat.popcount_add_add_factorization_choose_two m m
  rw [← two_mul, Nat.popcount_two_mul] at h
  omega

/-- Base-`p` digit extraction of the central binomial coefficient `Nat.choose (2 * k) k` for
`1 ≤ k` and `2 ^ (2 * k) ≤ p`. -/
theorem choose_two_mul_eq_div_mod {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ^ (2 * k) ≤ p) :
    Nat.choose (2 * k) k = ((p + 1) ^ (2 * k) / p ^ k) % p := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hbin : (p + 1) ^ (2 * k) = ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i * p ^ i := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hsplit1 :
      ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i * p ^ i =
        (∑ i ∈ Finset.range (k + 1), Nat.choose (2 * k) i * p ^ i) +
          ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1), Nat.choose (2 * k) i * p ^ i := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  have hsplit2 :
      ∑ i ∈ Finset.range (k + 1), Nat.choose (2 * k) i * p ^ i =
        (∑ i ∈ Finset.range k, Nat.choose (2 * k) i * p ^ i) + Nat.choose (2 * k) k * p ^ k :=
    Finset.sum_range_succ _ k
  set L := ∑ i ∈ Finset.range k, Nat.choose (2 * k) i * p ^ i
  set H := ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1), Nat.choose (2 * k) i * p ^ i
  have hsum_all : ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i = 2 ^ (2 * k) :=
    Nat.sum_range_choose (2 * k)
  have hchoose_pos : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
  have hlow_coeff : ∑ i ∈ Finset.range k, Nat.choose (2 * k) i < 2 ^ (2 * k) := by
    have hle : (∑ i ∈ Finset.range k, Nat.choose (2 * k) i) + Nat.choose (2 * k) k ≤
        ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega
  have hL_lt : L < p ^ k := by
    have hL_le : L ≤ (∑ i ∈ Finset.range k, Nat.choose (2 * k) i) * p ^ (k - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp_pos (by omega))
    have hmul_lt : (∑ i ∈ Finset.range k, Nat.choose (2 * k) i) * p ^ (k - 1) < p * p ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hlow_coeff hp) (by positivity)
    have hpow : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    omega
  have hH_dvd : p ^ (k + 1) ∣ H := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    exact dvd_mul_of_dvd_right (pow_dvd_pow p hi.1) _
  obtain ⟨q, hq⟩ := hH_dvd
  have htot : (p + 1) ^ (2 * k) = p ^ k * (Nat.choose (2 * k) k + p * q) + L := by
    rw [hbin, hsplit1, hsplit2, hq, pow_succ]
    ring
  have hdiv : (p + 1) ^ (2 * k) / p ^ k = Nat.choose (2 * k) k + p * q := by
    rw [htot, Nat.mul_add_div (by positivity : 0 < p ^ k), Nat.div_eq_of_lt hL_lt, add_zero]
  have hchoose_lt : Nat.choose (2 * k) k < p := by
    have h0k : Nat.choose (2 * k) 0 + Nat.choose (2 * k) k ≤
        ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i := by
      have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      have hpair : ∑ i ∈ ({0, k} : Finset ℕ), Nat.choose (2 * k) i =
          Nat.choose (2 * k) 0 + Nat.choose (2 * k) k := by
        rw [Finset.sum_pair (by omega : 0 ≠ k)]
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset hsub
    simp only [Nat.choose_zero_right] at h0k
    omega
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hchoose_lt]

/-- Modular digit extraction of `Nat.choose (2 * k) k % π` for `1 ≤ k`, `2 ^ (2 * k) ≤ p`, and
`π ∣ p`. -/
theorem choose_two_mul_mod_eq_div_mod {k p π : ℕ} (hk : 1 ≤ k) (hp : 2 ^ (2 * k) ≤ p)
    (hπ : π ∣ p) :
    Nat.choose (2 * k) k % π = ((p + 1) ^ (2 * k) / p ^ k) % π := by
  rw [choose_two_mul_eq_div_mod hk hp, Nat.mod_mod_of_dvd _ hπ]

/-- For `1 ≤ m` and `m.popcount < e`, the residue `Nat.choose (2 * m) m % 2 ^ e` is positive and
its greatest common divisor with `2 ^ e` equals `2 ^ m.popcount`. -/
theorem gcd_choose_mod_two_pow {m e : ℕ} (hm : 1 ≤ m) (he : m.popcount < e) :
    0 < Nat.choose (2 * m) m % 2 ^ e ∧
      Nat.gcd (Nat.choose (2 * m) m % 2 ^ e) (2 ^ e) = 2 ^ m.popcount := by
  have hc_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hc_ne : Nat.choose (2 * m) m ≠ 0 := hc_pos.ne'
  have hval : (Nat.choose (2 * m) m).factorization 2 = m.popcount :=
    (popcount_eq_factorization_choose_two m).symm
  have hnot_dvd : ¬ 2 ^ e ∣ Nat.choose (2 * m) m := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hc_ne, hval]
    omega
  have hmod_pos : 0 < Nat.choose (2 * m) m % 2 ^ e :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
  refine ⟨hmod_pos, ?_⟩
  have hgcd_mod : Nat.gcd (Nat.choose (2 * m) m % 2 ^ e) (2 ^ e) =
      Nat.gcd (Nat.choose (2 * m) m) (2 ^ e) := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  rw [hgcd_mod]
  have hdvd : 2 ^ m.popcount ∣ Nat.choose (2 * m) m := by
    rw [← hval]
    exact Nat.ordProj_dvd _ 2
  obtain ⟨r, hr⟩ := hdvd
  have htwo_not_dvd_r : ¬ 2 ∣ r := by
    intro h2r
    obtain ⟨s, rfl⟩ := h2r
    have hdvd_succ : 2 ^ (m.popcount + 1) ∣ Nat.choose (2 * m) m := by
      refine ⟨s, ?_⟩
      rw [hr, pow_succ]
      ring
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hc_ne, hval] at hdvd_succ
    omega
  have hcop : Nat.Coprime r (2 ^ (e - m.popcount)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr htwo_not_dvd_r).symm).pow_right _
  have hpow : 2 ^ e = 2 ^ m.popcount * 2 ^ (e - m.popcount) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt he)]
  rw [hr, hpow, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private theorem geom_sum_shift_mul (z a r m : ℕ) (hz : 1 ≤ z) :
    (z ^ a - 1) * (∑ i ∈ Finset.range (m + 1), z ^ (r + a * (m - i))) + z ^ r =
      z ^ (r + a * (m + 1)) := by
  have hza : 1 ≤ z ^ a := Nat.one_le_pow a z hz
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self, mul_zero, add_zero, mul_one]
    zify [hza]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [mul_add, add_right_comm, ih]
    have hexp : r + a * (m + 1 + 1) = a + (r + a * (m + 1)) := by ring
    rw [hexp, pow_add]
    zify [hza]
    ring

private theorem two_pow_ge_add_two {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h2 : 2 ≤ n
    · have := ih h2; rw [pow_succ]; omega
    · have hn1 : n = 1 := by omega
      subst hn1
      decide

private theorem card_filter_dvd_mul_range {α β : ℕ} (hα : 1 ≤ α) :
    ((Finset.range (α + 1)).filter fun j ↦ α ∣ β * j).card = Nat.gcd α β + 1 := by
  set g := Nat.gcd α β
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left β hα
  set α' := α / g
  set β' := β / g
  have hα' : g * α' = α := Nat.mul_div_cancel' (Nat.gcd_dvd_left α β)
  have hβ' : g * β' = β := Nat.mul_div_cancel' (Nat.gcd_dvd_right α β)
  have hα'_pos : 0 < α' := Nat.div_pos (Nat.le_of_dvd hα (Nat.gcd_dvd_left α β)) hg_pos
  have hcop : Nat.Coprime α' β' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hset : ((Finset.range (α + 1)).filter fun j ↦ α ∣ β * j) =
      (Finset.range (g + 1)).image (· * α') := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hdvd⟩
      have hdvd' : α' ∣ β' * j := by
        rw [← hα', ← hβ', mul_assoc] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd
      obtain ⟨k, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd'
      refine ⟨k, ?_, mul_comm k α'⟩
      have hle : k * α' ≤ g * α' := by
        rw [mul_comm, hα']
        omega
      have hk : k ≤ g := Nat.le_of_mul_le_mul_right hle hα'_pos
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ?_⟩
      · have hle : k * α' ≤ g * α' := Nat.mul_le_mul_right α' (by omega)
        rw [hα'] at hle
        omega
      · refine ⟨β' * k, ?_⟩
        rw [← hα', ← hβ']
        ring
  rw [hset, Finset.card_image_of_injective _ (mul_left_injective₀ hα'_pos.ne'), Finset.card_range]

private theorem gcd_arith_rem_lt {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hprod : 2 ≤ α * β) :
    let γ := α * β
    let z := 2 ^ γ
    (z ^ β - 1) * (∑ j ∈ Finset.range (α + 1), z ^ ((γ - β * j) % α)) + z ^ α <
      (z ^ α - 1) * (z ^ β - 1) := by
  dsimp only
  set γ := α * β
  set z := 2 ^ γ
  have hz4 : 4 ≤ z := by
    have : 2 ^ 2 ≤ 2 ^ γ := Nat.pow_le_pow_right (by omega) hprod
    omega
  have hz1 : 1 ≤ z := by omega
  let r : ℕ → ℕ := fun j ↦ (γ - β * j) % α
  set R₁ := ∑ j ∈ Finset.range (α + 1), z ^ r j
  have hr0 : r 0 = 0 := by simp [r, γ]
  have hrα : r α = 0 := by
    dsimp only [r, γ]
    rw [mul_comm β α, Nat.sub_self, Nat.zero_mod]
  have hR₁_le : R₁ ≤ 2 + (α - 1) * z ^ (α - 1) := by
    dsimp only [R₁]
    rw [Finset.sum_range_succ, hrα, pow_zero]
    have hα_eq : α = (α - 1) + 1 := by omega
    conv_lhs => enter [1, 1]; rw [hα_eq]
    rw [Finset.sum_range_succ', hr0, pow_zero]
    have hmid : ∑ j ∈ Finset.range (α - 1), z ^ r (j + 1) ≤ (α - 1) * z ^ (α - 1) := by
      calc
        ∑ j ∈ Finset.range (α - 1), z ^ r (j + 1)
          ≤ ∑ _j ∈ Finset.range (α - 1), z ^ (α - 1) :=
            Finset.sum_le_sum fun j _ ↦
              Nat.pow_le_pow_right hz1 (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega)))
        _ = (α - 1) * z ^ (α - 1) := by simp
    omega
  by_cases hα1 : α = 1
  · subst hα1
    have hβ2 : 2 ≤ β := by omega
    have hR₁2 : R₁ ≤ 2 := by simpa using hR₁_le
    have hzβ_gt : z + 1 < z ^ β := by
      have hsq : z ^ 2 ≤ z ^ β := Nat.pow_le_pow_right hz1 hβ2
      nlinarith
    have hstep1 : (z ^ β - 1) * R₁ + z ≤ (z ^ β - 1) * 2 + z := by nlinarith
    have hstep2 : (z ^ β - 1) * 2 + z < (z ^ β - 1) * 3 := by omega
    have hstep3 : (z ^ β - 1) * 3 ≤ (z - 1) * (z ^ β - 1) := by
      rw [mul_comm _ 3]
      exact Nat.mul_le_mul_right _ (by omega)
    simpa [pow_one] using lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 hstep3)
  · have hα2 : 2 ≤ α := by omega
    have h2α : α + 2 ≤ z :=
      (two_pow_ge_add_two hα2).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right α hβ))
    have hz_pow_ge : z ≤ z ^ (α - 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right hz1 (show 1 ≤ α - 1 by omega)
    have h3_ge : 3 ≤ 3 * z ^ (α - 1) := by omega
    have hpow : z * z ^ (α - 1) = z ^ α := by
      rw [← pow_succ', Nat.sub_add_cancel hα]
    have hsum_R₁ : R₁ + (3 * z ^ (α - 1) - 3) ≤ z ^ α - 1 := by
      have hmul : (α - 1 + 3) * z ^ (α - 1) ≤ z ^ α :=
        hpow ▸ Nat.mul_le_mul_right _ (by omega)
      have hza1 : 1 ≤ z ^ α := Nat.one_le_pow α z hz1
      zify [h3_ge, hza1]
      have hmul' : (((α - 1 : ℕ) : ℤ) + 3) * (z ^ (α - 1) : ℤ) ≤ (z ^ α : ℤ) := by
        exact_mod_cast hmul
      have hR₁' : (R₁ : ℤ) ≤ 2 + ((α - 1 : ℕ) : ℤ) * (z ^ (α - 1) : ℤ) := by
        exact_mod_cast hR₁_le
      linarith
    have htail_lt : z ^ α < (z ^ β - 1) * (3 * z ^ (α - 1) - 3) := by
      have hzβ_ge : z - 1 ≤ z ^ β - 1 := by
        have : z ≤ z ^ β := by simpa [pow_one] using Nat.pow_le_pow_right hz1 hβ
        omega
      have hstrict : z ^ α < (z - 1) * (3 * z ^ (α - 1) - 3) := by
        zify [hz1, h3_ge]
        have hpow' : (z : ℤ) * (z ^ (α - 1) : ℤ) = (z ^ α : ℤ) := by exact_mod_cast hpow
        have hz_ge' : (z : ℤ) ≤ (z ^ (α - 1) : ℤ) := by exact_mod_cast hz_pow_ge
        nlinarith
      exact lt_of_lt_of_le hstrict (Nat.mul_le_mul_right _ hzβ_ge)
    have hmul_le : (z ^ β - 1) * R₁ + (z ^ β - 1) * (3 * z ^ (α - 1) - 3) ≤
        (z ^ β - 1) * (z ^ α - 1) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ hsum_R₁
    rw [mul_comm (z ^ α - 1) (z ^ β - 1)]
    omega

/-- Arithmetic-term formula for the greatest common divisor of positive integers `α, β` with
`2 ≤ α * β`. -/
theorem gcd_eq_arith_term {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hprod : 2 ≤ α * β) :
    let γ := α * β
    1 ≤ (2 ^ (γ * (γ + α + β)) / ((2 ^ (γ * α) - 1) * (2 ^ (γ * β) - 1))) % 2 ^ γ ∧
      Nat.gcd α β =
        (2 ^ (γ * (γ + α + β)) / ((2 ^ (γ * α) - 1) * (2 ^ (γ * β) - 1))) % 2 ^ γ - 1 := by
  dsimp only
  set γ := α * β
  set z := 2 ^ γ
  have hz1 : 1 ≤ z := Nat.one_le_pow γ 2 (by omega)
  let I : ℕ → ℕ := fun j ↦ (γ - β * j) / α
  let r : ℕ → ℕ := fun j ↦ (γ - β * j) % α
  let S : ℕ := ∑ j ∈ Finset.range (α + 1),
      ∑ i ∈ Finset.range (I j + 1), z ^ (r j + α * (I j - i))
  let R₁ : ℕ := ∑ j ∈ Finset.range (α + 1), z ^ r j
  have hT_eq : (z ^ α - 1) * S + R₁ =
      ∑ j ∈ Finset.range (α + 1), z ^ (α + β * (α - j)) := by
    dsimp only [S, R₁]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [geom_sum_shift_mul z α (r j) (I j) hz1]
    congr 1
    have hdm : r j + α * I j = γ - β * j := by
      dsimp only [r, I]
      rw [add_comm]
      exact Nat.div_add_mod (γ - β * j) α
    have hsub : γ - β * j = β * (α - j) := by
      dsimp only [γ]
      rw [Nat.mul_sub_left_distrib, mul_comm α β]
    rw [mul_add, mul_one]
    omega
  have hdiv_eq :
      2 ^ (γ * (γ + α + β)) =
        (2 ^ (γ * α) - 1) * (2 ^ (γ * β) - 1) * S + ((z ^ β - 1) * R₁ + z ^ α) := by
    have h1 : (z ^ β - 1) * ((z ^ α - 1) * S + R₁) + z ^ α = z ^ (α + β * (α + 1)) :=
      hT_eq.symm ▸ geom_sum_shift_mul z β α α hz1
    have hexp : α + β * (α + 1) = γ + α + β := by dsimp only [γ]; ring
    rw [hexp] at h1
    simp only [z, ← pow_mul] at h1 ⊢
    linarith
  have hD_pos : 0 < (2 ^ (γ * α) - 1) * (2 ^ (γ * β) - 1) := by
    have h1 : 1 < 2 ^ (γ * α) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have h2 : 1 < 2 ^ (γ * β) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by nlinarith))
    exact Nat.mul_pos (by omega) (by omega)
  have hrem_lt : (z ^ β - 1) * R₁ + z ^ α < (2 ^ (γ * α) - 1) * (2 ^ (γ * β) - 1) := by
    have hlt := gcd_arith_rem_lt hα hβ hprod
    dsimp only at hlt
    change (z ^ β - 1) * R₁ + z ^ α < (z ^ α - 1) * (z ^ β - 1) at hlt
    simpa only [z, ← pow_mul] using hlt
  have hquot : 2 ^ (γ * (γ + α + β)) / ((2 ^ (γ * α) - 1) * (2 ^ (γ * β) - 1)) = S := by
    rw [hdiv_eq, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
  rw [hquot]
  have hS_split : S =
      (∑ j ∈ Finset.range (α + 1), ∑ i ∈ Finset.range (I j), z ^ (r j + α * (I j - i))) + R₁ := by
    dsimp only [S, R₁]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, add_zero]
  have hdvd_first : z ∣
      ∑ j ∈ Finset.range (α + 1), ∑ i ∈ Finset.range (I j), z ^ (r j + α * (I j - i)) := by
    refine Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpos : 0 < α * (I j - i) := Nat.mul_pos hα (by omega)
    exact dvd_pow_self z (by omega)
  have hR₁_split : R₁ =
      ((Finset.range (α + 1)).filter fun j ↦ r j = 0).card +
        ∑ j ∈ (Finset.range (α + 1)).filter fun j ↦ r j ≠ 0, z ^ r j := by
    dsimp only [R₁]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (α + 1)) (fun j ↦ r j = 0)]
    congr 1
    calc
      ∑ j ∈ (Finset.range (α + 1)).filter fun j ↦ r j = 0, z ^ r j
        = ∑ _j ∈ (Finset.range (α + 1)).filter fun j ↦ r j = 0, 1 :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, pow_zero]
      _ = ((Finset.range (α + 1)).filter fun j ↦ r j = 0).card := by simp
  have hdvd_second : z ∣ ∑ j ∈ (Finset.range (α + 1)).filter fun j ↦ r j ≠ 0, z ^ r j :=
    Finset.dvd_sum fun j hj ↦ dvd_pow_self z (Finset.mem_filter.mp hj).2
  have hfilter_eq : ((Finset.range (α + 1)).filter fun j ↦ r j = 0) =
      ((Finset.range (α + 1)).filter fun j ↦ α ∣ β * j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, r, γ]
    refine and_congr_right fun hj ↦ ?_
    have hbj : β * j ≤ α * β := by
      rw [mul_comm α β]
      exact Nat.mul_le_mul_left β (by omega)
    rw [← Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hsub
      have hall : α ∣ α * β := dvd_mul_right α β
      rw [← Nat.sub_add_cancel hbj] at hall
      exact (Nat.dvd_add_right hsub).mp hall
    · exact fun hbj_dvd ↦ Nat.dvd_sub (dvd_mul_right α β) hbj_dvd
  have hcard : ((Finset.range (α + 1)).filter fun j ↦ r j = 0).card = Nat.gcd α β + 1 := by
    rw [hfilter_eq, card_filter_dvd_mul_range hα]
  obtain ⟨q₁, hq₁⟩ := hdvd_first
  obtain ⟨q₂, hq₂⟩ := hdvd_second
  have hS_form : S = (Nat.gcd α β + 1) + z * (q₁ + q₂) := by
    rw [hS_split, hR₁_split, hcard, hq₁, hq₂]
    ring
  have hgcd_lt : Nat.gcd α β + 1 < z := by
    have hg_le : Nat.gcd α β ≤ α := Nat.gcd_le_left β hα
    have hα_le : α ≤ γ := Nat.le_mul_of_pos_right α hβ
    have h2γ : γ + 2 ≤ z := two_pow_ge_add_two hprod
    omega
  have hS_mod : S % z = Nat.gcd α β + 1 := by
    rw [hS_form, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgcd_lt]
  change 1 ≤ S % z ∧ Nat.gcd α β = S % z - 1
  omega

/-- Extraction of the exponent `ν < e` from `2 ^ ν` via `((2 ^ ν) ^ e % u ^ 2) / u = ν`, where
`u = 2 ^ e - 1` and `2 ≤ e`. -/
theorem valuation_extract_eq {e ν : ℕ} (he : 2 ≤ e) (hν : ν < e) :
    let u := 2 ^ e - 1
    ((2 ^ ν) ^ e % u ^ 2) / u = ν := by
  dsimp only
  set u := 2 ^ e - 1
  have h2e : 4 ≤ 2 ^ e := by
    have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
    omega
  have hu3 : 3 ≤ u := by omega
  have hu_add : u + 1 = 2 ^ e := Nat.sub_add_cancel (by omega)
  have hpow : (2 ^ ν) ^ e = (u + 1) ^ ν := by
    rw [← pow_mul, mul_comm, pow_mul, hu_add]
  have hexp : ∀ n : ℕ, ∃ q : ℕ, (u + 1) ^ n = u ^ 2 * q + (1 + n * u) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨(u + 1) * q + n, by rw [pow_succ', hq]; ring⟩
  obtain ⟨q, hq⟩ := hexp ν
  have hν_le_u : ν + 1 ≤ u := by have := two_pow_ge_add_two he; omega
  have hlt : 1 + ν * u < u ^ 2 := by
    have : (ν + 1) * u ≤ u * u := Nat.mul_le_mul_right u hν_le_u
    nlinarith
  rw [hpow, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, add_comm 1 (ν * u), mul_comm ν u,
    Nat.mul_add_div (by omega : 0 < u), Nat.div_eq_of_lt (by omega : 1 < u), add_zero]

/-! ### Algebraic cell packing identities -/

private theorem momentSum_cast_int (i Q : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (momentSum i Q (K - 1) : ℤ) = ∑ j ∈ Finset.range K, (j : ℤ) ^ i * (Q : ℤ) ^ j := by
  rw [momentSum_def, Nat.sub_add_cancel hK]
  push_cast
  rfl

/-- Exact moment evaluation of the signed cell packing over `Finset.range K × Finset.range K`,
together with exactness of the natural-number subtraction `(P + 2) * U₀ - U₂`, for `1 ≤ K` and
`(K - 1) ^ 2 < 2 ^ w`. -/
theorem signedPacking_eq_moments {K w : ℕ} (d Qx Qy : ℕ) (hK : 1 ≤ K)
    (hP : (K - 1) ^ 2 < 2 ^ w) :
    let P := 2 ^ w
    let U₀ := momentSum 0 Qx (K - 1)
    let U₂ := momentSum 2 Qx (K - 1)
    let V₀ := momentSum 0 Qy (K - 1)
    let V₂ := momentSum 2 Qy (K - 1)
    U₂ ≤ (P + 2) * U₀ ∧
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K,
          Qx ^ x * Qy ^ y *
            (((P : ℤ) - 1) *
              ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2))).toNat =
        (P - 1) * (V₀ * ((P + 2) * U₀ - U₂) + U₀ * (d * V₂)) := by
  dsimp only
  set P := 2 ^ w
  set U₀ := momentSum 0 Qx (K - 1)
  set U₂ := momentSum 2 Qx (K - 1)
  set V₀ := momentSum 0 Qy (K - 1)
  set V₂ := momentSum 2 Qy (K - 1)
  have hP1 : 1 ≤ P := Nat.one_le_pow w 2 (by omega)
  have hsub : U₂ ≤ (P + 2) * U₀ :=
    (momentSum_le_pow_mul_zero 2 Qx (K - 1)).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨hsub, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  have hU₀ : (U₀ : ℤ) = ∑ x ∈ Finset.range K, (Qx : ℤ) ^ x := by
    simpa [pow_zero, one_mul] using momentSum_cast_int 0 Qx hK
  have hU₂ : (U₂ : ℤ) = ∑ x ∈ Finset.range K, (x : ℤ) ^ 2 * (Qx : ℤ) ^ x :=
    momentSum_cast_int 2 Qx hK
  have hV₀ : (V₀ : ℤ) = ∑ y ∈ Finset.range K, (Qy : ℤ) ^ y := by
    simpa [pow_zero, one_mul] using momentSum_cast_int 0 Qy hK
  have hV₂ : (V₂ : ℤ) = ∑ y ∈ Finset.range K, (y : ℤ) ^ 2 * (Qy : ℤ) ^ y :=
    momentSum_cast_int 2 Qy hK
  have hlhs :
      ((∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K,
          Qx ^ x * Qy ^ y *
            (((P : ℤ) - 1) *
              ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2))).toNat : ℕ) : ℤ) =
        ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K,
          (Qx : ℤ) ^ x * (Qy : ℤ) ^ y *
            (((P : ℤ) - 1) * ((P : ℤ) + 2 - (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2)) := by
    push_cast
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mem_range] at hx
    have hx_sq : (x : ℤ) ^ 2 < (P : ℤ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hP
    have hnonneg :
        0 ≤ ((P : ℤ) - 1) * ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2)) := by
      have hdy : (0 : ℤ) ≤ (d : ℤ) * (y : ℤ) ^ 2 := by positivity
      exact mul_nonneg (by omega) (by linarith)
    rw [Int.toNat_of_nonneg hnonneg]
    ring
  rw [hlhs]
  have hterm : ∀ x y : ℕ,
      (Qx : ℤ) ^ x * (Qy : ℤ) ^ y *
          (((P : ℤ) - 1) * ((P : ℤ) + 2 - (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2)) =
        ((P : ℤ) - 1) *
          ((((P : ℤ) + 2) * (Qx : ℤ) ^ x - (x : ℤ) ^ 2 * (Qx : ℤ) ^ x) * (Qy : ℤ) ^ y +
            (Qx : ℤ) ^ x * ((d : ℤ) * ((y : ℤ) ^ 2 * (Qy : ℤ) ^ y))) := fun x y ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← hU₀, ← hU₂, ← hV₀, ← hV₂]
  zify [hP1, hsub]
  ring

/-- Exact moment evaluation of the squared cell packing over `Finset.range K × Finset.range K`,
together with exactness of both natural-number subtractions, for `1 ≤ K`, `1 ≤ d`, and
`d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem squaredPacking_eq_moments {K d w : ℕ} (Qx Qy : ℕ) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (hP : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let P := 2 ^ w
    let U₀ := momentSum 0 Qx (K - 1)
    let U₂ := momentSum 2 Qx (K - 1)
    let U₄ := momentSum 4 Qx (K - 1)
    let V₀ := momentSum 0 Qy (K - 1)
    let V₂ := momentSum 2 Qy (K - 1)
    let V₄ := momentSum 4 Qy (K - 1)
    U₄ ≤ P * U₀ ∧
      U₀ * (2 * (d * V₂) + d ^ 2 * V₄) ≤ V₀ * (P * U₀ - U₄) + 2 * U₂ * (V₀ + d * V₂) ∧
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K,
          Qx ^ x * Qy ^ y *
            (((P : ℤ) - 1) *
              ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2)).toNat =
        (P - 1) *
          (V₀ * (P * U₀ - U₄) + 2 * U₂ * (V₀ + d * V₂) - U₀ * (2 * (d * V₂) + d ^ 2 * V₄)) := by
  dsimp only
  set P := 2 ^ w
  set U₀ := momentSum 0 Qx (K - 1)
  set U₂ := momentSum 2 Qx (K - 1)
  set U₄ := momentSum 4 Qx (K - 1)
  set V₀ := momentSum 0 Qy (K - 1)
  set V₂ := momentSum 2 Qy (K - 1)
  set V₄ := momentSum 4 Qy (K - 1)
  have hP1 : 1 ≤ P := Nat.one_le_pow w 2 (by omega)
  have hsub1 : U₄ ≤ P * U₀ := by
    have hK4 : (K - 1) ^ 4 ≤ P := by
      have h1 : (K - 1) ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : K ^ 4 ≤ d ^ 2 * K ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact (momentSum_le_pow_mul_zero 4 Qx (K - 1)).trans (Nat.mul_le_mul_right _ hK4)
  have hU₀ : (U₀ : ℤ) = ∑ x ∈ Finset.range K, (Qx : ℤ) ^ x := by
    simpa [pow_zero, one_mul] using momentSum_cast_int 0 Qx hK
  have hU₂ : (U₂ : ℤ) = ∑ x ∈ Finset.range K, (x : ℤ) ^ 2 * (Qx : ℤ) ^ x :=
    momentSum_cast_int 2 Qx hK
  have hU₄ : (U₄ : ℤ) = ∑ x ∈ Finset.range K, (x : ℤ) ^ 4 * (Qx : ℤ) ^ x :=
    momentSum_cast_int 4 Qx hK
  have hV₀ : (V₀ : ℤ) = ∑ y ∈ Finset.range K, (Qy : ℤ) ^ y := by
    simpa [pow_zero, one_mul] using momentSum_cast_int 0 Qy hK
  have hV₂ : (V₂ : ℤ) = ∑ y ∈ Finset.range K, (y : ℤ) ^ 2 * (Qy : ℤ) ^ y :=
    momentSum_cast_int 2 Qy hK
  have hV₄ : (V₄ : ℤ) = ∑ y ∈ Finset.range K, (y : ℤ) ^ 4 * (Qy : ℤ) ^ y :=
    momentSum_cast_int 4 Qy hK
  have hcell_pos : ∀ x ∈ Finset.range K, ∀ y ∈ Finset.range K,
      (1 : ℤ) ≤ (P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2 := by
    intro x hx y hy
    rw [Finset.mem_range] at hx hy
    have hupper : (x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2 ≤ (d : ℤ) * (K : ℤ) ^ 2 := by
      have hx2 : (x : ℤ) ^ 2 ≤ (K : ℤ) ^ 2 := by nlinarith
      have hdy : (0 : ℤ) ≤ (d : ℤ) * (y : ℤ) ^ 2 := by positivity
      nlinarith
    have hlower : -((d : ℤ) * (K : ℤ) ^ 2) ≤ (x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2 := by
      have hy1 : (y : ℤ) ≤ (K : ℤ) - 1 := by omega
      have hy2 : (y : ℤ) ^ 2 ≤ ((K : ℤ) - 1) ^ 2 := by nlinarith
      have hdK : 1 + (d : ℤ) * ((K : ℤ) - 1) ^ 2 ≤ (d : ℤ) * (K : ℤ) ^ 2 := by nlinarith
      have hx0 : (0 : ℤ) ≤ (x : ℤ) ^ 2 := by positivity
      nlinarith
    have hsq : ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2 ≤ ((d : ℤ) * (K : ℤ) ^ 2) ^ 2 := by
      nlinarith
    have hP' : ((d : ℤ) * (K : ℤ) ^ 2) ^ 2 ≤ (P : ℤ) := by
      have : (d ^ 2 * K ^ 4 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP
      linarith
    linarith
  have hinner_sum :
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K,
          (Qx : ℤ) ^ x * (Qy : ℤ) ^ y *
            ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2) =
        (V₀ : ℤ) * ((P : ℤ) * (U₀ : ℤ) - (U₄ : ℤ)) +
          2 * (U₂ : ℤ) * ((V₀ : ℤ) + (d : ℤ) * (V₂ : ℤ)) -
          (U₀ : ℤ) * (2 * ((d : ℤ) * (V₂ : ℤ)) + (d : ℤ) ^ 2 * (V₄ : ℤ)) := by
    have hterm : ∀ x y : ℕ,
        (Qx : ℤ) ^ x * (Qy : ℤ) ^ y *
            ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2) =
          (((P : ℤ) * (Qx : ℤ) ^ x - (x : ℤ) ^ 4 * (Qx : ℤ) ^ x) * (Qy : ℤ) ^ y +
            (2 * ((x : ℤ) ^ 2 * (Qx : ℤ) ^ x)) *
              ((Qy : ℤ) ^ y + (d : ℤ) * ((y : ℤ) ^ 2 * (Qy : ℤ) ^ y))) -
            (Qx : ℤ) ^ x *
              (2 * ((d : ℤ) * ((y : ℤ) ^ 2 * (Qy : ℤ) ^ y)) +
                (d : ℤ) ^ 2 * ((y : ℤ) ^ 4 * (Qy : ℤ) ^ y)) := fun x y ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hU₀, ← hU₂, ← hU₄, ← hV₀, ← hV₂, ← hV₄]
    ring
  have hinner_nonneg :
      (0 : ℤ) ≤
        (V₀ : ℤ) * ((P : ℤ) * (U₀ : ℤ) - (U₄ : ℤ)) +
          2 * (U₂ : ℤ) * ((V₀ : ℤ) + (d : ℤ) * (V₂ : ℤ)) -
          (U₀ : ℤ) * (2 * ((d : ℤ) * (V₂ : ℤ)) + (d : ℤ) ^ 2 * (V₄ : ℤ)) := by
    rw [← hinner_sum]
    exact Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
      mul_nonneg (by positivity) (by linarith [hcell_pos x hx y hy])
  have hsub2 : U₀ * (2 * (d * V₂) + d ^ 2 * V₄) ≤ V₀ * (P * U₀ - U₄) + 2 * U₂ * (V₀ + d * V₂) := by
    zify [hsub1]
    linarith
  refine ⟨hsub1, hsub2, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  have hlhs :
      ((∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K,
          Qx ^ x * Qy ^ y *
            (((P : ℤ) - 1) *
              ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2)).toNat : ℕ) : ℤ) =
        ((P : ℤ) - 1) *
          ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K,
            (Qx : ℤ) ^ x * (Qy : ℤ) ^ y *
              ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2) := by
    push_cast
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hnonneg :
        0 ≤ ((P : ℤ) - 1) * ((P : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2) :=
      mul_nonneg (by omega) (by linarith [hcell_pos x hx y hy])
    rw [Int.toNat_of_nonneg hnonneg]
    ring
  rw [hlhs, hinner_sum]
  zify [hP1, hsub1, hsub2]

end Papers.arxiv_2609_28649

