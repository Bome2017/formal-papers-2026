module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14314.NegQuarterRate

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Motivating and Multiparameter `q`-Analogues of Convergence Rate `-1/4`

This module formalizes under standard Lean axioms all explicit `q`-analogues associated with the
`-1/4` convergence-rate transformation (`theoremnegquart_alg` / `theoremnegquart`) in John M.
Campbell's paper *"The construction of $q$-analogues via $_3\phi_2$-series and $q$-difference
equations"* (`arXiv:2602.14314v1`):

1. **Adamchik--Wagon BBP-type `q`-analogue (`qAnalogue_adamchik_wagon_bbp`)**: exterior-disk
   `q`-analogue (`1 < ‖q‖`) of `π = ∑_{n≥0} (-1/4)^n (2/(4n+1) + 2/(4n+2) + 1/(4n+3))` over any
   complete normed field `𝕜`, proved by specializing `theoremnegquart_alg` at
   `(α, β, γ, δ) = (q, q, q^3, q^2)` in base `q^2`.
2. **Catalan, `π^2`, and `√3` `q`-analogues (`qAnalogue_chu_zhang_85`, `qAnalogue_chu_ex10`,
   `qAnalogue_chu_ex11_first`, `qAnalogue_chu_ex11_second`, `qAnalogue_chu_ex12`)**: explicit
   normed-field `q`-identities on `1 < ‖q‖` for Chu--Zhang's `18 G` series, Chu's `2 π^2 / 3`
   series, both `q`-analogues of Chu's `3 π^2 / 8` series, and Chu's `64 √3 / 3` series.
3. **Real-base `q`-specializations (`qAnalogue_ex13` -- `qAnalogue_ex22`)**: exterior-disk
   `q`-analogues (`1 < q : ℝ`) for all ten remaining rational parameter tuples `(a, b, c, d)` in
   the `-1/4` convergence-rate section.

## Main declarations

* `Papers.arxiv_2602_14314.qAnalogue_adamchik_wagon_bbp`
* `Papers.arxiv_2602_14314.qAnalogue_chu_zhang_85`
* `Papers.arxiv_2602_14314.qAnalogue_chu_ex10`
* `Papers.arxiv_2602_14314.qAnalogue_chu_ex11_first`
* `Papers.arxiv_2602_14314.qAnalogue_chu_ex11_second`
* `Papers.arxiv_2602_14314.qAnalogue_chu_ex12`
* `Papers.arxiv_2602_14314.qAnalogue_ex13` .. `Papers.arxiv_2602_14314.qAnalogue_ex22`

## Source correspondence

* `qaccelerateV238.tex`:
  - Section 3.5 (lines 681--694, Adamchik--Wagon BBP `q`-analogue):
    `qAnalogue_adamchik_wagon_bbp`.
  - Section 4.2, Example 9 (lines 997--1014): `qAnalogue_chu_zhang_85`.
  - Section 4.2, Example 10 (`\label{20251q129wwww411qqqqqqqqqqqqq103AM1A}`, lines 1027--1038):
    `qAnalogue_chu_ex10`.
  - Section 4.2, Example 11 (`\label{20q25q1qq12q9wrwrrwwr4r1e1e1e0e3wAwqM1qA}`, lines
    1050--1089): `qAnalogue_chu_ex11_first`, `qAnalogue_chu_ex11_second`.
  - Section 4.2, Example 12 (lines 1091--1118): `qAnalogue_chu_ex12`.
  - Section 4.2, Examples 13--22 (lines 1132--1274): `qAnalogue_ex13` -- `qAnalogue_ex22`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

/-! ### Part 1: Explicit Normed-Field `q`-Analogues on `1 < ‖q‖` -/

section DisplayedNegQuarterQAnalogues

private lemma one_sub_pow_ne_zero_of_one_lt_norm' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : 1 - q ^ m ≠ 0 := by
  intro h0
  have heq : q ^ m = 1 := by linear_combination -h0
  have hnorm : ‖q ^ m‖ = 1 := by rw [heq, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hq hm.ne']

private lemma one_add_pow_ne_zero_of_one_lt_norm {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : 1 + q ^ m ≠ 0 := by
  intro h0
  have heq : q ^ m = -1 := by linear_combination h0
  have hnorm : ‖q ^ m‖ = 1 := by rw [heq, norm_neg, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hq hm.ne']

private lemma pow_sub_one_ne_zero_of_one_lt_norm {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : q ^ m - 1 ≠ 0 := fun h0 ↦
  one_sub_pow_ne_zero_of_one_lt_norm' hq hm (by linear_combination -h0)

private lemma pow_add_one_ne_zero_of_one_lt_norm {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : q ^ m + 1 ≠ 0 := fun h0 ↦
  one_add_pow_ne_zero_of_one_lt_norm hq hm (by linear_combination h0)

private lemma qPochhammer_pow_ne_zero' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {a s : ℕ} (ha : 0 < a) (n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  apply one_sub_pow_ne_zero_of_one_lt_norm' hq (Nat.add_pos_left ha (s * j))
  rw [pow_add, pow_mul, hj, sub_self]

private lemma qPochhammer_pow_shift_mul {R : Type*} [CommRing R] (q : R) (a s n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n * (1 - q ^ (s * n + a)) =
      (1 - q ^ a) * TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n := by
  have hk := TauCeti.qPochhammer_succ (q ^ a) (q ^ s) n
  have hl := TauCeti.qPochhammer_succ_left (q ^ a) (q ^ s) n
  rw [← pow_mul, ← pow_add, add_comm a (s * n)] at hk
  rw [← pow_add] at hl
  exact hk.symm.trans hl

private lemma qPochhammer_pow_div_shift {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {a s : ℕ} (ha : 0 < a) (n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n / TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n =
      (1 - q ^ a) / (1 - q ^ (s * n + a)) := by
  have hd1 : TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n ≠ 0 :=
    qPochhammer_pow_ne_zero' hq (Nat.add_pos_left ha s) n
  have hd2 : 1 - q ^ (s * n + a) ≠ 0 :=
    one_sub_pow_ne_zero_of_one_lt_norm' hq (Nat.add_pos_right (s * n) ha)
  rw [div_eq_div_iff hd1 hd2]
  exact qPochhammer_pow_shift_mul q a s n

private lemma two_mul_choose_two_add_two_mul (n : ℕ) :
    2 * n.choose 2 + 2 * n = n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    calc
      2 * (n + n.choose 2) + 2 * (n + 1) = (2 * n.choose 2 + 2 * n) + 2 * n + 2 := by ring
      _ = (n ^ 2 + n) + 2 * n + 2 := by rw [ih]
      _ = (n + 1) ^ 2 + (n + 1) := by ring

private lemma pow_mul_add_eq {R : Type*} [Monoid R] (q : R) (k n r : ℕ) :
    q ^ (k * n + r) = (q ^ n) ^ k * q ^ r := by
  rw [pow_add, mul_comm k n, pow_mul]

private lemma pow_mul_eq' {R : Type*} [Monoid R] (q : R) (k n : ℕ) :
    q ^ (k * n) = (q ^ n) ^ k := by
  rw [mul_comm k n, pow_mul]

private def negQuarterPolyPow {R : Type*} [CommRing R] (a b c d s : ℕ) (q : R) (n : ℕ) : R :=
  let X := (q ^ n) ^ s;
  -q ^ (a + b + c + d) * X ^ 3 - q ^ (a + b + c + d + s) * X ^ 3 +
    q ^ (a + b + c + 2 * d) * X ^ 5 - q ^ (a + b + 2 * d + s) * X ^ 4 +
    q ^ (2 * a + b + s) + q ^ (a + c + 2 * d + s) * X ^ 4 -
    q ^ (2 * a + d + s) * X + q ^ (a + 2 * d + s) * X ^ 3 +
    q ^ (b + c + 2 * d + s) * X ^ 5 - q ^ (c + 2 * d + s) * X ^ 4 +
    q ^ (2 * c + 2 * d) * X ^ 5 - q ^ (2 * c + 3 * d) * X ^ 7

private lemma qPochhammer_four_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : 1 < ‖q‖)
    {a b c d s t n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n ≠ 0 ∧
      TauCeti.qPochhammer (q ^ b) (q ^ s) n ≠ 0 ∧
      TauCeti.qPochhammer (q ^ c) (q ^ s) n ≠ 0 ∧
      TauCeti.qPochhammer (q ^ d) (q ^ s) n ≠ 0 ∧
      TauCeti.qPochhammer (q ^ t) (q ^ 2) n ≠ 0 := by
  exact ⟨qPochhammer_pow_ne_zero' hq ha n, qPochhammer_pow_ne_zero' hq hb n,
    qPochhammer_pow_ne_zero' hq hc n, qPochhammer_pow_ne_zero' hq hd n,
    qPochhammer_pow_ne_zero' hq ht n⟩

private lemma pow_div_pow_eq {𝕜 : Type*} [Field 𝕜] {q : 𝕜} (hq0 : q ≠ 0) {u v : ℕ}
    (huv : v ≤ u) : q ^ u / q ^ v = q ^ (u - v) := by
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel huv, pow_add]
  exact mul_div_cancel_right₀ (q ^ (u - v)) (pow_ne_zero v hq0)

private lemma theoremnegquart_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (a b c d s : ℕ) (hq : 1 < ‖q‖)
    (hcond : 0 < s ∧ 0 < c ∧ 0 < d ∧ a ≤ c ∧ a ≤ d ∧ b ≤ d ∧ a ≤ b + s ∧ a + b + s < c + d) :
    HasSum (fun n : ℕ ↦
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (s * n.choose 2 + (b + s - a) * n) *
        (TauCeti.qPochhammer (q ^ (d - a)) (q ^ (2 * s)) n *
          TauCeti.qPochhammer (q ^ (d + s - a)) (q ^ (2 * s)) n /
          (TauCeti.qPochhammer (q ^ (d + s)) (q ^ (2 * s)) n *
            TauCeti.qPochhammer (q ^ (d + 2 * s)) (q ^ (2 * s)) n *
            TauCeti.qPochhammer (q ^ (c + d + s - (a + b))) (q ^ (2 * s)) n *
            TauCeti.qPochhammer (q ^ (c + d + 2 * s - (a + b))) (q ^ (2 * s)) n)) *
        (TauCeti.qPochhammer (q ^ b) (q ^ s) n *
          TauCeti.qPochhammer (q ^ (c - a)) (q ^ s) n *
          TauCeti.qPochhammer (q ^ (d - b)) (q ^ s) n /
          TauCeti.qPochhammer (q ^ c) (q ^ s) n) *
        negQuarterPolyPow a b c d s q n)
      ((1 - q ^ d) * (q ^ (c + d) - q ^ (a + b)) * (q ^ (c + d) - q ^ (a + b + s)) *
        ∑' k : ℕ, (TauCeti.qPochhammer (q ^ a) (q ^ s) k *
          TauCeti.qPochhammer (q ^ b) (q ^ s) k /
          (TauCeti.qPochhammer (q ^ c) (q ^ s) k *
            TauCeti.qPochhammer (q ^ d) (q ^ s) k)) * q ^ (s * k)) := by
  rcases hcond with ⟨hs, hc, hd, hac, had, hbd, habs, habcd_lt⟩
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqs_norm : 1 < ‖q ^ s‖ := by rw [norm_pow]; exact one_lt_pow₀ hq hs.ne'
  have habcd : ‖q ^ a * q ^ b * q ^ s‖ < ‖q ^ c * q ^ d‖ := by
    rw [← pow_add, ← pow_add, ← pow_add, norm_pow, norm_pow]
    exact pow_lt_pow_right₀ hq habcd_lt
  have hqc : ∀ m : ℕ, 1 - q ^ c * (q ^ s) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]
    exact one_sub_pow_ne_zero_of_one_lt_norm' hq (Nat.add_pos_left hc _)
  have hqd : ∀ m : ℕ, 1 - q ^ d * (q ^ s) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]
    exact one_sub_pow_ne_zero_of_one_lt_norm' hq (Nat.add_pos_left hd _)
  have hthm := theoremnegquart_alg (α := q ^ a) (β := q ^ b) (γ := q ^ c) (δ := q ^ d)
    (q := q ^ s) hqs_norm habcd (pow_ne_zero a hq0) (pow_ne_zero b hq0) hqc hqd
  rw [phi32_self_eq_tsum (q ^ a) (q ^ b) (q ^ c) (q ^ d) hqs_norm] at hthm
  have htsum : (∑' k : ℕ, (TauCeti.qPochhammer (q ^ a) (q ^ s) k *
        TauCeti.qPochhammer (q ^ b) (q ^ s) k /
        (TauCeti.qPochhammer (q ^ c) (q ^ s) k *
          TauCeti.qPochhammer (q ^ d) (q ^ s) k)) * (q ^ s) ^ k) =
      ∑' k : ℕ, (TauCeti.qPochhammer (q ^ a) (q ^ s) k *
        TauCeti.qPochhammer (q ^ b) (q ^ s) k /
        (TauCeti.qPochhammer (q ^ c) (q ^ s) k *
          TauCeti.qPochhammer (q ^ d) (q ^ s) k)) * q ^ (s * k) :=
    tsum_congr fun k ↦ by rw [← pow_mul]
  rw [htsum, ← pow_add q c d, ← pow_add q a b, ← pow_add q (a + b) s,
    show (q ^ s) ^ 2 = q ^ (2 * s) by rw [← pow_mul, mul_comm],
    pow_div_pow_eq hq0 had,
    show q ^ d * q ^ s / q ^ a = q ^ (d + s - a) by
      rw [← pow_add]; exact pow_div_pow_eq hq0 (had.trans (Nat.le_add_right d s)),
    ← pow_add q d s, ← pow_add q d (2 * s),
    show q ^ (c + d) * q ^ s / q ^ (a + b) = q ^ (c + d + s - (a + b)) by
      rw [← pow_add]; exact pow_div_pow_eq hq0 (by omega),
    show q ^ (c + d) * q ^ (2 * s) / q ^ (a + b) = q ^ (c + d + 2 * s - (a + b)) by
      rw [← pow_add]; exact pow_div_pow_eq hq0 (by omega),
    pow_div_pow_eq hq0 hac, pow_div_pow_eq hq0 hbd] at hthm
  refine hthm.congr_fun fun n ↦ ?_
  have hinv_c : ((q ^ s)⁻¹) ^ (n.choose 2) = (q⁻¹) ^ (s * n.choose 2) := by
    rw [← inv_pow, ← pow_mul]
  have habs_pow : (q ^ a / (q ^ b * q ^ s)) ^ n = (q⁻¹) ^ ((b + s - a) * n) := by
    have h1 : q ^ a / (q ^ b * q ^ s) = (q⁻¹) ^ (b + s - a) := by
      have hden : q ^ b * q ^ s = q ^ a * q ^ (b + s - a) := by
        rw [← pow_add, ← pow_add, show a + (b + s - a) = b + s by omega]
      rw [hden, inv_pow]
      field_simp [hq0]
    rw [h1, ← pow_mul]
  have hpoly : negQuarterPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) (q ^ s) n =
      (q⁻¹) ^ ((b + s - a) * n) * negQuarterPolyPow a b c d s q n := by
    rw [negQuarterPolyAlg_def, habs_pow]
    congr 1
    dsimp only [negQuarterPolyPow]
    have hp_rn : ∀ r : ℕ, (q ^ s) ^ (r * n) = ((q ^ n) ^ s) ^ r := fun r ↦ by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hp_rn1 : ∀ r : ℕ, (q ^ s) ^ (r * n + 1) = ((q ^ n) ^ s) ^ r * q ^ s := fun r ↦ by
      rw [pow_succ, hp_rn]
    rw [hp_rn 3, hp_rn1 3, hp_rn 5, hp_rn1 4, hp_rn1 5, hp_rn 7,
      show (q ^ s) ^ (n + 1) = (q ^ n) ^ s * q ^ s by
        rw [pow_succ, ← pow_mul, ← pow_mul, mul_comm s n]]
    rw [show 2 * a = a + a by omega, show 2 * c = c + c by omega,
      show 2 * d = d + d by omega, show 3 * d = d + d + d by omega]
    simp only [pow_add]
    ring
  rw [hinv_c, hpoly, pow_add (q⁻¹) (s * n.choose 2) ((b + s - a) * n)]
  ring

/-- Exterior-disk `q`-analogue (`1 < ‖q‖`) of the Adamchik--Wagon BBP-type formula
`π = ∑_{n≥0} (-1/4)^n (2/(4n+1) + 2/(4n+2) + 1/(4n+3))` over any complete normed field `𝕜`,
obtained from `theoremnegquart_alg` at `(α, β, γ, δ) = (q, q, q^3, q^2)` in base `q^2`. -/
theorem qAnalogue_adamchik_wagon_bbp {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    q * (1 - q ^ 2) *
        ∑' n : ℕ, q ^ (2 * n) *
          (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
          (1 / (1 - q ^ (2 * n + 1))) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2 + n) *
        (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammer (q ^ 6) (q ^ 4) n)) *
        ((1 - q ^ (6 * n + 4) - q ^ (8 * n + 3) - q ^ (8 * n + 4) +
            q ^ (10 * n + 5) + q ^ (12 * n + 6)) /
          ((1 - q ^ (4 * n + 1)) * (1 - q ^ (4 * n + 3)))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hthm := theoremnegquart_pow (q := q) 1 1 3 2 2 hq (by omega)
  simp only [pow_one] at hthm
  have hphi : (∑' k : ℕ, (TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k /
        (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)) *
        q ^ (2 * k)) =
      (1 - q) * ∑' n : ℕ, q ^ (2 * n) *
        (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
        (1 / (1 - q ^ (2 * n + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrat := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    simp only [pow_one] at hrat
    calc
      (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)) *
          q ^ (2 * n)
          = (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
              (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
              q ^ (2 * n) := by ring
      _ = _ := by rw [hrat]; ring
  rw [hphi] at hthm
  set C : 𝕜 := q ^ 5 * (1 - q) ^ 2 * (1 - q ^ 3)
  have h1q : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm' hq one_pos
  have h1q3 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
  have hC_ne : C ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hq0) (pow_ne_zero 2 h1q)) h1q3
  have hscale := hthm.mul_left C⁻¹
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2 + n) *
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
            (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammer (q ^ 6) (q ^ 4) n)) *
          ((1 - q ^ (6 * n + 4) - q ^ (8 * n + 3) - q ^ (8 * n + 4) +
              q ^ (10 * n + 5) + q ^ (12 * n + 6)) /
            ((1 - q ^ (4 * n + 1)) * (1 - q ^ (4 * n + 3)))) =
        C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (2 * n.choose 2 + (1 + 2 - 1) * n) *
          (TauCeti.qPochhammer (q ^ (2 - 1)) (q ^ (2 * 2)) n *
            TauCeti.qPochhammer (q ^ (2 + 2 - 1)) (q ^ (2 * 2)) n /
            (TauCeti.qPochhammer (q ^ (2 + 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (2 + 2 * 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 2 + 2 - (1 + 1))) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 2 + 2 * 2 - (1 + 1))) (q ^ (2 * 2)) n)) *
          (TauCeti.qPochhammer q (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (3 - 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (2 - 1)) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          negQuarterPolyPow 1 1 3 2 2 q n) := fun n ↦ by
    have hexp : 2 * n.choose 2 + (1 + 2 - 1) * n = n ^ 2 + n :=
      two_mul_choose_two_add_two_mul n
    have hr1 := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 4) (by omega) n
    have hr2 := qPochhammer_pow_div_shift (q := q) hq (a := 3) (s := 4) (by omega) n
    have hr3 := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    simp only [pow_one] at hr1 hr3
    have hpoly : negQuarterPolyPow 1 1 3 2 2 q n =
        q ^ 5 * (1 - q ^ (2 * n + 1)) *
          (1 - q ^ (6 * n + 4) - q ^ (8 * n + 3) - q ^ (8 * n + 4) +
            q ^ (10 * n + 5) + q ^ (12 * n + 6)) := by
      dsimp only [negQuarterPolyPow]
      rw [show (q ^ n) ^ 2 = q ^ (2 * n) by rw [← pow_mul, mul_comm],
        show q ^ (2 * n + 1) = q ^ (2 * n) * q by rw [pow_add, pow_one],
        show q ^ (6 * n + 4) = (q ^ (2 * n)) ^ 3 * q ^ 4 by
          rw [← pow_mul, ← pow_add, show 2 * n * 3 + 4 = 6 * n + 4 by omega],
        show q ^ (8 * n + 3) = (q ^ (2 * n)) ^ 4 * q ^ 3 by
          rw [← pow_mul, ← pow_add, show 2 * n * 4 + 3 = 8 * n + 3 by omega],
        show q ^ (8 * n + 4) = (q ^ (2 * n)) ^ 4 * q ^ 4 by
          rw [← pow_mul, ← pow_add, show 2 * n * 4 + 4 = 8 * n + 4 by omega],
        show q ^ (10 * n + 5) = (q ^ (2 * n)) ^ 5 * q ^ 5 by
          rw [← pow_mul, ← pow_add, show 2 * n * 5 + 5 = 10 * n + 5 by omega],
        show q ^ (12 * n + 6) = (q ^ (2 * n)) ^ 6 * q ^ 6 by
          rw [← pow_mul, ← pow_add, show 2 * n * 6 + 6 = 12 * n + 6 by omega]]
      ring
    obtain ⟨hs4, hs5, hs6, hs7, hs3⟩ :=
      qPochhammer_four_ne_zero hq (a := 4) (b := 5) (c := 6) (d := 7) (s := 4) (t := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hd1 : 1 - q ^ (4 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hd2 : 1 - q ^ (4 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hd3 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    rw [hexp, hpoly]
    norm_num only
    rw [pow_one]
    have hmul_split :
        (TauCeti.qPochhammer q (q ^ 4) n * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n /
            (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammer (q ^ 6) (q ^ 4) n *
              TauCeti.qPochhammer (q ^ 5) (q ^ 4) n * TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) =
        (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
            (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammer (q ^ 6) (q ^ 4) n)) *
          (TauCeti.qPochhammer q (q ^ 4) n / TauCeti.qPochhammer (q ^ 5) (q ^ 4) n) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 4) n / TauCeti.qPochhammer (q ^ 7) (q ^ 4) n) *
          (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) := by
      field_simp [hs4, hs5, hs6, hs7, hs3]
    conv_rhs => arg 2; arg 1; rw [mul_assoc, hmul_split, hr1, hr2, hr3]
    dsimp only [C]
    field_simp [hq0, h1q, h1q3, hs4, hs6, hd1, hd2, hd3]
  have hsum := hscale.congr_fun hterm
  have hval : C⁻¹ * ((1 - q ^ 2) * (q ^ (3 + 2) - q ^ (1 + 1)) *
        (q ^ (3 + 2) - q ^ (1 + 1 + 2)) *
        ((1 - q) * ∑' n : ℕ, q ^ (2 * n) *
          (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
          (1 / (1 - q ^ (2 * n + 1))))) =
      q * (1 - q ^ 2) * ∑' n : ℕ, q ^ (2 * n) *
        (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
        (1 / (1 - q ^ (2 * n + 1))) := by
    generalize ∑' n : ℕ, q ^ (2 * n) *
      (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
      (1 / (1 - q ^ (2 * n + 1))) = S
    have hp : (1 - q ^ 2) * (q ^ (3 + 2) - q ^ (1 + 1)) * (q ^ (3 + 2) - q ^ (1 + 1 + 2)) *
        ((1 - q) * S) = C * (q * (1 - q ^ 2) * S) := by dsimp only [C]; ring
    rw [hp, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hsum
  exact hsum.tsum_eq.symm

/-- Exterior-disk `q`-analogue (`1 < ‖q‖`) of the Chu--Zhang Catalan series for `18 G` over any
complete normed field `𝕜`, obtained from `theoremnegquart_alg` at
`(α, β, γ, δ) = (q, q^2, q^3, q^3)` in base `q^2`. -/
theorem qAnalogue_chu_zhang_85 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    q ^ 2 * (1 - q) * (1 - q ^ 3) ^ 2 *
        ∑' n : ℕ,
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          (q ^ (2 * n) / (1 - q ^ (2 * n + 1))) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2 + 2 * n) *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n /
          (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n ^ 2 *
            TauCeti.qPochhammer (q ^ 7) (q ^ 4) n ^ 2)) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 *
        (1 - q ^ (6 * n + 5) - 2 * q ^ (8 * n + 5) + q ^ (10 * n + 7) + q ^ (12 * n + 8)) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hthm := theoremnegquart_pow (q := q) 1 2 3 3 2 hq (by omega)
  simp only [pow_one] at hthm
  have hphi :
      (∑' k : ℕ, (TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k /
        (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) *
        q ^ (2 * k)) =
      (1 - q) * ∑' n : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
        (q ^ (2 * n) / (1 - q ^ (2 * n + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrat := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    simp only [pow_one] at hrat
    calc
      (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * TauCeti.qPochhammer (q ^ 3) (q ^ 2) n)) *
          q ^ (2 * n)
          = (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
              q ^ (2 * n) := by ring
      _ = _ := by rw [hrat]; ring
  rw [hphi] at hthm
  set C : 𝕜 := q ^ 6 * (1 - q)
  have h1q : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm' hq one_pos
  have hC_ne : C ≠ 0 := mul_ne_zero (pow_ne_zero 6 hq0) h1q
  have hscale := hthm.mul_left C⁻¹
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2 + 2 * n) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n /
            (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n ^ 2 *
              TauCeti.qPochhammer (q ^ 7) (q ^ 4) n ^ 2)) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 *
          (1 - q ^ (6 * n + 5) - 2 * q ^ (8 * n + 5) + q ^ (10 * n + 7) + q ^ (12 * n + 8)) =
        C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (2 * n.choose 2 + (2 + 2 - 1) * n) *
          (TauCeti.qPochhammer (q ^ (3 - 1)) (q ^ (2 * 2)) n *
            TauCeti.qPochhammer (q ^ (3 + 2 - 1)) (q ^ (2 * 2)) n /
            (TauCeti.qPochhammer (q ^ (3 + 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 2 * 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 3 + 2 - (1 + 2))) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 3 + 2 * 2 - (1 + 2))) (q ^ (2 * 2)) n)) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (3 - 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (3 - 2)) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          negQuarterPolyPow 1 2 3 3 2 q n) := fun n ↦ by
    have hexp : 2 * n.choose 2 + (2 + 2 - 1) * n = n ^ 2 + 2 * n := by
      have h := two_mul_choose_two_add_two_mul n; omega
    have hr := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    simp only [pow_one] at hr
    have hpoly : negQuarterPolyPow 1 2 3 3 2 q n =
        q ^ 6 * (1 - q ^ (2 * n + 1)) *
          (1 - q ^ (6 * n + 5) - 2 * q ^ (8 * n + 5) + q ^ (10 * n + 7) + q ^ (12 * n + 8)) := by
      dsimp only [negQuarterPolyPow]
      rw [show (q ^ n) ^ 2 = q ^ (2 * n) by rw [← pow_mul, mul_comm],
        show q ^ (2 * n + 1) = q ^ (2 * n) * q by rw [pow_add, pow_one],
        show q ^ (6 * n + 5) = (q ^ (2 * n)) ^ 3 * q ^ 5 by
          rw [← pow_mul, ← pow_add, show 2 * n * 3 + 5 = 6 * n + 5 by omega],
        show q ^ (8 * n + 5) = (q ^ (2 * n)) ^ 4 * q ^ 5 by
          rw [← pow_mul, ← pow_add, show 2 * n * 4 + 5 = 8 * n + 5 by omega],
        show q ^ (10 * n + 7) = (q ^ (2 * n)) ^ 5 * q ^ 7 by
          rw [← pow_mul, ← pow_add, show 2 * n * 5 + 7 = 10 * n + 7 by omega],
        show q ^ (12 * n + 8) = (q ^ (2 * n)) ^ 6 * q ^ 8 by
          rw [← pow_mul, ← pow_add, show 2 * n * 6 + 8 = 12 * n + 8 by omega]]
      ring
    have hs5 : TauCeti.qPochhammer (q ^ 5) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) n
    have hs7 : TauCeti.qPochhammer (q ^ 7) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) n
    have hd1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    rw [hexp, hpoly]
    norm_num only
    rw [pow_one]
    have hmul_split :
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n =
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 *
            (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) := by
      ring
    rw [hmul_split, hr]
    dsimp only [C]
    field_simp [hq0, h1q, hs5, hs7, hd1]
  have hsum := hscale.congr_fun hterm
  have hval : C⁻¹ * ((1 - q ^ 3) * (q ^ (3 + 3) - q ^ (1 + 2)) *
        (q ^ (3 + 3) - q ^ (1 + 2 + 2)) *
        ((1 - q) * ∑' n : ℕ,
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          (q ^ (2 * n) / (1 - q ^ (2 * n + 1))))) =
      q ^ 2 * (1 - q) * (1 - q ^ 3) ^ 2 * ∑' n : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
        (q ^ (2 * n) / (1 - q ^ (2 * n + 1))) := by
    generalize ∑' n : ℕ,
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
      (q ^ (2 * n) / (1 - q ^ (2 * n + 1))) = S
    have hp : (1 - q ^ 3) * (q ^ (3 + 3) - q ^ (1 + 2)) * (q ^ (3 + 3) - q ^ (1 + 2 + 2)) *
        ((1 - q) * S) = C * (q ^ 2 * (1 - q) * (1 - q ^ 3) ^ 2 * S) := by
      dsimp only [C]; ring
    rw [hp, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hsum
  exact hsum.tsum_eq.symm

/-- Exterior-disk `q`-analogue (`1 < ‖q‖`) of Chu's `-1/4`-rate series for `2 π^2 / 3` over any
complete normed field `𝕜`, obtained from `theoremnegquart_alg` at
`(α, β, γ, δ) = (q, q, q^2, q^2)` in base `q`. -/
theorem qAnalogue_chu_ex10 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    q * (1 - q ^ 2) * ∑' n : ℕ, q ^ n / (1 - q ^ (n + 1)) ^ 2 =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2 + n) *
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 4) (q ^ 2) n)) *
        ((1 + q ^ (n + 1) + q ^ (2 * n + 2) - 2 * q ^ (4 * n + 3) - q ^ (5 * n + 4)) /
          ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hthm := theoremnegquart_pow (q := q) 1 1 2 2 1 hq (by omega)
  simp only [pow_one, one_mul] at hthm
  have hphi : (∑' k : ℕ, (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k /
        (TauCeti.qPochhammer (q ^ 2) q k * TauCeti.qPochhammer (q ^ 2) q k)) * q ^ k) =
      (1 - q) ^ 2 * ∑' n : ℕ, q ^ n / (1 - q ^ (n + 1)) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrat := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 1) (by omega) n
    simp only [pow_one, one_mul] at hrat
    calc
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer (q ^ 2) q n * TauCeti.qPochhammer (q ^ 2) q n)) * q ^ n
          = (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (q ^ 2) q n) ^ 2 * q ^ n := by ring
      _ = _ := by rw [hrat, div_pow]; ring
  rw [hphi] at hthm
  set C : 𝕜 := q ^ 4 * (1 - q) ^ 3 * (1 - q ^ 2)
  have h1q : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm' hq one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
  have hC_ne : C ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hq0) (pow_ne_zero 3 h1q)) h1q2
  have hscale := hthm.mul_left C⁻¹
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2 + n) *
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 4) (q ^ 2) n)) *
          ((1 + q ^ (n + 1) + q ^ (2 * n + 2) - 2 * q ^ (4 * n + 3) - q ^ (5 * n + 4)) /
            ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)))) =
        C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2 + (1 + 1 - 1) * n) *
          (TauCeti.qPochhammer (q ^ (2 - 1)) (q ^ (2 * 1)) n *
            TauCeti.qPochhammer (q ^ (2 + 1 - 1)) (q ^ (2 * 1)) n /
            (TauCeti.qPochhammer (q ^ (2 + 1)) (q ^ (2 * 1)) n *
              TauCeti.qPochhammer (q ^ (2 + 2 * 1)) (q ^ (2 * 1)) n *
              TauCeti.qPochhammer (q ^ (2 + 2 + 1 - (1 + 1))) (q ^ (2 * 1)) n *
              TauCeti.qPochhammer (q ^ (2 + 2 + 2 * 1 - (1 + 1))) (q ^ (2 * 1)) n)) *
          (TauCeti.qPochhammer q q n *
            TauCeti.qPochhammer (q ^ (2 - 1)) q n *
            TauCeti.qPochhammer (q ^ (2 - 1)) q n /
            TauCeti.qPochhammer (q ^ 2) q n) *
          negQuarterPolyPow 1 1 2 2 1 q n) := fun n ↦ by
    have hr1 := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    have hr2 := qPochhammer_pow_div_shift (q := q) hq (a := 2) (s := 2) (by omega) n
    have hm := qPochhammer_pow_shift_mul q 1 1 n
    simp only [pow_one, one_mul] at hr1 hm
    have hpoly : negQuarterPolyPow 1 1 2 2 1 q n =
        q ^ 4 * (1 - q ^ (n + 1)) ^ 2 *
          (1 + q ^ (n + 1) + q ^ (2 * n + 2) - 2 * q ^ (4 * n + 3) - q ^ (5 * n + 4)) := by
      dsimp only [negQuarterPolyPow]
      rw [pow_one,
        show q ^ (n + 1) = q ^ n * q by rw [pow_add, pow_one],
        show q ^ (2 * n + 2) = (q ^ n) ^ 2 * q ^ 2 by
          rw [← pow_mul, ← pow_add, show n * 2 + 2 = 2 * n + 2 by omega],
        show q ^ (4 * n + 3) = (q ^ n) ^ 4 * q ^ 3 by
          rw [← pow_mul, ← pow_add, show n * 4 + 3 = 4 * n + 3 by omega],
        show q ^ (5 * n + 4) = (q ^ n) ^ 5 * q ^ 4 by
          rw [← pow_mul, ← pow_add, show n * 5 + 4 = 5 * n + 4 by omega]]
      ring
    have hs2 : TauCeti.qPochhammer (q ^ 2) q n ≠ 0 := by
      simpa only [pow_one] using qPochhammer_pow_ne_zero' hq (a := 2) (s := 1) (by omega) n
    have hs3 : TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) n
    have hs4 : TauCeti.qPochhammer (q ^ 4) (q ^ 2) n ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) n
    have hd1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hd2 : 1 - q ^ (2 * n + 2) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    rw [hpoly]
    norm_num only
    rw [pow_one, one_mul]
    have hq_sq : (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q n *
          TauCeti.qPochhammer q q n / TauCeti.qPochhammer (q ^ 2) q n) *
          (1 - q ^ (n + 1)) ^ 2 =
        (1 - q) ^ 2 * TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n := by
      have hsq : (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) ^ 2 =
          ((1 - q) * TauCeti.qPochhammer (q ^ 2) q n) ^ 2 := by rw [hm]
      calc
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q n *
            TauCeti.qPochhammer q q n / TauCeti.qPochhammer (q ^ 2) q n) *
            (1 - q ^ (n + 1)) ^ 2
            = TauCeti.qPochhammer q q n *
                (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) ^ 2 /
                TauCeti.qPochhammer (q ^ 2) q n := by ring
        _ = TauCeti.qPochhammer q q n *
              ((1 - q) * TauCeti.qPochhammer (q ^ 2) q n) ^ 2 /
              TauCeti.qPochhammer (q ^ 2) q n := by rw [hsq]
        _ = _ := by field_simp [hs2]
    have hmul_split :
        (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n)) =
        (1 / (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n)) *
          (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 4) (q ^ 2) n) := by
      field_simp [hs3, hs4]
    rw [hmul_split, hr1, hr2]
    calc
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2 + n) *
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 4) (q ^ 2) n)) *
          ((1 + q ^ (n + 1) + q ^ (2 * n + 2) - 2 * q ^ (4 * n + 3) - q ^ (5 * n + 4)) /
            ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2))))
          = C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2 + n) *
              ((1 / (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
                  TauCeti.qPochhammer (q ^ 4) (q ^ 2) n)) *
                ((1 - q) / (1 - q ^ (2 * n + 1))) *
                ((1 - q ^ 2) / (1 - q ^ (2 * n + 2)))) *
              ((1 - q) ^ 2 * TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n) *
              (q ^ 4 * (1 + q ^ (n + 1) + q ^ (2 * n + 2) -
                2 * q ^ (4 * n + 3) - q ^ (5 * n + 4)))) := by
            dsimp only [C]; field_simp [hq0, h1q, h1q2, hs3, hs4, hd1, hd2]
      _ = _ := by rw [← hq_sq]; ring
  have hsum := hscale.congr_fun hterm
  have hval : C⁻¹ * ((1 - q ^ 2) * (q ^ (2 + 2) - q ^ (1 + 1)) *
        (q ^ (2 + 2) - q ^ (1 + 1 + 1)) *
        ((1 - q) ^ 2 * ∑' n : ℕ, q ^ n / (1 - q ^ (n + 1)) ^ 2)) =
      q * (1 - q ^ 2) * ∑' n : ℕ, q ^ n / (1 - q ^ (n + 1)) ^ 2 := by
    generalize ∑' n : ℕ, q ^ n / (1 - q ^ (n + 1)) ^ 2 = S
    have hp : (1 - q ^ 2) * (q ^ (2 + 2) - q ^ (1 + 1)) * (q ^ (2 + 2) - q ^ (1 + 1 + 1)) *
        ((1 - q) ^ 2 * S) = C * (q * (1 - q ^ 2) * S) := by dsimp only [C]; ring
    rw [hp, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hsum
  exact hsum.tsum_eq.symm

/-- First exterior-disk `q`-analogue (`1 < ‖q‖`) of Chu's `-1/4`-rate series for `3 π^2 / 8`
over any complete normed field `𝕜`, obtained from `theoremnegquart_alg` at
`(α, β, γ, δ) = (q^2, q^2, q^3, q^4)` in base `q^2`. -/
theorem qAnalogue_chu_ex11_first {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    q ^ 2 * (1 - q ^ 3) *
        ∑' n : ℕ,
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          (q ^ (2 * n) / (1 - q ^ (2 * n + 2))) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2 + n) *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
          (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n *
            TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
        ((1 + q ^ (2 * n + 1) + q ^ (4 * n + 2) + q ^ (6 * n + 4) -
            q ^ (6 * n + 5) - q ^ (8 * n + 5) - q ^ (8 * n + 6) - q ^ (10 * n + 7)) /
          ((1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2)))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hthm := theoremnegquart_pow (q := q) 2 2 3 4 2 hq (by omega)
  have hphi : (∑' k : ℕ, (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) k /
        (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 4) (q ^ 2) k)) *
        q ^ (2 * k)) =
      (1 - q ^ 2) * ∑' n : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
        (q ^ (2 * n) / (1 - q ^ (2 * n + 2))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrat := qPochhammer_pow_div_shift (q := q) hq (a := 2) (s := 2) (by omega) n
    calc
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n)) *
          q ^ (2 * n)
          = (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 4) (q ^ 2) n) *
              q ^ (2 * n) := by ring
      _ = _ := by rw [hrat]; ring
  rw [hphi] at hthm
  set C : 𝕜 := q ^ 8 * (1 - q) * (1 - q ^ 2) * (1 - q ^ 4)
  have h1q : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm' hq one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
  have h1q4 : 1 - q ^ 4 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
  have hC_ne : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hq0) h1q) h1q2) h1q4
  have hscale := hthm.mul_left C⁻¹
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2 + n) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n *
              TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
          ((1 + q ^ (2 * n + 1) + q ^ (4 * n + 2) + q ^ (6 * n + 4) -
              q ^ (6 * n + 5) - q ^ (8 * n + 5) - q ^ (8 * n + 6) - q ^ (10 * n + 7)) /
            ((1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2)))) =
        C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (2 * n.choose 2 + (2 + 2 - 2) * n) *
          (TauCeti.qPochhammer (q ^ (4 - 2)) (q ^ (2 * 2)) n *
            TauCeti.qPochhammer (q ^ (4 + 2 - 2)) (q ^ (2 * 2)) n /
            (TauCeti.qPochhammer (q ^ (4 + 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (4 + 2 * 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 4 + 2 - (2 + 2))) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 4 + 2 * 2 - (2 + 2))) (q ^ (2 * 2)) n)) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (3 - 2)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (4 - 2)) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          negQuarterPolyPow 2 2 3 4 2 q n) := fun n ↦ by
    have hexp : 2 * n.choose 2 + (2 + 2 - 2) * n = n ^ 2 + n :=
      two_mul_choose_two_add_two_mul n
    have hr1 := qPochhammer_pow_div_shift (q := q) hq (a := 2) (s := 4) (by omega) n
    have hr2 := qPochhammer_pow_div_shift (q := q) hq (a := 4) (s := 4) (by omega) n
    have hr3 := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    simp only [pow_one] at hr3
    have hf1 : 1 - q ^ (4 * n + 2) = (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) := by
      simp only [pow_mul_add_eq, pow_one]; ring
    have hf2 : 1 - q ^ (4 * n + 4) = (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2)) := by
      simp only [pow_mul_add_eq]; ring
    have hpoly : negQuarterPolyPow 2 2 3 4 2 q n =
        q ^ 8 * (1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)) *
          (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2) + q ^ (6 * n + 4) -
            q ^ (6 * n + 5) - q ^ (8 * n + 5) - q ^ (8 * n + 6) - q ^ (10 * n + 7)) := by
      dsimp only [negQuarterPolyPow]
      rw [show (q ^ n) ^ 2 = q ^ (2 * n) by rw [← pow_mul, mul_comm],
        show q ^ (2 * n + 1) = q ^ (2 * n) * q by rw [pow_add, pow_one],
        show q ^ (2 * n + 2) = q ^ (2 * n) * q ^ 2 by rw [pow_add],
        show q ^ (4 * n + 2) = (q ^ (2 * n)) ^ 2 * q ^ 2 by
          rw [← pow_mul, ← pow_add, show 2 * n * 2 + 2 = 4 * n + 2 by omega],
        show q ^ (6 * n + 4) = (q ^ (2 * n)) ^ 3 * q ^ 4 by
          rw [← pow_mul, ← pow_add, show 2 * n * 3 + 4 = 6 * n + 4 by omega],
        show q ^ (6 * n + 5) = (q ^ (2 * n)) ^ 3 * q ^ 5 by
          rw [← pow_mul, ← pow_add, show 2 * n * 3 + 5 = 6 * n + 5 by omega],
        show q ^ (8 * n + 5) = (q ^ (2 * n)) ^ 4 * q ^ 5 by
          rw [← pow_mul, ← pow_add, show 2 * n * 4 + 5 = 8 * n + 5 by omega],
        show q ^ (8 * n + 6) = (q ^ (2 * n)) ^ 4 * q ^ 6 by
          rw [← pow_mul, ← pow_add, show 2 * n * 4 + 6 = 8 * n + 6 by omega],
        show q ^ (10 * n + 7) = (q ^ (2 * n)) ^ 5 * q ^ 7 by
          rw [← pow_mul, ← pow_add, show 2 * n * 5 + 7 = 10 * n + 7 by omega]]
      ring
    obtain ⟨hs5, hs6, hs7, hs8, hs3⟩ :=
      qPochhammer_four_ne_zero hq (a := 5) (b := 6) (c := 7) (d := 8) (s := 4) (t := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hd1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hd2 : 1 + q ^ (2 * n + 1) ≠ 0 := one_add_pow_ne_zero_of_one_lt_norm hq (by omega)
    have hd3 : 1 - q ^ (2 * n + 2) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hd4 : 1 + q ^ (2 * n + 2) ≠ 0 := one_add_pow_ne_zero_of_one_lt_norm hq (by omega)
    rw [hexp, hpoly]
    norm_num only
    rw [pow_one]
    have hmul_split :
        (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n /
            (TauCeti.qPochhammer (q ^ 6) (q ^ 4) n * TauCeti.qPochhammer (q ^ 8) (q ^ 4) n *
              TauCeti.qPochhammer (q ^ 5) (q ^ 4) n * TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n * TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n / TauCeti.qPochhammer (q ^ 6) (q ^ 4) n) *
          (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n / TauCeti.qPochhammer (q ^ 8) (q ^ 4) n) *
          (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) := by
      field_simp [hs5, hs6, hs7, hs8, hs3]
    conv_rhs => arg 2; arg 1; rw [mul_assoc, hmul_split, hr1, hr2, hr3]
    rw [hf1, hf2]
    dsimp only [C]
    field_simp [hq0, h1q, h1q2, h1q4, hs5, hs7, hd1, hd2, hd3, hd4]
  have hsum := hscale.congr_fun hterm
  have hval : C⁻¹ * ((1 - q ^ 4) * (q ^ (3 + 4) - q ^ (2 + 2)) *
        (q ^ (3 + 4) - q ^ (2 + 2 + 2)) *
        ((1 - q ^ 2) * ∑' n : ℕ,
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          (q ^ (2 * n) / (1 - q ^ (2 * n + 2))))) =
      q ^ 2 * (1 - q ^ 3) * ∑' n : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
        (q ^ (2 * n) / (1 - q ^ (2 * n + 2))) := by
    generalize ∑' n : ℕ,
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
      (q ^ (2 * n) / (1 - q ^ (2 * n + 2))) = S
    have hp : (1 - q ^ 4) * (q ^ (3 + 4) - q ^ (2 + 2)) * (q ^ (3 + 4) - q ^ (2 + 2 + 2)) *
        ((1 - q ^ 2) * S) = C * (q ^ 2 * (1 - q ^ 3) * S) := by dsimp only [C]; ring
    rw [hp, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hsum
  exact hsum.tsum_eq.symm

/-- Second exterior-disk `q`-analogue (`1 < ‖q‖`) of Chu's `-1/4`-rate series for `3 π^2 / 8`
over any complete normed field `𝕜`, obtained from `theoremnegquart_alg` at
`(α, β, γ, δ) = (q, q, q^3, q^3)` in base `q^2`. -/
theorem qAnalogue_chu_ex11_second {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    (1 - q) ^ 2 * q * (1 + q + q ^ 2) *
        ∑' n : ℕ, q ^ (2 * n) / (1 - q ^ (2 * n + 1)) ^ 2 =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n * (n + 1)) *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
          (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n *
            TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
        ((-q ^ (2 * n + 1) - q ^ (4 * n + 2) - q ^ (6 * n + 4) +
            q ^ (6 * n + 5) + q ^ (8 * n + 5) + q ^ (8 * n + 6) + q ^ (10 * n + 7) - 1) /
          ((q ^ (2 * n + 1) - 1) * (q ^ (2 * n + 1) + 1) * (q ^ (2 * n + 2) + 1))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hthm := theoremnegquart_pow (q := q) 1 1 3 3 2 hq (by omega)
  simp only [pow_one] at hthm
  have hphi : (∑' k : ℕ, (TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k /
        (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) *
        q ^ (2 * k)) =
      (1 - q) ^ 2 * ∑' n : ℕ, q ^ (2 * n) / (1 - q ^ (2 * n + 1)) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrat := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    simp only [pow_one] at hrat
    calc
      (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * TauCeti.qPochhammer (q ^ 3) (q ^ 2) n)) *
          q ^ (2 * n)
          = (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) ^ 2 *
              q ^ (2 * n) := by ring
      _ = _ := by rw [hrat, div_pow]; ring
  rw [hphi] at hthm
  set C : 𝕜 := q ^ 5 * (1 - q) * (1 - q ^ 2) * (1 - q ^ 4)
  have h1q : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm' hq one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
  have h1q4 : 1 - q ^ 4 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
  have hC_ne : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hq0) h1q) h1q2) h1q4
  have hscale := hthm.mul_left C⁻¹
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n * (n + 1)) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n *
              TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
          ((-q ^ (2 * n + 1) - q ^ (4 * n + 2) - q ^ (6 * n + 4) +
              q ^ (6 * n + 5) + q ^ (8 * n + 5) + q ^ (8 * n + 6) + q ^ (10 * n + 7) - 1) /
            ((q ^ (2 * n + 1) - 1) * (q ^ (2 * n + 1) + 1) * (q ^ (2 * n + 2) + 1))) =
        C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (2 * n.choose 2 + (1 + 2 - 1) * n) *
          (TauCeti.qPochhammer (q ^ (3 - 1)) (q ^ (2 * 2)) n *
            TauCeti.qPochhammer (q ^ (3 + 2 - 1)) (q ^ (2 * 2)) n /
            (TauCeti.qPochhammer (q ^ (3 + 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 2 * 2)) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 3 + 2 - (1 + 1))) (q ^ (2 * 2)) n *
              TauCeti.qPochhammer (q ^ (3 + 3 + 2 * 2 - (1 + 1))) (q ^ (2 * 2)) n)) *
          (TauCeti.qPochhammer q (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (3 - 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (3 - 1)) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) *
          negQuarterPolyPow 1 1 3 3 2 q n) := fun n ↦ by
    have hexp : 2 * n.choose 2 + (1 + 2 - 1) * n = n * (n + 1) :=
      (two_mul_choose_two_add_two_mul n).trans (by ring)
    have hr1 := qPochhammer_pow_div_shift (q := q) hq (a := 2) (s := 4) (by omega) n
    have hr2 := qPochhammer_pow_div_shift (q := q) hq (a := 4) (s := 4) (by omega) n
    have hr3 := qPochhammer_pow_div_shift (q := q) hq (a := 1) (s := 2) (by omega) n
    simp only [pow_one] at hr3
    have hf1 : 1 - q ^ (4 * n + 2) = -(q ^ (2 * n + 1) - 1) * (q ^ (2 * n + 1) + 1) := by
      simp only [pow_mul_add_eq, pow_one]; ring
    have hf2 : 1 - q ^ (4 * n + 4) = (1 - q ^ (2 * n + 2)) * (q ^ (2 * n + 2) + 1) := by
      simp only [pow_mul_add_eq]; ring
    have hpoly : negQuarterPolyPow 1 1 3 3 2 q n =
        -q ^ 5 * (1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)) *
          (-q ^ (2 * n + 1) - q ^ (4 * n + 2) - q ^ (6 * n + 4) +
            q ^ (6 * n + 5) + q ^ (8 * n + 5) + q ^ (8 * n + 6) + q ^ (10 * n + 7) - 1) := by
      dsimp only [negQuarterPolyPow]
      rw [show (q ^ n) ^ 2 = q ^ (2 * n) by rw [← pow_mul, mul_comm],
        show q ^ (2 * n + 1) = q ^ (2 * n) * q by rw [pow_add, pow_one],
        show q ^ (2 * n + 2) = q ^ (2 * n) * q ^ 2 by rw [pow_add],
        show q ^ (4 * n + 2) = (q ^ (2 * n)) ^ 2 * q ^ 2 by
          rw [← pow_mul, ← pow_add, show 2 * n * 2 + 2 = 4 * n + 2 by omega],
        show q ^ (6 * n + 4) = (q ^ (2 * n)) ^ 3 * q ^ 4 by
          rw [← pow_mul, ← pow_add, show 2 * n * 3 + 4 = 6 * n + 4 by omega],
        show q ^ (6 * n + 5) = (q ^ (2 * n)) ^ 3 * q ^ 5 by
          rw [← pow_mul, ← pow_add, show 2 * n * 3 + 5 = 6 * n + 5 by omega],
        show q ^ (8 * n + 5) = (q ^ (2 * n)) ^ 4 * q ^ 5 by
          rw [← pow_mul, ← pow_add, show 2 * n * 4 + 5 = 8 * n + 5 by omega],
        show q ^ (8 * n + 6) = (q ^ (2 * n)) ^ 4 * q ^ 6 by
          rw [← pow_mul, ← pow_add, show 2 * n * 4 + 6 = 8 * n + 6 by omega],
        show q ^ (10 * n + 7) = (q ^ (2 * n)) ^ 5 * q ^ 7 by
          rw [← pow_mul, ← pow_add, show 2 * n * 5 + 7 = 10 * n + 7 by omega]]
      ring
    obtain ⟨hs5, hs6, hs7, hs8, hs3⟩ :=
      qPochhammer_four_ne_zero hq (a := 5) (b := 6) (c := 7) (d := 8) (s := 4) (t := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hd1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hd1' : q ^ (2 * n + 1) - 1 ≠ 0 := pow_sub_one_ne_zero_of_one_lt_norm hq (by omega)
    have hd2 : q ^ (2 * n + 1) + 1 ≠ 0 := pow_add_one_ne_zero_of_one_lt_norm hq (by omega)
    have hd3 : 1 - q ^ (2 * n + 2) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hd4 : q ^ (2 * n + 2) + 1 ≠ 0 := pow_add_one_ne_zero_of_one_lt_norm hq (by omega)
    rw [hexp, hpoly]
    norm_num only
    have hmul_split :
        (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n /
            (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n * TauCeti.qPochhammer (q ^ 7) (q ^ 4) n *
              TauCeti.qPochhammer (q ^ 6) (q ^ 4) n * TauCeti.qPochhammer (q ^ 8) (q ^ 4) n)) *
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 5) (q ^ 4) n * TauCeti.qPochhammer (q ^ 7) (q ^ 4) n)) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n / TauCeti.qPochhammer (q ^ 6) (q ^ 4) n) *
          (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n / TauCeti.qPochhammer (q ^ 8) (q ^ 4) n) *
          (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (q ^ 3) (q ^ 2) n) := by
      field_simp [hs5, hs6, hs7, hs8, hs3]
    conv_rhs => arg 2; arg 1; rw [mul_assoc, hmul_split, hr1, hr2, hr3]
    rw [hf1, hf2]
    dsimp only [C]
    field_simp [hq0, h1q, h1q2, h1q4, hs5, hs7, hd1, hd1', hd2, hd3, hd4]
  have hsum := hscale.congr_fun hterm
  have hval : C⁻¹ * ((1 - q ^ 3) * (q ^ (3 + 3) - q ^ (1 + 1)) *
        (q ^ (3 + 3) - q ^ (1 + 1 + 2)) *
        ((1 - q) ^ 2 * ∑' n : ℕ, q ^ (2 * n) / (1 - q ^ (2 * n + 1)) ^ 2)) =
      (1 - q) ^ 2 * q * (1 + q + q ^ 2) *
        ∑' n : ℕ, q ^ (2 * n) / (1 - q ^ (2 * n + 1)) ^ 2 := by
    generalize ∑' n : ℕ, q ^ (2 * n) / (1 - q ^ (2 * n + 1)) ^ 2 = S
    have hp : (1 - q ^ 3) * (q ^ (3 + 3) - q ^ (1 + 1)) * (q ^ (3 + 3) - q ^ (1 + 1 + 2)) *
        ((1 - q) ^ 2 * S) = C * ((1 - q) ^ 2 * q * (1 + q + q ^ 2) * S) := by
      dsimp only [C]; ring
    rw [hp, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hsum
  exact hsum.tsum_eq.symm

/-- Exterior-disk `q`-analogue (`1 < ‖q‖`) of Chu's `-1/4`-rate Ramanujan-type series for
`64 √3 / 3` over any complete normed field `𝕜`, obtained from `theoremnegquart_alg` at
`(α, β, γ, δ) = (q, q, q^4, q^6)` in base `q^6`. -/
theorem qAnalogue_chu_ex12 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    q * (1 + q) * (1 - q ^ 6) * (1 - q ^ 8) *
        ∑' n : ℕ, q ^ (6 * n) *
          (TauCeti.qPochhammer q (q ^ 6) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 4) (q ^ 6) n *
              TauCeti.qPochhammer (q ^ 6) (q ^ 6) n)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (3 * n ^ 2 + 3 * n) *
        (TauCeti.qPochhammer (q ^ 5) (q ^ 12) n * TauCeti.qPochhammer (q ^ 11) (q ^ 12) n /
          (TauCeti.qPochhammer (q ^ 12) (q ^ 12) n *
            TauCeti.qPochhammer (q ^ 14) (q ^ 12) n *
            TauCeti.qPochhammer (q ^ 18) (q ^ 12) n *
            TauCeti.qPochhammer (q ^ 20) (q ^ 12) n)) *
        (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n * TauCeti.qPochhammer (q ^ 5) (q ^ 6) n *
          TauCeti.qPochhammer (q ^ 7) (q ^ 6) n /
          TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) *
        ((1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2)) *
          (1 + q ^ (6 * n + 1) + q ^ (6 * n + 3) - q ^ (6 * n + 5) +
            q ^ (12 * n + 2) + q ^ (12 * n + 4) - q ^ (12 * n + 8) +
            q ^ (18 * n + 5) - q ^ (18 * n + 9) + q ^ (18 * n + 10) -
            q ^ (18 * n + 11) - q ^ (24 * n + 10) - q ^ (24 * n + 12) -
            q ^ (30 * n + 13))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hthm := theoremnegquart_pow (q := q) 1 1 4 6 6 hq (by omega)
  simp only [pow_one] at hthm
  set C : 𝕜 := q ^ 9 * (1 - q)
  have h1q : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm' hq one_pos
  have hC_ne : C ≠ 0 := mul_ne_zero (pow_ne_zero 9 hq0) h1q
  have hscale := hthm.mul_left C⁻¹
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (3 * n ^ 2 + 3 * n) *
          (TauCeti.qPochhammer (q ^ 5) (q ^ 12) n * TauCeti.qPochhammer (q ^ 11) (q ^ 12) n /
            (TauCeti.qPochhammer (q ^ 12) (q ^ 12) n *
              TauCeti.qPochhammer (q ^ 14) (q ^ 12) n *
              TauCeti.qPochhammer (q ^ 18) (q ^ 12) n *
              TauCeti.qPochhammer (q ^ 20) (q ^ 12) n)) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n * TauCeti.qPochhammer (q ^ 5) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 7) (q ^ 6) n /
            TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) *
          ((1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2)) *
            (1 + q ^ (6 * n + 1) + q ^ (6 * n + 3) - q ^ (6 * n + 5) +
              q ^ (12 * n + 2) + q ^ (12 * n + 4) - q ^ (12 * n + 8) +
              q ^ (18 * n + 5) - q ^ (18 * n + 9) + q ^ (18 * n + 10) -
              q ^ (18 * n + 11) - q ^ (24 * n + 10) - q ^ (24 * n + 12) -
              q ^ (30 * n + 13))) =
        C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (6 * n.choose 2 + (1 + 6 - 1) * n) *
          (TauCeti.qPochhammer (q ^ (6 - 1)) (q ^ (2 * 6)) n *
            TauCeti.qPochhammer (q ^ (6 + 6 - 1)) (q ^ (2 * 6)) n /
            (TauCeti.qPochhammer (q ^ (6 + 6)) (q ^ (2 * 6)) n *
              TauCeti.qPochhammer (q ^ (6 + 2 * 6)) (q ^ (2 * 6)) n *
              TauCeti.qPochhammer (q ^ (4 + 6 + 6 - (1 + 1))) (q ^ (2 * 6)) n *
              TauCeti.qPochhammer (q ^ (4 + 6 + 2 * 6 - (1 + 1))) (q ^ (2 * 6)) n)) *
          (TauCeti.qPochhammer q (q ^ 6) n *
            TauCeti.qPochhammer (q ^ (4 - 1)) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ (6 - 1)) (q ^ 6) n /
            TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) *
          negQuarterPolyPow 1 1 4 6 6 q n) := fun n ↦ by
    have hexp : 6 * n.choose 2 + (1 + 6 - 1) * n = 3 * n ^ 2 + 3 * n := by
      have h := two_mul_choose_two_add_two_mul n; omega
    have hm := qPochhammer_pow_shift_mul q 1 6 n
    simp only [pow_one] at hm
    set P : 𝕜 := (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2)) *
      (1 + q ^ (6 * n + 1) + q ^ (6 * n + 3) - q ^ (6 * n + 5) +
        q ^ (12 * n + 2) + q ^ (12 * n + 4) - q ^ (12 * n + 8) +
        q ^ (18 * n + 5) - q ^ (18 * n + 9) + q ^ (18 * n + 10) -
        q ^ (18 * n + 11) - q ^ (24 * n + 10) - q ^ (24 * n + 12) -
        q ^ (30 * n + 13))
    have hpoly : negQuarterPolyPow 1 1 4 6 6 q n = q ^ 9 * (1 - q ^ (6 * n + 1)) * P := by
      dsimp only [P, negQuarterPolyPow]
      set t := q ^ (2 * n)
      have ht3 : (q ^ n) ^ 6 = t ^ 3 := by
        dsimp only [t]; rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [ht3,
        show q ^ (2 * n + 1) = t * q by dsimp only [t]; rw [pow_add, pow_one],
        show q ^ (4 * n + 2) = t ^ 2 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 2 + 2 = 4 * n + 2 by omega],
        show q ^ (6 * n + 1) = t ^ 3 * q by
          dsimp only [t]
          rw [← pow_mul, show 6 * n + 1 = 2 * n * 3 + 1 by omega, pow_add, pow_one],
        show q ^ (6 * n + 3) = t ^ 3 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 3 = 6 * n + 3 by omega],
        show q ^ (6 * n + 5) = t ^ 3 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 5 = 6 * n + 5 by omega],
        show q ^ (12 * n + 2) = t ^ 6 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 2 = 12 * n + 2 by omega],
        show q ^ (12 * n + 4) = t ^ 6 * q ^ 4 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 4 = 12 * n + 4 by omega],
        show q ^ (12 * n + 8) = t ^ 6 * q ^ 8 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 8 = 12 * n + 8 by omega],
        show q ^ (18 * n + 5) = t ^ 9 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 9 + 5 = 18 * n + 5 by omega],
        show q ^ (18 * n + 9) = t ^ 9 * q ^ 9 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 9 + 9 = 18 * n + 9 by omega],
        show q ^ (18 * n + 10) = t ^ 9 * q ^ 10 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 9 + 10 = 18 * n + 10 by omega],
        show q ^ (18 * n + 11) = t ^ 9 * q ^ 11 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 9 + 11 = 18 * n + 11 by omega],
        show q ^ (24 * n + 10) = t ^ 12 * q ^ 10 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 12 + 10 = 24 * n + 10 by omega],
        show q ^ (24 * n + 12) = t ^ 12 * q ^ 12 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 12 + 12 = 24 * n + 12 by omega],
        show q ^ (30 * n + 13) = t ^ 15 * q ^ 13 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 15 + 13 = 30 * n + 13 by omega]]
      ring
    rw [hexp, hpoly]
    norm_num only
    have hstep :
        (TauCeti.qPochhammer q (q ^ 6) n * TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 5) (q ^ 6) n / TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) *
          (q ^ 9 * (1 - q ^ (6 * n + 1)) * P) =
        C * ((TauCeti.qPochhammer (q ^ 3) (q ^ 6) n * TauCeti.qPochhammer (q ^ 5) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 7) (q ^ 6) n / TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) *
          P) := by
      dsimp only [C]
      calc
        (TauCeti.qPochhammer q (q ^ 6) n * TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 5) (q ^ 6) n / TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) *
          (q ^ 9 * (1 - q ^ (6 * n + 1)) * P)
            = ((TauCeti.qPochhammer q (q ^ 6) n * (1 - q ^ (6 * n + 1))) *
                TauCeti.qPochhammer (q ^ 3) (q ^ 6) n * TauCeti.qPochhammer (q ^ 5) (q ^ 6) n /
                TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) * (q ^ 9 * P) := by
              simp only [div_eq_mul_inv]; ring
        _ = _ := by rw [hm]; simp only [div_eq_mul_inv]; ring
    have hden_comm :
        TauCeti.qPochhammer (q ^ 12) (q ^ 12) n * TauCeti.qPochhammer (q ^ 18) (q ^ 12) n *
            TauCeti.qPochhammer (q ^ 14) (q ^ 12) n * TauCeti.qPochhammer (q ^ 20) (q ^ 12) n =
          TauCeti.qPochhammer (q ^ 12) (q ^ 12) n * TauCeti.qPochhammer (q ^ 14) (q ^ 12) n *
            TauCeti.qPochhammer (q ^ 18) (q ^ 12) n *
            TauCeti.qPochhammer (q ^ 20) (q ^ 12) n := by
      ring
    rw [hden_comm]
    set A := (-1 : 𝕜) ^ n * (q⁻¹) ^ (3 * n ^ 2 + 3 * n) *
      (TauCeti.qPochhammer (q ^ 5) (q ^ 12) n * TauCeti.qPochhammer (q ^ 11) (q ^ 12) n /
        (TauCeti.qPochhammer (q ^ 12) (q ^ 12) n * TauCeti.qPochhammer (q ^ 14) (q ^ 12) n *
          TauCeti.qPochhammer (q ^ 18) (q ^ 12) n * TauCeti.qPochhammer (q ^ 20) (q ^ 12) n))
    calc
      A * (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n * TauCeti.qPochhammer (q ^ 5) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 7) (q ^ 6) n / TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) * P
          = C⁻¹ * (C * (A * ((TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
              TauCeti.qPochhammer (q ^ 5) (q ^ 6) n * TauCeti.qPochhammer (q ^ 7) (q ^ 6) n /
              TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) * P))) := by
            rw [inv_mul_cancel_left₀ hC_ne]; ring
      _ = C⁻¹ * (A * ((TauCeti.qPochhammer q (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 6) n * TauCeti.qPochhammer (q ^ 5) (q ^ 6) n /
            TauCeti.qPochhammer (q ^ 4) (q ^ 6) n) * (q ^ 9 * (1 - q ^ (6 * n + 1)) * P))) := by
          rw [mul_left_comm C A, hstep]
      _ = _ := by ring
  have hsum := hscale.congr_fun hterm
  have htsum_eq :
      (∑' k : ℕ, (TauCeti.qPochhammer q (q ^ 6) k * TauCeti.qPochhammer q (q ^ 6) k /
        (TauCeti.qPochhammer (q ^ 4) (q ^ 6) k * TauCeti.qPochhammer (q ^ 6) (q ^ 6) k)) *
        q ^ (6 * k)) =
      ∑' n : ℕ, q ^ (6 * n) *
        (TauCeti.qPochhammer q (q ^ 6) n ^ 2 /
          (TauCeti.qPochhammer (q ^ 4) (q ^ 6) n * TauCeti.qPochhammer (q ^ 6) (q ^ 6) n)) :=
    tsum_congr fun n ↦ by ring
  rw [htsum_eq] at hsum
  have hval : C⁻¹ * ((1 - q ^ 6) * (q ^ (4 + 6) - q ^ (1 + 1)) *
        (q ^ (4 + 6) - q ^ (1 + 1 + 6)) *
        ∑' n : ℕ, q ^ (6 * n) *
          (TauCeti.qPochhammer q (q ^ 6) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 4) (q ^ 6) n * TauCeti.qPochhammer (q ^ 6) (q ^ 6) n))) =
      q * (1 + q) * (1 - q ^ 6) * (1 - q ^ 8) *
        ∑' n : ℕ, q ^ (6 * n) *
          (TauCeti.qPochhammer q (q ^ 6) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 4) (q ^ 6) n * TauCeti.qPochhammer (q ^ 6) (q ^ 6) n)) := by
    generalize ∑' n : ℕ, q ^ (6 * n) *
      (TauCeti.qPochhammer q (q ^ 6) n ^ 2 /
        (TauCeti.qPochhammer (q ^ 4) (q ^ 6) n * TauCeti.qPochhammer (q ^ 6) (q ^ 6) n)) = S
    have hp : (1 - q ^ 6) * (q ^ (4 + 6) - q ^ (1 + 1)) * (q ^ (4 + 6) - q ^ (1 + 1 + 6)) * S =
        C * (q * (1 + q) * (1 - q ^ 6) * (1 - q ^ 8) * S) := by dsimp only [C]; ring
    rw [hp, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hsum
  exact hsum.tsum_eq.symm

end DisplayedNegQuarterQAnalogues

/-! ### Part 2: Real-Base `-1/4` `q`-Specializations (`1 < q : ℝ`) -/

section NegQuarterSpecializations

private lemma theoremnegquart_spec
    (a b c d da da1 d1 d2 cdab1 cdab2 ca db cd ab ab1 : ℝ) {q : ℝ} (hq : 1 < q)
    (hcond : a + b + 1 < c + d ∧ 0 < c ∧ 0 < d ∧
      -a + d = da ∧ -a + d + 1 = da1 ∧ d + 1 = d1 ∧ d + 2 = d2 ∧
      -a - b + c + d + 1 = cdab1 ∧ -a - b + c + d + 2 = cdab2 ∧
      -a + c = ca ∧ -b + d = db ∧ c + d = cd ∧ a + b = ab ∧ a + b + 1 = ab1) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ da) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ da1) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ d1) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ d2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ cdab1) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ cdab2) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ b) q n * TauCeti.qPochhammer (q ^ ca) q n *
          TauCeti.qPochhammer (q ^ db) q n / TauCeti.qPochhammer (q ^ c) q n) *
        negQuarterPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) q n)
      ((1 - q ^ d) * (q ^ cd - q ^ ab) * (q ^ cd - q ^ ab1) *
        QCalculus.phi32 (q ^ a) (q ^ b) q (q ^ c) (q ^ d) q q) := by
  rcases hcond with ⟨habcd, hc, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hconv : |q ^ (a + b + 1) / q ^ (c + d)| < 1 := by
    rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hq_pos _)),
      div_lt_one (Real.rpow_pos_of_pos hq_pos _)]
    exact (Real.rpow_lt_rpow_left_iff hq).mpr habcd
  exact theoremnegquart hq hconv (fun m ↦ by positivity) (fun m ↦ by positivity)

private lemma rpow_three (q : ℝ) : q ^ (3 : ℝ) = q ^ 3 := by
  exact_mod_cast Real.rpow_natCast q 3

private lemma rpow_four (q : ℝ) : q ^ (4 : ℝ) = q ^ 4 := by
  exact_mod_cast Real.rpow_natCast q 4

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (1/3, 1/6, 1, 5/6)` for the
`-1/4`-rate Ramanujan-type series evaluating to `20 * 2^(1/3) / 3`. -/
theorem qAnalogue_ex13 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ (11 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (17 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 3 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (10 / 3 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (2 / 3 : ℝ)) q n ^ 2 / TauCeti.qPochhammer q q n) *
        negQuarterPolyAlg (q ^ (1 / 3 : ℝ)) (q ^ (1 / 6 : ℝ)) q (q ^ (5 / 6 : ℝ)) q n)
      ((1 - q ^ (5 / 6 : ℝ)) * (q ^ (11 / 6 : ℝ) - q ^ (1 / 2 : ℝ)) *
        (q ^ (11 / 6 : ℝ) - q ^ (3 / 2 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 3 : ℝ)) (q ^ (1 / 6 : ℝ)) q q (q ^ (5 / 6 : ℝ)) q q) := by
  have h := theoremnegquart_spec (1 / 3) (1 / 6) 1 (5 / 6) (1 / 2) (3 / 2) (11 / 6) (17 / 6)
    (7 / 3) (10 / 3) (2 / 3) (2 / 3) (11 / 6) (1 / 2) (3 / 2) hq (by norm_num)
  rw [Real.rpow_one] at h
  exact h.congr_fun fun n ↦ by ring

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (1/2, 1, 3/2, 2)` for the
`-1/4`-rate Ramanujan-type series evaluating to `16 log 2`. -/
theorem qAnalogue_ex14 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ^ 2 *
            TauCeti.qPochhammer (q ^ 4) (q ^ 2) n ^ 2)) *
        (TauCeti.qPochhammer q q n ^ 3 / TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n) *
        negQuarterPolyAlg (q ^ (1 / 2 : ℝ)) q (q ^ (3 / 2 : ℝ)) (q ^ 2) q n)
      ((1 - q ^ 2) * (q ^ (7 / 2 : ℝ) - q ^ (3 / 2 : ℝ)) *
        (q ^ (7 / 2 : ℝ) - q ^ (5 / 2 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) q q (q ^ (3 / 2 : ℝ)) (q ^ 2) q q) := by
  have h := theoremnegquart_spec (1 / 2) 1 (3 / 2) 2 (3 / 2) (5 / 2) 3 4
    3 4 1 1 (7 / 2) (3 / 2) (5 / 2) hq (by norm_num)
  rw [Real.rpow_one, Real.rpow_two, rpow_three, rpow_four] at h
  exact h.congr_fun fun n ↦ by ring

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (3/4, 1/4, 3/2, 1)` for the
`-1/4`-rate Ramanujan-type series evaluating to `16 √2`. -/
theorem qAnalogue_ex15 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (1 / 4 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (5 / 4 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 2 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (1 / 4 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (3 / 4 : ℝ)) q n ^ 2 /
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n) *
        negQuarterPolyAlg (q ^ (3 / 4 : ℝ)) (q ^ (1 / 4 : ℝ)) (q ^ (3 / 2 : ℝ)) q q n)
      ((1 - q) * (q ^ (5 / 2 : ℝ) - q) * (q ^ (5 / 2 : ℝ) - q ^ 2) *
        QCalculus.phi32 (q ^ (3 / 4 : ℝ)) (q ^ (1 / 4 : ℝ)) q (q ^ (3 / 2 : ℝ)) q q q) := by
  have h := theoremnegquart_spec (3 / 4) (1 / 4) (3 / 2) 1 (1 / 4) (5 / 4) 2 3
    (5 / 2) (7 / 2) (3 / 4) (3 / 4) (5 / 2) 1 2 hq (by norm_num)
  rw [Real.rpow_one, Real.rpow_two, rpow_three] at h
  exact h.congr_fun fun n ↦ by ring

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (3/4, 1, 3/2, 3/2)` for the
`-1/4`-rate Ramanujan-type series evaluating to `5 Γ(1/4)^4 / (16 π)`. -/
theorem qAnalogue_ex16 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (3 / 4 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (7 / 4 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (9 / 4 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (13 / 4 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (3 / 4 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n /
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n) *
        negQuarterPolyAlg (q ^ (3 / 4 : ℝ)) q (q ^ (3 / 2 : ℝ)) (q ^ (3 / 2 : ℝ)) q n)
      ((1 - q ^ (3 / 2 : ℝ)) * (q ^ 3 - q ^ (7 / 4 : ℝ)) *
        (q ^ 3 - q ^ (11 / 4 : ℝ)) *
        QCalculus.phi32 (q ^ (3 / 4 : ℝ)) q q (q ^ (3 / 2 : ℝ)) (q ^ (3 / 2 : ℝ)) q q) := by
  have h := theoremnegquart_spec (3 / 4) 1 (3 / 2) (3 / 2) (3 / 4) (7 / 4) (5 / 2) (7 / 2)
    (9 / 4) (13 / 4) (3 / 4) (1 / 2) 3 (7 / 4) (11 / 4) hq (by norm_num)
  rwa [Real.rpow_one, rpow_three] at h

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (1/4, 1/4, 1, 1)` for the
`-1/4`-rate Ramanujan-type series evaluating to `8 Γ(1/4)^2 / π^(3/2)`. -/
theorem qAnalogue_ex17 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (3 / 4 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (7 / 4 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 2 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (1 / 4 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (3 / 4 : ℝ)) q n ^ 2 / TauCeti.qPochhammer q q n) *
        negQuarterPolyAlg (q ^ (1 / 4 : ℝ)) (q ^ (1 / 4 : ℝ)) q q q n)
      ((1 - q) * (q ^ 2 - q ^ (1 / 2 : ℝ)) * (q ^ 2 - q ^ (3 / 2 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 4 : ℝ)) (q ^ (1 / 4 : ℝ)) q q q q q) := by
  have h := theoremnegquart_spec (1 / 4) (1 / 4) 1 1 (3 / 4) (7 / 4) 2 3
    (5 / 2) (7 / 2) (3 / 4) (3 / 4) 2 (1 / 2) (3 / 2) hq (by norm_num)
  rw [Real.rpow_one, Real.rpow_two, rpow_three] at h
  exact h.congr_fun fun n ↦ by ring

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (1/2, 5/6, 1, 2)` for the
`-1/4`-rate Ramanujan-type series evaluating to `2^(25/3) π / (3 Γ(1/3)^3)`. -/
theorem qAnalogue_ex18 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 4) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (8 / 3 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (11 / 3 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (7 / 6 : ℝ)) q n / TauCeti.qPochhammer q q n) *
        negQuarterPolyAlg (q ^ (1 / 2 : ℝ)) (q ^ (5 / 6 : ℝ)) q (q ^ 2) q n)
      ((1 - q ^ 2) * (q ^ 3 - q ^ (4 / 3 : ℝ)) * (q ^ 3 - q ^ (7 / 3 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (5 / 6 : ℝ)) q q (q ^ 2) q q) := by
  have h := theoremnegquart_spec (1 / 2) (5 / 6) 1 2 (3 / 2) (5 / 2) 3 4
    (8 / 3) (11 / 3) (1 / 2) (7 / 6) 3 (4 / 3) (7 / 3) hq (by norm_num)
  rwa [Real.rpow_one, Real.rpow_two, rpow_three, rpow_four] at h

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (3/4, 1/2, 1, 3/2)` for the
`-1/4`-rate Ramanujan-type series evaluating to `15 Γ(1/4)^2 / (28 √(2 π))`. -/
theorem qAnalogue_ex19 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (3 / 4 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (7 / 4 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (9 / 4 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (13 / 4 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 4 : ℝ)) q n) *
        negQuarterPolyAlg (q ^ (3 / 4 : ℝ)) (q ^ (1 / 2 : ℝ)) q (q ^ (3 / 2 : ℝ)) q n)
      ((1 - q ^ (3 / 2 : ℝ)) * (q ^ (5 / 2 : ℝ) - q ^ (5 / 4 : ℝ)) *
        (q ^ (5 / 2 : ℝ) - q ^ (9 / 4 : ℝ)) *
        QCalculus.phi32 (q ^ (3 / 4 : ℝ)) (q ^ (1 / 2 : ℝ)) q q (q ^ (3 / 2 : ℝ)) q q) := by
  have h := theoremnegquart_spec (3 / 4) (1 / 2) 1 (3 / 2) (3 / 4) (7 / 4) (5 / 2) (7 / 2)
    (9 / 4) (13 / 4) (1 / 4) 1 (5 / 2) (5 / 4) (9 / 4) hq (by norm_num)
  rw [Real.rpow_one] at h
  have hq_norm : 1 < ‖q‖ := by rwa [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hq)]
  refine h.congr_fun fun n ↦ ?_
  rw [mul_div_cancel_right₀ _ (qPochhammer_self_ne_zero_of_one_lt_norm hq_norm n)]

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (3/2, 1/6, 2, 1)` for the
`-1/4`-rate Ramanujan-type series evaluating to `2^(14/3) √3 Γ(1/3)^3 / (5 π^2)`. -/
theorem qAnalogue_ex20 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (-1 / 2 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 3 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (10 / 3 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n / TauCeti.qPochhammer (q ^ 2) q n) *
        negQuarterPolyAlg (q ^ (3 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) (q ^ 2) q q n)
      ((1 - q) * (q ^ 3 - q ^ (5 / 3 : ℝ)) * (q ^ 3 - q ^ (8 / 3 : ℝ)) *
        QCalculus.phi32 (q ^ (3 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q (q ^ 2) q q q) := by
  have h := theoremnegquart_spec (3 / 2) (1 / 6) 2 1 (-1 / 2) (1 / 2) 2 3
    (7 / 3) (10 / 3) (1 / 2) (5 / 6) 3 (5 / 3) (8 / 3) hq (by norm_num)
  rwa [Real.rpow_one, Real.rpow_two, rpow_three] at h

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (-1/2, 1/4, 1, 1/2)` for the
`-1/4`-rate Ramanujan-type series evaluating to `21 π^(3/2) / (2 √2 Γ(1/4)^2)`. -/
theorem qAnalogue_ex21 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (11 / 4 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (15 / 4 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (1 / 4 : ℝ)) q n ^ 2 *
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n / TauCeti.qPochhammer q q n) *
        negQuarterPolyAlg (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 4 : ℝ)) q (q ^ (1 / 2 : ℝ)) q n)
      ((1 - q ^ (1 / 2 : ℝ)) * (q ^ (3 / 2 : ℝ) - q ^ (-1 / 4 : ℝ)) *
        (q ^ (3 / 2 : ℝ) - q ^ (3 / 4 : ℝ)) *
        QCalculus.phi32 (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 4 : ℝ)) q q (q ^ (1 / 2 : ℝ)) q q) := by
  have h := theoremnegquart_spec (-1 / 2) (1 / 4) 1 (1 / 2) 1 2 (3 / 2) (5 / 2)
    (11 / 4) (15 / 4) (3 / 2) (1 / 4) (3 / 2) (-1 / 4) (3 / 4) hq (by norm_num)
  rw [Real.rpow_one, Real.rpow_two] at h
  exact h.congr_fun fun n ↦ by ring

/-- Exterior-disk `q`-analogue (`1 < q : ℝ`) at `(a, b, c, d) = (1/2, 1/6, 1, 1)` for the
`-1/4`-rate Ramanujan-type series evaluating to `2^(11/3) Γ(1/3)^3 / (5 √3 π^2)`. -/
theorem qAnalogue_ex22 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 3 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (10 / 3 : ℝ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n / TauCeti.qPochhammer q q n) *
        negQuarterPolyAlg (q ^ (1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q q q n)
      ((1 - q) * (q ^ 2 - q ^ (2 / 3 : ℝ)) * (q ^ 2 - q ^ (5 / 3 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q q q q q) := by
  have h := theoremnegquart_spec (1 / 2) (1 / 6) 1 1 (1 / 2) (3 / 2) 2 3
    (7 / 3) (10 / 3) (1 / 2) (5 / 6) 2 (2 / 3) (5 / 3) hq (by norm_num)
  rwa [Real.rpow_one, Real.rpow_two, rpow_three] at h

end NegQuarterSpecializations

end Papers.arxiv_2602_14314
