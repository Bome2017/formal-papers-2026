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

public import Papers.arxiv_2602_14314.NegTwentySeventhRate

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Explicit `-1/27` `q`-Analogues (Section 4.5, Examples 38--40)

This module formalizes under standard Lean axioms all three exterior-disk (`1 < ‖q‖`) explicit
`q`-analogues in Section 4.5 of John M. Campbell's paper *"The construction of $q$-analogues via
$_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`), proved over any complete
normed field `𝕜` by specializing `theoremnegtwentyseventh_alg`:

1. **`qAnalogue_chu_zhang_27`** (Example 38): `q`-analogue of Chu--Zhang's `-1/27`-rate formula
   for `15 π / 8`, obtained at `(α, β, γ, δ; q) = (q, q, q^3, q^2; q^2)`.
2. **`qAnalogue_chu_zhang_25`** (Example 39): `q`-analogue of Chu--Zhang's `-1/27`-rate formula
   for `π^2 / 2`, obtained at `(α, β, γ, δ; q) = (q, q, q^2, q^2; q)`.
3. **`qAnalogue_chu_zhang_29`** (Example 40): `q`-analogue of Chu--Zhang's `-1/27`-rate formula
   for `30 G`, obtained at `(α, β, γ, δ; q) = (q^2, q, q^3, q^3; q^2)`.

## Main declarations

* `Papers.arxiv_2602_14314.qAnalogue_chu_zhang_27`
* `Papers.arxiv_2602_14314.qAnalogue_chu_zhang_25`
* `Papers.arxiv_2602_14314.qAnalogue_chu_zhang_29`

## Source correspondence

* `qaccelerateV238.tex`:
  - Section 4.5 Example 38 (lines 1502--1530): `qAnalogue_chu_zhang_27`.
  - Section 4.5 Example 39 (lines 1532--1558): `qAnalogue_chu_zhang_25`.
  - Section 4.5 Example 40 (lines 1560--1592): `qAnalogue_chu_zhang_29`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

section NegTwentySeventhExamplesQ

private lemma one_sub_pow_ne_zero_of_one_lt_norm_27 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : 1 - q ^ m ≠ 0 := by
  intro h0
  have heq : q ^ m = 1 := by linear_combination -h0
  have hnorm : ‖q ^ m‖ = 1 := by rw [heq, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hq hm.ne']

private lemma qPochhammer_pow_ne_zero_27 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {a s : ℕ} (ha : 0 < a) (n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  apply one_sub_pow_ne_zero_of_one_lt_norm_27 hq (Nat.add_pos_left ha (s * j))
  rw [pow_add, pow_mul, hj, sub_self]

private lemma qPochhammer_pow_shift_mul_27 {R : Type*} [CommRing R] (q : R) (a s n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n * (1 - q ^ (s * n + a)) =
      (1 - q ^ a) * TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n := by
  have hk := TauCeti.qPochhammer_succ (q ^ a) (q ^ s) n
  have hl := TauCeti.qPochhammer_succ_left (q ^ a) (q ^ s) n
  rw [← pow_mul, ← pow_add, add_comm a (s * n)] at hk
  rw [← pow_add] at hl
  exact hk.symm.trans hl

private lemma qPochhammer_pow_div_shift_27 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {a s : ℕ} (ha : 0 < a) (n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n / TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n =
      (1 - q ^ a) / (1 - q ^ (s * n + a)) := by
  have hd1 : TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n ≠ 0 :=
    qPochhammer_pow_ne_zero_27 hq (Nat.add_pos_left ha s) n
  have hd2 : 1 - q ^ (s * n + a) ≠ 0 :=
    one_sub_pow_ne_zero_of_one_lt_norm_27 hq (Nat.add_pos_right (s * n) ha)
  rw [div_eq_div_iff hd1 hd2]
  exact qPochhammer_pow_shift_mul_27 q a s n

private lemma pow_add_split {R : Type*} [Monoid R] (q : R) (a b : ℕ) :
    q ^ (a + b) = q ^ a * q ^ b := pow_add q a b

private lemma pow_mul_comm_split {R : Type*} [Monoid R] (q : R) (k n : ℕ) :
    q ^ (k * n) = (q ^ n) ^ k := by rw [mul_comm k n, pow_mul]

private lemma two_mul_choose_two_add_n (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    calc
      2 * (n + n.choose 2) + (n + 1) = (2 * n.choose 2 + n) + 2 * n + 1 := by ring
      _ = n ^ 2 + 2 * n + 1 := by rw [ih]
      _ = (n + 1) ^ 2 := by ring

/-- **Section 4.5, Example 38**: exterior-disk `q`-analogue (`1 < ‖q‖`) of Chu--Zhang's `-1/27`
series for `15 π / 8` over any complete normed field `𝕜`, obtained by specializing
`theoremnegtwentyseventh_alg` at `(α, β, γ, δ; q) = (q, q, q^3, q^2; q^2)`. -/
theorem qAnalogue_chu_zhang_27 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    q * (1 - q ^ 5) *
        ∑' k : ℕ, q ^ (2 * k) *
          (TauCeti.qPochhammer q (q ^ 2) k ^ 2 /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n + n ^ 2) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 2 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 7) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 11) (q ^ 6) n)) *
        ((1 - q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 2) + q ^ (4 * n + 3) +
            q ^ (6 * n + 2) - q ^ (6 * n + 5) + q ^ (8 * n + 3) - q ^ (10 * n + 6) -
            q ^ (10 * n + 7) - q ^ (12 * n + 7) - q ^ (14 * n + 8)) /
          (q ^ (2 * n + 1) + q ^ (4 * n + 2) + 1)) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hq2 : 1 < ‖q ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hq two_ne_zero
  have habcd : ‖q * q * q ^ 2‖ < ‖q ^ 3 * q ^ 2‖ := by
    rw [← pow_two q, ← pow_add, ← pow_add, norm_pow, norm_pow]
    exact pow_lt_pow_right₀ hq (by omega)
  have hγ : ∀ m : ℕ, 1 - q ^ 3 * (q ^ 2) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have hδ : ∀ m : ℕ, 1 - q ^ 2 * (q ^ 2) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have hthm := theoremnegtwentyseventh_alg (α := q) (β := q) (γ := q ^ 3) (δ := q ^ 2)
    (q := q ^ 2) hq2 habcd hq0 hq0 hγ hδ
  rw [phi32_self_eq_tsum q q (q ^ 3) (q ^ 2) hq2] at hthm
  have hphi : (∑' k : ℕ, (TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k /
        (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)) *
        (q ^ 2) ^ k) =
      ∑' k : ℕ, q ^ (2 * k) *
        (TauCeti.qPochhammer q (q ^ 2) k ^ 2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) :=
    tsum_congr fun k ↦ by rw [← pow_mul]; ring
  rw [hphi] at hthm
  have h11 : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm_27 hq one_pos
  have h12 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have h13 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have h15 : 1 - q ^ 5 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  set pref : 𝕜 := (1 - q ^ 3) * (1 - q ^ 2) * (q ^ 3 * q ^ 2 * q ^ 2 - q * q) *
    (q ^ 3 * q ^ 2 - q * q) * (q ^ 3 * q ^ 2 - q * q * q ^ 2)
  have hpref_eq : pref = -q ^ 8 * (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) ^ 2 * (1 - q ^ 5) := by
    dsimp only [pref]; ring
  set C : 𝕜 := -q ^ 7 * (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) ^ 2
  have hC_ne : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 7 hq0)) h11) h12)
      (pow_ne_zero 2 h13)
  have hpref_fac : pref = C * (q * (1 - q ^ 5)) := by rw [hpref_eq]; dsimp only [C]; ring
  have hscale := hthm.mul_left C⁻¹
  have hval : C⁻¹ * (pref * ∑' k : ℕ, q ^ (2 * k) *
        (TauCeti.qPochhammer q (q ^ 2) k ^ 2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k))) =
      q * (1 - q ^ 5) * ∑' k : ℕ, q ^ (2 * k) *
        (TauCeti.qPochhammer q (q ^ 2) k ^ 2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) := by
    rw [hpref_fac, mul_assoc, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hscale
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n + n ^ 2) *
          (TauCeti.qPochhammer q (q ^ 2) n ^ 2 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
              TauCeti.qPochhammer (q ^ 7) (q ^ 6) n *
              TauCeti.qPochhammer (q ^ 11) (q ^ 6) n)) *
          ((1 - q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 2) + q ^ (4 * n + 3) +
              q ^ (6 * n + 2) - q ^ (6 * n + 5) + q ^ (8 * n + 3) - q ^ (10 * n + 6) -
              q ^ (10 * n + 7) - q ^ (12 * n + 7) - q ^ (14 * n + 8)) /
            (q ^ (2 * n + 1) + q ^ (4 * n + 2) + 1)) =
        C⁻¹ * ((-1 : 𝕜) ^ n * ((q ^ 2)⁻¹) ^ (n.choose 2) *
          (TauCeti.qPochhammer (q ^ 3 / q) ((q ^ 2) ^ 2) n *
            TauCeti.qPochhammer (q ^ 3 * q ^ 2 / q) ((q ^ 2) ^ 2) n *
            TauCeti.qPochhammer (q ^ 2 / q) ((q ^ 2) ^ 2) n *
            TauCeti.qPochhammer (q ^ 2 * q ^ 2 / q) ((q ^ 2) ^ 2) n /
            (TauCeti.qPochhammer (q ^ 3 * q ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 3 * (q ^ 2) ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 2 * q ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 2 * (q ^ 2) ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 3 * q ^ 2 * (q ^ 2) ^ 2 / (q * q)) ((q ^ 2) ^ 3) n *
              TauCeti.qPochhammer (q ^ 3 * q ^ 2 * (q ^ 2) ^ 3 / (q * q)) ((q ^ 2) ^ 3) n *
              TauCeti.qPochhammer (q ^ 3 * q ^ 2 * (q ^ 2) ^ 4 / (q * q)) ((q ^ 2) ^ 3) n)) *
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 3 / q) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 2 / q) (q ^ 2) n) *
          negTwentySeventhPolyAlg q q (q ^ 3) (q ^ 2) (q ^ 2) n) := fun n ↦ by
    have hq_exp : ((q ^ 2)⁻¹) ^ (n.choose 2) * (q / (q * q ^ 2)) ^ n = (q⁻¹) ^ (n + n ^ 2) := by
      have h1 : q / (q * q ^ 2) = (q⁻¹) ^ 2 := by rw [inv_pow]; field_simp [hq0]
      rw [← inv_pow, ← pow_mul, h1, ← pow_mul, ← pow_add,
        show 2 * n.choose 2 + 2 * n = n + n ^ 2 by have := two_mul_choose_two_add_n n; omega]
    have h1_4n1 : 1 - q ^ (4 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_4n2 : 1 - q ^ (4 * n + 2) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_4n3 : 1 - q ^ (4 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_2n1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have hcyc : q ^ (2 * n + 1) + q ^ (4 * n + 2) + 1 ≠ 0 := fun h0 ↦ by
      have h3 : 1 - q ^ (6 * n + 3) =
          (1 - q ^ (2 * n + 1)) * (q ^ (2 * n + 1) + q ^ (4 * n + 2) + 1) := by
        rw [show 6 * n + 3 = 3 * (2 * n + 1) by omega, pow_mul,
          show 4 * n + 2 = 2 * (2 * n + 1) by omega, pow_mul]
        ring
      rw [h0, mul_zero] at h3
      exact one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega) h3
    have h5_eq : TauCeti.qPochhammer (q ^ 5) (q ^ 4) n =
        TauCeti.qPochhammer q (q ^ 4) n * (1 - q ^ (4 * n + 1)) / (1 - q) := by
      have hr := qPochhammer_pow_shift_mul_27 q 1 4 n
      rw [pow_one, mul_comm (1 - q)] at hr
      exact (eq_div_iff h11).mpr hr.symm
    have h7_eq : TauCeti.qPochhammer (q ^ 7) (q ^ 4) n =
        TauCeti.qPochhammer (q ^ 3) (q ^ 4) n * (1 - q ^ (4 * n + 3)) / (1 - q ^ 3) := by
      have hr := qPochhammer_pow_shift_mul_27 q 3 4 n
      rw [mul_comm (1 - q ^ 3)] at hr
      exact (eq_div_iff h13).mpr hr.symm
    have h6_eq : TauCeti.qPochhammer (q ^ 6) (q ^ 4) n =
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * (1 - q ^ (4 * n + 2)) / (1 - q ^ 2) := by
      have hr := qPochhammer_pow_shift_mul_27 q 2 4 n
      rw [mul_comm (1 - q ^ 2)] at hr
      exact (eq_div_iff h12).mpr hr.symm
    have h9_eq : TauCeti.qPochhammer (q ^ 9) (q ^ 6) n =
        TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
          ((1 - q ^ (2 * n + 1)) * (q ^ (2 * n + 1) + q ^ (4 * n + 2) + 1)) / (1 - q ^ 3) := by
      have hr := qPochhammer_pow_shift_mul_27 q 3 6 n
      have hfac : 1 - q ^ (6 * n + 3) =
          (1 - q ^ (2 * n + 1)) * (q ^ (2 * n + 1) + q ^ (4 * n + 2) + 1) := by
        rw [show 6 * n + 3 = 3 * (2 * n + 1) by omega, pow_mul,
          show 4 * n + 2 = 2 * (2 * n + 1) by omega, pow_mul]
        ring
      rw [hfac, mul_comm (1 - q ^ 3)] at hr
      exact (eq_div_iff h13).mpr hr.symm
    have hpoly : negTwentySeventhPolyAlg q q (q ^ 3) (q ^ 2) (q ^ 2) n =
        (q / (q * q ^ 2)) ^ n *
          (-q ^ 7 * (1 - q ^ (2 * n + 1)) * (1 - q ^ (4 * n + 1)) *
            (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 3)) *
            (1 - q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 2) + q ^ (4 * n + 3) +
              q ^ (6 * n + 2) - q ^ (6 * n + 5) + q ^ (8 * n + 3) - q ^ (10 * n + 6) -
              q ^ (10 * n + 7) - q ^ (12 * n + 7) - q ^ (14 * n + 8))) := by
      rw [negTwentySeventhPolyAlg_def]
      congr 1
      have hqn : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
      rw [hqn]
      set t := q ^ (2 * n)
      rw [show q ^ (2 * n + 1) = t * q by dsimp only [t]; rw [pow_add, pow_one],
        show q ^ (2 * n + 2) = t * q ^ 2 by dsimp only [t]; rw [pow_add],
        show q ^ (4 * n + 1) = t ^ 2 * q by
          dsimp only [t]; rw [← pow_mul, ← pow_succ, show 2 * n * 2 + 1 = 4 * n + 1 by omega],
        show q ^ (4 * n + 2) = t ^ 2 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 2 + 2 = 4 * n + 2 by omega],
        show q ^ (4 * n + 3) = t ^ 2 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 2 + 3 = 4 * n + 3 by omega],
        show q ^ (6 * n + 2) = t ^ 3 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 2 = 6 * n + 2 by omega],
        show q ^ (6 * n + 5) = t ^ 3 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 5 = 6 * n + 5 by omega],
        show q ^ (8 * n + 3) = t ^ 4 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 4 + 3 = 8 * n + 3 by omega],
        show q ^ (10 * n + 6) = t ^ 5 * q ^ 6 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 5 + 6 = 10 * n + 6 by omega],
        show q ^ (10 * n + 7) = t ^ 5 * q ^ 7 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 5 + 7 = 10 * n + 7 by omega],
        show q ^ (12 * n + 7) = t ^ 6 * q ^ 7 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 7 = 12 * n + 7 by omega],
        show q ^ (14 * n + 8) = t ^ 7 * q ^ 8 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 7 + 8 = 14 * n + 8 by omega]]
      ring
    have s_args :
        q ^ 3 / q = q ^ 2 ∧ q ^ 3 * q ^ 2 / q = q ^ 4 ∧ q ^ 2 / q = q ∧
        q ^ 2 * q ^ 2 / q = q ^ 3 ∧ (q ^ 2) ^ 2 = q ^ 4 ∧ (q ^ 2) ^ 3 = q ^ 6 ∧
        q ^ 3 * q ^ 2 = q ^ 5 ∧ q ^ 3 * (q ^ 2) ^ 2 = q ^ 7 ∧ q ^ 2 * q ^ 2 = q ^ 4 ∧
        q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 ∧ q ^ 3 * q ^ 2 * (q ^ 2) ^ 2 / (q * q) = q ^ 7 ∧
        q ^ 3 * q ^ 2 * (q ^ 2) ^ 3 / (q * q) = q ^ 9 ∧
        q ^ 3 * q ^ 2 * (q ^ 2) ^ 4 / (q * q) = q ^ 11 := by
      refine ⟨by field_simp [hq0], by field_simp [hq0], by field_simp [hq0], by field_simp [hq0],
        by ring, by ring, by ring, by ring, by ring, by ring,
        by field_simp [hq0], by field_simp [hq0], by field_simp [hq0]⟩
    rw [hpoly, s_args.2.2.2.2.2.2.2.2.2.2.1, s_args.2.2.2.2.2.2.2.2.2.2.2.1,
      s_args.2.2.2.2.2.2.2.2.2.2.2.2, s_args.2.2.2.2.2.2.2.1, s_args.2.2.2.2.2.2.2.2.2.1,
      s_args.2.1, s_args.2.2.2.1, s_args.2.2.2.2.2.2.1, s_args.2.2.2.2.2.2.2.2.1, s_args.1,
      s_args.2.2.1, s_args.2.2.2.2.1, s_args.2.2.2.2.2.1]
    have h4ne : TauCeti.qPochhammer (q ^ 4) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have hq4_ne : TauCeti.qPochhammer q (q ^ 4) n ≠ 0 := by
      simpa only [pow_one] using qPochhammer_pow_ne_zero_27 hq one_pos n
    have h24_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h34_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h36ne : TauCeti.qPochhammer (q ^ 3) (q ^ 6) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h76ne : TauCeti.qPochhammer (q ^ 7) (q ^ 6) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h116ne : TauCeti.qPochhammer (q ^ 11) (q ^ 6) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    rw [h5_eq, h7_eq, h6_eq, h9_eq]
    dsimp only [C]
    rw [← hq_exp]
    field_simp [hq0, h11, h12, h13, hq4_ne, h24_ne, h34_ne, h4ne, h36ne, h76ne, h116ne,
      h1_4n1, h1_4n2, h1_4n3, h1_2n1, hcyc]
  exact (hscale.congr_fun hterm).tsum_eq.symm

/-- **Section 4.5, Example 39**: exterior-disk `q`-analogue (`1 < ‖q‖`) of Chu--Zhang's `-1/27`
series for `π^2 / 2` over any complete normed field `𝕜`, obtained by specializing
`theoremnegtwentyseventh_alg` at `(α, β, γ, δ; q) = (q, q, q^2, q^2; q)`. -/
theorem qAnalogue_chu_zhang_25 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    -q * (1 - q) ^ 3 * (1 + q) * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2 =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n * (n + 1) / 2) *
        (TauCeti.qPochhammer q q n ^ 3 * TauCeti.qPochhammer q (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 3) n *
            TauCeti.qPochhammer (q ^ 4) (q ^ 3) n *
            TauCeti.qPochhammer (q ^ 5) (q ^ 3) n)) *
        ((-q ^ (2 * n + 1) - q ^ (2 * n + 2) - 3 * q ^ (3 * n + 2) - q ^ (4 * n + 3) +
            q ^ (5 * n + 3) + 2 * q ^ (6 * n + 4) + q ^ (6 * n + 5) + 2 * q ^ (7 * n + 5) +
            q ^ (8 * n + 6) - 1) /
          ((q ^ (n + 1) + 1) * (q ^ (n + 1) + q ^ (2 * n + 2) + 1))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have habcd : ‖q * q * q‖ < ‖q ^ 2 * q ^ 2‖ := by
    rw [show q * q * q = q ^ 3 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring, norm_pow, norm_pow]
    exact pow_lt_pow_right₀ hq (by omega)
  have hγ : ∀ m : ℕ, 1 - q ^ 2 * q ^ m ≠ 0 := fun m ↦ by
    rw [← pow_add]; exact one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have hthm := theoremnegtwentyseventh_alg (α := q) (β := q) (γ := q ^ 2) (δ := q ^ 2)
    (q := q) hq habcd hq0 hq0 hγ hγ
  rw [phi32_self_eq_tsum q q (q ^ 2) (q ^ 2) hq] at hthm
  have h11 : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm_27 hq one_pos
  have h12 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have h13 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have hphi : (∑' k : ℕ, (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k /
        (TauCeti.qPochhammer (q ^ 2) q k * TauCeti.qPochhammer (q ^ 2) q k)) * q ^ k) =
      (1 - q) ^ 2 * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hr := qPochhammer_pow_div_shift_27 hq (a := 1) (s := 1) one_pos k
    simp only [pow_one, one_mul] at hr
    calc
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k /
          (TauCeti.qPochhammer (q ^ 2) q k * TauCeti.qPochhammer (q ^ 2) q k)) * q ^ k
          = (TauCeti.qPochhammer q q k / TauCeti.qPochhammer (q ^ 2) q k) ^ 2 * q ^ k := by ring
      _ = _ := by rw [hr, div_pow]; ring
  rw [hphi] at hthm
  set pref : 𝕜 := (1 - q ^ 2) * (1 - q ^ 2) * (q ^ 2 * q ^ 2 * q - q * q) *
    (q ^ 2 * q ^ 2 - q * q) * (q ^ 2 * q ^ 2 - q * q * q)
  set C : 𝕜 := q ^ 6 * (1 - q) ^ 4 * (1 + q) ^ 2 * (1 + q + q ^ 2)
  have h1q12 : 1 + q + q ^ 2 ≠ 0 := fun h0 ↦ by
    have hfac : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
    rw [h0, mul_zero] at hfac
    exact h13 hfac
  have hq1_ne : 1 + q ≠ 0 := fun h0 ↦ by
    have hfac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [h0, mul_zero] at hfac
    exact h12 hfac
  have hC_ne : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hq0)
      (pow_ne_zero 4 h11)) (pow_ne_zero 2 hq1_ne)) h1q12
  have hpref_fac : pref * (1 - q) ^ 2 = C * (-q * (1 - q) ^ 3 * (1 + q)) := by
    dsimp only [pref, C]; ring
  have hscale := hthm.mul_left C⁻¹
  have hval : C⁻¹ * (pref * ((1 - q) ^ 2 * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2)) =
      -q * (1 - q) ^ 3 * (1 + q) * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2 := by
    rw [← mul_assoc pref, hpref_fac, mul_assoc C, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hscale
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n * (n + 1) / 2) *
          (TauCeti.qPochhammer q q n ^ 3 * TauCeti.qPochhammer q (q ^ 2) n /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 3) (q ^ 3) n *
              TauCeti.qPochhammer (q ^ 4) (q ^ 3) n *
              TauCeti.qPochhammer (q ^ 5) (q ^ 3) n)) *
          ((-q ^ (2 * n + 1) - q ^ (2 * n + 2) - 3 * q ^ (3 * n + 2) - q ^ (4 * n + 3) +
              q ^ (5 * n + 3) + 2 * q ^ (6 * n + 4) + q ^ (6 * n + 5) + 2 * q ^ (7 * n + 5) +
              q ^ (8 * n + 6) - 1) /
            ((q ^ (n + 1) + 1) * (q ^ (n + 1) + q ^ (2 * n + 2) + 1))) =
        C⁻¹ * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) *
          (TauCeti.qPochhammer (q ^ 2 / q) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 2 * q / q) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 2 / q) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 2 * q / q) (q ^ 2) n /
            (TauCeti.qPochhammer (q ^ 2 * q) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 2 * q) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 2 * q ^ 2 * q ^ 2 / (q * q)) (q ^ 3) n *
              TauCeti.qPochhammer (q ^ 2 * q ^ 2 * q ^ 3 / (q * q)) (q ^ 3) n *
              TauCeti.qPochhammer (q ^ 2 * q ^ 2 * q ^ 4 / (q * q)) (q ^ 3) n)) *
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2 / q) q n *
            TauCeti.qPochhammer (q ^ 2 / q) q n) *
          negTwentySeventhPolyAlg q q (q ^ 2) (q ^ 2) q n) := fun n ↦ by
    have hexp_tri : n.choose 2 + n = n * (n + 1) / 2 := by
      have h2 : (n.choose 2 + n) * 2 = n * (n + 1) := by
        have hch := two_mul_choose_two_add_n n
        calc (n.choose 2 + n) * 2 = (2 * n.choose 2 + n) + n := by ring
          _ = n ^ 2 + n := by rw [hch]
          _ = n * (n + 1) := by ring
      exact Nat.eq_div_of_mul_eq_left two_ne_zero h2
    have hq_exp : (q⁻¹) ^ (n.choose 2) * (q / (q * q)) ^ n = (q⁻¹) ^ (n * (n + 1) / 2) := by
      have h1 : q / (q * q) = q⁻¹ := by field_simp [hq0]
      rw [h1, ← pow_add, hexp_tri]
    have h1_n1 : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_2n1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_2n2 : 1 - q ^ (2 * n + 2) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_3n3 : 1 - q ^ (3 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have hden1 : q ^ (n + 1) + 1 ≠ 0 := fun h0 ↦ by
      have h2 : 1 - q ^ (2 * n + 2) = (1 - q ^ (n + 1)) * (q ^ (n + 1) + 1) := by
        rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; ring
      rw [h0, mul_zero] at h2
      exact h1_2n2 h2
    have hden2 : q ^ (n + 1) + q ^ (2 * n + 2) + 1 ≠ 0 := fun h0 ↦ by
      have h3 : 1 - q ^ (3 * n + 3) =
          (1 - q ^ (n + 1)) * (q ^ (n + 1) + q ^ (2 * n + 2) + 1) := by
        rw [show 3 * n + 3 = 3 * (n + 1) by omega, show 2 * n + 2 = 2 * (n + 1) by omega,
          pow_mul, pow_mul]
        ring
      rw [h0, mul_zero] at h3
      exact h1_3n3 h3
    have h3_eq : TauCeti.qPochhammer (q ^ 3) (q ^ 2) n =
        TauCeti.qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) / (1 - q) := by
      have hr := qPochhammer_pow_shift_mul_27 q 1 2 n
      rw [pow_one, show 1 + 2 = 3 by norm_num, mul_comm (1 - q)] at hr
      exact (eq_div_iff h11).mpr hr.symm
    have h4_eq : TauCeti.qPochhammer (q ^ 4) (q ^ 2) n =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 2)) / (1 - q ^ 2) := by
      have hr := qPochhammer_pow_shift_mul_27 q 2 2 n
      rw [show 2 + 2 = 4 by norm_num, mul_comm (1 - q ^ 2)] at hr
      exact (eq_div_iff h12).mpr hr.symm
    have h6_eq : TauCeti.qPochhammer (q ^ 6) (q ^ 3) n =
        TauCeti.qPochhammer (q ^ 3) (q ^ 3) n *
          ((1 - q ^ (n + 1)) * (q ^ (n + 1) + q ^ (2 * n + 2) + 1)) / (1 - q ^ 3) := by
      have hr := qPochhammer_pow_shift_mul_27 q 3 3 n
      have hfac : 1 - q ^ (3 * n + 3) =
          (1 - q ^ (n + 1)) * (q ^ (n + 1) + q ^ (2 * n + 2) + 1) := by
        rw [show 3 * n + 3 = 3 * (n + 1) by omega, show 2 * n + 2 = 2 * (n + 1) by omega,
          pow_mul, pow_mul]
        ring
      rw [hfac, show 3 + 3 = 6 by norm_num, mul_comm (1 - q ^ 3)] at hr
      exact (eq_div_iff h13).mpr hr.symm
    have hpoly : negTwentySeventhPolyAlg q q (q ^ 2) (q ^ 2) q n =
        (q / (q * q)) ^ n *
          (q ^ 6 * (1 - q ^ (n + 1)) ^ 3 * (1 - q ^ (2 * n + 1)) * (q ^ (n + 1) + 1) *
            (-q ^ (2 * n + 1) - q ^ (2 * n + 2) - 3 * q ^ (3 * n + 2) - q ^ (4 * n + 3) +
              q ^ (5 * n + 3) + 2 * q ^ (6 * n + 4) + q ^ (6 * n + 5) + 2 * q ^ (7 * n + 5) +
              q ^ (8 * n + 6) - 1)) := by
      rw [negTwentySeventhPolyAlg_def]
      congr 1
      set t := q ^ n
      rw [show q ^ (n + 1) = t * q by dsimp only [t]; rw [pow_add, pow_one],
        show q ^ (2 * n + 1) = t ^ 2 * q by
          dsimp only [t]; rw [← pow_mul, ← pow_succ, show n * 2 + 1 = 2 * n + 1 by omega],
        show q ^ (2 * n + 2) = t ^ 2 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 2 + 2 = 2 * n + 2 by omega],
        show q ^ (3 * n + 2) = t ^ 3 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 3 + 2 = 3 * n + 2 by omega],
        show q ^ (4 * n + 3) = t ^ 4 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 4 + 3 = 4 * n + 3 by omega],
        show q ^ (5 * n + 3) = t ^ 5 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 5 + 3 = 5 * n + 3 by omega],
        show q ^ (6 * n + 4) = t ^ 6 * q ^ 4 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 6 + 4 = 6 * n + 4 by omega],
        show q ^ (6 * n + 5) = t ^ 6 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 6 + 5 = 6 * n + 5 by omega],
        show q ^ (7 * n + 5) = t ^ 7 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 7 + 5 = 7 * n + 5 by omega],
        show q ^ (8 * n + 6) = t ^ 8 * q ^ 6 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show n * 8 + 6 = 8 * n + 6 by omega]]
      ring
    have s_args :
        q ^ 2 / q = q ∧ q ^ 2 * q / q = q ^ 2 ∧ q ^ 2 * q = q ^ 3 ∧
        q ^ 2 * q ^ 2 = q ^ 4 ∧ q ^ 2 * q ^ 2 * q ^ 2 / (q * q) = q ^ 4 ∧
        q ^ 2 * q ^ 2 * q ^ 3 / (q * q) = q ^ 5 ∧
        q ^ 2 * q ^ 2 * q ^ 4 / (q * q) = q ^ 6 := by
      refine ⟨by field_simp [hq0], by field_simp [hq0], by ring, by ring,
        by field_simp [hq0], by field_simp [hq0], by field_simp [hq0]⟩
    rw [hpoly, s_args.2.2.2.2.1, s_args.2.2.2.2.2.1, s_args.2.2.2.2.2.2, s_args.2.1, s_args.1,
      s_args.2.2.1, s_args.2.2.2.1]
    have hq2_ne : TauCeti.qPochhammer q (q ^ 2) n ≠ 0 := by
      simpa only [pow_one] using qPochhammer_pow_ne_zero_27 hq one_pos n
    have h22_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h32_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h33_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 3) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h43_ne : TauCeti.qPochhammer (q ^ 4) (q ^ 3) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h53_ne : TauCeti.qPochhammer (q ^ 5) (q ^ 3) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have hfac22 : 1 - q ^ (2 * n + 2) = (1 - q ^ (n + 1)) * (q ^ (n + 1) + 1) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; ring
    have h12_fac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    have h13_fac : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
    rw [h3_eq, h4_eq, h6_eq, hfac22, h12_fac, h13_fac]
    dsimp only [C]
    rw [← hq_exp]
    field_simp [hq0, h11, hq1_ne, h1q12, hq2_ne, h22_ne, h33_ne, h43_ne, h53_ne,
      h1_n1, h1_2n1, hden1, hden2]
  exact (hscale.congr_fun hterm).tsum_eq.symm

/-- **Section 4.5, Example 40**: exterior-disk `q`-analogue (`1 < ‖q‖`) of Chu--Zhang's `-1/27`
series for `30 G` over any complete normed field `𝕜`, obtained by specializing
`theoremnegtwentyseventh_alg` at `(α, β, γ, δ; q) = (q^2, q, q^3, q^3; q^2)`. -/
theorem qAnalogue_chu_zhang_29 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    q * (1 - q ^ 5) *
        ∑' k : ℕ, (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2) *
        (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 7) (q ^ 6) n *
            TauCeti.qPochhammer (q ^ 11) (q ^ 6) n)) *
        ((q ^ (2 * n + 1) - 2 * q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 2) -
            q ^ (4 * n + 3) + q ^ (4 * n + 4) + q ^ (6 * n + 2) + 2 * q ^ (6 * n + 3) -
            q ^ (6 * n + 4) - q ^ (6 * n + 5) + q ^ (8 * n + 3) - q ^ (8 * n + 4) -
            2 * q ^ (8 * n + 5) - q ^ (8 * n + 6) + q ^ (8 * n + 7) - q ^ (10 * n + 5) -
            q ^ (10 * n + 6) - q ^ (10 * n + 7) + q ^ (10 * n + 8) - q ^ (12 * n + 6) -
            q ^ (12 * n + 7) - q ^ (12 * n + 8) + q ^ (12 * n + 9) - q ^ (14 * n + 8) +
            q ^ (14 * n + 9) + q ^ (14 * n + 10) + q ^ (16 * n + 10) + q ^ (18 * n + 11) + 1) /
          ((1 - q ^ (4 * n + 1)) * (1 - q ^ (4 * n + 3)) *
            (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2)))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hq2 : 1 < ‖q ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hq two_ne_zero
  have habcd : ‖q ^ 2 * q * q ^ 2‖ < ‖q ^ 3 * q ^ 3‖ := by
    rw [show q ^ 2 * q * q ^ 2 = q ^ 5 by ring, show q ^ 3 * q ^ 3 = q ^ 6 by ring,
      norm_pow, norm_pow]
    exact pow_lt_pow_right₀ hq (by omega)
  have hγ : ∀ m : ℕ, 1 - q ^ 3 * (q ^ 2) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have hthm := theoremnegtwentyseventh_alg (α := q ^ 2) (β := q) (γ := q ^ 3) (δ := q ^ 3)
    (q := q ^ 2) hq2 habcd (pow_ne_zero 2 hq0) hq0 hγ hγ
  rw [phi32_self_eq_tsum (q ^ 2) q (q ^ 3) (q ^ 3) hq2] at hthm
  have h11 : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_one_lt_norm_27 hq one_pos
  have h13 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have h15 : 1 - q ^ 5 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
  have hphi : (∑' k : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) *
          (q ^ 2) ^ k) =
      (1 - q) * ∑' k : ℕ, (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hr := qPochhammer_pow_div_shift_27 hq (a := 1) (s := 2) one_pos k
    rw [pow_one, show 1 + 2 = 3 by norm_num] at hr
    have hk_ne : 1 - q ^ (2 * k + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have hq3_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 2) k ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) k
    calc
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) *
          (q ^ 2) ^ k
          = (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
              (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
              q ^ (2 * k) := by rw [← pow_mul]; ring
      _ = (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
            ((1 - q) / (1 - q ^ (2 * k + 1))) * q ^ (2 * k) := by rw [hr]
      _ = (1 - q) * ((q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) := by
          field_simp [hk_ne, hq3_ne]
  rw [hphi] at hthm
  set pref : 𝕜 := (1 - q ^ 3) * (1 - q ^ 3) * (q ^ 3 * q ^ 3 * q ^ 2 - q ^ 2 * q) *
    (q ^ 3 * q ^ 3 - q ^ 2 * q) * (q ^ 3 * q ^ 3 - q ^ 2 * q * q ^ 2)
  set C : 𝕜 := -q ^ 10 * (1 - q) ^ 2 * (1 - q ^ 3) ^ 3
  have hC_ne : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 10 hq0)) (pow_ne_zero 2 h11))
      (pow_ne_zero 3 h13)
  have hpref_fac : pref * (1 - q) = C * (q * (1 - q ^ 5)) := by dsimp only [pref, C]; ring
  have hscale := hthm.mul_left C⁻¹
  have hval : C⁻¹ * (pref * ((1 - q) *
        ∑' k : ℕ, (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k))) =
      q * (1 - q ^ 5) *
        ∑' k : ℕ, (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) := by
    rw [← mul_assoc pref, hpref_fac, mul_assoc C, inv_mul_cancel_left₀ hC_ne]
  rw [hval] at hscale
  have hterm : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n ^ 2) *
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
              TauCeti.qPochhammer (q ^ 7) (q ^ 6) n *
              TauCeti.qPochhammer (q ^ 11) (q ^ 6) n)) *
          ((q ^ (2 * n + 1) - 2 * q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 2) -
              q ^ (4 * n + 3) + q ^ (4 * n + 4) + q ^ (6 * n + 2) + 2 * q ^ (6 * n + 3) -
              q ^ (6 * n + 4) - q ^ (6 * n + 5) + q ^ (8 * n + 3) - q ^ (8 * n + 4) -
              2 * q ^ (8 * n + 5) - q ^ (8 * n + 6) + q ^ (8 * n + 7) - q ^ (10 * n + 5) -
              q ^ (10 * n + 6) - q ^ (10 * n + 7) + q ^ (10 * n + 8) - q ^ (12 * n + 6) -
              q ^ (12 * n + 7) - q ^ (12 * n + 8) + q ^ (12 * n + 9) - q ^ (14 * n + 8) +
              q ^ (14 * n + 9) + q ^ (14 * n + 10) + q ^ (16 * n + 10) + q ^ (18 * n + 11) + 1) /
            ((1 - q ^ (4 * n + 1)) * (1 - q ^ (4 * n + 3)) *
              (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2)))) =
        C⁻¹ * ((-1 : 𝕜) ^ n * ((q ^ 2)⁻¹) ^ (n.choose 2) *
          (TauCeti.qPochhammer (q ^ 3 / q ^ 2) ((q ^ 2) ^ 2) n *
            TauCeti.qPochhammer (q ^ 3 * q ^ 2 / q ^ 2) ((q ^ 2) ^ 2) n *
            TauCeti.qPochhammer (q ^ 3 / q ^ 2) ((q ^ 2) ^ 2) n *
            TauCeti.qPochhammer (q ^ 3 * q ^ 2 / q ^ 2) ((q ^ 2) ^ 2) n /
            (TauCeti.qPochhammer (q ^ 3 * q ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 3 * (q ^ 2) ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 3 * q ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 3 * (q ^ 2) ^ 2) ((q ^ 2) ^ 2) n *
              TauCeti.qPochhammer (q ^ 3 * q ^ 3 * (q ^ 2) ^ 2 / (q ^ 2 * q)) ((q ^ 2) ^ 3) n *
              TauCeti.qPochhammer (q ^ 3 * q ^ 3 * (q ^ 2) ^ 3 / (q ^ 2 * q)) ((q ^ 2) ^ 3) n *
              TauCeti.qPochhammer (q ^ 3 * q ^ 3 * (q ^ 2) ^ 4 / (q ^ 2 * q)) ((q ^ 2) ^ 3) n)) *
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 3 / q) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3 / q) (q ^ 2) n) *
          negTwentySeventhPolyAlg (q ^ 2) q (q ^ 3) (q ^ 3) (q ^ 2) n) := fun n ↦ by
    have hq_exp : ((q ^ 2)⁻¹) ^ (n.choose 2) * (q ^ 2 / (q * q ^ 2)) ^ n = (q⁻¹) ^ (n ^ 2) := by
      have h1 : q ^ 2 / (q * q ^ 2) = q⁻¹ := by field_simp [hq0]
      rw [← inv_pow, ← pow_mul, h1, ← pow_add, two_mul_choose_two_add_n n]
    have h1_2n1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_4n1 : 1 - q ^ (4 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_4n3 : 1 - q ^ (4 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have h1_6n3 : 1 - q ^ (6 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm_27 hq (by omega)
    have hcyc : 1 + q ^ (2 * n + 1) + q ^ (4 * n + 2) ≠ 0 := fun h0 ↦ by
      have h3 : 1 - q ^ (6 * n + 3) =
          (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2)) := by
        rw [show 6 * n + 3 = 3 * (2 * n + 1) by omega, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
          pow_mul, pow_mul]
        ring
      rw [h0, mul_zero] at h3
      exact h1_6n3 h3
    have h5_eq : TauCeti.qPochhammer (q ^ 5) (q ^ 4) n =
        TauCeti.qPochhammer q (q ^ 4) n * (1 - q ^ (4 * n + 1)) / (1 - q) := by
      have hr := qPochhammer_pow_shift_mul_27 q 1 4 n
      rw [pow_one, mul_comm (1 - q)] at hr
      exact (eq_div_iff h11).mpr hr.symm
    have h7_eq : TauCeti.qPochhammer (q ^ 7) (q ^ 4) n =
        TauCeti.qPochhammer (q ^ 3) (q ^ 4) n * (1 - q ^ (4 * n + 3)) / (1 - q ^ 3) := by
      have hr := qPochhammer_pow_shift_mul_27 q 3 4 n
      rw [mul_comm (1 - q ^ 3)] at hr
      exact (eq_div_iff h13).mpr hr.symm
    have h9_eq : TauCeti.qPochhammer (q ^ 9) (q ^ 6) n =
        TauCeti.qPochhammer (q ^ 3) (q ^ 6) n *
          ((1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2))) / (1 - q ^ 3) := by
      have hr := qPochhammer_pow_shift_mul_27 q 3 6 n
      have hfac : 1 - q ^ (6 * n + 3) =
          (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) + q ^ (4 * n + 2)) := by
        rw [show 6 * n + 3 = 3 * (2 * n + 1) by omega, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
          pow_mul, pow_mul]
        ring
      rw [hfac, mul_comm (1 - q ^ 3)] at hr
      exact (eq_div_iff h13).mpr hr.symm
    have hpoly : negTwentySeventhPolyAlg (q ^ 2) q (q ^ 3) (q ^ 3) (q ^ 2) n =
        (q ^ 2 / (q * q ^ 2)) ^ n *
          (-q ^ 10 * (1 - q ^ (2 * n + 1)) * (1 - q ^ (4 * n + 1)) * (1 - q ^ (4 * n + 3)) *
            (q ^ (2 * n + 1) - 2 * q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 2) -
              q ^ (4 * n + 3) + q ^ (4 * n + 4) + q ^ (6 * n + 2) + 2 * q ^ (6 * n + 3) -
              q ^ (6 * n + 4) - q ^ (6 * n + 5) + q ^ (8 * n + 3) - q ^ (8 * n + 4) -
              2 * q ^ (8 * n + 5) - q ^ (8 * n + 6) + q ^ (8 * n + 7) - q ^ (10 * n + 5) -
              q ^ (10 * n + 6) - q ^ (10 * n + 7) + q ^ (10 * n + 8) - q ^ (12 * n + 6) -
              q ^ (12 * n + 7) - q ^ (12 * n + 8) + q ^ (12 * n + 9) - q ^ (14 * n + 8) +
              q ^ (14 * n + 9) + q ^ (14 * n + 10) + q ^ (16 * n + 10) +
              q ^ (18 * n + 11) + 1)) := by
      rw [negTwentySeventhPolyAlg_def]
      congr 1
      have hqn : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
      rw [hqn]
      set t := q ^ (2 * n)
      rw [show q ^ (2 * n + 1) = t * q by dsimp only [t]; rw [pow_add, pow_one],
        show q ^ (2 * n + 2) = t * q ^ 2 by dsimp only [t]; rw [pow_add],
        show q ^ (4 * n + 1) = t ^ 2 * q by
          dsimp only [t]; rw [← pow_mul, ← pow_succ, show 2 * n * 2 + 1 = 4 * n + 1 by omega],
        show q ^ (4 * n + 2) = t ^ 2 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 2 + 2 = 4 * n + 2 by omega],
        show q ^ (4 * n + 3) = t ^ 2 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 2 + 3 = 4 * n + 3 by omega],
        show q ^ (4 * n + 4) = t ^ 2 * q ^ 4 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 2 + 4 = 4 * n + 4 by omega],
        show q ^ (6 * n + 2) = t ^ 3 * q ^ 2 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 2 = 6 * n + 2 by omega],
        show q ^ (6 * n + 3) = t ^ 3 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 3 = 6 * n + 3 by omega],
        show q ^ (6 * n + 4) = t ^ 3 * q ^ 4 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 4 = 6 * n + 4 by omega],
        show q ^ (6 * n + 5) = t ^ 3 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 3 + 5 = 6 * n + 5 by omega],
        show q ^ (8 * n + 3) = t ^ 4 * q ^ 3 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 4 + 3 = 8 * n + 3 by omega],
        show q ^ (8 * n + 4) = t ^ 4 * q ^ 4 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 4 + 4 = 8 * n + 4 by omega],
        show q ^ (8 * n + 5) = t ^ 4 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 4 + 5 = 8 * n + 5 by omega],
        show q ^ (8 * n + 6) = t ^ 4 * q ^ 6 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 4 + 6 = 8 * n + 6 by omega],
        show q ^ (8 * n + 7) = t ^ 4 * q ^ 7 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 4 + 7 = 8 * n + 7 by omega],
        show q ^ (10 * n + 5) = t ^ 5 * q ^ 5 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 5 + 5 = 10 * n + 5 by omega],
        show q ^ (10 * n + 6) = t ^ 5 * q ^ 6 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 5 + 6 = 10 * n + 6 by omega],
        show q ^ (10 * n + 7) = t ^ 5 * q ^ 7 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 5 + 7 = 10 * n + 7 by omega],
        show q ^ (10 * n + 8) = t ^ 5 * q ^ 8 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 5 + 8 = 10 * n + 8 by omega],
        show q ^ (12 * n + 6) = t ^ 6 * q ^ 6 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 6 = 12 * n + 6 by omega],
        show q ^ (12 * n + 7) = t ^ 6 * q ^ 7 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 7 = 12 * n + 7 by omega],
        show q ^ (12 * n + 8) = t ^ 6 * q ^ 8 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 8 = 12 * n + 8 by omega],
        show q ^ (12 * n + 9) = t ^ 6 * q ^ 9 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 6 + 9 = 12 * n + 9 by omega],
        show q ^ (14 * n + 8) = t ^ 7 * q ^ 8 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 7 + 8 = 14 * n + 8 by omega],
        show q ^ (14 * n + 9) = t ^ 7 * q ^ 9 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 7 + 9 = 14 * n + 9 by omega],
        show q ^ (14 * n + 10) = t ^ 7 * q ^ 10 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 7 + 10 = 14 * n + 10 by omega],
        show q ^ (16 * n + 10) = t ^ 8 * q ^ 10 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 8 + 10 = 16 * n + 10 by omega],
        show q ^ (18 * n + 11) = t ^ 9 * q ^ 11 by
          dsimp only [t]; rw [← pow_mul, ← pow_add, show 2 * n * 9 + 11 = 18 * n + 11 by omega]]
      ring
    have s_args :
        q ^ 3 / q ^ 2 = q ∧ q ^ 3 * q ^ 2 / q ^ 2 = q ^ 3 ∧ (q ^ 2) ^ 2 = q ^ 4 ∧
        (q ^ 2) ^ 3 = q ^ 6 ∧ q ^ 3 * q ^ 2 = q ^ 5 ∧ q ^ 3 * (q ^ 2) ^ 2 = q ^ 7 ∧
        q ^ 3 * q ^ 3 * (q ^ 2) ^ 2 / (q ^ 2 * q) = q ^ 7 ∧
        q ^ 3 * q ^ 3 * (q ^ 2) ^ 3 / (q ^ 2 * q) = q ^ 9 ∧
        q ^ 3 * q ^ 3 * (q ^ 2) ^ 4 / (q ^ 2 * q) = q ^ 11 ∧ q ^ 3 / q = q ^ 2 := by
      refine ⟨by field_simp [hq0], by field_simp [hq0], by ring, by ring, by ring, by ring,
        by field_simp [hq0], by field_simp [hq0], by field_simp [hq0], by field_simp [hq0]⟩
    rw [hpoly, s_args.2.2.2.2.2.2.1, s_args.2.2.2.2.2.2.2.1, s_args.2.2.2.2.2.2.2.2.1,
      s_args.2.2.2.2.2.1, s_args.2.1, s_args.2.2.2.2.1, s_args.1, s_args.2.2.1, s_args.2.2.2.1,
      s_args.2.2.2.2.2.2.2.2.2]
    have hq4_ne : TauCeti.qPochhammer q (q ^ 4) n ≠ 0 := by
      simpa only [pow_one] using qPochhammer_pow_ne_zero_27 hq one_pos n
    have h34_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h36_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 6) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h76_ne : TauCeti.qPochhammer (q ^ 7) (q ^ 6) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    have h116_ne : TauCeti.qPochhammer (q ^ 11) (q ^ 6) n ≠ 0 :=
      qPochhammer_pow_ne_zero_27 hq (by omega) n
    rw [h5_eq, h7_eq, h9_eq]
    dsimp only [C]
    rw [← hq_exp]
    field_simp [hq0, h11, h13, hq4_ne, h34_ne, h36_ne, h76_ne, h116_ne,
      h1_2n1, h1_4n1, h1_4n3, hcyc]
  exact (hscale.congr_fun hterm).tsum_eq.symm

end NegTwentySeventhExamplesQ

end Papers.arxiv_2602_14314
