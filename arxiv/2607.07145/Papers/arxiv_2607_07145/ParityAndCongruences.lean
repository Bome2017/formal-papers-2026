module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric H. Liu, Ernest X. W. Xia, "A proof of
   Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series",
   arXiv:2607.07145v2, https://arxiv.org/abs/2607.07145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07145.FormalIdentities
public import Papers.arxiv_2607_07145.QuadraticFormR2
public import Papers.arxiv_2607_07145.SeriesModuloTwo

/-!
# Parity of `t_o(n)` and Modulo-$8$ Congruences for `s_1(n)`

Formalization of Eq. `(2.12)`, Theorem 1.3, the modulo-$8$ decomposition Eqs. `(3.2)`–`(3.8)`,
and Theorem 1.4 from Liu and Xia, *A proof of Andrews-El Bachraoui's conjecture on the parity of
coefficients of a $q$-series* (`arXiv:2607.07145v2`, under standard Lean axioms).

## Main declarations

* `uCount_succ_and_chi_eq_zero_of_r2_eq_zero`
* `toCoeff_even_of_not_represented`, `toCoeff_even_of_prime_dvd_odd_multiplicity`,
  `toCoeff_even_witness_seven`
* `s1_modEq_eight`, `multiplicity_twentyFour_add_three_eq`
* `uCount_congr_arg_eq_zero`, `chi_pred_congr_arg_eq_zero`, `chi_congr_arg_counterexample`,
  `mu_congr_arg_eq_zero`
* `s1_congr_mod_eight`, `s1_congr_mod_eight_witness_five`, `s1_mod_eight_mod_twentyFive`

## Source correspondence

* Section 2:
  - Eq. `(2.12)`: `uCount_succ_and_chi_eq_zero_of_r2_eq_zero`.
  - Theorem 1.3 (Eq. `(1.3)`, confirming Conjecture 1.2 of Andrews–El Bachraoui):
    `toCoeff_even_of_not_represented` (quadratic-form representation form) and
    `toCoeff_even_of_prime_dvd_odd_multiplicity` (prime-exponent form), with non-vacuity
    witness `toCoeff_even_witness_seven` at $(n, p) = (7, 5)$.
* Section 3:
  - Eqs. `(3.2)` and `(3.4)`: `s1_modEq_eight`.
  - $p$-adic valuation calculation in the proof of Theorem 1.4:
    `multiplicity_twentyFour_add_three_eq`.
  - Eqs. `(3.5)` and `(3.6)`: `uCount_congr_arg_eq_zero`.
  - Amended shift-index form of Eq. `(3.7)`: `chi_pred_congr_arg_eq_zero`, together with
    `chi_congr_arg_counterexample` for the literal unshifted display in Eq. `(3.7)`.
  - Eq. `(3.8)`: `mu_congr_arg_eq_zero`.
  - Theorem 1.4 (Eq. `(1.4)`): `s1_congr_mod_eight`, with non-vacuity witness
    `s1_congr_mod_eight_witness_five` at $(p, k, n) = (5, 0, 1)$.
  - Closing $p = 5, k = 0$ corollary: `s1_mod_eight_mod_twentyFive`.

## Formalization notes

In Section 3 of `arXiv:2607.07145v2` (Eq. `(3.7)` in the proof of Theorem 1.4, following
Eq. `(3.4)`), the paper writes $\chi(p^{2\alpha+1}n + (p^{2\alpha+2}-1)/8) = 0$ where
Eq. `(3.4)` evaluates $\chi(N - 1)$. At $(p, \alpha, n) = (7, 0, 2)$ one has $N = 20$ and
$\chi(20) = 1 \neq 0$ (`chi_congr_arg_counterexample`), whereas the needed identity
$\chi(N - 1) = 0$ holds (`chi_pred_congr_arg_eq_zero`).
-/

public section

namespace Papers.arxiv_2607_07145

open PowerSeries

/-! ### Parity of `t_o(n)` -/

section TheoremOne

/-- Simultaneous vanishing of $u_1(n + 1)$, $u_2(n + 1)$, and $\chi(n)$ whenever
$r_2(8n + 9) = 0$. -/
theorem uCount_succ_and_chi_eq_zero_of_r2_eq_zero {n : ℕ} (hr : r2 (8 * n + 9) = 0) :
    uCount1 (n + 1) = 0 ∧ uCount2 (n + 1) = 0 ∧ chi n = 0 := by
  have hr3 : r2 (3 * (8 * n + 9)) = 0 := r2_three_mul_eq_zero_of_r2_eq_zero (by omega) hr
  have hno := (r2_eq_zero_iff_not_exists (3 * (8 * n + 9))).mp hr3
  have h1 : uCount1 (n + 1) = 0 :=
    (uCount1_eq_zero_iff (n + 1)).mpr fun k m hkm ↦
      hno (12 * (m : ℤ) + 1) (6 * k + 1) (by push_cast at hkm ⊢; linarith)
  have h2 : uCount2 (n + 1) = 0 :=
    (uCount2_eq_zero_iff (n + 1)).mpr fun k m hkm ↦
      hno (12 * (m : ℤ) + 5) (6 * k + 1) (by push_cast at hkm ⊢; linarith)
  have hchi : chi n = 0 := by
    rw [chi_eq_zero_iff]
    rintro ⟨m, hm⟩
    have hr0 := (r2_eq_zero_iff_not_exists (8 * n + 9)).mp hr
    exact hr0 (4 * (m : ℤ) + 1) 0 (by push_cast; linarith)
  exact ⟨h1, h2, hchi⟩

/-- Parity criterion in quadratic-form representation terms: if $8n + 9$ is not represented by
$x^2 + 2y^2$ over $\mathbb{Z}$, then $t_o(n) \equiv 0 \pmod 2$. -/
theorem toCoeff_even_of_not_represented {n : ℕ}
    (hn : ∀ x y : ℤ, x ^ 2 + 2 * y ^ 2 ≠ 8 * (n : ℤ) + 9) :
    toCoeff n ≡ 0 [ZMOD 2] := by
  have hr : r2 (8 * n + 9) = 0 :=
    (r2_eq_zero_iff_not_exists (8 * n + 9)).mpr fun x y hxy ↦
      hn x y (by exact_mod_cast hxy)
  obtain ⟨h1, h2, hchi⟩ := uCount_succ_and_chi_eq_zero_of_r2_eq_zero hr
  have hsum := toCoeff_modTwo_eq_sum n
  rw [uCount_def, h1, h2, hchi] at hsum
  simpa using hsum

/-- Parity criterion in prime-factorization terms: if $8n + 9$ has a prime divisor
$p \equiv 5, 7 \pmod 8$ of odd multiplicity, then $t_o(n) \equiv 0 \pmod 2$. -/
theorem toCoeff_even_of_prime_dvd_odd_multiplicity {n p : ℕ} (hp : p.Prime)
    (hp57 : p % 8 = 5 ∨ p % 8 = 7) (hodd : Odd (multiplicity p (8 * n + 9))) :
    toCoeff n ≡ 0 [ZMOD 2] := by
  have hr : r2 (8 * n + 9) = 0 := (r2_eq_zero_iff (by omega)).mpr ⟨p, hp, hp57, hodd⟩
  exact toCoeff_even_of_not_represented fun x y hxy ↦
    (r2_eq_zero_iff_not_exists (8 * n + 9)).mp hr x y (by exact_mod_cast hxy)

/-- Concrete non-vacuity witness for `toCoeff_even_of_prime_dvd_odd_multiplicity` at
$(n, p) = (7, 5)$, where $8 \cdot 7 + 9 = 65 = 5 \cdot 13$ has $\nu_5(65) = 1$ and
$t_o(7) \equiv 0 \pmod 2$. -/
theorem toCoeff_even_witness_seven :
    Nat.Prime 5 ∧ (5 % 8 = 5 ∨ 5 % 8 = 7) ∧
      Odd (multiplicity 5 (8 * 7 + 9)) ∧ toCoeff 7 ≡ 0 [ZMOD 2] := by
  have hp : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have hmult : multiplicity 5 (8 * 7 + 9) = 1 := by
    rw [show 8 * 7 + 9 = 5 * 13 by norm_num, Nat.multiplicity_mul (by decide) (by decide),
      Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  have hodd : Odd (multiplicity 5 (8 * 7 + 9)) := by rw [hmult]; exact ⟨0, rfl⟩
  exact ⟨hp, Or.inl rfl, hodd, toCoeff_even_of_prime_dvd_odd_multiplicity hp (Or.inl rfl) hodd⟩

end TheoremOne

/-! ### Modulo-$8$ Congruences for `s_1(n)` -/

section ModEightCongruences

/-- Modulo-$8$ decomposition of $s_1(n)$: for every $n \in \mathbb{N}$,
$s_1(n) \equiv 4 u(n) + 4 \chi((n : \mathbb{Z}) - 1) + \mu(n) \pmod 8$. -/
theorem s1_modEq_eight (n : ℕ) :
    (s1 n : ℤ) ≡ 4 * (uCount n : ℤ) + 4 * chi ((n : ℤ) - 1) + mu n [ZMOD 8] := by
  have h1 := congrArg (PowerSeries.coeff n) seriesS1_eq_altTri_add_four_mul_X_mul_seriesTo
  rw [coeff_seriesS1_eq_s1, map_add, coeff_altTriSeries, mul_assoc,
    show (4 : ℤ⟦X⟧) = C 4 by simp, PowerSeries.coeff_C_mul] at h1
  have h2 := seriesTo_modTwo n
  rw [map_add] at h2
  have hM := coeff_P2_mul_seriesEvenP_modTwo n
  rw [← Nat.cast_add, ← uCount_def] at hM
  have hC := coeff_oddTriSeries_eq_chi n
  have h4_mod : 4 * PowerSeries.coeff n (X * seriesTo) ≡
      4 * ((uCount n : ℤ) + chi ((n : ℤ) - 1)) [ZMOD 8] := by
    have h2' := h2.trans (hM.add (by rw [hC]))
    rw [Int.modEq_iff_dvd] at h2' ⊢
    obtain ⟨k, hk⟩ := h2'
    exact ⟨k, by linarith⟩
  rw [h1]
  have hfin := (Int.ModEq.refl (mu n)).add h4_mod
  have heq1 : mu n + 4 * ((uCount n : ℤ) + chi ((n : ℤ) - 1)) =
      4 * (uCount n : ℤ) + 4 * chi ((n : ℤ) - 1) + mu n := by ring
  rw [heq1] at hfin
  exact hfin

private lemma p_sq_sub_one_dvd_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    8 ∣ p ^ (2 * k + 2) - 1 := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have h8 : p ^ 2 % 8 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h <;>
      rw [h]
  have hpow : p ^ (2 * k + 2) % 8 = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
    have : ∀ m : ℕ, (p ^ 2) ^ m % 8 = 1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.mul_mod, ihm, h8]
    exact this (k + 1)
  have hpos : 1 ≤ p ^ (2 * k + 2) := Nat.one_le_pow _ _ hp.pos
  omega

/-- Exact $p$-adic valuation identity: for a prime $p \equiv 5, 7 \pmod 8$ and $p \nmid n$,
$\nu_p(24(p^{2k+1}n + (p^{2k+2}-1)/8) + 3) = 2k + 1$. -/
theorem multiplicity_twentyFour_add_three_eq {p : ℕ} (hp : p.Prime)
    (hp57 : p % 8 = 5 ∨ p % 8 = 7) {k n : ℕ} (hpn : ¬ p ∣ n) :
    multiplicity p (24 * (p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8) + 3) = 2 * k + 1 := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have h8 := p_sq_sub_one_dvd_eight hp hp2 k
  have hdiv : 24 * ((p ^ (2 * k + 2) - 1) / 8) + 3 = 3 * p ^ (2 * k + 2) := by
    have h1 : 8 * ((p ^ (2 * k + 2) - 1) / 8) = p ^ (2 * k + 2) - 1 :=
      Nat.mul_div_cancel' h8
    have hpos : 1 ≤ p ^ (2 * k + 2) := Nat.one_le_pow _ _ hp.pos
    omega
  have hval : 24 * (p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8) + 3 =
      p ^ (2 * k + 1) * (24 * n + 3 * p) := by
    calc 24 * (p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8) + 3
        = 24 * (p ^ (2 * k + 1) * n) + (24 * ((p ^ (2 * k + 2) - 1) / 8) + 3) := by ring
      _ = 24 * (p ^ (2 * k + 1) * n) + 3 * p ^ (2 * k + 2) := by rw [hdiv]
      _ = p ^ (2 * k + 1) * (24 * n + 3 * p) := by rw [pow_succ]; ring
  have hndvd : ¬ p ∣ (24 * n + 3 * p) := fun hd ↦ by
    have h1 : p ∣ 24 * n := (Nat.dvd_add_left (dvd_mul_left p 3)).mp hd
    rcases hp.dvd_mul.mp h1 with h24 | hn'
    · have : p ≤ 24 := Nat.le_of_dvd (by decide) h24
      have : p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 15 ∨ p = 21 ∨ p = 23 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h24 <;> decide
    · exact hpn hn'
  have hpos : 24 * n + 3 * p ≠ 0 := by omega
  rw [hval, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hpos,
    Nat.multiplicity_pow, Nat.Prime.multiplicity_self, mul_one,
    multiplicity_eq_zero_of_not_dvd hndvd, add_zero]

/-- Vanishing of $u(p^{2k+1}n + (p^{2k+2}-1)/8)$ for any prime $p \equiv 5, 7 \pmod 8$ with
$p \nmid n$. -/
theorem uCount_congr_arg_eq_zero {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7)
    {k n : ℕ} (hpn : ¬ p ∣ n) :
    uCount (p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8) = 0 := by
  let N := p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8
  have hmult := multiplicity_twentyFour_add_three_eq (k := k) hp hp57 hpn
  have hodd : Odd (multiplicity p (24 * N + 3)) := by rw [hmult]; exact ⟨k, by ring⟩
  have hr : r2 (24 * N + 3) = 0 := (r2_eq_zero_iff (by omega)).mpr ⟨p, hp, hp57, hodd⟩
  exact uCount_eq_zero_of_not_sq_add_two_sq fun x y hxy ↦
    (r2_eq_zero_iff_not_exists (24 * N + 3)).mp hr x y (by exact_mod_cast hxy)

/-- Shift-index vanishing $\chi(p^{2k+1}n + (p^{2k+2}-1)/8 - 1) = 0$ for any prime
$p \equiv 5, 7 \pmod 8$ with $p \nmid n$. -/
theorem chi_pred_congr_arg_eq_zero {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7)
    {k n : ℕ} (hpn : ¬ p ∣ n) :
    chi (((p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8 : ℕ) : ℤ) - 1) = 0 := by
  let N := p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8
  rw [chi_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hp2 : p ≠ 2 := by omega
  have h8 := p_sq_sub_one_dvd_eight hp hp2 k
  have hpos : 1 ≤ p ^ (2 * k + 2) := Nat.one_le_pow _ _ hp.pos
  have h8N1 : 8 * N + 1 = p ^ (2 * k + 1) * (8 * n + p) := by
    have h1 : 8 * ((p ^ (2 * k + 2) - 1) / 8) = p ^ (2 * k + 2) - 1 := Nat.mul_div_cancel' h8
    calc 8 * N + 1
        = 8 * (p ^ (2 * k + 1) * n) + (8 * ((p ^ (2 * k + 2) - 1) / 8) + 1) := by
          dsimp only [N]; ring
      _ = 8 * (p ^ (2 * k + 1) * n) + p ^ (2 * k + 2) := by
          rw [h1, Nat.sub_add_cancel hpos]
      _ = p ^ (2 * k + 1) * (8 * n + p) := by rw [pow_succ]; ring
  have hsq : 8 * N + 1 = (4 * m + 1) ^ 2 := by zify; linarith
  have hmult1 : multiplicity p (8 * N + 1) = 2 * k + 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hnd : ¬ p ∣ (8 * n + p) := fun hd ↦ by
      have h1 : p ∣ 8 * n := (Nat.dvd_add_left (dvd_refl p)).mp hd
      rcases hp.dvd_mul.mp h1 with h8d | hn'
      · have : p ≤ 8 := Nat.le_of_dvd (by decide) h8d
        rcases (by omega : p = 5 ∨ p = 7) with rfl | rfl <;> revert h8d <;> decide
      · exact hpn hn'
    rw [h8N1, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) (by omega),
      Nat.multiplicity_pow, Nat.Prime.multiplicity_self, mul_one,
      multiplicity_eq_zero_of_not_dvd hnd, add_zero]
  have hmult2 : multiplicity p (8 * N + 1) = 2 * multiplicity p (4 * m + 1) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [hsq, Nat.multiplicity_pow]
  omega

/-- At $(p, k, n) = (7, 0, 2)$, the prime $p = 7 \equiv 7 \pmod 8$ does not divide $n = 2$, yet
the unshifted value $N = p^{2k+1}n + (p^{2k+2}-1)/8 = 20$ satisfies $\chi(20) = 1 \neq 0$. -/
theorem chi_congr_arg_counterexample :
    Nat.Prime 7 ∧ (7 % 8 = 5 ∨ 7 % 8 = 7) ∧ ¬ 7 ∣ 2 ∧
      chi ((7 ^ (2 * 0 + 1) * 2 + (7 ^ (2 * 0 + 2) - 1) / 8 : ℕ) : ℤ) = 1 := by
  refine ⟨by decide, Or.inr rfl, by decide, ?_⟩
  rw [show (7 ^ (2 * 0 + 1) * 2 + (7 ^ (2 * 0 + 2) - 1) / 8 : ℕ) = 20 by norm_num]
  exact (chi_eq_one_iff 20).mpr ⟨3, by norm_num⟩

private lemma two_mul_tri_local (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

/-- Vanishing of $\mu(p^{2k+1}n + (p^{2k+2}-1)/8)$ for any prime $p \equiv 5, 7 \pmod 8$ with
$p \nmid n$. -/
theorem mu_congr_arg_eq_zero {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7)
    {k n : ℕ} (hpn : ¬ p ∣ n) :
    mu (p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8) = 0 := by
  let N := p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8
  refine mu_eq_zero fun m hm ↦ ?_
  have hp2 : p ≠ 2 := by omega
  have h8 := p_sq_sub_one_dvd_eight hp hp2 k
  have hpos : 1 ≤ p ^ (2 * k + 2) := Nat.one_le_pow _ _ hp.pos
  have h8N1 : 8 * N + 1 = p ^ (2 * k + 1) * (8 * n + p) := by
    have h1 : 8 * ((p ^ (2 * k + 2) - 1) / 8) = p ^ (2 * k + 2) - 1 := Nat.mul_div_cancel' h8
    calc 8 * N + 1
        = 8 * (p ^ (2 * k + 1) * n) + (8 * ((p ^ (2 * k + 2) - 1) / 8) + 1) := by
          dsimp only [N]; ring
      _ = 8 * (p ^ (2 * k + 1) * n) + p ^ (2 * k + 2) := by
          rw [h1, Nat.sub_add_cancel hpos]
      _ = p ^ (2 * k + 1) * (8 * n + p) := by rw [pow_succ]; ring
  have hsq : 8 * N + 1 = (2 * m + 1) ^ 2 := by
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := two_mul_tri_local m
    have : 2 * N = m * (m + 1) := by dsimp only [N]; rw [hm, h2]
    linarith
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ (8 * n + p) := fun hd ↦ by
    have h1 : p ∣ 8 * n := (Nat.dvd_add_left (dvd_refl p)).mp hd
    rcases hp.dvd_mul.mp h1 with h8d | hn'
    · have : p ≤ 8 := Nat.le_of_dvd (by decide) h8d
      rcases (by omega : p = 5 ∨ p = 7) with rfl | rfl <;> revert h8d <;> decide
    · exact hpn hn'
  have hmult1 : multiplicity p (8 * N + 1) = 2 * k + 1 := by
    rw [h8N1, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) (by omega),
      Nat.multiplicity_pow, Nat.Prime.multiplicity_self, mul_one,
      multiplicity_eq_zero_of_not_dvd hnd, add_zero]
  have hmult2 : multiplicity p (8 * N + 1) = 2 * multiplicity p (2 * m + 1) := by
    rw [hsq, Nat.multiplicity_pow]
  omega

/-- Modulo-$8$ congruence for $s_1$: for any prime $p \equiv 5, 7 \pmod 8$ and any
$k, n \in \mathbb{N}$ with $p \nmid n$,
$s_1(p^{2k+1}n + (p^{2k+2} - 1)/8) \equiv 0 \pmod 8$. -/
theorem s1_congr_mod_eight {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7)
    (k n : ℕ) (hpn : ¬ p ∣ n) :
    (s1 (p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8) : ℤ) ≡ 0 [ZMOD 8] := by
  have hmod := s1_modEq_eight (p ^ (2 * k + 1) * n + (p ^ (2 * k + 2) - 1) / 8)
  rw [uCount_congr_arg_eq_zero hp hp57 hpn, chi_pred_congr_arg_eq_zero hp hp57 hpn,
    mu_congr_arg_eq_zero hp hp57 hpn] at hmod
  simpa using hmod

/-- Concrete non-vacuity witness for `s1_congr_mod_eight` at $(p, k, n) = (5, 0, 1)$, yielding
$s_1(8) \equiv 0 \pmod 8$. -/
theorem s1_congr_mod_eight_witness_five :
    Nat.Prime 5 ∧ (5 % 8 = 5 ∨ 5 % 8 = 7) ∧ ¬ 5 ∣ 1 ∧ (s1 8 : ℤ) ≡ 0 [ZMOD 8] := by
  have hp : Nat.Prime 5 := by decide
  have hnd : ¬ 5 ∣ 1 := by decide
  have h := s1_congr_mod_eight hp (Or.inl rfl) 0 1 hnd
  rw [show 5 ^ (2 * 0 + 1) * 1 + (5 ^ (2 * 0 + 2) - 1) / 8 = 8 by norm_num] at h
  exact ⟨hp, Or.inl rfl, hnd, h⟩

/-- Modulo-$25$ arithmetic-progression congruences for $s_1$: for all $n \in \mathbb{N}$,
$s_1(25n + r) \equiv 0 \pmod 8$ for $r \in \{8, 13, 18, 23\}$. -/
theorem s1_mod_eight_mod_twentyFive (n : ℕ) :
    (s1 (25 * n + 8) : ℤ) ≡ 0 [ZMOD 8] ∧
      (s1 (25 * n + 13) : ℤ) ≡ 0 [ZMOD 8] ∧
      (s1 (25 * n + 18) : ℤ) ≡ 0 [ZMOD 8] ∧
      (s1 (25 * n + 23) : ℤ) ≡ 0 [ZMOD 8] := by
  have hp5 : Nat.Prime 5 := by decide
  have hc : ∀ r ∈ ({1, 2, 3, 4} : Finset ℕ),
      (s1 (25 * n + 5 * r + 3) : ℤ) ≡ 0 [ZMOD 8] := fun r hr ↦ by
    have hnd : ¬ 5 ∣ (5 * n + r) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega
    have h := s1_congr_mod_eight hp5 (Or.inl rfl) 0 (5 * n + r) hnd
    rwa [show 5 ^ (2 * 0 + 1) * (5 * n + r) + (5 ^ (2 * 0 + 2) - 1) / 8 =
      25 * n + 5 * r + 3 by omega] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hc 1 (by simp)
  · simpa using hc 2 (by simp)
  · simpa using hc 3 (by simp)
  · simpa using hc 4 (by simp)

end ModEightCongruences

end Papers.arxiv_2607_07145
