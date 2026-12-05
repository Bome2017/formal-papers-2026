module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himaghna Roy Choudhury, Shicheng Wei,
   "Prime Quadruplets and Jump Conditions on Arithmetic Functions", arXiv:2606.10331,
   https://arxiv.org/abs/2606.10331. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10331.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Single Prime-Power Solutions (`arXiv:2606.10331`)

Formalization of Section 3 (`\label{sec:SinglePrimePower}`, Theorem 3.1 / `\label{primepower}`)
of Himaghna Roy Choudhury and Shicheng Wei,
*Prime Quadruplets and Jump Conditions on Arithmetic Functions* (`arXiv:2606.10331`):
* auxiliary integer functions `A(m) = m - φ(m)`, `B(m) = σ(m) - m`, `T(m) = B(m) - A(m)`, and
  `Q(m) = A(m) * B(m) - m * T(m) = m ^ 2 - φ(m) * σ(m)`;
* exact rational product identity
  `φ(m) * σ(m) / m ^ 2 = ∏ r ∈ m.primeFactors, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1))`
  for every `m ≥ 1`;
* strict inequality `Q(m) < m` when `m = r ^ e` (`r` prime, `e ≥ 1`) and `Q(m) > m` when
  `2 ≤ m.primeFactors.card`; and
* Theorem 3.1 (`primepower`): no prime `p` and exponent `k ≥ 2` satisfy both simultaneous jump
  conditions `φ(p ^ k + 12) = φ(p ^ k) + 12` and `σ(p ^ k + 12) = σ(p ^ k) + 12`.

## Main declarations

- `Papers.arxiv_2606_10331.totientDeficit`: `A(m) = m - φ(m)` in `ℤ`.
- `Papers.arxiv_2606_10331.sigmaExcess`: `B(m) = σ(m) - m` in `ℤ`.
- `Papers.arxiv_2606_10331.jumpGap`: `T(m) = B(m) - A(m)` in `ℤ`.
- `Papers.arxiv_2606_10331.quadDefect`: `Q(m) = A(m) * B(m) - m * T(m)` in `ℤ`, and
  `quadDefect_eq_sq_sub_totient_mul_sigma`.
- `Papers.arxiv_2606_10331.totient_mul_sigma_div_sq_eq_prod`:
  `φ(m) * σ(m) / m ^ 2 = ∏ r ∈ m.primeFactors, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1))`
  for `0 < m`.
- `Papers.arxiv_2606_10331.quadDefect_prime_pow`,
  `Papers.arxiv_2606_10331.quadDefect_lt_self_of_prime_pow`: exact evaluation `Q(r ^ e) =
  r ^ (e - 1)` and `Q(m) < m` for prime powers `r ^ e` (`r` prime, `e ≥ 1`).
- `Papers.arxiv_2606_10331.self_lt_quadDefect_of_two_le_card_primeFactors`: `m < Q(m)` when
  `2 ≤ m.primeFactors.card`.
- `not_satisfiesJumpConditions_prime_pow`: Theorem 3.1: no prime `p` and `k ≥ 2` satisfy
  `SatisfiesJumpConditions (p ^ k)`.
- `Papers.arxiv_2606_10331.not_isPrimePow_of_isCompositeJumpSolution`: corollary that no
  composite jump solution `n` is a prime power (`¬ IsPrimePow n`).
- `Papers.arxiv_2606_10331.satisfiesJumpConditions_five_pow_one`: sharpness witness at `k = 1`.

## Source correspondence

- `main.tex` (`arXiv:2606.10331`):
  - Definitions of `A(m)`, `B(m)`, `T(m)`, `Q(m)`:
    `Papers.arxiv_2606_10331.totientDeficit`,
    `Papers.arxiv_2606_10331.sigmaExcess`,
    `Papers.arxiv_2606_10331.jumpGap`,
    `Papers.arxiv_2606_10331.quadDefect`.
  - Product identity for `φ(m) * σ(m) / m^2`:
    `Papers.arxiv_2606_10331.totient_mul_sigma_div_sq_eq_prod`.
  - Inequalities `Q(m) < m` and `Q(m) > m`:
    `Papers.arxiv_2606_10331.quadDefect_prime_pow`,
    `Papers.arxiv_2606_10331.quadDefect_lt_self_of_prime_pow`,
    `Papers.arxiv_2606_10331.self_lt_quadDefect_of_two_le_card_primeFactors`.
  - Theorem 3.1:
    `Papers.arxiv_2606_10331.not_satisfiesJumpConditions_prime_pow`,
    `Papers.arxiv_2606_10331.not_isPrimePow_of_isCompositeJumpSolution`,
    `Papers.arxiv_2606_10331.satisfiesJumpConditions_five_pow_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_10331

open ArithmeticFunction Nat
open scoped ArithmeticFunction.sigma

/-! ### 1. Auxiliary Functions `A(m)`, `B(m)`, `T(m)`, and `Q(m)` -/

/-- Auxiliary totient deficit `A(m) = m - φ(m)` in `ℤ`. -/
def totientDeficit (m : ℕ) : ℤ :=
  (m : ℤ) - (φ m : ℤ)

/-- Definitional equality for `totientDeficit`. -/
lemma totientDeficit_def (m : ℕ) : totientDeficit m = (m : ℤ) - (φ m : ℤ) :=
  rfl

/-- Auxiliary divisor excess `B(m) = σ 1 m - m` in `ℤ`. -/
def sigmaExcess (m : ℕ) : ℤ :=
  (σ 1 m : ℤ) - (m : ℤ)

/-- Definitional equality for `sigmaExcess`. -/
lemma sigmaExcess_def (m : ℕ) : sigmaExcess m = (σ 1 m : ℤ) - (m : ℤ) :=
  rfl

/-- Auxiliary difference `T(m) = B(m) - A(m)` in `ℤ`. -/
def jumpGap (m : ℕ) : ℤ :=
  sigmaExcess m - totientDeficit m

/-- Definitional equality for `jumpGap`. -/
lemma jumpGap_def (m : ℕ) : jumpGap m = sigmaExcess m - totientDeficit m :=
  rfl

/-- Auxiliary quadratic defect `Q(m) = A(m) * B(m) - m * T(m)` in `ℤ`. -/
def quadDefect (m : ℕ) : ℤ :=
  totientDeficit m * sigmaExcess m - (m : ℤ) * jumpGap m

/-- Definitional equality for `quadDefect`. -/
lemma quadDefect_def (m : ℕ) :
    quadDefect m = totientDeficit m * sigmaExcess m - (m : ℤ) * jumpGap m :=
  rfl

/-- Algebraic identity `Q(m) = m ^ 2 - φ(m) * σ(m)` in `ℤ`. -/
@[simp, grind =]
theorem quadDefect_eq_sq_sub_totient_mul_sigma (m : ℕ) :
    quadDefect m = (m : ℤ) ^ 2 - (φ m : ℤ) * (σ 1 m : ℤ) := by
  dsimp only [quadDefect, jumpGap, sigmaExcess, totientDeficit]
  ring

/-- Invariance of `totientDeficit`, `sigmaExcess`, and `jumpGap` under `+ 12` when
`SatisfiesJumpConditions n` holds. -/
theorem aux_eq_add_twelve_of_satisfiesJumpConditions {n : ℕ}
    (hn : SatisfiesJumpConditions n) :
    totientDeficit (n + 12) = totientDeficit n ∧
      sigmaExcess (n + 12) = sigmaExcess n ∧
      jumpGap (n + 12) = jumpGap n := by
  rcases hn with ⟨hphi, hsig⟩
  have hA : totientDeficit (n + 12) = totientDeficit n := by
    dsimp only [totientDeficit]
    omega
  have hB : sigmaExcess (n + 12) = sigmaExcess n := by
    dsimp only [sigmaExcess]
    omega
  have hT : jumpGap (n + 12) = jumpGap n := by
    dsimp only [jumpGap]
    rw [hA, hB]
  exact ⟨hA, hB, hT⟩

/-- Recursion identity `Q(n + 12) = Q(n) - 12 * T(n)` under `SatisfiesJumpConditions n`. -/
theorem quadDefect_add_twelve_eq {n : ℕ} (hn : SatisfiesJumpConditions n) :
    quadDefect (n + 12) = quadDefect n - 12 * jumpGap n := by
  obtain ⟨hA, hB, hT⟩ := aux_eq_add_twelve_of_satisfiesJumpConditions hn
  rw [quadDefect_def, hA, hB, hT, quadDefect_def]
  push_cast
  ring

/-! ### 2. Prime-Power Values and Product Identity for `φ(m) * σ(m) / m ^ 2` -/

/-- Geometric-sum identity `(r - 1) * σ 1 (r ^ e) = r ^ (e + 1) - 1` in `ℤ` for a prime `r`. -/
private lemma sub_one_mul_sigma_one_prime_pow_int {r : ℕ} (hr : r.Prime) (e : ℕ) :
    ((r : ℤ) - 1) * (σ 1 (r ^ e) : ℤ) = (r : ℤ) ^ (e + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hr]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih]
    push_cast
    ring

/-- Prime-power evaluation `A(p ^ k) = p ^ (k - 1)` for prime `p` and `1 ≤ k`. -/
theorem totientDeficit_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    totientDeficit (p ^ k) = (p : ℤ) ^ (k - 1) := by
  dsimp only [totientDeficit]
  rw [Nat.totient_prime_pow hp hk]
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hp1 : 1 ≤ p := hp.one_le
  have hpow_z : (p : ℤ) ^ k = (p : ℤ) ^ (k - 1) * (p : ℤ) := by
    exact_mod_cast hpow
  zify [hp1]
  rw [hpow_z]
  ring

/-- Prime-power formula for `(φ (r ^ e) : ℚ) * (σ 1 (r ^ e) : ℚ) / (r ^ e : ℚ) ^ 2` when `1 ≤ e`. -/
private lemma totient_mul_sigma_div_sq_prime_pow {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) :
    ((φ (r ^ e) : ℚ) * (σ 1 (r ^ e) : ℚ)) / ((r : ℚ) ^ e) ^ 2 =
      1 - (r : ℚ)⁻¹ ^ (e + 1) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.pos
  have hr_ne : (r : ℚ) ≠ 0 := hr_pos.ne'
  have hsig : ((r : ℚ) - 1) * (σ 1 (r ^ e) : ℚ) = (r : ℚ) ^ (e + 1) - 1 := by
    exact_mod_cast sub_one_mul_sigma_one_prime_pow_int hr e
  have hphi : (φ (r ^ e) : ℚ) = (r : ℚ) ^ (e - 1) * ((r : ℚ) - 1) := by
    rw [Nat.totient_prime_pow hr he]
    have h1 : 1 ≤ r := hr.one_le
    push_cast [h1]
    rfl
  have hpow1 : (r : ℚ) ^ (e - 1) * (r : ℚ) ^ (e + 1) = ((r : ℚ) ^ e) ^ 2 := by
    have hexp : (e - 1) + (e + 1) = e * 2 := by omega
    rw [← pow_add, hexp, pow_mul]
  rw [hphi]
  calc ((r : ℚ) ^ (e - 1) * ((r : ℚ) - 1) * (σ 1 (r ^ e) : ℚ)) / ((r : ℚ) ^ e) ^ 2
      = ((r : ℚ) ^ (e - 1) * (((r : ℚ) - 1) * (σ 1 (r ^ e) : ℚ))) / ((r : ℚ) ^ e) ^ 2 := by ring
    _ = ((r : ℚ) ^ (e - 1) * ((r : ℚ) ^ (e + 1) - 1)) / ((r : ℚ) ^ e) ^ 2 := by rw [hsig]
    _ = (((r : ℚ) ^ e) ^ 2 - (r : ℚ) ^ (e - 1)) / ((r : ℚ) ^ e) ^ 2 := by
        rw [mul_sub, mul_one, hpow1]
    _ = 1 - (r : ℚ)⁻¹ ^ (e + 1) := by
        have hpow_ne : ((r : ℚ) ^ e) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero e hr_ne)
        have h_inv : (r : ℚ) ^ (e - 1) / ((r : ℚ) ^ e) ^ 2 = (r : ℚ)⁻¹ ^ (e + 1) := by
          rw [inv_pow, ← one_div, div_eq_div_iff hpow_ne (pow_ne_zero (e + 1) hr_ne), one_mul]
          exact hpow1
        rw [sub_div, div_self hpow_ne, h_inv]

/-- Exact product formula `φ(m) * σ(m) / m ^ 2 = ∏ r ∈ m.primeFactors, (1 - r⁻¹ ^ (e_r + 1))`
over `ℚ` for every positive integer `m`. -/
theorem totient_mul_sigma_div_sq_eq_prod {m : ℕ} (hm : 0 < m) :
    ((φ m : ℚ) * (σ 1 m : ℚ)) / ((m : ℚ) ^ 2) =
      ∏ r ∈ m.primeFactors, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hsig_prod :
      σ 1 m = ∏ r ∈ m.primeFactors, σ 1 (r ^ m.factorization r) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hm0]
    exact Finset.prod_congr (Nat.support_factorization m) fun _ _ ↦ rfl
  have hm_prod :
      m = ∏ r ∈ m.primeFactors, r ^ m.factorization r := by
    rw [← Nat.support_factorization m]
    exact (Nat.prod_factorization_pow_eq_self hm0).symm
  have hphi_prod :
      φ m = ∏ r ∈ m.primeFactors, φ (r ^ m.factorization r) := by
    rw [Nat.multiplicative_factorization φ (fun _ _ h ↦ Nat.totient_mul h) Nat.totient_one hm0,
      Finsupp.prod, Nat.support_factorization]
  rw [hphi_prod, hsig_prod]
  conv_lhs =>
    rhs
    rw [hm_prod]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_exp : 1 ≤ m.factorization r :=
    Nat.Prime.factorization_pos_of_dvd hr_prime hm0 (Nat.dvd_of_mem_primeFactors hr)
  exact totient_mul_sigma_div_sq_prime_pow hr_prime hr_exp

/-! ### 3. Bounds `Q(m) < m` and `Q(m) > m` -/

/-- Prime-power evaluation of `Q(r ^ e)`: `Q(r ^ e) = r ^ (e - 1)` for prime `r` and `e ≥ 1`. -/
theorem quadDefect_prime_pow {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) :
    quadDefect (r ^ e) = (r : ℤ) ^ (e - 1) := by
  have hm_pos : 0 < r ^ e := pow_pos hr.pos e
  have hprod := totient_mul_sigma_div_sq_eq_prod hm_pos
  have he_ne : e ≠ 0 := by omega
  have hpf : (r ^ e).primeFactors = {r} := Nat.primeFactors_prime_pow he_ne hr
  rw [hpf, Finset.prod_singleton, Nat.Prime.factorization_pow hr,
    Finsupp.single_eq_same] at hprod
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have hq : ((quadDefect (r ^ e) : ℤ) : ℚ) = ((r : ℚ) ^ (e - 1)) := by
    rw [quadDefect_eq_sq_sub_totient_mul_sigma]
    push_cast
    have hmul : (φ (r ^ e) : ℚ) * (σ 1 (r ^ e) : ℚ) =
        ((r : ℚ) ^ e) ^ 2 * (1 - (r : ℚ)⁻¹ ^ (e + 1)) := by
      have hprod' : ((φ (r ^ e) : ℚ) * (σ 1 (r ^ e) : ℚ)) / ((r : ℚ) ^ e) ^ 2 =
          1 - (r : ℚ)⁻¹ ^ (e + 1) := by
        simpa [Nat.cast_pow] using hprod
      rw [← hprod', mul_div_cancel₀ _ (pow_ne_zero 2 (pow_ne_zero e hr_ne))]
    rw [hmul]
    have hpow : (r : ℚ) ^ (e - 1) * (r : ℚ) ^ (e + 1) = ((r : ℚ) ^ e) ^ 2 := by
      have hexp : (e - 1) + (e + 1) = e * 2 := by omega
      rw [← pow_add, hexp, pow_mul]
    calc (((r : ℚ) ^ e) ^ 2 - ((r : ℚ) ^ e) ^ 2 * (1 - (r : ℚ)⁻¹ ^ (e + 1)))
        = ((r : ℚ) ^ e) ^ 2 * ((r : ℚ)⁻¹ ^ (e + 1)) := by ring
      _ = ((r : ℚ) ^ (e - 1) * (r : ℚ) ^ (e + 1)) * (r : ℚ)⁻¹ ^ (e + 1) := by rw [hpow]
      _ = (r : ℚ) ^ (e - 1) := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_ne, one_pow, mul_one]
  exact_mod_cast hq

/-- If `m = r ^ e` for a prime `r` and `e ≥ 1`, then `Q(m) < m`. -/
theorem quadDefect_lt_self_of_prime_pow {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) :
    quadDefect (r ^ e) < (r ^ e : ℤ) := by
  rw [quadDefect_prime_pow hr he]
  have hpow : (r : ℤ) ^ (e - 1) < (r : ℤ) ^ e := by
    have hlt1 : 1 < (r : ℤ) := by exact_mod_cast hr.one_lt
    have hlt_exp : e - 1 < e := by omega
    exact pow_lt_pow_right₀ hlt1 hlt_exp
  simpa using hpow

/-- Auxiliary product bound on `(0, 1)`: if `∀ x ∈ s, 0 < f x ∧ f x < 1`, then
`0 < ∏ x ∈ s, f x`, and `∏ x ∈ s, f x < 1` whenever `s.Nonempty`. -/
private lemma prod_lt_one_of_mem_Ioo {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ x ∈ s, 0 < f x ∧ f x < 1) :
    0 < ∏ x ∈ s, f x ∧ (s.Nonempty → ∏ x ∈ s, f x < 1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have htf : ∀ x ∈ t, 0 < f x ∧ f x < 1 := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨ht_pos, ht_lt⟩ := ih htf
    rw [Finset.prod_insert hat]
    refine ⟨mul_pos ha.1 ht_pos, fun _ ↦ ?_⟩
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simpa using ha.2
    · exact (mul_lt_mul_of_pos_right ha.2 ht_pos).trans_le (by simpa using (ht_lt hne).le)

/-- If `m` has at least two distinct prime factors, then `m < Q(m)`. -/
theorem self_lt_quadDefect_of_two_le_card_primeFactors {m : ℕ}
    (hm_fac : 2 ≤ m.primeFactors.card) :
    (m : ℤ) < quadDefect m := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hm_fac
    · exact hp
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hne : m.primeFactors.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hm_fac)
  obtain ⟨r₁, hr₁_mem, hr₁_min⟩ :=
    Finset.exists_min_image m.primeFactors id hne
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have he₁ : 1 ≤ m.factorization r₁ :=
    Nat.Prime.factorization_pos_of_dvd hr₁_prime hm0 (Nat.dvd_of_mem_primeFactors hr₁_mem)
  have hrest_ne : (m.primeFactors.erase r₁).Nonempty := by
    have : 1 ≤ (m.primeFactors.erase r₁).card := by
      rw [Finset.card_erase_of_mem hr₁_mem]
      omega
    exact Finset.card_pos.mp this
  obtain ⟨r₂, hr₂_mem⟩ := hrest_ne
  have hr₂_ne : r₂ ≠ r₁ := (Finset.mem_erase.mp hr₂_mem).1
  have hr₂_fac : r₂ ∈ m.primeFactors := (Finset.mem_erase.mp hr₂_mem).2
  have hr₁_lt_r₂ : r₁ < r₂ := by
    have hle := hr₁_min r₂ hr₂_fac
    change r₁ ≤ r₂ at hle
    exact lt_of_le_of_ne hle hr₂_ne.symm
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_fac
  have he₂ : 1 ≤ m.factorization r₂ :=
    Nat.Prime.factorization_pos_of_dvd hr₂_prime hm0 (Nat.dvd_of_mem_primeFactors hr₂_fac)
  -- `r₁ ^ (e₁ + 1) < r₁ ^ e₁ * r₂ ^ e₂ ≤ m`.
  have hpow_lt_m : r₁ ^ (m.factorization r₁ + 1) < m := by
    have hpair_dvd : r₁ ^ m.factorization r₁ * r₂ ^ m.factorization r₂ ∣ m := by
      have hcop : Nat.Coprime (r₁ ^ m.factorization r₁) (r₂ ^ m.factorization r₂) :=
        ((Nat.coprime_primes hr₁_prime hr₂_prime).mpr hr₂_ne.symm).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m r₁) (Nat.ordProj_dvd m r₂)
    have hle_m : r₁ ^ m.factorization r₁ * r₂ ^ m.factorization r₂ ≤ m :=
      Nat.le_of_dvd hm_pos hpair_dvd
    have hr₁_lt_r₂pow : r₁ < r₂ ^ m.factorization r₂ :=
      lt_of_lt_of_le hr₁_lt_r₂ (Nat.le_self_pow (by omega) r₂)
    calc r₁ ^ (m.factorization r₁ + 1) = r₁ ^ m.factorization r₁ * r₁ := by rw [pow_succ]
      _ < r₁ ^ m.factorization r₁ * r₂ ^ m.factorization r₂ :=
        Nat.mul_lt_mul_of_pos_left hr₁_lt_r₂pow (pow_pos hr₁_prime.pos _)
      _ ≤ m := hle_m
  -- Rational comparison `Q(m) > m^2 / r₁^(e₁+1) > m`.
  have hprod_eq := totient_mul_sigma_div_sq_eq_prod hm_pos
  have hsplit : ∏ r ∈ m.primeFactors, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) =
      (1 - (r₁ : ℚ)⁻¹ ^ (m.factorization r₁ + 1)) *
        ∏ r ∈ m.primeFactors.erase r₁, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) := by
    rw [← Finset.mul_prod_erase m.primeFactors _ hr₁_mem]
  have hfactors : ∀ r ∈ m.primeFactors,
      0 < (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) ∧
        (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) < 1 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h2 : (2 : ℚ) ≤ r := by exact_mod_cast hrp.two_le
    have hinv_pos : 0 < (r : ℚ)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : (r : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hpow_pos : 0 < (r : ℚ)⁻¹ ^ (m.factorization r + 1) := pow_pos hinv_pos _
    have hpow_lt : (r : ℚ)⁻¹ ^ (m.factorization r + 1) < 1 :=
      pow_lt_one₀ hinv_pos.le hinv_lt (by omega)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨_, hrest_lt⟩ := prod_lt_one_of_mem_Ioo (m.primeFactors.erase r₁)
    (fun r ↦ 1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1))
    (fun r hr ↦ hfactors r (Finset.mem_of_mem_erase hr))
  have hrest_lt1 : ∏ r ∈ m.primeFactors.erase r₁, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) < 1 :=
    hrest_lt ⟨r₂, hr₂_mem⟩
  have hr₁_pos_f : 0 < 1 - (r₁ : ℚ)⁻¹ ^ (m.factorization r₁ + 1) :=
    (hfactors r₁ hr₁_mem).1
  have hprod_lt : ∏ r ∈ m.primeFactors, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) <
      1 - (r₁ : ℚ)⁻¹ ^ (m.factorization r₁ + 1) := by
    rw [hsplit]
    exact mul_lt_of_lt_one_right hr₁_pos_f hrest_lt1
  have hm_q_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hQ_rat : ((m : ℚ) ^ 2) * (r₁ : ℚ)⁻¹ ^ (m.factorization r₁ + 1) < (quadDefect m : ℚ) := by
    rw [quadDefect_eq_sq_sub_totient_mul_sigma]
    push_cast
    have hmul : (φ m : ℚ) * (σ 1 m : ℚ) =
        (m : ℚ) ^ 2 * ∏ r ∈ m.primeFactors, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) := by
      rw [← hprod_eq, mul_div_cancel₀ _ (pow_ne_zero 2 hm_q_pos.ne')]
    rw [hmul]
    have hle_mul : (m : ℚ) ^ 2 *
        ∏ r ∈ m.primeFactors, (1 - (r : ℚ)⁻¹ ^ (m.factorization r + 1)) <
        (m : ℚ) ^ 2 * (1 - (r₁ : ℚ)⁻¹ ^ (m.factorization r₁ + 1)) :=
      mul_lt_mul_of_pos_left hprod_lt (sq_pos_of_pos hm_q_pos)
    linarith
  have hm_lt_div : (m : ℚ) < ((m : ℚ) ^ 2) * (r₁ : ℚ)⁻¹ ^ (m.factorization r₁ + 1) := by
    have hr₁_pow_pos : (0 : ℚ) < (r₁ : ℚ) ^ (m.factorization r₁ + 1) :=
      pow_pos (Nat.cast_pos.mpr hr₁_prime.pos) _
    rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hr₁_pow_pos]
    have hpow_q : (r₁ : ℚ) ^ (m.factorization r₁ + 1) < (m : ℚ) := by
      exact_mod_cast hpow_lt_m
    calc (m : ℚ) * (r₁ : ℚ) ^ (m.factorization r₁ + 1)
        < (m : ℚ) * (m : ℚ) := mul_lt_mul_of_pos_left hpow_q hm_q_pos
      _ = (m : ℚ) ^ 2 := (sq (m : ℚ)).symm
  have hfinal_q : (m : ℚ) < (quadDefect m : ℚ) := hm_lt_div.trans hQ_rat
  exact_mod_cast hfinal_q

/-! ### 4. Theorem 3.1: Non-Existence of Prime-Power Solutions -/

/-- No prime `p` and exponent `k ≥ 2` satisfy both simultaneous jump conditions
`φ(p ^ k + 12) = φ(p ^ k) + 12` and `σ(p ^ k + 12) = σ(p ^ k) + 12`. -/
theorem not_satisfiesJumpConditions_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    ¬ SatisfiesJumpConditions (p ^ k) := by
  intro hjump
  set n := p ^ k
  set N := n + 12
  have hn_pos : 0 < n := pow_pos hp.pos k
  have hN_gt1 : 1 < N := by omega
  have hA_eq : totientDeficit N = totientDeficit n :=
    (aux_eq_add_twelve_of_satisfiesJumpConditions hjump).1
  have hT_pos : 0 < jumpGap n := by
    have hk1 : 1 ≤ k := by omega
    have hp_z1 : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
    have hsig_n : ((p : ℤ) - 1) * (σ 1 n : ℤ) = (p : ℤ) ^ (k + 1) - 1 :=
      sub_one_mul_sigma_one_prime_pow_int hp k
    have hA_n : totientDeficit n = (p : ℤ) ^ (k - 1) :=
      totientDeficit_prime_pow hp hk1
    have hB_n : ((p : ℤ) - 1) * sigmaExcess n = (p : ℤ) ^ k - 1 := by
      dsimp only [sigmaExcess]
      rw [mul_sub, hsig_n]
      change (p : ℤ) ^ (k + 1) - 1 - ((p : ℤ) - 1) * (p ^ k : ℕ) = (p : ℤ) ^ k - 1
      push_cast
      ring
    have hT_mul : ((p : ℤ) - 1) * jumpGap n = (p : ℤ) ^ (k - 1) - 1 := by
      dsimp only [jumpGap]
      rw [mul_sub, hB_n, hA_n]
      have hpow : (p : ℤ) ^ k = (p : ℤ) ^ (k - 1) * (p : ℤ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow]
      ring
    have hpow_gt : (1 : ℤ) < (p : ℤ) ^ (k - 1) :=
      one_lt_pow₀ hp_z1 (by omega : k - 1 ≠ 0)
    have hpm1_pos : (0 : ℤ) < (p : ℤ) - 1 := by linarith
    nlinarith
  have hQN_lt_N : quadDefect N < (N : ℤ) := by
    have hrec : quadDefect N = quadDefect n - 12 * jumpGap n := quadDefect_add_twelve_eq hjump
    have hQn_lt : quadDefect n < (n : ℤ) := quadDefect_lt_self_of_prime_pow hp (by omega)
    omega
  -- Split on the number of distinct prime factors of `N`.
  rcases Nat.lt_trichotomy N.primeFactors.card 1 with h0 | h1 | h2
  · have hpf_empty : N.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
    have hN01 : N = 0 ∨ N = 1 := Nat.primeFactors_eq_empty.mp hpf_empty
    omega
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    have hq_mem : q ∈ N.primeFactors := by rw [hq_eq]; exact Finset.mem_singleton_self q
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    set ℓ := N.factorization q
    have hℓ_pos : 1 ≤ ℓ :=
      Nat.Prime.factorization_pos_of_dvd hq_prime (by omega) (Nat.dvd_of_mem_primeFactors hq_mem)
    have hN_pow : N = q ^ ℓ := by
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hq_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have hAN : totientDeficit N = (q : ℤ) ^ (ℓ - 1) := by
      rw [hN_pow]; exact totientDeficit_prime_pow hq_prime hℓ_pos
    have hAn : totientDeficit n = (p : ℤ) ^ (k - 1) :=
      totientDeficit_prime_pow hp (by omega)
    have hpow_eq : p ^ (k - 1) = q ^ (ℓ - 1) := by
      have : (p : ℤ) ^ (k - 1) = (q : ℤ) ^ (ℓ - 1) := by rw [← hAn, ← hAN, hA_eq]
      exact_mod_cast this
    have hℓ_ge2 : 2 ≤ ℓ := by
      by_contra hlt
      have hℓ1 : ℓ = 1 := by omega
      rw [hℓ1, Nat.sub_self, pow_zero] at hpow_eq
      have hgt1 : 1 < p ^ (k - 1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    have h_dvd : p ∣ q ^ (ℓ - 1) := by
      rw [← hpow_eq]
      exact dvd_pow_self p (by omega)
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow h_dvd)
    subst hpq
    have hkℓ_sub : k - 1 = ℓ - 1 := Nat.pow_right_injective hp.two_le hpow_eq
    have hkℓ : k = ℓ := by omega
    have hNn : N = n := by
      dsimp only [n]
      rw [hN_pow, hkℓ]
    omega
  · have hN_lt_QN : (N : ℤ) < quadDefect N :=
      self_lt_quadDefect_of_two_le_card_primeFactors h2
    omega

/-- Corollary: no composite solution to the simultaneous jump conditions is a prime power. -/
theorem not_isPrimePow_of_isCompositeJumpSolution {n : ℕ} (hn : IsCompositeJumpSolution n) :
    ¬ IsPrimePow n := by
  rintro ⟨p, k, hp_prime, hk_pos, rfl⟩
  have hp : p.Prime := hp_prime.nat_prime
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [pow_one] at hn
    exact hn.isComposite.not_prime hp
  exact not_satisfiesJumpConditions_prime_pow hp hk2 hn.satisfiesJumpConditions

/-- Sharpness witness: the exponent hypothesis `2 ≤ k` in `not_satisfiesJumpConditions_prime_pow`
is sharp, since at `k = 1` the prime `p = 5` satisfies `SatisfiesJumpConditions (5 ^ 1)`. -/
theorem satisfiesJumpConditions_five_pow_one : SatisfiesJumpConditions (5 ^ 1) := by
  decide

end Papers.arxiv_2606_10331
