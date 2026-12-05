module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Timothy Huber, James
   McLaughlin, Dongxi Ye, "The $p$-Dissection of a Product of Quintuple Products",
   arXiv:2603.04666, https://arxiv.org/abs/2603.04666, DOI:
   https://doi.org/10.1007/s40993-026-00794-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.AnalyticTheta
public import PaperLib.NumberTheory.QSeries.LaurentDissection
public import PaperLib.NumberTheory.QSeries.Positivity

/-!
# Shared Definitions and Arithmetic Parameters for Quintuple-Product $p$-Dissections

Core arithmetic parameters, formal Laurent generating series, coefficient sequences, and
formal-to-analytic evaluation bridges for `arXiv:2603.04666` (*The $p$-Dissection of a Product of
Quintuple Products* by Taylor Daniels, Timothy Huber, James McLaughlin, and Dongxi Ye).

## Main declarations

* Two-square prime arithmetic (`Papers.«arxiv-2603.04666»`):
  `two_squares_parity`, `two_dvd_three_mul_sub_sum`, `two_dvd_three_mul_add_sub`,
  `isCoprime_of_sq_add_sq_eq_prime`, `not_dvd_left_of_sq_add_sq_eq_prime`,
  `not_dvd_right_of_sq_add_sq_eq_prime`, `not_dvd_add_of_sq_add_sq_eq_prime`,
  `not_dvd_sub_of_sq_add_sq_eq_prime`, `exists_mu_modEq`.
* Dissection exponent parameters (`Papers.«arxiv-2603.04666»`):
  `paramY`, `paramYPos`, `paramS`, `paramAlpha`, `paramBeta`, `paramGamma`, `paramSigma`,
  `paramDelta`, `paramXi`, `paramChi`, `paramChiStar`, and their exact linear/rational unfolding
  identities (`mul_paramS_eq`, `one_add_mul_paramS`, `two_mul_paramAlpha`, `two_mul_paramBeta`,
  `two_mul_paramGamma`, `two_mul_paramSigma`, `six_mul_paramDelta`, `six_mul_paramXi`,
  `six_mul_paramChi_sub`, `six_mul_paramChiStar_sub`, `cast_paramAlpha`, `cast_paramBeta`,
  `cast_paramChi`, `cast_paramChiStar`).
* Formal quintuple-pair and quotient series (`Papers.«arxiv-2603.04666»`):
  `quintuplePairSeries`, `coeffA`, `quintupleQuotientSeries`, `coeffB`, `rComponentTerm`, and
  analytic evaluation bridges `hasAbsLaurentSum_quintuplePairSeries`, `tsum_coeffA_eq`,
  `hasAbsLaurentSum_quintupleQuotientSeries`, `tsum_coeffB_eq`.

## Source correspondence

Corresponds to `pDissectionQuintuple.tex` (`arXiv:2603.04666`):

* `\label{eq:atDefin}`, `\label{w1}`, `\label{Qdissectc2eq1}`: `quintuplePairSeries`, `coeffA`,
  `quintupleQuotientSeries`, `coeffB`, `tsum_coeffA_eq`, `tsum_coeffB_eq`.
* `\label{def:y-mu-s}`: `paramY`, `paramYPos`, `paramS`, `mul_paramS_eq`, `one_add_mul_paramS`.
* `\label{eq:a(k)}`, `\label{eq:b(k)}`, `\label{eq:g(k)}`, and $\sigma_t$ (p.~6):
  `paramAlpha`, `paramBeta`, `paramGamma`, `paramSigma`.
* `\label{lem:rComponent}` ($\delta$, $\xi$, `\eqref{eq:rComponent0}`):
  `paramDelta`, `paramXi`, `rComponentTerm`.
* `\label{t2}`, `\label{thm:QuintDiss(5mod12)}` ($\chi_k$, $\chi_k^*$):
  `paramChi`, `paramChiStar`.

## Formalization notes

None in the parameter definitions themselves; see `Papers/arxiv-2603.04666/README.md`
(`## Formalization Notes`) for downstream statement notes.
-/

public section

namespace Papers.arxiv_2603_04666

open scoped LaurentSeries PowerSeries

/-! ### Part 1: Two-Square Prime Arithmetic and Exact Divisibility Helpers -/

/-- If $p = m^2 + n^2$ with $p$ odd, then $m + n$ and $m - n$ are both odd. -/
theorem two_squares_parity {p : ℕ} (hp2 : p % 2 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) :
    (m + n) % 2 = 1 ∧ (m - n) % 2 = 1 := by
  have hpZ : (p : ℤ) % 2 = 1 := by omega
  have hsq : (m ^ 2 + n ^ 2) % 2 = 1 := by rw [← hmn]; exact hpZ
  rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1 <;>
    rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
  · exfalso
    have : (m ^ 2 + n ^ 2) % 2 = 0 := by
      rw [sq, sq, Int.add_emod, Int.mul_emod m, Int.mul_emod n, hm0, hn0]; norm_num
    omega
  · constructor <;> omega
  · constructor <;> omega
  · exfalso
    have : (m ^ 2 + n ^ 2) % 2 = 0 := by
      rw [sq, sq, Int.add_emod, Int.mul_emod m, Int.mul_emod n, hm1, hn1]; norm_num
    omega

/-- If $p = m^2 + n^2$, then $2 \mid (3 p - m - n) p$. -/
theorem two_dvd_three_mul_sub_sum {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) :
    (2 : ℤ) ∣ (3 * (p : ℤ) - m - n) * (p : ℤ) := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · refine ⟨(3 * (2 * (k : ℤ)) - m - n) * (k : ℤ), ?_⟩; push_cast; ring
  · have hpar := two_squares_parity (by omega) hmn
    have hdvd : (2 : ℤ) ∣ 3 * ((2 * k + 1 : ℕ) : ℤ) - (m + n) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have h1 : ((2 * k + 1 : ℕ) : ℤ) % 2 = 1 := by omega
      have h2 := hpar.1
      omega
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c * ((2 * k + 1 : ℕ) : ℤ), ?_⟩
    rw [show 3 * ((2 * k + 1 : ℕ) : ℤ) - m - n = 3 * ((2 * k + 1 : ℕ) : ℤ) - (m + n) by ring, hc]
    ring

/-- If $p = m^2 + n^2$, then $2 \mid (3 p + m - n) p$. -/
theorem two_dvd_three_mul_add_sub {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) :
    (2 : ℤ) ∣ (3 * (p : ℤ) + m - n) * (p : ℤ) := by
  have h := two_dvd_three_mul_sub_sum (p := p) (m := -m) (n := n) (by rw [neg_sq]; exact hmn)
  rwa [show 3 * (p : ℤ) - -m - n = 3 * (p : ℤ) + m - n by ring] at h

/-- If a prime $p$ satisfies $p = m^2 + n^2$, then $m$ and $n$ are coprime in `ℤ`. -/
theorem isCoprime_of_sq_add_sq_eq_prime {p : ℕ} (hp : p.Prime) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : IsCoprime m n := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set g : ℕ := Int.gcd m n
  have hgm : (g : ℤ) ∣ m := Int.gcd_dvd_left m n
  have hgn : (g : ℤ) ∣ n := Int.gcd_dvd_right m n
  have hgpZ : ((g ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
    rw [hmn, Nat.cast_pow]
    exact dvd_add (pow_dvd_pow_of_dvd hgm 2) (pow_dvd_pow_of_dvd hgn 2)
  have hgp : g ^ 2 ∣ p := Int.ofNat_dvd.mp hgpZ
  rcases hp.eq_one_or_self_of_dvd (g ^ 2) hgp with h1 | hp_eq
  · rw [sq] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  · exfalso
    have hg2 : 2 ≤ g := by
      by_contra hlt
      interval_cases g
      · simp at hp_eq; exact hp.ne_zero hp_eq.symm
      · simp at hp_eq; exact hp.ne_one hp_eq.symm
    have hnot : ¬ (g ^ 2).Prime := by
      rw [sq]
      exact Nat.not_prime_mul (by omega) (by omega)
    exact hnot (hp_eq.symm ▸ hp)

/-- If a prime $p$ satisfies $p = m^2 + n^2$, then $p \nmid m$. -/
theorem not_dvd_left_of_sq_add_sq_eq_prime {p : ℕ} (hp : p.Prime) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : ¬ (p : ℤ) ∣ m := by
  intro hm
  obtain ⟨k, hk⟩ := hm
  have hpn2 : (p : ℤ) ∣ n ^ 2 := by
    refine ⟨1 - (p : ℤ) * k ^ 2, ?_⟩
    rw [hk] at hmn
    linarith
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpn : (p : ℤ) ∣ n := hp_primeZ.dvd_of_dvd_pow hpn2
  have hcop := isCoprime_of_sq_add_sq_eq_prime hp hmn
  have hp1 : (p : ℤ) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hcop
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right ⟨k, hk⟩ u) (dvd_mul_of_dvd_right hpn v)
  exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hp1))

/-- If a prime $p$ satisfies $p = m^2 + n^2$, then $p \nmid n$. -/
theorem not_dvd_right_of_sq_add_sq_eq_prime {p : ℕ} (hp : p.Prime) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : ¬ (p : ℤ) ∣ n :=
  not_dvd_left_of_sq_add_sq_eq_prime hp (by linarith : (p : ℤ) = n ^ 2 + m ^ 2)

/-- If an odd prime $p$ satisfies $p = m^2 + n^2$, then $p \nmid (m + n)$. -/
theorem not_dvd_add_of_sq_add_sq_eq_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : ¬ (p : ℤ) ∣ m + n := by
  intro hadd
  have h2m2 : (p : ℤ) ∣ 2 * m ^ 2 := by
    have h1 : 2 * m ^ 2 = (m + n) * (m - n) + (m ^ 2 + n ^ 2) := by ring
    rw [h1, ← hmn]
    exact dvd_add (dvd_mul_of_dvd_left hadd _) (dvd_refl _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd h2m2 with hp_two | hpm2
  · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hp_two)
    have hp_ge : 2 ≤ p := hp.two_le
    omega
  · exact not_dvd_left_of_sq_add_sq_eq_prime hp hmn (hpZ.dvd_of_dvd_pow hpm2)

/-- If an odd prime $p$ satisfies $p = m^2 + n^2$, then $p \nmid (m - n)$. -/
theorem not_dvd_sub_of_sq_add_sq_eq_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : ¬ (p : ℤ) ∣ m - n := by
  have h := not_dvd_add_of_sq_add_sq_eq_prime hp hp2
    (m := m) (n := -n) (by rw [neg_sq]; exact hmn)
  rwa [← sub_eq_add_neg] at h

/-- For a prime $p \equiv 1 \pmod 4$ with $p = m^2 + n^2$, $3 m$ is invertible modulo $p$: there
exists $\mu \in \mathbb{Z}$ with $3 m \mu \equiv 1 \pmod p$. -/
theorem exists_mu_modEq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : ∃ μ : ℤ, 3 * m * μ ≡ 1 [ZMOD p] := by
  have hp5 : 5 ≤ p := by
    have hge := hp.two_le
    by_contra hlt
    interval_cases p <;> omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd_m : ¬ (p : ℤ) ∣ m := not_dvd_left_of_sq_add_sq_eq_prime hp hmn
  have hndvd_3 : ¬ (p : ℤ) ∣ 3 := by
    intro h3
    have : p ≤ 3 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h3)
    omega
  have hndvd_3m : ¬ (p : ℤ) ∣ 3 * m := fun h ↦
    (hpZ.dvd_or_dvd h).elim hndvd_3 hndvd_m
  have hcop : IsCoprime (3 * m) (p : ℤ) :=
    (hpZ.coprime_iff_not_dvd.mpr hndvd_3m).symm
  obtain ⟨μ, ν, hμν⟩ := hcop
  refine ⟨μ, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨ν, by linarith⟩

/-! ### Part 2: Dissection Exponent Parameters (`def:y-mu-s`, `eq:a(k)`..`eq:g(k)`, `\chi_k`) -/

/-- Base exponent $y = 3 p^2$ as an integer (`\label{def:y-mu-s}`). -/
def paramY (p : ℕ) : ℤ := 3 * (p : ℤ) ^ 2

theorem paramY_def (p : ℕ) : paramY p = 3 * (p : ℤ) ^ 2 := by rfl

/-- Base exponent $y = 3 p^2$ as a positive natural `ℕ+` (`\label{def:y-mu-s}`). -/
def paramYPos (p : ℕ+) : ℕ+ := 3 * p * p

theorem paramYPos_def (p : ℕ+) : paramYPos p = 3 * p * p := by rfl

theorem coe_int_paramYPos (p : ℕ+) : ((paramYPos p : ℕ+) : ℤ) = paramY p := by
  rw [paramYPos_def, paramY_def]; push_cast; ring

@[simp, grind =]
theorem coe_nat_paramYPos (p : ℕ+) : ((paramYPos p : ℕ+) : ℕ) = 3 * (p : ℕ) ^ 2 := by
  rw [paramYPos_def]; push_cast; ring

/-- Auxiliary quotient $s = (3 m \mu - 1) / p$ (`\label{def:y-mu-s}`). -/
def paramS (p : ℕ) (m μ : ℤ) : ℤ := (3 * m * μ - 1) / (p : ℤ)

theorem paramS_def (p : ℕ) (m μ : ℤ) : paramS p m μ = (3 * m * μ - 1) / (p : ℤ) := by rfl

/-- Exact division identity $p s = 3 m \mu - 1$ whenever $3 m \mu \equiv 1 \pmod p$. -/
theorem mul_paramS_eq {p : ℕ} {m μ : ℤ} (hμ : 3 * m * μ ≡ 1 [ZMOD p]) :
    (p : ℤ) * paramS p m μ = 3 * m * μ - 1 := by
  rw [paramS_def]
  have hdvd : (p : ℤ) ∣ 3 * m * μ - 1 := by
    rw [Int.modEq_iff_dvd] at hμ
    obtain ⟨k, hk⟩ := hμ
    exact ⟨-k, by linarith⟩
  exact Int.mul_ediv_cancel' hdvd

/-- Exact identity $1 + p s = 3 m \mu$ whenever $3 m \mu \equiv 1 \pmod p$. -/
theorem one_add_mul_paramS {p : ℕ} {m μ : ℤ} (hμ : 3 * m * μ ≡ 1 [ZMOD p]) :
    1 + (p : ℤ) * paramS p m μ = 3 * m * μ := by
  linarith [mul_paramS_eq hμ]

/-- Theta exponent $\alpha_k = 3 b p + 3 k m p + \frac{(3 p - m - n) p}{2}$ (`\label{eq:a(k)}`),
written as a single even numerator over $2$ to avoid integer-division truncation on odd summands. -/
def paramAlpha (p : ℕ) (m n b k : ℤ) : ℤ :=
  3 * b * (p : ℤ) + 3 * k * m * (p : ℤ) + (3 * (p : ℤ) - m - n) * (p : ℤ) / 2

theorem paramAlpha_def (p : ℕ) (m n b k : ℤ) :
    paramAlpha p m n b k =
      3 * b * (p : ℤ) + 3 * k * m * (p : ℤ) + (3 * (p : ℤ) - m - n) * (p : ℤ) / 2 := by
  rfl

/-- Exact clearing-of-denominators identity for `paramAlpha` when $p = m^2 + n^2$. -/
theorem two_mul_paramAlpha {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    2 * paramAlpha p m n b k =
      6 * b * (p : ℤ) + 6 * k * m * (p : ℤ) - (m + n) * (p : ℤ) + 3 * (p : ℤ) ^ 2 := by
  rw [paramAlpha_def]
  have h2 := Int.mul_ediv_cancel' (two_dvd_three_mul_sub_sum hmn)
  linarith

/-- Field-cast form of `paramAlpha` matching `\eqref{eq:a(k)}` verbatim:
$3 b p + 3 k m p - \frac{(m + n) p}{2} + \frac{3 p^2}{2}$. -/
theorem cast_paramAlpha {R : Type*} [Field R] [CharZero R] {p : ℕ} {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    (paramAlpha p m n b k : R) =
      3 * (b : R) * (p : R) + 3 * (k : R) * (m : R) * (p : R) -
        ((m : R) + (n : R)) * (p : R) / 2 + 3 * (p : R) ^ 2 / 2 := by
  have h2 : (2 : R) * (paramAlpha p m n b k : R) =
      6 * (b : R) * (p : R) + 6 * (k : R) * (m : R) * (p : R) -
        ((m : R) + (n : R)) * (p : R) + 3 * (p : R) ^ 2 := by
    exact_mod_cast two_mul_paramAlpha hmn b k
  have h2ne : (2 : R) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2ne
  rw [h2]
  field_simp
  ring

/-- Shift law $\alpha_{k + p} = \alpha_k + m y$ (`\label{k+p}`). -/
theorem paramAlpha_add_p {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    paramAlpha p m n b (k + (p : ℤ)) = paramAlpha p m n b k + m * paramY p := by
  have h1 := two_mul_paramAlpha hmn b (k + (p : ℤ))
  have h2 := two_mul_paramAlpha hmn b k
  rw [paramY_def]
  linarith

/-- Theta exponent $\beta_k = 3 k n p + \frac{(3 p + m - n) p}{2}$ (`\label{eq:b(k)}`). -/
def paramBeta (p : ℕ) (m n k : ℤ) : ℤ :=
  3 * k * n * (p : ℤ) + (3 * (p : ℤ) + m - n) * (p : ℤ) / 2

theorem paramBeta_def (p : ℕ) (m n k : ℤ) :
    paramBeta p m n k = 3 * k * n * (p : ℤ) + (3 * (p : ℤ) + m - n) * (p : ℤ) / 2 := by
  rfl

/-- Exact clearing-of-denominators identity for `paramBeta` when $p = m^2 + n^2$. -/
theorem two_mul_paramBeta {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (k : ℤ) :
    2 * paramBeta p m n k = 6 * k * n * (p : ℤ) + (m - n) * (p : ℤ) + 3 * (p : ℤ) ^ 2 := by
  rw [paramBeta_def]
  have h2 := Int.mul_ediv_cancel' (two_dvd_three_mul_add_sub hmn)
  linarith

/-- Field-cast form of `paramBeta` matching `\eqref{eq:b(k)}` verbatim:
$3 k n p + \frac{(m - n) p}{2} + \frac{3 p^2}{2}$. -/
theorem cast_paramBeta {R : Type*} [Field R] [CharZero R] {p : ℕ} {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (k : ℤ) :
    (paramBeta p m n k : R) =
      3 * (k : R) * (n : R) * (p : R) + ((m : R) - (n : R)) * (p : R) / 2 +
        3 * (p : R) ^ 2 / 2 := by
  have h2 : (2 : R) * (paramBeta p m n k : R) =
      6 * (k : R) * (n : R) * (p : R) + ((m : R) - (n : R)) * (p : R) + 3 * (p : R) ^ 2 := by
    exact_mod_cast two_mul_paramBeta hmn k
  have h2ne : (2 : R) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2ne
  rw [h2]
  field_simp
  ring

/-- Shift law $\beta_{k + p} = \beta_k + n y$ (`\label{k+p}`). -/
theorem paramBeta_add_p {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (k : ℤ) :
    paramBeta p m n (k + (p : ℤ)) = paramBeta p m n k + n * paramY p := by
  have h1 := two_mul_paramBeta hmn (k + (p : ℤ))
  have h2 := two_mul_paramBeta hmn k
  rw [paramY_def]
  linarith

/-- External $q$-exponent $\gamma_k = 3 b k m + \frac{k(3 k - 1) p}{2}$ (`\label{eq:g(k)}`). -/
def paramGamma (p : ℕ) (m b k : ℤ) : ℤ :=
  3 * b * k * m + k * (3 * k - 1) / 2 * (p : ℤ)

theorem paramGamma_def (p : ℕ) (m b k : ℤ) :
    paramGamma p m b k = 3 * b * k * m + k * (3 * k - 1) / 2 * (p : ℤ) := by
  rfl

/-- Exact clearing-of-denominators identity for `paramGamma`. -/
theorem two_mul_paramGamma (p : ℕ) (m b k : ℤ) :
    2 * paramGamma p m b k = 6 * b * k * m + k * (3 * k - 1) * (p : ℤ) := by
  rw [paramGamma_def]
  have hpent : (2 : ℤ) ∣ k * (3 * k - 1) := by
    rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
  have h2 := Int.mul_ediv_cancel' hpent
  linear_combination (p : ℤ) * h2

/-- Congruence $\gamma_k \equiv 3 b k m \pmod p$. -/
theorem paramGamma_modEq (p : ℕ) (m b k : ℤ) :
    paramGamma p m b k ≡ 3 * b * k * m [ZMOD p] := by
  rw [paramGamma_def, Int.modEq_iff_dvd]
  exact ⟨-(k * (3 * k - 1) / 2), by ring⟩

/-- Triangular base-shift exponent $\sigma_t = \frac{t(t - 1) y}{2}$ with $y = 3 p^2$. -/
def paramSigma (p : ℕ) (t : ℤ) : ℤ :=
  t * (t - 1) / 2 * paramY p

theorem paramSigma_def (p : ℕ) (t : ℤ) : paramSigma p t = t * (t - 1) / 2 * paramY p := by rfl

/-- Exact clearing-of-denominators identity $2 \sigma_t = t(t - 1) y$. -/
theorem two_mul_paramSigma (p : ℕ) (t : ℤ) :
    2 * paramSigma p t = t * (t - 1) * paramY p := by
  rw [paramSigma_def]
  have htri := Int.mul_ediv_cancel' (Int.even_mul_pred_self t).two_dvd
  linear_combination paramY p * htri

/-- Reflection identity $\sigma_{-t} = t y + \sigma_t$ (p.~6). -/
theorem paramSigma_neg (p : ℕ) (t : ℤ) :
    paramSigma p (-t) = t * paramY p + paramSigma p t := by
  have h1 := two_mul_paramSigma p (-t)
  have h2 := two_mul_paramSigma p t
  have h3 : 2 * paramSigma p (-t) = 2 * (t * paramY p + paramSigma p t) := by
    linear_combination h1 - h2
  linarith

/-- Shift exponent $\delta = -b n p s + \frac{(1 + p s) p^2 s}{6}$ (`\label{lem:rComponent}`). -/
def paramDelta (p : ℕ) (n b s : ℤ) : ℤ :=
  -b * n * (p : ℤ) * s + (1 + (p : ℤ) * s) * (p : ℤ) ^ 2 * s / 6

theorem paramDelta_def (p : ℕ) (n b s : ℤ) :
    paramDelta p n b s = -b * n * (p : ℤ) * s + (1 + (p : ℤ) * s) * (p : ℤ) ^ 2 * s / 6 := by
  rfl

/-- Shift exponent $\xi = -b m p s - \kappa p^2 s + \frac{(1 + p s) p^2 s}{6}$
(`\label{lem:rComponent}`). -/
def paramXi (p : ℕ) (m b s κ : ℤ) : ℤ :=
  -b * m * (p : ℤ) * s - κ * (p : ℤ) ^ 2 * s + (1 + (p : ℤ) * s) * (p : ℤ) ^ 2 * s / 6

theorem paramXi_def (p : ℕ) (m b s κ : ℤ) :
    paramXi p m b s κ =
      -b * m * (p : ℤ) * s - κ * (p : ℤ) ^ 2 * s + (1 + (p : ℤ) * s) * (p : ℤ) ^ 2 * s / 6 := by
  rfl

/-- Whenever $p$ is odd and $1 + p s \equiv 0 \pmod 3$, $(1 + p s) p^2 s$ is divisible by $6$. -/
theorem six_dvd_one_add_mul_s {p : ℕ} (hp2 : p % 2 = 1) {s : ℤ} (h3 : (3 : ℤ) ∣ 1 + (p : ℤ) * s) :
    (6 : ℤ) ∣ (1 + (p : ℤ) * s) * (p : ℤ) ^ 2 * s := by
  obtain ⟨c, hc⟩ := h3
  have hpZ : (p : ℤ) % 2 = 1 := by omega
  have heven : (2 : ℤ) ∣ c * s := by
    rcases Int.emod_two_eq_zero_or_one s with hs0 | hs1
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hs0
      exact ⟨c * k, by ring⟩
    · have hc2 : c % 2 = 0 := by
        have h1 : (1 + (p : ℤ) * s) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod, hpZ, hs1]; norm_num
        rw [hc] at h1
        omega
      obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hc2
      exact ⟨k * s, by ring⟩
  obtain ⟨d, hd⟩ := heven
  refine ⟨d * (p : ℤ) ^ 2, ?_⟩
  rw [hc]
  linear_combination 3 * (p : ℤ) ^ 2 * hd

/-- Exact clearing-of-denominators identity for `paramDelta` when $p$ is odd and
$3 m \mu \equiv 1 \pmod p$. -/
theorem six_mul_paramDelta {p : ℕ} (hp2 : p % 2 = 1) {m μ : ℤ}
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (n b : ℤ) :
    6 * paramDelta p n b (paramS p m μ) =
      -6 * b * n * (p : ℤ) * paramS p m μ +
        (1 + (p : ℤ) * paramS p m μ) * (p : ℤ) ^ 2 * paramS p m μ := by
  rw [paramDelta_def]
  have h3 : (3 : ℤ) ∣ 1 + (p : ℤ) * paramS p m μ := by
    rw [one_add_mul_paramS hμ]; exact ⟨m * μ, by ring⟩
  have h6 := Int.mul_ediv_cancel' (six_dvd_one_add_mul_s hp2 h3)
  linarith

/-- Exact clearing-of-denominators identity for `paramXi` when $p$ is odd and
$3 m \mu \equiv 1 \pmod p$. -/
theorem six_mul_paramXi {p : ℕ} (hp2 : p % 2 = 1) {m μ : ℤ}
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b κ : ℤ) :
    6 * paramXi p m b (paramS p m μ) κ =
      -6 * b * m * (p : ℤ) * paramS p m μ - 6 * κ * (p : ℤ) ^ 2 * paramS p m μ +
        (1 + (p : ℤ) * paramS p m μ) * (p : ℤ) ^ 2 * paramS p m μ := by
  rw [paramXi_def]
  have h3 : (3 : ℤ) ∣ 1 + (p : ℤ) * paramS p m μ := by
    rw [one_add_mul_paramS hμ]; exact ⟨m * μ, by ring⟩
  have h6 := Int.mul_ediv_cancel' (six_dvd_one_add_mul_s hp2 h3)
  linarith

/-- External Winquist $q$-exponent
$\chi_k = \gamma_k + p (1 - n s) \bigl(k n + \frac{p + m - n(1 + p s)}{6}\bigr)$ for the branch
$m \equiv -n \pmod 3$ (`\label{t2}`, `\label{thm:QuintDiss(5mod12)}`), written with a single
numerator over $6$ so integer division is exact for both parities of $m$. -/
def paramChi (p : ℕ) (m n b s k : ℤ) : ℤ :=
  paramGamma p m b k +
    (p : ℤ) * ((1 - n * s) * (6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * s))) / 6)

theorem paramChi_def (p : ℕ) (m n b s k : ℤ) :
    paramChi p m n b s k =
      paramGamma p m b k +
        (p : ℤ) * ((1 - n * s) * (6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * s))) / 6) := by
  rfl

private lemma six_dvd_chi_num {p : ℕ} (hp12 : p % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (k : ℤ) :
    (6 : ℤ) ∣ (1 - n * paramS p m μ) *
      (6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * paramS p m μ))) := by
  set s := paramS p m μ
  have h1ps : 1 + (p : ℤ) * s = 3 * (m * μ) := by linear_combination one_add_mul_paramS hμ
  have hp2 : p % 2 = 1 := by omega
  have hpZ2 : (p : ℤ) % 2 = 1 := by omega
  have hpZ3 : (p : ℤ) % 3 = 2 := by omega
  have hpar := two_squares_parity hp2 hmn
  have hs3 : s % 3 = 1 := by
    have h0 : (1 + (p : ℤ) * s) % 3 = 0 := by rw [h1ps, Int.mul_emod]; norm_num
    rw [Int.add_emod, Int.mul_emod, hpZ3] at h0
    omega
  have hmn3 : (m + n) % 3 = 0 := by
    rw [Int.modEq_iff_dvd] at hmod3
    obtain ⟨c, hc⟩ := hmod3
    have : m + n = -3 * c := by linarith
    rw [this]; omega
  have hdvd2 : (2 : ℤ) ∣
      (1 - n * s) * (6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * s))) := by
    rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
    · have hm1 : m % 2 = 1 := by have := hpar.1; omega
      obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero hn0
      have hd : (2 : ℤ) ∣ 6 * k * (2 * c) + ((p : ℤ) + m - 2 * c * (1 + (p : ℤ) * s)) := by
        obtain ⟨d, hd⟩ : (2 : ℤ) ∣ (p : ℤ) + m := Int.dvd_of_emod_eq_zero (by omega)
        refine ⟨6 * k * c + d - c * (1 + (p : ℤ) * s), ?_⟩
        linear_combination hd
      exact dvd_mul_of_dvd_right hd _
    · have hm0 : m % 2 = 0 := by have := hpar.1; omega
      obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
      have hs1 : s % 2 = 1 := by
        have hev : (1 + (p : ℤ) * s) % 2 = 0 := by
          rw [h1ps, show 3 * (2 * c * μ) = 2 * (3 * c * μ) by ring]; omega
        rw [Int.add_emod, Int.mul_emod, hpZ2] at hev
        omega
      have hd : (2 : ℤ) ∣ 1 - n * s := by
        refine Int.dvd_of_emod_eq_zero ?_
        have hns : (n * s) % 2 = 1 := by rw [Int.mul_emod, hn1, hs1]; norm_num
        omega
      exact dvd_mul_of_dvd_left hd _
  have hdvd3 : (3 : ℤ) ∣
      (1 - n * s) * (6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * s))) := by
    have hm_cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm_cases with hm0 | hm1 | hm2
    · exfalso
      have hn0 : n % 3 = 0 := by omega
      have hsq : (m ^ 2 + n ^ 2) % 3 = 0 := by
        rw [sq, sq, Int.add_emod, Int.mul_emod m, Int.mul_emod n, hm0, hn0]; norm_num
      rw [← hmn] at hsq; omega
    · have hd : (3 : ℤ) ∣ 6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * s)) := by
        rw [h1ps]
        obtain ⟨d, hd⟩ : (3 : ℤ) ∣ (p : ℤ) + m := Int.dvd_of_emod_eq_zero (by omega)
        refine ⟨2 * k * n + d - n * (m * μ), ?_⟩
        linear_combination hd
      exact dvd_mul_of_dvd_right hd _
    · have hn1 : n % 3 = 1 := by omega
      have hd : (3 : ℤ) ∣ 1 - n * s := by
        refine Int.dvd_of_emod_eq_zero ?_
        have hns : (n * s) % 3 = 1 := by rw [Int.mul_emod, hn1, hs3]; norm_num
        omega
      exact dvd_mul_of_dvd_left hd _
  exact IsCoprime.mul_dvd (by decide) hdvd2 hdvd3

/-- Exact clearing-of-denominators identity for `paramChi`. -/
theorem six_mul_paramChi_sub {p : ℕ} (hp12 : p % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b k : ℤ) :
    6 * (paramChi p m n b (paramS p m μ) k - paramGamma p m b k) =
      (p : ℤ) * (1 - n * paramS p m μ) *
        (6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * paramS p m μ))) := by
  rw [paramChi_def, add_sub_cancel_left]
  have h6 := Int.mul_ediv_cancel' (six_dvd_chi_num hp12 hmn hmod3 hμ k)
  linear_combination (p : ℤ) * h6

/-- Field-cast form of `paramChi` matching `\eqref{eq:WinqDiss(m=-n(3))}` and `\label{t2}`
verbatim. -/
theorem cast_paramChi {R : Type*} [Field R] [CharZero R] {p : ℕ} (hp12 : p % 12 = 5)
    {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b k : ℤ) :
    (paramChi p m n b (paramS p m μ) k : R) =
      (paramGamma p m b k : R) +
        (p : R) * (1 - (n : R) * (paramS p m μ : R)) *
          ((k : R) * (n : R) +
            ((p : R) + (m : R) - (n : R) * (1 + (p : R) * (paramS p m μ : R))) / 6) := by
  have h6 : (6 : R) * ((paramChi p m n b (paramS p m μ) k : R) - (paramGamma p m b k : R)) =
      (p : R) * (1 - (n : R) * (paramS p m μ : R)) *
        (6 * (k : R) * (n : R) +
          ((p : R) + (m : R) - (n : R) * (1 + (p : R) * (paramS p m μ : R)))) := by
    exact_mod_cast six_mul_paramChi_sub hp12 hmn hmod3 hμ b k
  have h6ne : (6 : R) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6ne
  have hlhs :
      (6 : R) * (paramChi p m n b (paramS p m μ) k : R) =
        6 * (paramGamma p m b k : R) +
          (6 : R) * ((paramChi p m n b (paramS p m μ) k : R) - (paramGamma p m b k : R)) := by
    ring
  rw [hlhs, h6]
  field_simp

/-- External Winquist $q$-exponent
$\chi_k^* = \gamma_k + p (1 - m s) \bigl(b + k m + \frac{p - m(1 + p s) - n}{6}\bigr)$ for the
branch $m \equiv n \pmod 3$ (`\label{thm:QuintDiss(5mod12)}`). -/
def paramChiStar (p : ℕ) (m n b s k : ℤ) : ℤ :=
  paramGamma p m b k +
    (p : ℤ) * ((1 - m * s) * (6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * s) - n)) / 6)

theorem paramChiStar_def (p : ℕ) (m n b s k : ℤ) :
    paramChiStar p m n b s k =
      paramGamma p m b k +
        (p : ℤ) *
          ((1 - m * s) * (6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * s) - n)) / 6) := by
  rfl

private lemma six_dvd_chiStar_num {p : ℕ} (hp12 : p % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b k : ℤ) :
    (6 : ℤ) ∣ (1 - m * paramS p m μ) *
      (6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * paramS p m μ) - n)) := by
  set s := paramS p m μ
  have h1ps : 1 + (p : ℤ) * s = 3 * (m * μ) := by linear_combination one_add_mul_paramS hμ
  have hp2 : p % 2 = 1 := by omega
  have hpZ2 : (p : ℤ) % 2 = 1 := by omega
  have hpZ3 : (p : ℤ) % 3 = 2 := by omega
  have hpar := two_squares_parity hp2 hmn
  have hs3 : s % 3 = 1 := by
    have h0 : (1 + (p : ℤ) * s) % 3 = 0 := by rw [h1ps, Int.mul_emod]; norm_num
    rw [Int.add_emod, Int.mul_emod, hpZ3] at h0
    omega
  have hmn3 : (m - n) % 3 = 0 := by
    rw [Int.modEq_iff_dvd] at hmod3
    obtain ⟨c, hc⟩ := hmod3
    have : m - n = -3 * c := by linarith
    rw [this]; omega
  have hdvd2 : (2 : ℤ) ∣
      (1 - m * s) * (6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * s) - n)) := by
    rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
    · have hn1 : n % 2 = 1 := by have := hpar.1; omega
      obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
      obtain ⟨d, hd⟩ : (2 : ℤ) ∣ (p : ℤ) - n := Int.dvd_of_emod_eq_zero (by omega)
      have hR : (2 : ℤ) ∣ 6 * (b + k * (2 * c)) + ((p : ℤ) - 2 * c * (1 + (p : ℤ) * s) - n) :=
        ⟨3 * (b + k * (2 * c)) + d - c * (1 + (p : ℤ) * s), by linear_combination hd⟩
      exact dvd_mul_of_dvd_right hR _
    · have hn0 : n % 2 = 0 := by have := hpar.1; omega
      rcases Int.emod_two_eq_zero_or_one s with hs0 | hs1
      · have h1ps1 : (1 + (p : ℤ) * s) % 2 = 1 := by
          rw [Int.add_emod, Int.mul_emod, hpZ2, hs0]; norm_num
        have hmul1 : (m * (1 + (p : ℤ) * s)) % 2 = 1 := by
          rw [Int.mul_emod, hm1, h1ps1]; norm_num
        obtain ⟨d, hd⟩ : (2 : ℤ) ∣ (p : ℤ) - m * (1 + (p : ℤ) * s) - n :=
          Int.dvd_of_emod_eq_zero (by omega)
        have hR : (2 : ℤ) ∣ 6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * s) - n) :=
          ⟨3 * (b + k * m) + d, by linear_combination hd⟩
        exact dvd_mul_of_dvd_right hR _
      · have hd : (2 : ℤ) ∣ 1 - m * s := by
          refine Int.dvd_of_emod_eq_zero ?_
          have hms : (m * s) % 2 = 1 := by rw [Int.mul_emod, hm1, hs1]; norm_num
          omega
        exact dvd_mul_of_dvd_left hd _
  have hdvd3 : (3 : ℤ) ∣
      (1 - m * s) * (6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * s) - n)) := by
    have hm_cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm_cases with hm0 | hm1 | hm2
    · exfalso
      have hn0 : n % 3 = 0 := by omega
      have hsq : (m ^ 2 + n ^ 2) % 3 = 0 := by
        rw [sq, sq, Int.add_emod, Int.mul_emod m, Int.mul_emod n, hm0, hn0]; norm_num
      rw [← hmn] at hsq; omega
    · have hd : (3 : ℤ) ∣ 1 - m * s := by
        refine Int.dvd_of_emod_eq_zero ?_
        have hms : (m * s) % 3 = 1 := by rw [Int.mul_emod, hm1, hs3]; norm_num
        omega
      exact dvd_mul_of_dvd_left hd _
    · have hn2 : n % 3 = 2 := by omega
      obtain ⟨d, hd⟩ : (3 : ℤ) ∣ (p : ℤ) - n := Int.dvd_of_emod_eq_zero (by omega)
      have hR : (3 : ℤ) ∣ 6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * s) - n) := by
        rw [h1ps]
        exact ⟨2 * (b + k * m) + d - m * (m * μ), by linear_combination hd⟩
      exact dvd_mul_of_dvd_right hR _
  exact IsCoprime.mul_dvd (by decide) hdvd2 hdvd3

/-- Exact clearing-of-denominators identity for `paramChiStar`. -/
theorem six_mul_paramChiStar_sub {p : ℕ} (hp12 : p % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b k : ℤ) :
    6 * (paramChiStar p m n b (paramS p m μ) k - paramGamma p m b k) =
      (p : ℤ) * (1 - m * paramS p m μ) *
        (6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * paramS p m μ) - n)) := by
  rw [paramChiStar_def, add_sub_cancel_left]
  have h6 := Int.mul_ediv_cancel' (six_dvd_chiStar_num hp12 hmn hmod3 hμ b k)
  linear_combination (p : ℤ) * h6

/-- Field-cast form of `paramChiStar` matching `\eqref{eq:WinqDiss(m=n(3))}` verbatim. -/
theorem cast_paramChiStar {R : Type*} [Field R] [CharZero R] {p : ℕ} (hp12 : p % 12 = 5)
    {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b k : ℤ) :
    (paramChiStar p m n b (paramS p m μ) k : R) =
      (paramGamma p m b k : R) +
        (p : R) * (1 - (m : R) * (paramS p m μ : R)) *
          ((b : R) + (k : R) * (m : R) +
            ((p : R) - (m : R) * (1 + (p : R) * (paramS p m μ : R)) - (n : R)) / 6) := by
  have h6 : (6 : R) * ((paramChiStar p m n b (paramS p m μ) k : R) - (paramGamma p m b k : R)) =
      (p : R) * (1 - (m : R) * (paramS p m μ : R)) *
        (6 * ((b : R) + (k : R) * (m : R)) +
          ((p : R) - (m : R) * (1 + (p : R) * (paramS p m μ : R)) - (n : R))) := by
    exact_mod_cast six_mul_paramChiStar_sub hp12 hmn hmod3 hμ b k
  have h6ne : (6 : R) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6ne
  have hlhs :
      (6 : R) * (paramChiStar p m n b (paramS p m μ) k : R) =
        6 * (paramGamma p m b k : R) +
          (6 : R) * ((paramChiStar p m n b (paramS p m μ) k : R) - (paramGamma p m b k : R)) := by
    ring
  rw [hlhs, h6]
  field_simp

/-- Congruence $\chi_k \equiv 3 b k m \pmod p$. -/
theorem paramChi_modEq (p : ℕ) (m n b s k : ℤ) :
    paramChi p m n b s k ≡ 3 * b * k * m [ZMOD p] := by
  refine (Int.modEq_iff_dvd.mpr ?_).trans (paramGamma_modEq p m b k)
  rw [paramChi_def]
  exact ⟨-((1 - n * s) * (6 * k * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * s))) / 6), by ring⟩

/-- Congruence $\chi_k^* \equiv 3 b k m \pmod p$. -/
theorem paramChiStar_modEq (p : ℕ) (m n b s k : ℤ) :
    paramChiStar p m n b s k ≡ 3 * b * k * m [ZMOD p] := by
  refine (Int.modEq_iff_dvd.mpr ?_).trans (paramGamma_modEq p m b k)
  rw [paramChiStar_def]
  exact ⟨-((1 - m * s) * (6 * (b + k * m) + ((p : ℤ) - m * (1 + (p : ℤ) * s) - n)) / 6), by ring⟩

/-! ### Part 3: Formal Quintuple-Pair Series, Quotient Series, and Analytic Bridges -/

/-- Formal Laurent product $Q(X^{b m}, X^p) Q(X^{b n}, X^p) \in \mathbb{Z}\mathopen{\lParen} X
\mathclose{\rParen}$ (`\label{eq:atDefin}`). -/
noncomputable def quintuplePairSeries (p : ℕ+) (m n b : ℤ) : ℤ⸨X⸩ :=
  LaurentSeries.quintupleSeries (b * m) p * LaurentSeries.quintupleSeries (b * n) p

theorem quintuplePairSeries_def (p : ℕ+) (m n b : ℤ) :
    quintuplePairSeries p m n b =
      LaurentSeries.quintupleSeries (b * m) p * LaurentSeries.quintupleSeries (b * n) p := by
  rfl

/-- Symmetry of `quintuplePairSeries` in $(m, n)$. -/
theorem quintuplePairSeries_comm (p : ℕ+) (m n b : ℤ) :
    quintuplePairSeries p m n b = quintuplePairSeries p n m b := by
  rw [quintuplePairSeries_def, quintuplePairSeries_def, mul_comm]

/-- Vanishing of `quintuplePairSeries` when $p \mid b$. -/
theorem quintuplePairSeries_eq_zero_of_dvd (p : ℕ+) (m n : ℤ) {b : ℤ}
    (hb : (p : ℤ) ∣ b) : quintuplePairSeries p m n b = 0 := by
  obtain ⟨t, rfl⟩ := hb
  rw [quintuplePairSeries_def, show (p : ℤ) * t * m = (t * m) * (p : ℤ) by ring,
    LaurentSeries.quintupleSeries_mul_y, zero_mul]

/-- Bilateral Laurent coefficient sequence $(a_t)_{t \in \mathbb{Z}}$ of
$Q(X^{b m}, X^p) Q(X^{b n}, X^p) = \sum_{t \in \mathbb{Z}} a_t X^t$ (`\label{eq:atDefin}`). -/
noncomputable def coeffA (p : ℕ+) (m n b t : ℤ) : ℤ :=
  (quintuplePairSeries p m n b).coeff t

theorem coeffA_def (p : ℕ+) (m n b t : ℤ) :
    coeffA p m n b t = (quintuplePairSeries p m n b).coeff t := by
  rfl

@[simp, grind =]
theorem coeff_quintuplePairSeries (p : ℕ+) (m n b t : ℤ) :
    (quintuplePairSeries p m n b).coeff t = coeffA p m n b t := by
  rfl

/-- Symmetry of `coeffA` in $(m, n)$. -/
theorem coeffA_comm (p : ℕ+) (m n b t : ℤ) :
    coeffA p m n b t = coeffA p n m b t := by
  rw [coeffA_def, coeffA_def, quintuplePairSeries_comm]

/-- Formal Laurent quotient series
$Q(X^{b m}, X^p) Q(X^{b n}, X^p) / (X^p; X^p)_\infty^2 \in \mathbb{Z}\mathopen{\lParen} X
\mathclose{\rParen}$ (`\label{w1}`, `\label{Qdissectc2eq1}`). -/
noncomputable def quintupleQuotientSeries (p : ℕ+) (m n b : ℤ) : ℤ⸨X⸩ :=
  quintuplePairSeries p m n b *
    LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) ^ 2

theorem quintupleQuotientSeries_def (p : ℕ+) (m n b : ℤ) :
    quintupleQuotientSeries p m n b =
      quintuplePairSeries p m n b *
        LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) ^ 2 := by
  rfl

/-- Symmetry of `quintupleQuotientSeries` in $(m, n)$. -/
theorem quintupleQuotientSeries_comm (p : ℕ+) (m n b : ℤ) :
    quintupleQuotientSeries p m n b = quintupleQuotientSeries p n m b := by
  rw [quintupleQuotientSeries_def, quintupleQuotientSeries_def, quintuplePairSeries_comm]

/-- Vanishing of `quintupleQuotientSeries` when $p \mid b$. -/
theorem quintupleQuotientSeries_eq_zero_of_dvd (p : ℕ+) (m n : ℤ) {b : ℤ}
    (hb : (p : ℤ) ∣ b) : quintupleQuotientSeries p m n b = 0 := by
  rw [quintupleQuotientSeries_def, quintuplePairSeries_eq_zero_of_dvd p m n hb, zero_mul]

/-- Bilateral Laurent coefficient sequence $(b_t)_{t \in \mathbb{Z}}$ of
$Q(X^{b m}, X^p) Q(X^{b n}, X^p) / (X^p; X^p)_\infty^2 = \sum_{t \in \mathbb{Z}} b_t X^t$
(`\label{Qdissectc2eq1}`, `\label{Qdissectc2eq1p5mod12}`). -/
noncomputable def coeffB (p : ℕ+) (m n b t : ℤ) : ℤ :=
  (quintupleQuotientSeries p m n b).coeff t

theorem coeffB_def (p : ℕ+) (m n b t : ℤ) :
    coeffB p m n b t = (quintupleQuotientSeries p m n b).coeff t := by
  rfl

@[simp, grind =]
theorem coeff_quintupleQuotientSeries (p : ℕ+) (m n b t : ℤ) :
    (quintupleQuotientSeries p m n b).coeff t = coeffB p m n b t := by
  rfl

/-- Symmetry of `coeffB` in $(m, n)$. -/
theorem coeffB_comm (p : ℕ+) (m n b t : ℤ) :
    coeffB p m n b t = coeffB p n m b t := by
  rw [coeffB_def, coeffB_def, quintupleQuotientSeries_comm]

/-- Four-term formal theta-bracket combination appearing in Lemma `\ref{lem:rComponent}`
(`\eqref{eq:rComponent0}`). -/
noncomputable def rComponentTerm (p : ℕ+) (m n b s κ : ℤ) : ℤ⸨X⸩ :=
  let α := paramAlpha p m n b κ
  let β := paramBeta p m n κ
  let γ := paramGamma p m b κ
  let δ := paramDelta p n b s
  let ξ := paramXi p m b s κ
  let y := paramYPos p
  let p2 : ℤ := (p : ℤ) ^ 2
  HahnSeries.single γ 1 *
      (LaurentSeries.thetaBracket (-1 : ℤˣ) α y * LaurentSeries.thetaBracket (-1 : ℤˣ) β y) -
    HahnSeries.single (γ + δ) 1 *
      (LaurentSeries.thetaBracket (-1 : ℤˣ) (α - n * s * p2) y *
        LaurentSeries.thetaBracket (-1 : ℤˣ) (β + m * s * p2) y) -
    HahnSeries.single (γ + ξ) 1 *
      (LaurentSeries.thetaBracket (-1 : ℤˣ) (α - m * s * p2) y *
        LaurentSeries.thetaBracket (-1 : ℤˣ) (β - n * s * p2) y) +
    HahnSeries.single (γ + δ + ξ) 1 *
      (LaurentSeries.thetaBracket (-1 : ℤˣ) (α - m * s * p2 - n * s * p2) y *
        LaurentSeries.thetaBracket (-1 : ℤˣ) (β + m * s * p2 - n * s * p2) y)

theorem rComponentTerm_def (p : ℕ+) (m n b s κ : ℤ) :
    rComponentTerm p m n b s κ =
      HahnSeries.single (paramGamma p m b κ) 1 *
          (LaurentSeries.thetaBracket (-1 : ℤˣ) (paramAlpha p m n b κ) (paramYPos p) *
            LaurentSeries.thetaBracket (-1 : ℤˣ) (paramBeta p m n κ) (paramYPos p)) -
        HahnSeries.single (paramGamma p m b κ + paramDelta p n b s) 1 *
          (LaurentSeries.thetaBracket (-1 : ℤˣ)
              (paramAlpha p m n b κ - n * s * (p : ℤ) ^ 2) (paramYPos p) *
            LaurentSeries.thetaBracket (-1 : ℤˣ)
              (paramBeta p m n κ + m * s * (p : ℤ) ^ 2) (paramYPos p)) -
        HahnSeries.single (paramGamma p m b κ + paramXi p m b s κ) 1 *
          (LaurentSeries.thetaBracket (-1 : ℤˣ)
              (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2) (paramYPos p) *
            LaurentSeries.thetaBracket (-1 : ℤˣ)
              (paramBeta p m n κ - n * s * (p : ℤ) ^ 2) (paramYPos p)) +
        HahnSeries.single
            (paramGamma p m b κ + paramDelta p n b s + paramXi p m b s κ) 1 *
          (LaurentSeries.thetaBracket (-1 : ℤˣ)
              (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2 - n * s * (p : ℤ) ^ 2)
              (paramYPos p) *
            LaurentSeries.thetaBracket (-1 : ℤˣ)
              (paramBeta p m n κ + m * s * (p : ℤ) ^ 2 - n * s * (p : ℤ) ^ 2)
              (paramYPos p)) := by
  rfl

section AnalyticBridges

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute Laurent evaluation bridge for `quintuplePairSeries` (`\label{eq:atDefin}`): for
`‖q‖ < 1` and `q ≠ 0`, `quintuplePairSeries p m n b` evaluates absolutely at `q` to
`QSeries.quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) *
QSeries.quintupleProd (q ^ (b * n)) (q ^ (p : ℕ))`. -/
theorem hasAbsLaurentSum_quintuplePairSeries {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (m n b : ℤ) :
    QSeries.HasAbsLaurentSum (quintuplePairSeries p m n b) q
      (QSeries.quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) *
        QSeries.quintupleProd (q ^ (b * n)) (q ^ (p : ℕ))) := by
  rw [quintuplePairSeries_def]
  exact QSeries.hasAbsLaurentSum_mul hq0
    (QSeries.hasAbsLaurentSum_quintupleSeries hq hq0 (b * m) p)
    (QSeries.hasAbsLaurentSum_quintupleSeries hq hq0 (b * n) p)

/-- Analytic `tsum` expansion matching `\eqref{eq:atDefin}`:
$\sum_{t \in \mathbb{Z}} a_t q^t = Q(q^{b m}, q^p) Q(q^{b n}, q^p)$. -/
theorem tsum_coeffA_eq {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (m n b : ℤ) :
    (∑' t : ℤ, (coeffA p m n b t : 𝕜) * q ^ t) =
      QSeries.quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) *
        QSeries.quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) :=
  (hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b).2.tsum_eq

/-- Absolute Laurent evaluation bridge for `quintupleQuotientSeries` (`\label{w1}`): for
`‖q‖ < 1` and `q ≠ 0`, `quintupleQuotientSeries p m n b` evaluates absolutely at `q` to
`QSeries.quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) *
QSeries.quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) /
TauCeti.qPochhammerInf (q ^ (p : ℕ)) (q ^ (p : ℕ)) ^ 2`. -/
theorem hasAbsLaurentSum_quintupleQuotientSeries {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (m n b : ℤ) :
    QSeries.HasAbsLaurentSum (quintupleQuotientSeries p m n b) q
      (QSeries.quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) *
        QSeries.quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) /
        TauCeti.qPochhammerInf (q ^ (p : ℕ)) (q ^ (p : ℕ)) ^ 2) := by
  have hqp : ‖q ^ (p : ℕ)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq p.ne_zero
  rw [quintupleQuotientSeries_def, div_eq_mul_inv, ← inv_pow]
  exact QSeries.hasAbsLaurentSum_mul hq0
    (hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b)
    (QSeries.hasAbsLaurentSum_pow hq0
      (QSeries.hasAbsLaurentSum_expand p (QSeries.hasAbsLaurentSum_partitionSeries hqp)) 2)

/-- Analytic `tsum` expansion matching `\eqref{w1}` and `\eqref{Qdissectc2eq1}`:
$\sum_{t \in \mathbb{Z}} b_t q^t = Q(q^{b m}, q^p) Q(q^{b n}, q^p) / (q^p; q^p)_\infty^2$. -/
theorem tsum_coeffB_eq {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (m n b : ℤ) :
    (∑' t : ℤ, (coeffB p m n b t : 𝕜) * q ^ t) =
      QSeries.quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) *
        QSeries.quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) /
        TauCeti.qPochhammerInf (q ^ (p : ℕ)) (q ^ (p : ℕ)) ^ 2 :=
  (hasAbsLaurentSum_quintupleQuotientSeries hq hq0 p m n b).2.tsum_eq

end AnalyticBridges

end Papers.arxiv_2603_04666
