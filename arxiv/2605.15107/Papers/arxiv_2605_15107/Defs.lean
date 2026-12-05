module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews and Mohamed El Bachraoui, "Solutions for Hecke Sum Questions of Banerjee and
Bringmann", arXiv:2605.15107 (source preprint Solution_Bnrj-Brng_conjectture.tex, May 2026),
https://arxiv.org/abs/2605.15107. Original paper copyright (c) 2026 George E. Andrews and
Mohamed El Bachraoui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.AnalyticBailey
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Definitions, Sieve Operators, Summability, Symmetries, and Bailey Transform

Core definitions and foundational API for formalizing Andrews and El Bachraoui's two-variable
Hecke-type identities (`arXiv:2605.15107`, `Solution_Bnrj-Brng_conjectture.tex`), built on
`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QCalculus.IsBaileyPair`,
`PowerSeries.dissect`, and `PowerSeries.expand`:

1. **Formal power-series sieve operator**: `Papers.arxiv_2605_15107.sieve`, coefficient
   characterization, linearity, connection to `PowerSeries.expand` and `PowerSeries.dissect`,
   parity splitting, and `expand 4` commutation.
2. **Analytic root-of-unity sieve filter**: `Papers.arxiv_2605_15107.sieveFilter`, linearity,
   circle congruence, parity and modulo-$4$ identities, `w ^ 4` factor extraction, series
   interchange, and extraction of residue-class power series.
3. **Hecke-type series and companion series**: `Papers.arxiv_2605_15107.heckeS`,
   `Papers.arxiv_2605_15107.heckeSa`, `Papers.arxiv_2605_15107.heckePa`, together with additional
   residue-class and cyclotomic companion series (`Papers.arxiv_2605_15107.heckeSRes`,
   `Papers.arxiv_2605_15107.heckeT`, `Papers.arxiv_2605_15107.heckeU`,
   `Papers.arxiv_2605_15107.heckeV`, `Papers.arxiv_2605_15107.cyclotomicCoeffC`, and
   `Papers.arxiv_2605_15107.cyclotomicCoeffD`).
4. **Zero evaluations, absolute convergence on $\lvert q \rvert < 1$, and parameter symmetries**:
   evaluations at $q = 0$, absolute summability for $\lVert q \rVert < 1$, and involutive parameter
   symmetries $a \leftrightarrow a^{-1}$ and $a \leftrightarrow -a$.
5. **Conjugate Bailey pairs and Bailey's transform**:
   `Papers.arxiv_2605_15107.IsConjugateBaileyPair` and `Papers.arxiv_2605_15107.bailey_transform`.

## Main declarations

* `Papers.arxiv_2605_15107.sieve`, `Papers.arxiv_2605_15107.sieve_eq_expand_dissect`,
  `Papers.arxiv_2605_15107.sieve_two_zero_add_sieve_two_one`,
  `Papers.arxiv_2605_15107.sieve_four_one_add_sieve_four_three`,
  `Papers.arxiv_2605_15107.sieve_four_expand_four_mul`.
* `Papers.arxiv_2605_15107.sieveFilter`, `Papers.arxiv_2605_15107.sieveFilter_two_zero`,
  `Papers.arxiv_2605_15107.sieveFilter_two_one`,
  `Papers.arxiv_2605_15107.sieveFilter_two_zero_add_one`,
  `Papers.arxiv_2605_15107.sieveFilter_four_one_add_three`,
  `Papers.arxiv_2605_15107.sieveFilter_four_mul_comp_pow_four`,
  `Papers.arxiv_2605_15107.sieveFilter_tsum`, `Papers.arxiv_2605_15107.sieveFilter_eq_tsum_modEq`,
  `Papers.arxiv_2605_15107.sieveFilter_eq_tsum_coeff_sieve`,
  `Papers.arxiv_2605_15107.hasSum_coeff_sieve`.
* `Papers.arxiv_2605_15107.heckeS`, `Papers.arxiv_2605_15107.heckeSa`,
  `Papers.arxiv_2605_15107.heckePa`, `Papers.arxiv_2605_15107.heckeSRes`,
  `Papers.arxiv_2605_15107.heckeSRes_zero_right`, `Papers.arxiv_2605_15107.heckeT`,
  `Papers.arxiv_2605_15107.heckeU`, `Papers.arxiv_2605_15107.heckeV`,
  `Papers.arxiv_2605_15107.cyclotomicCoeffC`, `Papers.arxiv_2605_15107.cyclotomicCoeffD`.
* `Papers.arxiv_2605_15107.heckeS_zero`, `Papers.arxiv_2605_15107.heckeSa_zero`,
  `Papers.arxiv_2605_15107.heckePa_zero`, `Papers.arxiv_2605_15107.heckeT_zero`,
  `Papers.arxiv_2605_15107.heckeU_zero`, `Papers.arxiv_2605_15107.heckeV_zero`.
* `Papers.arxiv_2605_15107.summable_norm_heckeSa`, `Papers.arxiv_2605_15107.summable_heckeSa`,
  `Papers.arxiv_2605_15107.summable_norm_heckeS`, `Papers.arxiv_2605_15107.summable_heckeS`,
  `Papers.arxiv_2605_15107.summable_norm_heckeT`, `Papers.arxiv_2605_15107.summable_heckeT`,
  `Papers.arxiv_2605_15107.summable_norm_heckeU`, `Papers.arxiv_2605_15107.summable_heckeU`,
  `Papers.arxiv_2605_15107.summable_norm_heckeV`, `Papers.arxiv_2605_15107.summable_heckeV`.
* `Papers.arxiv_2605_15107.heckeSa_one`, `Papers.arxiv_2605_15107.heckeSa_inv`,
  `Papers.arxiv_2605_15107.heckePa_inv`, `Papers.arxiv_2605_15107.heckeSa_neg`,
  `Papers.arxiv_2605_15107.heckePa_neg`, `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckePa_neg`,
  `Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa_neg`.
* `Papers.arxiv_2605_15107.IsConjugateBaileyPair`,
  `Papers.arxiv_2605_15107.isConjugateBaileyPair_iff_tsum_ge`,
  `Papers.arxiv_2605_15107.bailey_transform`.

## Source correspondence

* `Solution_Bnrj-Brng_conjectture.tex`:
  - Section 1 (sieve notation $|\mathcal{S}_{N, r}$): `Papers.arxiv_2605_15107.sieve`,
    `Papers.arxiv_2605_15107.sieveFilter`.
  - Section 1 (definition of $S(q)$ and Eq. (1)): `Papers.arxiv_2605_15107.heckeS`,
    `Papers.arxiv_2605_15107.heckeSa`, `Papers.arxiv_2605_15107.heckePa`,
    `Papers.arxiv_2605_15107.heckeSa_one`.
  - Section 2 (Eqs. (6)–(8)): `QCalculus.IsBaileyPair`,
    `Papers.arxiv_2605_15107.IsConjugateBaileyPair`, `Papers.arxiv_2605_15107.bailey_transform`.
* Additional definitions and parameter symmetries (beyond `Solution_Bnrj-Brng_conjectture.tex`):
  - Parameter symmetries: `Papers.arxiv_2605_15107.heckeSa_inv`,
    `Papers.arxiv_2605_15107.heckePa_inv`, `Papers.arxiv_2605_15107.heckeSa_neg`,
    `Papers.arxiv_2605_15107.heckePa_neg`,
    `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckePa_neg`,
    `Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa_neg`.
  - Residue-class specialization and cyclotomic companion series:
    `Papers.arxiv_2605_15107.heckeSRes`, `Papers.arxiv_2605_15107.heckeT`,
    `Papers.arxiv_2605_15107.heckeU`, `Papers.arxiv_2605_15107.heckeV`,
    `Papers.arxiv_2605_15107.cyclotomicCoeffC`, `Papers.arxiv_2605_15107.cyclotomicCoeffD`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15107

section PowerSeriesSieve

open PowerSeries

section SieveSemiring

variable {R : Type*} [Semiring R]

/-- Residue-class sieve operator on formal power series `R⟦X⟧`, retaining coefficients whose
degree `n` satisfies `(n : ℤ) ≡ r [ZMOD N]` and zeroing all other coefficients. -/
noncomputable def sieve (N : ℕ) (r : ℤ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if (n : ℤ) ≡ r [ZMOD N] then PowerSeries.coeff n f else 0

/-- Defining coefficient construction of `Papers.arxiv_2605_15107.sieve`. -/
theorem sieve_def (N : ℕ) (r : ℤ) (f : R⟦X⟧) :
    sieve N r f =
      PowerSeries.mk fun n ↦ if (n : ℤ) ≡ r [ZMOD N] then PowerSeries.coeff n f else 0 :=
  rfl

@[simp, grind =]
theorem coeff_sieve (N : ℕ) (r : ℤ) (n : ℕ) (f : R⟦X⟧) :
    coeff n (sieve N r f) = if (n : ℤ) ≡ r [ZMOD N] then coeff n f else 0 := by
  rw [sieve_def, coeff_mk]

@[simp, grind =]
theorem sieve_zero (N : ℕ) (r : ℤ) : sieve N r (0 : R⟦X⟧) = 0 := by ext n; simp

@[simp, grind =]
theorem sieve_add (N : ℕ) (r : ℤ) (f g : R⟦X⟧) :
    sieve N r (f + g) = sieve N r f + sieve N r g := by
  ext n; rw [map_add, coeff_sieve, coeff_sieve, coeff_sieve, map_add]; split_ifs <;> simp

@[simp, grind =]
theorem sieve_smul (N : ℕ) (r : ℤ) (c : R) (f : R⟦X⟧) :
    sieve N r (c • f) = c • sieve N r f := by
  ext n; rw [coeff_sieve, coeff_smul, coeff_smul, coeff_sieve]; split_ifs <;> simp

/-- Parity partition of a formal power series: the even part plus the odd part equals the whole
series. -/
theorem sieve_two_zero_add_sieve_two_one (f : R⟦X⟧) :
    sieve 2 0 f + sieve 2 1 f = f := by
  ext n; rw [map_add, coeff_sieve, coeff_sieve]
  have hm0 : ((n : ℤ) ≡ 0 [ZMOD (2 : ℕ)]) ↔ n % 2 = 0 := by
    simp only [Int.ModEq, Nat.cast_ofNat]; omega
  have hm1 : ((n : ℤ) ≡ 1 [ZMOD (2 : ℕ)]) ↔ n % 2 = 1 := by
    simp only [Int.ModEq, Nat.cast_ofNat]; omega
  simp only [hm0, hm1]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Splitting the odd part of a formal power series into residue classes $1$ and $3$ modulo $4$. -/
theorem sieve_four_one_add_sieve_four_three (f : R⟦X⟧) :
    sieve 4 1 f + sieve 4 3 f = sieve 2 1 f := by
  ext n; rw [map_add, coeff_sieve, coeff_sieve, coeff_sieve]
  have hm1 : ((n : ℤ) ≡ 1 [ZMOD (4 : ℕ)]) ↔ n % 4 = 1 := by
    simp only [Int.ModEq, Nat.cast_ofNat]; omega
  have hm3 : ((n : ℤ) ≡ 3 [ZMOD (4 : ℕ)]) ↔ n % 4 = 3 := by
    simp only [Int.ModEq, Nat.cast_ofNat]; omega
  have hm2 : ((n : ℤ) ≡ 1 [ZMOD (2 : ℕ)]) ↔ n % 2 = 1 := by
    simp only [Int.ModEq, Nat.cast_ofNat]; omega
  simp only [hm1, hm3, hm2]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [h, show n % 2 = (n % 4) % 2 by omega]

end SieveSemiring

section SieveRing

variable {R : Type*} [Ring R]

@[simp, grind =]
theorem sieve_neg (N : ℕ) (r : ℤ) (f : R⟦X⟧) : sieve N r (-f) = -sieve N r f := by
  ext n; rw [map_neg, coeff_sieve, coeff_sieve, map_neg]; split_ifs <;> simp

@[simp, grind =]
theorem sieve_sub (N : ℕ) (r : ℤ) (f g : R⟦X⟧) :
    sieve N r (f - g) = sieve N r f - sieve N r g := by
  ext n; rw [map_sub, coeff_sieve, coeff_sieve, coeff_sieve, map_sub]; split_ifs <;> simp

end SieveRing

section SieveCommRing

variable {R : Type*} [CommRing R]

/-- Representation of `Papers.arxiv_2605_15107.sieve N r f` in terms of `PowerSeries.expand` and
`PowerSeries.dissect` for `N ≠ 0` and `r < N`. -/
theorem sieve_eq_expand_dissect {N r : ℕ} (hN : N ≠ 0) (hr : r < N) (f : R⟦X⟧) :
    sieve N r f = X ^ r * expand N hN (dissect N r f) := by
  ext n; rw [coeff_sieve, coeff_X_pow_mul']
  split_ifs with hmod hle hle
  · have hmod' : n % N = r := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using Int.natCast_modEq_iff.mp hmod
    have hdvd : N ∣ n - r := by
      have hdiv := Nat.div_add_mod n N; rw [hmod'] at hdiv; exact ⟨n / N, by omega⟩
    rw [coeff_expand, ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim, coeff_dissect,
      Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]
  · exfalso
    have hmod' : n % N = r := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using Int.natCast_modEq_iff.mp hmod
    exact hle (hmod' ▸ Nat.mod_le n N)
  · rw [coeff_expand]
    split_ifs with hdvd
    · exfalso; apply hmod; rcases hdvd with ⟨k, hk⟩
      exact Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by zify [hle] at hk; linarith⟩
    · rfl
  · rfl

/-- Left multiplication by `expand 4 _ g` commutes with `sieve 4 r`. -/
theorem sieve_four_expand_four_mul (r : ℤ) (g f : R⟦X⟧) :
    sieve 4 r (expand 4 (NeZero.ne 4) g * f) = expand 4 (NeZero.ne 4) g * sieve 4 r f := by
  ext n; rw [coeff_sieve, coeff_mul, coeff_mul]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [coeff_sieve]
    split_ifs with hp2
    · rfl
    · rw [coeff_expand]
      split_ifs with hdvd
      · exfalso; have hsum := Finset.mem_antidiagonal.mp hp; rcases hdvd with ⟨k, hk⟩
        have hp2n : (p.2 : ℤ) ≡ (n : ℤ) [ZMOD (4 : ℕ)] :=
          Int.modEq_iff_dvd.mpr ⟨(k : ℤ), by omega⟩
        exact hp2 (hp2n.trans hn)
      · simp
  · symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [coeff_expand, coeff_sieve]
    split_ifs with hdvd hp2
    · exfalso; have hsum := Finset.mem_antidiagonal.mp hp; rcases hdvd with ⟨k, hk⟩
      have hnp2 : (n : ℤ) ≡ (p.2 : ℤ) [ZMOD (4 : ℕ)] :=
        Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by omega⟩
      exact hn (hnp2.trans hp2)
    · simp
    · simp
    · simp

end SieveCommRing

end PowerSeriesSieve

section SieveFilter

private lemma norm_exp_two_pi_mul_I_div (k N : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)‖ = 1 := by
  have heq : (2 * Real.pi * Complex.I * (k : ℂ) / N : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Analytic root-of-unity sieve filter extracting the `n ≡ r (mod N)` part of a function
`F : ℂ → ℂ` via the discrete Fourier average over `N`-th roots of unity (returning `0` when
`N = 0`). -/
noncomputable def sieveFilter (N : ℕ) (r : ℤ) (F : ℂ → ℂ) (q : ℂ) : ℂ :=
  if N = 0 then 0
  else (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
      F (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q)

/-- Defining discrete Fourier average formula for `Papers.arxiv_2605_15107.sieveFilter`. -/
theorem sieveFilter_def (N : ℕ) (r : ℤ) (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter N r F q =
      if N = 0 then 0
      else (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
          F (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) := rfl

@[simp, grind =]
theorem sieveFilter_zero_left (r : ℤ) (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter 0 r F q = 0 := by
  simp [sieveFilter_def]

/-- Additivity of `Papers.arxiv_2605_15107.sieveFilter` in the function argument. -/
theorem sieveFilter_add (N : ℕ) (r : ℤ) (F G : ℂ → ℂ) (q : ℂ) :
    sieveFilter N r (fun w ↦ F w + G w) q = sieveFilter N r F q + sieveFilter N r G q := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [sieveFilter_def, hN, ↓reduceIte, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `Papers.arxiv_2605_15107.sieveFilter` in the function argument. -/
theorem sieveFilter_sub (N : ℕ) (r : ℤ) (F G : ℂ → ℂ) (q : ℂ) :
    sieveFilter N r (fun w ↦ F w - G w) q = sieveFilter N r F q - sieveFilter N r G q := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [sieveFilter_def, hN, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]

/-- Negation compatibility of `Papers.arxiv_2605_15107.sieveFilter` in the function argument. -/
theorem sieveFilter_neg (N : ℕ) (r : ℤ) (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter N r (fun w ↦ -F w) q = -sieveFilter N r F q := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [sieveFilter_def, hN, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]

/-- Scalar-multiplication compatibility of `Papers.arxiv_2605_15107.sieveFilter`. -/
theorem sieveFilter_const_mul (N : ℕ) (r : ℤ) (c : ℂ) (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter N r (fun w ↦ c * F w) q = c * sieveFilter N r F q := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [sieveFilter_def, hN, ↓reduceIte]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Congruence for `Papers.arxiv_2605_15107.sieveFilter` when `F` and `G` agree on the circle of
radius `‖q‖`. -/
theorem sieveFilter_congr {N : ℕ} {r : ℤ} {F G : ℂ → ℂ} {q : ℂ}
    (h : ∀ w, ‖w‖ = ‖q‖ → F w = G w) :
    sieveFilter N r F q = sieveFilter N r G q := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [sieveFilter_def, hN, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h _ (by rw [norm_mul, norm_exp_two_pi_mul_I_div, one_mul])]

/-- Even-part evaluation of `Papers.arxiv_2605_15107.sieveFilter 2 0`. -/
theorem sieveFilter_two_zero (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter 2 0 F q = (F q + F (-q)) / 2 := by
  rw [sieveFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1b : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / ↑(2 : ℕ)) = -1 := by
    rw [show (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / ↑(2 : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  simp only [Nat.cast_zero, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero,
    one_mul, h1b, neg_one_mul]
  ring

/-- Odd-part evaluation of `Papers.arxiv_2605_15107.sieveFilter 2 1`. -/
theorem sieveFilter_two_one (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter 2 1 F q = (F q - F (-q)) / 2 := by
  rw [sieveFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1a : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) * ↑(1 : ℤ) / ↑(2 : ℕ)) = -1 := by
    rw [show (-2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) * ↑(1 : ℤ) / ↑(2 : ℕ) : ℂ) =
      -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg_pi_mul_I]
  have h1b : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / ↑(2 : ℕ)) = -1 := by
    rw [show (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / ↑(2 : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul, h1a, h1b,
    neg_one_mul]
  ring

/-- Parity decomposition of `F q` via `sieveFilter 2 0` and `sieveFilter 2 1`. -/
theorem sieveFilter_two_zero_add_one (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter 2 0 F q + sieveFilter 2 1 F q = F q := by
  rw [sieveFilter_two_zero, sieveFilter_two_one]; ring

/-- Modulo-$4$ odd residue decomposition for `Papers.arxiv_2605_15107.sieveFilter`. -/
theorem sieveFilter_four_one_add_three (F : ℂ → ℂ) (q : ℂ) :
    sieveFilter 4 1 F q + sieveFilter 4 3 F q = sieveFilter 2 1 F q := by
  rw [sieveFilter_def, sieveFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), ← mul_add, ← Finset.sum_add_distrib]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc1 : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) * ↑(1 : ℤ) / ↑(4 : ℕ)) +
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) * ↑(3 : ℤ) / ↑(4 : ℕ)) = 0 := by
    rw [show (-2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) * ↑(3 : ℤ) / ↑(4 : ℕ) : ℂ) =
      (-2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) * ↑(1 : ℤ) / ↑(4 : ℕ)) + -(Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_neg_pi_mul_I]; ring
  have h2a : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(2 : ℕ) * ↑(1 : ℤ) / ↑(4 : ℕ)) = -1 := by
    rw [show (-2 * ↑Real.pi * Complex.I * ↑(2 : ℕ) * ↑(1 : ℤ) / ↑(4 : ℕ) : ℂ) =
      -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg_pi_mul_I]
  have h2b : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(2 : ℕ) * ↑(3 : ℤ) / ↑(4 : ℕ)) = -1 := by
    rw [show (-2 * ↑Real.pi * Complex.I * ↑(2 : ℕ) * ↑(3 : ℤ) / ↑(4 : ℕ) : ℂ) =
      (-1 : ℤ) * (2 * ↑Real.pi * Complex.I) + -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg_pi_mul_I, one_mul]
  have h2z : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(2 : ℕ) / ↑(4 : ℕ)) = -1 := by
    rw [show (2 * ↑Real.pi * Complex.I * ↑(2 : ℕ) / ↑(4 : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hc3 : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) * ↑(1 : ℤ) / ↑(4 : ℕ)) +
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) * ↑(3 : ℤ) / ↑(4 : ℕ)) = 0 := by
    rw [show (-2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) * ↑(3 : ℤ) / ↑(4 : ℕ) : ℂ) =
      (-2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) * ↑(1 : ℤ) / ↑(4 : ℕ)) +
        ((-1 : ℤ) * (2 * ↑Real.pi * Complex.I) + -(Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_neg_pi_mul_I]; ring
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul, h2a, h2b,
    h2z, neg_one_mul]
  have ht3 : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) * ↑(1 : ℤ) / ↑(4 : ℕ)) *
        F (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) / ↑(4 : ℕ)) * q) +
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) * ↑(3 : ℤ) / ↑(4 : ℕ)) *
        F (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(3 : ℕ) / ↑(4 : ℕ)) * q) = 0 := by
    rw [← add_mul, hc3, zero_mul]
  rw [← add_mul, hc1, zero_mul, ht3, sieveFilter_two_one]
  ring

/-- A function of `w ^ 4` factors out of `Papers.arxiv_2605_15107.sieveFilter 4 r`. -/
theorem sieveFilter_four_mul_comp_pow_four (r : ℤ) (g F : ℂ → ℂ) (q : ℂ) :
    sieveFilter 4 r (fun w ↦ g (w ^ 4) * F w) q = g (q ^ 4) * sieveFilter 4 r F q := by
  rw [sieveFilter_def, sieveFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzeta : (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (4 : ℕ))) ^ 4 = 1 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / ((4 : ℕ) : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  rw [mul_pow, hzeta, one_mul]
  ring

/-- Interchange of `Papers.arxiv_2605_15107.sieveFilter` with a `tsum` under coordinatewise
summability at the roots of unity. -/
theorem sieveFilter_tsum {ι : Type*} (N : ℕ) (r : ℤ) (f : ι → ℂ → ℂ) (q : ℂ)
    (hf : ∀ k ∈ Finset.range N,
      Summable fun i ↦ f i (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q)) :
    sieveFilter N r (fun w ↦ ∑' i, f i w) q = ∑' i, sieveFilter N r (f i) q := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [sieveFilter_def, hN, ↓reduceIte]
    have hf' : ∀ k ∈ Finset.range N,
        Summable fun i ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
          f i (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) :=
      fun k hk ↦ (hf k hk).mul_left _
    have hswap : (∑ k ∈ Finset.range N,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
          ∑' i, f i (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q)) =
        ∑' i, ∑ k ∈ Finset.range N,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
            f i (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) := by
      have h1 : ∀ k ∈ Finset.range N,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
            ∑' i, f i (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) =
          ∑' i, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
            f i (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) :=
        fun _ _ ↦ tsum_mul_left.symm
      rw [Finset.sum_congr rfl h1, (Summable.tsum_finsetSum hf').symm]
    rw [hswap, tsum_mul_left]

private lemma sum_root_of_unity_modEq {N : ℕ} (hN : N ≠ 0) (n : ℕ) (r : ℤ) :
    (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ n =
      if (n : ℤ) ≡ r [ZMOD N] then 1 else 0 := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - r : ℂ) / N)
  have hterm : ∀ k : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ n = w ^ k := fun k ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  split_ifs with hmod
  · obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    have hw : w = 1 := by
      have hexp : 2 * Real.pi * Complex.I * ((n : ℤ) - r : ℂ) / N =
          (-t : ℤ) * (2 * Real.pi * Complex.I) := by
        have hcast : ((n : ℤ) - r : ℂ) = (N : ℂ) * (-t : ℤ) := by
          exact_mod_cast (show (n : ℤ) - r = N * (-t) by linarith)
        rw [hcast]; field_simp [hNC]
      rw [show w = Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - r : ℂ) / N) from rfl, hexp]
      exact Complex.exp_int_mul_two_pi_mul_I (-t)
    simp [hw, hNC]
  · have hwN : w ^ N = 1 := by
      rw [show w = Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - r : ℂ) / N) from rfl,
        ← Complex.exp_nat_mul]
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * ((n : ℤ) - r : ℂ) / N) =
          ((n : ℤ) - r : ℤ) * (2 * Real.pi * Complex.I) := by field_simp [hNC]; push_cast; ring
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - r)
    have hw1 : w ≠ 1 := fun hw1 ↦ by
      rw [show w = Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - r : ℂ) / N) from rfl,
        Complex.exp_eq_one_iff] at hw1
      obtain ⟨m, hm⟩ := hw1
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq1 : ((n : ℤ) - r : ℂ) / N = (m : ℂ) := mul_left_cancel₀ h2pi <| by
        calc (2 : ℂ) * Real.pi * Complex.I * (((n : ℤ) - r : ℂ) / N)
            = 2 * Real.pi * Complex.I * ((n : ℤ) - r : ℂ) / N := by ring
          _ = m * (2 * Real.pi * Complex.I) := hm
          _ = 2 * Real.pi * Complex.I * m := by ring
      have heq2 : ((n : ℤ) - r : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
        calc ((n : ℤ) - r : ℂ) = (((n : ℤ) - r : ℂ) / N) * N := (div_mul_cancel₀ _ hNC).symm
          _ = (m : ℂ) * N := by rw [heq1]
          _ = ((m * (N : ℤ) : ℤ) : ℂ) := by push_cast; ring
      have hint : (n : ℤ) - r = m * (N : ℤ) := by exact_mod_cast heq2
      exact hmod (Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩)
    rw [geom_sum_eq hw1, hwN, sub_self, zero_div, mul_zero]

/-- If `F` has an absolutely convergent power series `∑' n, A n * w ^ n` on the circle `‖w‖ = ‖q‖`,
then `sieveFilter N r F q` extracts the `n ≡ r [ZMOD N]` subseries. -/
theorem sieveFilter_eq_tsum_modEq {N : ℕ} (hN : N ≠ 0) (r : ℤ) (A : ℕ → ℂ) (F : ℂ → ℂ)
    {q : ℂ} (hsum : Summable fun n ↦ ‖A n * q ^ n‖)
    (hF : ∀ k ∈ Finset.range N,
      HasSum (fun n ↦ A n * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) ^ n)
        (F (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q))) :
    sieveFilter N r F q = ∑' n : ℕ, if (n : ℤ) ≡ r [ZMOD N] then A n * q ^ n else 0 := by
  have hsum_k : ∀ k ∈ Finset.range N,
      Summable fun n ↦ A n * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) ^ n :=
    fun _ _ ↦ (hsum.congr fun n ↦ by
      rw [norm_mul, norm_pow, norm_mul, norm_pow, norm_mul, norm_exp_two_pi_mul_I_div,
        one_mul]).of_norm
  have hcongr : sieveFilter N r F q =
      sieveFilter N r (fun w ↦ ∑' n : ℕ, A n * w ^ n) q := by
    simp only [sieveFilter_def, hN, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(hF k hk).tsum_eq]
  rw [hcongr, sieveFilter_tsum N r (fun n w ↦ A n * w ^ n) q hsum_k]
  refine tsum_congr fun n ↦ ?_
  rw [sieveFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN]
  calc (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
          (A n * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) ^ n)
      = (N : ℂ)⁻¹ * ((A n * q ^ n) * ∑ k ∈ Finset.range N,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ n) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow]; ring
    _ = (A n * q ^ n) * ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * r / N) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ n) := by ring
    _ = (A n * q ^ n) * (if (n : ℤ) ≡ r [ZMOD N] then 1 else 0) := by
          rw [sum_root_of_unity_modEq hN n r]
    _ = if (n : ℤ) ≡ r [ZMOD N] then A n * q ^ n else 0 := by
          split_ifs <;> simp

/-- Bridge between formal `Papers.arxiv_2605_15107.sieve` and analytic
`Papers.arxiv_2605_15107.sieveFilter`: if `f : ℂ⟦X⟧` expands as `∑' n, f.coeff n * w ^ n`
(absolutely at `‖q‖`) with value `F w` on the roots of unity `ζ_N^k * q`, then
`sieveFilter N r F q` equals `∑' n, PowerSeries.coeff n (sieve N r f) * q ^ n`. -/
theorem sieveFilter_eq_tsum_coeff_sieve {N : ℕ} (hN : N ≠ 0) (r : ℤ) (f : PowerSeries ℂ)
    (F : ℂ → ℂ) {q : ℂ} (hsum : Summable fun n ↦ ‖PowerSeries.coeff n f * q ^ n‖)
    (hF : ∀ k ∈ Finset.range N,
      HasSum (fun n ↦ PowerSeries.coeff n f *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) ^ n)
        (F (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q))) :
    sieveFilter N r F q = ∑' n : ℕ, PowerSeries.coeff n (sieve N r f) * q ^ n := by
  rw [sieveFilter_eq_tsum_modEq hN r (fun n ↦ PowerSeries.coeff n f) F hsum hF]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_sieve]
  split_ifs <;> simp

/-- `HasSum` version of `Papers.arxiv_2605_15107.sieveFilter_eq_tsum_coeff_sieve`: the formal
sieved power series `Papers.arxiv_2605_15107.sieve N r f` evaluated termwise at `q` sums to
`Papers.arxiv_2605_15107.sieveFilter N r F q`. -/
theorem hasSum_coeff_sieve {N : ℕ} (hN : N ≠ 0) (r : ℤ) (f : PowerSeries ℂ) (F : ℂ → ℂ)
    {q : ℂ} (hsum : Summable fun n ↦ ‖PowerSeries.coeff n f * q ^ n‖)
    (hF : ∀ k ∈ Finset.range N,
      HasSum (fun n ↦ PowerSeries.coeff n f *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q) ^ n)
        (F (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) * q))) :
    HasSum (fun n ↦ PowerSeries.coeff n (sieve N r f) * q ^ n)
      (sieveFilter N r F q) := by
  have hs : Summable fun n ↦ PowerSeries.coeff n (sieve N r f) * q ^ n := by
    refine Summable.of_norm_bounded hsum fun n ↦ ?_
    rw [coeff_sieve]
    split_ifs
    · exact le_rfl
    · rw [zero_mul, norm_zero]
      exact norm_nonneg _
  rw [sieveFilter_eq_tsum_coeff_sieve hN r f F hsum hF]
  exact hs.hasSum

end SieveFilter

section SeriesDefs

/-- Andrews--El Bachraoui's two-color partition series
$S(q) = \sum_{m \ge 0} \frac{(q; q^2)_m^2 q^{2m}}{(-q^2; q^2)_m}$. -/
noncomputable def heckeS (q : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammer q (q ^ 2) m ^ 2 * q ^ (2 * m) /
    TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m

/-- Defining series formula for `Papers.arxiv_2605_15107.heckeS`. -/
theorem heckeS_def (q : ℂ) :
    heckeS q = ∑' m : ℕ, TauCeti.qPochhammer q (q ^ 2) m ^ 2 * q ^ (2 * m) /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m := rfl

/-- Two-variable refinement
$S_a(q) = \sum_{m \ge 0} \frac{(a q; q^2)_m (q / a; q^2)_m q^{2m}}{(-q^2; q^2)_m}$. -/
noncomputable def heckeSa (a q : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammer (a * q) (q ^ 2) m * TauCeti.qPochhammer (q / a) (q ^ 2) m *
    q ^ (2 * m) / TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m

/-- Defining series formula for `Papers.arxiv_2605_15107.heckeSa`. -/
theorem heckeSa_def (a q : ℂ) :
    heckeSa a q = ∑' m : ℕ,
      TauCeti.qPochhammer (a * q) (q ^ 2) m * TauCeti.qPochhammer (q / a) (q ^ 2) m *
        q ^ (2 * m) / TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m := rfl

/-- Normalized two-variable Hecke series $P_a(q) = (q^4; q^4)_\infty S_a(q)$. -/
noncomputable def heckePa (a q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * heckeSa a q

/-- Defining product formula for `Papers.arxiv_2605_15107.heckePa`. -/
theorem heckePa_def (a q : ℂ) :
    heckePa a q = TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * heckeSa a q := rfl

/-- Residue-class sieve specialization $S_{r, N}(q) = S(q) \mid \mathcal{S}_{N, r}$. -/
noncomputable def heckeSRes (r : ℤ) (N : ℕ) (q : ℂ) : ℂ :=
  sieveFilter N r heckeS q

/-- Defining formula for `Papers.arxiv_2605_15107.heckeSRes`. -/
theorem heckeSRes_def (r : ℤ) (N : ℕ) (q : ℂ) :
    heckeSRes r N q = sieveFilter N r heckeS q := rfl

@[simp, grind =]
theorem heckeSRes_zero_right (r : ℤ) (q : ℂ) : heckeSRes r 0 q = 0 := by
  simp [heckeSRes_def]

/-- The $a = i$ companion series
$T(q) = \sum_{m \ge 0} \frac{(-q^2; q^4)_m q^{2m}}{(-q^2; q^2)_m}$. -/
noncomputable def heckeT (q : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammer (-(q ^ 2)) (q ^ 4) m * q ^ (2 * m) /
    TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m

/-- Defining series formula for `Papers.arxiv_2605_15107.heckeT`. -/
theorem heckeT_def (q : ℂ) :
    heckeT q = ∑' m : ℕ, TauCeti.qPochhammer (-(q ^ 2)) (q ^ 4) m * q ^ (2 * m) /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m := rfl

/-- The primitive sixth-root companion series
$U(q) = \sum_{m \ge 0} \frac{(-q^3; q^6)_m q^{2m}}{(-q; q^2)_m (-q^2; q^2)_m}$. -/
noncomputable def heckeU (q : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammer (-(q ^ 3)) (q ^ 6) m * q ^ (2 * m) /
    (TauCeti.qPochhammer (-q) (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)

/-- Defining series formula for `Papers.arxiv_2605_15107.heckeU`. -/
theorem heckeU_def (q : ℂ) :
    heckeU q = ∑' m : ℕ, TauCeti.qPochhammer (-(q ^ 3)) (q ^ 6) m * q ^ (2 * m) /
      (TauCeti.qPochhammer (-q) (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m) := rfl

/-- The primitive cube-root companion series
$V(q) = \sum_{m \ge 0} \frac{(q^3; q^6)_m q^{2m}}{(q; q^2)_m (-q^2; q^2)_m}$. -/
noncomputable def heckeV (q : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammer (q ^ 3) (q ^ 6) m * q ^ (2 * m) /
    (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)

/-- Defining series formula for `Papers.arxiv_2605_15107.heckeV`. -/
theorem heckeV_def (q : ℂ) :
    heckeV q = ∑' m : ℕ, TauCeti.qPochhammer (q ^ 3) (q ^ 6) m * q ^ (2 * m) /
      (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m) := rfl

/-- Cyclotomic companion coefficient $C_r = 2 \cos(\pi r / 3)$ for $r \in \mathbb{Z}$. -/
noncomputable def cyclotomicCoeffC (r : ℤ) : ℂ :=
  2 * Real.cos (Real.pi * r / 3)

/-- Defining trigonometric formula for `Papers.arxiv_2605_15107.cyclotomicCoeffC`. -/
theorem cyclotomicCoeffC_def (r : ℤ) :
    cyclotomicCoeffC r = 2 * Real.cos (Real.pi * r / 3) := rfl

/-- Exponential sum formula $C_r = \rho^r + \rho^{-r}$ with $\rho = e^{\pi i / 3}$. -/
theorem cyclotomicCoeffC_eq_exp_add (r : ℤ) :
    cyclotomicCoeffC r =
      Complex.exp (Real.pi * Complex.I / 3) ^ r +
        Complex.exp (Real.pi * Complex.I / 3) ^ (-r) := by
  rw [cyclotomicCoeffC_def, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have hcos : ((Real.cos (Real.pi * (r : ℝ) / 3) : ℝ) : ℂ) =
      (Complex.exp ((r : ℂ) * (Real.pi * Complex.I / 3)) +
        Complex.exp ((-r : ℤ) * (Real.pi * Complex.I / 3))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1
    push_cast
    rw [show (Real.pi * (r : ℂ) / 3 * Complex.I) = (r : ℂ) * (Real.pi * Complex.I / 3) by ring,
      show (-(Real.pi * (r : ℂ) / 3) * Complex.I) = -(r : ℂ) * (Real.pi * Complex.I / 3) by ring]
  rw [hcos]
  ring

/-- Periodicity $C_{r + 6} = C_r$ of `Papers.arxiv_2605_15107.cyclotomicCoeffC`. -/
theorem cyclotomicCoeffC_add_six (r : ℤ) :
    cyclotomicCoeffC (r + 6) = cyclotomicCoeffC r := by
  rw [cyclotomicCoeffC_def, cyclotomicCoeffC_def]
  have harg : Real.pi * ((r + 6 : ℤ) : ℝ) / 3 = Real.pi * (r : ℝ) / 3 + 2 * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_add_two_pi]

@[simp, grind =]
theorem cyclotomicCoeffC_neg (r : ℤ) : cyclotomicCoeffC (-r) = cyclotomicCoeffC r := by
  rw [cyclotomicCoeffC_def, cyclotomicCoeffC_def]
  have harg : Real.pi * ((-r : ℤ) : ℝ) / 3 = -(Real.pi * (r : ℝ) / 3) := by push_cast; ring
  rw [harg, Real.cos_neg]

@[simp, grind =]
theorem cyclotomicCoeffC_zero : cyclotomicCoeffC 0 = 2 := by simp [cyclotomicCoeffC_def]

@[simp, grind =]
theorem cyclotomicCoeffC_one : cyclotomicCoeffC 1 = 1 := by
  rw [cyclotomicCoeffC_def]; simp only [Int.cast_one, mul_one, Real.cos_pi_div_three]; norm_num

@[simp, grind =]
theorem cyclotomicCoeffC_two : cyclotomicCoeffC 2 = -1 := by
  rw [cyclotomicCoeffC_def]
  rw [show Real.pi * ((2 : ℤ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

@[simp, grind =]
theorem cyclotomicCoeffC_three : cyclotomicCoeffC 3 = -2 := by
  rw [cyclotomicCoeffC_def]
  rw [show Real.pi * ((3 : ℤ) : ℝ) / 3 = Real.pi by push_cast; ring, Real.cos_pi]; norm_num

@[simp, grind =]
theorem cyclotomicCoeffC_four : cyclotomicCoeffC 4 = -1 := by
  rw [cyclotomicCoeffC_def]
  rw [show Real.pi * ((4 : ℤ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
    Real.cos_add_pi, Real.cos_pi_div_three]; norm_num

@[simp, grind =]
theorem cyclotomicCoeffC_five : cyclotomicCoeffC 5 = 1 := by
  rw [cyclotomicCoeffC_def]
  rw [show Real.pi * ((5 : ℤ) : ℝ) / 3 = 2 * Real.pi - Real.pi / 3 by push_cast; ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_three]; norm_num

/-- Cyclotomic companion coefficient $D_r = 2 \cos(\pi r / 3)$ for $r \in \mathbb{Z}$. -/
noncomputable def cyclotomicCoeffD (r : ℤ) : ℂ :=
  2 * Real.cos (Real.pi * r / 3)

/-- Defining trigonometric formula for `Papers.arxiv_2605_15107.cyclotomicCoeffD`. -/
theorem cyclotomicCoeffD_def (r : ℤ) :
    cyclotomicCoeffD r = 2 * Real.cos (Real.pi * r / 3) := rfl

/-- Identification `cyclotomicCoeffD r = cyclotomicCoeffC r`. -/
theorem cyclotomicCoeffD_eq_cyclotomicCoeffC (r : ℤ) :
    cyclotomicCoeffD r = cyclotomicCoeffC r := rfl

/-- Periodicity $D_{r + 6} = D_r$ of `Papers.arxiv_2605_15107.cyclotomicCoeffD`. -/
theorem cyclotomicCoeffD_add_six (r : ℤ) :
    cyclotomicCoeffD (r + 6) = cyclotomicCoeffD r := cyclotomicCoeffC_add_six r

@[simp, grind =] theorem cyclotomicCoeffD_neg (r : ℤ) :
    cyclotomicCoeffD (-r) = cyclotomicCoeffD r := cyclotomicCoeffC_neg r
@[simp, grind =] theorem cyclotomicCoeffD_zero : cyclotomicCoeffD 0 = 2 := cyclotomicCoeffC_zero
@[simp, grind =] theorem cyclotomicCoeffD_one : cyclotomicCoeffD 1 = 1 := cyclotomicCoeffC_one
@[simp, grind =] theorem cyclotomicCoeffD_two : cyclotomicCoeffD 2 = -1 := cyclotomicCoeffC_two
@[simp, grind =] theorem cyclotomicCoeffD_three : cyclotomicCoeffD 3 = -2 := cyclotomicCoeffC_three
@[simp, grind =] theorem cyclotomicCoeffD_four : cyclotomicCoeffD 4 = -1 := cyclotomicCoeffC_four
@[simp, grind =] theorem cyclotomicCoeffD_five : cyclotomicCoeffD 5 = 1 := cyclotomicCoeffC_five

end SeriesDefs

section ZeroEvaluations

private lemma tsum_mul_zero_pow_two_mul_eq_one (f : ℕ → ℂ) (hf0 : f 0 = 1) :
    (∑' m : ℕ, f m * (0 : ℂ) ^ (2 * m)) = 1 := by
  rw [tsum_eq_single (0 : ℕ)]
  · simp [hf0]
  · intro m hm; rw [zero_pow (by omega), mul_zero]

/-- Value of `Papers.arxiv_2605_15107.heckeS` at `q = 0`. -/
@[simp, grind =]
theorem heckeS_zero : heckeS 0 = 1 := by
  rw [heckeS_def, tsum_congr fun m ↦ show
    TauCeti.qPochhammer (0 : ℂ) (0 ^ 2) m ^ 2 * 0 ^ (2 * m) /
      TauCeti.qPochhammer (-(0 ^ 2)) (0 ^ 2) m =
    (TauCeti.qPochhammer (0 : ℂ) 0 m ^ 2 / TauCeti.qPochhammer 0 0 m) * 0 ^ (2 * m) by simp]
  exact tsum_mul_zero_pow_two_mul_eq_one _ (by simp)

/-- Value of `Papers.arxiv_2605_15107.heckeSa` at `q = 0`. -/
@[simp, grind =]
theorem heckeSa_zero (a : ℂ) : heckeSa a 0 = 1 := by
  rw [heckeSa_def, tsum_congr fun m ↦ show
    TauCeti.qPochhammer (a * 0) (0 ^ 2) m * TauCeti.qPochhammer (0 / a) (0 ^ 2) m * 0 ^ (2 * m) /
      TauCeti.qPochhammer (-(0 ^ 2)) (0 ^ 2) m =
    (TauCeti.qPochhammer (0 : ℂ) 0 m * TauCeti.qPochhammer 0 0 m / TauCeti.qPochhammer 0 0 m) *
      0 ^ (2 * m) by simp]
  exact tsum_mul_zero_pow_two_mul_eq_one _ (by simp)

/-- Value of `Papers.arxiv_2605_15107.heckePa` at `q = 0`. -/
@[simp, grind =]
theorem heckePa_zero (a : ℂ) : heckePa a 0 = 1 := by rw [heckePa_def, heckeSa_zero]; simp

/-- Value of `Papers.arxiv_2605_15107.heckeT` at `q = 0`. -/
@[simp, grind =]
theorem heckeT_zero : heckeT 0 = 1 := by
  rw [heckeT_def, tsum_congr fun m ↦ show
    TauCeti.qPochhammer (-(0 ^ 2 : ℂ)) (0 ^ 4) m * 0 ^ (2 * m) /
      TauCeti.qPochhammer (-(0 ^ 2)) (0 ^ 2) m =
    (TauCeti.qPochhammer (0 : ℂ) 0 m / TauCeti.qPochhammer 0 0 m) * 0 ^ (2 * m) by simp]
  exact tsum_mul_zero_pow_two_mul_eq_one _ (by simp)

/-- Value of `Papers.arxiv_2605_15107.heckeU` at `q = 0`. -/
@[simp, grind =]
theorem heckeU_zero : heckeU 0 = 1 := by
  rw [heckeU_def, tsum_congr fun m ↦ show
    TauCeti.qPochhammer (-(0 ^ 3 : ℂ)) (0 ^ 6) m * 0 ^ (2 * m) /
      (TauCeti.qPochhammer (-0) (0 ^ 2) m * TauCeti.qPochhammer (-(0 ^ 2)) (0 ^ 2) m) =
    (TauCeti.qPochhammer (0 : ℂ) 0 m /
      (TauCeti.qPochhammer 0 0 m * TauCeti.qPochhammer 0 0 m)) * 0 ^ (2 * m) by simp]
  exact tsum_mul_zero_pow_two_mul_eq_one _ (by simp)

/-- Value of `Papers.arxiv_2605_15107.heckeV` at `q = 0`. -/
@[simp, grind =]
theorem heckeV_zero : heckeV 0 = 1 := by
  rw [heckeV_def, tsum_congr fun m ↦ show
    TauCeti.qPochhammer (0 ^ 3 : ℂ) (0 ^ 6) m * 0 ^ (2 * m) /
      (TauCeti.qPochhammer 0 (0 ^ 2) m * TauCeti.qPochhammer (-(0 ^ 2)) (0 ^ 2) m) =
    (TauCeti.qPochhammer (0 : ℂ) 0 m /
      (TauCeti.qPochhammer 0 0 m * TauCeti.qPochhammer 0 0 m)) * 0 ^ (2 * m) by simp]
  exact tsum_mul_zero_pow_two_mul_eq_one _ (by simp)

end ZeroEvaluations

section Summability

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private noncomputable def invPochConst (a b : ℂ) : ℝ :=
  (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖b‖)) / ‖TauCeti.qPochhammerInf a b‖

private lemma invPoch_bound (a : ℂ) {b : ℂ} (hb : ‖b‖ < 1) (ha : ‖a‖ < 1) (m : ℕ) :
    ‖(TauCeti.qPochhammer a b m)⁻¹‖ ≤ invPochConst a b :=
  QCalculus.norm_inv_qPochhammer_le hb (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hb ha) m

private lemma summable_norm_mul_pow_two_mul {q : ℂ} (hq : ‖q‖ < 1) (f : ℕ → ℂ) (C : ℝ)
    (hf : ∀ m, ‖f m‖ ≤ C) :
    Summable fun m : ℕ ↦ ‖f m * q ^ (2 * m)‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left C)
  rw [norm_mul, pow_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hf m) (pow_nonneg (norm_nonneg (q ^ 2)) m)

/-- Absolute summability of the series `Papers.arxiv_2605_15107.heckeSa` for `‖q‖ < 1`. -/
theorem summable_norm_heckeSa (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖TauCeti.qPochhammer (a * q) (q ^ 2) m * TauCeti.qPochhammer (q / a) (q ^ 2) m *
        q ^ (2 * m) / TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have hns : ‖-(q ^ 2)‖ < 1 := by simpa only [norm_neg] using hq2
  have h := summable_norm_mul_pow_two_mul hq
    (fun m ↦ TauCeti.qPochhammer (a * q) (q ^ 2) m * TauCeti.qPochhammer (q / a) (q ^ 2) m /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)
    (Real.exp (‖a * q‖ / (1 - ‖q ^ 2‖)) * Real.exp (‖q / a‖ / (1 - ‖q ^ 2‖)) *
      invPochConst (-(q ^ 2)) (q ^ 2)) fun m ↦ by
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    have hb1 := QCalculus.norm_qPochhammer_le_exp (a * q) hq2 m
    have hb2 := QCalculus.norm_qPochhammer_le_exp (q / a) hq2 m
    have hb3 := invPoch_bound (-(q ^ 2)) hq2 hns m
    gcongr
  exact h.congr fun m ↦ by congr 1; ring

/-- Summability of the series `Papers.arxiv_2605_15107.heckeSa` for `‖q‖ < 1`. -/
theorem summable_heckeSa (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      TauCeti.qPochhammer (a * q) (q ^ 2) m * TauCeti.qPochhammer (q / a) (q ^ 2) m *
        q ^ (2 * m) / TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m :=
  (summable_norm_heckeSa a hq).of_norm

/-- Absolute summability of the series `Papers.arxiv_2605_15107.heckeS` for `‖q‖ < 1`. -/
theorem summable_norm_heckeS {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖TauCeti.qPochhammer q (q ^ 2) m ^ 2 * q ^ (2 * m) /
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m‖ :=
  (summable_norm_heckeSa 1 hq).congr fun m ↦ by simp only [one_mul, div_one, sq]

/-- Summability of the series `Papers.arxiv_2605_15107.heckeS` for `‖q‖ < 1`. -/
theorem summable_heckeS {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      TauCeti.qPochhammer q (q ^ 2) m ^ 2 * q ^ (2 * m) /
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m :=
  (summable_norm_heckeS hq).of_norm

/-- Absolute summability of the series `Papers.arxiv_2605_15107.heckeT` for `‖q‖ < 1`. -/
theorem summable_norm_heckeT {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖TauCeti.qPochhammer (-(q ^ 2)) (q ^ 4) m * q ^ (2 * m) /
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have hns : ‖-(q ^ 2)‖ < 1 := by simpa only [norm_neg] using hq2
  have h := summable_norm_mul_pow_two_mul hq
    (fun m ↦ TauCeti.qPochhammer (-(q ^ 2)) (q ^ 4) m /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)
    (Real.exp (‖-(q ^ 2)‖ / (1 - ‖q ^ 4‖)) * invPochConst (-(q ^ 2)) (q ^ 2)) fun m ↦ by
    rw [div_eq_mul_inv, norm_mul]
    have hb1 := QCalculus.norm_qPochhammer_le_exp (-(q ^ 2)) hq4 m
    have hb2 := invPoch_bound (-(q ^ 2)) hq2 hns m
    gcongr
  exact h.congr fun m ↦ by congr 1; ring

/-- Summability of the series `Papers.arxiv_2605_15107.heckeT` for `‖q‖ < 1`. -/
theorem summable_heckeT {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 4) m * q ^ (2 * m) /
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m :=
  (summable_norm_heckeT hq).of_norm

private lemma invPochConst_nonneg (a b : ℂ) : 0 ≤ invPochConst a b := by
  unfold invPochConst; positivity

private lemma summable_norm_div_two_poch {q a₁ b₁ a₂ b₂ : ℂ} (hq : ‖q‖ < 1)
    (hb₁ : ‖b₁‖ < 1) (ha₂ : ‖a₂‖ < 1) (hb₂ : ‖b₂‖ < 1) :
    Summable fun m : ℕ ↦
      ‖TauCeti.qPochhammer a₁ b₁ m * q ^ (2 * m) /
        (TauCeti.qPochhammer a₂ (q ^ 2) m * TauCeti.qPochhammer b₂ (q ^ 2) m)‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have h := summable_norm_mul_pow_two_mul hq
    (fun m ↦ TauCeti.qPochhammer a₁ b₁ m /
      (TauCeti.qPochhammer a₂ (q ^ 2) m * TauCeti.qPochhammer b₂ (q ^ 2) m))
    (Real.exp (‖a₁‖ / (1 - ‖b₁‖)) *
      invPochConst a₂ (q ^ 2) * invPochConst b₂ (q ^ 2)) fun m ↦ by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, norm_mul, norm_mul]
    have h1 := QCalculus.norm_qPochhammer_le_exp a₁ hb₁ m
    have h2 := invPoch_bound a₂ hq2 ha₂ m
    have h3 := invPoch_bound b₂ hq2 hb₂ m
    have hnn1 : 0 ≤ invPochConst a₂ (q ^ 2) := invPochConst_nonneg _ _
    gcongr
  exact h.congr fun m ↦ by congr 1; ring

/-- Absolute summability of the series `Papers.arxiv_2605_15107.heckeU` for `‖q‖ < 1`. -/
theorem summable_norm_heckeU {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖TauCeti.qPochhammer (-(q ^ 3)) (q ^ 6) m * q ^ (2 * m) /
        (TauCeti.qPochhammer (-q) (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)‖ :=
  summable_norm_div_two_poch hq (norm_pow_lt_one_of_pos hq (by decide))
    (by simpa only [norm_neg] using hq)
    (by simpa only [norm_neg] using norm_pow_lt_one_of_pos hq (by decide))

/-- Summability of the series `Papers.arxiv_2605_15107.heckeU` for `‖q‖ < 1`. -/
theorem summable_heckeU {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      TauCeti.qPochhammer (-(q ^ 3)) (q ^ 6) m * q ^ (2 * m) /
        (TauCeti.qPochhammer (-q) (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m) :=
  (summable_norm_heckeU hq).of_norm

/-- Absolute summability of the series `Papers.arxiv_2605_15107.heckeV` for `‖q‖ < 1`. -/
theorem summable_norm_heckeV {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖TauCeti.qPochhammer (q ^ 3) (q ^ 6) m * q ^ (2 * m) /
        (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m)‖ :=
  summable_norm_div_two_poch hq (norm_pow_lt_one_of_pos hq (by decide)) hq
    (by simpa only [norm_neg] using norm_pow_lt_one_of_pos hq (by decide))

/-- Summability of the series `Papers.arxiv_2605_15107.heckeV` for `‖q‖ < 1`. -/
theorem summable_heckeV {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      TauCeti.qPochhammer (q ^ 3) (q ^ 6) m * q ^ (2 * m) /
        (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m) :=
  (summable_norm_heckeV hq).of_norm

end Summability

section Symmetries

/-- Specialization `S₁(q) = S(q)`. -/
theorem heckeSa_one (q : ℂ) : heckeSa 1 q = heckeS q := by
  rw [heckeSa_def, heckeS_def]; refine tsum_congr fun m ↦ ?_; simp only [one_mul, div_one, sq]

/-- Parameter inversion symmetry `S_{a⁻¹}(q) = S_a(q)`. -/
theorem heckeSa_inv (a q : ℂ) : heckeSa a⁻¹ q = heckeSa a q := by
  rw [heckeSa_def, heckeSa_def]; refine tsum_congr fun m ↦ ?_
  rw [show a⁻¹ * q = q / a by rw [div_eq_mul_inv, mul_comm],
    show q / a⁻¹ = a * q by rw [div_inv_eq_mul, mul_comm],
    mul_comm (TauCeti.qPochhammer (q / a) (q ^ 2) m)]

/-- Parameter inversion symmetry `P_{a⁻¹}(q) = P_a(q)`. -/
theorem heckePa_inv (a q : ℂ) : heckePa a⁻¹ q = heckePa a q := by
  rw [heckePa_def, heckePa_def, heckeSa_inv]

/-- Parameter negation symmetry `S_{-a}(q) = S_a(-q)`. -/
theorem heckeSa_neg (a q : ℂ) : heckeSa (-a) q = heckeSa a (-q) := by
  rw [heckeSa_def, heckeSa_def]; refine tsum_congr fun m ↦ ?_
  rw [show (-a) * q = a * (-q) by ring, show q / (-a) = (-q) / a by rw [div_neg, neg_div],
    show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ (2 * m) = q ^ (2 * m) by
      rw [pow_mul, neg_sq, ← pow_mul]]

/-- Parameter negation symmetry `P_{-a}(q) = P_a(-q)`. -/
theorem heckePa_neg (a q : ℂ) : heckePa (-a) q = heckePa a (-q) := by
  rw [heckePa_def, heckePa_def, heckeSa_neg, show (-q) ^ 4 = q ^ 4 by ring]

/-- Even-part invariance under `a ↦ -a` for `P_a(q)`. -/
theorem sieveFilter_two_zero_heckePa_neg (a q : ℂ) :
    sieveFilter 2 0 (heckePa (-a)) q = sieveFilter 2 0 (heckePa a) q := by
  rw [sieveFilter_two_zero, sieveFilter_two_zero, heckePa_neg, heckePa_neg, neg_neg, add_comm]

/-- Odd-part sign flip under `a ↦ -a` for `P_a(q)`. -/
theorem sieveFilter_two_one_heckePa_neg (a q : ℂ) :
    sieveFilter 2 1 (heckePa (-a)) q = -sieveFilter 2 1 (heckePa a) q := by
  rw [sieveFilter_two_one, sieveFilter_two_one, heckePa_neg, heckePa_neg, neg_neg]; ring

end Symmetries

section ConjugateBaileyAndTransform

/-- A pair `(γ, δ)` over a normed field `𝕜` is a conjugate Bailey pair with base `q` if
$\gamma_R = \sum_{k = 0}^\infty \frac{\delta_{R + k}}{(q; q)_k (q; q)_{2R + k}}$ for all
$R \in \mathbb{N}$. -/
def IsConjugateBaileyPair {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (γ δ : ℕ → 𝕜) : Prop :=
  ∀ R : ℕ, γ R = ∑' k : ℕ,
    δ (R + k) / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * R + k))

/-- Defining characterization of `Papers.arxiv_2605_15107.IsConjugateBaileyPair`. -/
theorem isConjugateBaileyPair_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (γ δ : ℕ → 𝕜) :
    IsConjugateBaileyPair q γ δ ↔
      ∀ R : ℕ, γ R = ∑' k : ℕ,
        δ (R + k) / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * R + k)) :=
  Iff.rfl

@[simp, grind =]
theorem isConjugateBaileyPair_iff {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (γ δ : ℕ → 𝕜) :
    IsConjugateBaileyPair q γ δ ↔
      ∀ R : ℕ, γ R = ∑' k : ℕ,
        δ (R + k) / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * R + k)) :=
  Iff.rfl

/-- Equivalent tail-sum formulation of `Papers.arxiv_2605_15107.IsConjugateBaileyPair` indexed by
$N \ge R$. -/
theorem isConjugateBaileyPair_iff_tsum_ge {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (γ δ : ℕ → 𝕜) :
    IsConjugateBaileyPair q γ δ ↔
      ∀ R : ℕ, γ R = ∑' N : ℕ,
        if R ≤ N then δ N / (TauCeti.qPochhammer q q (N - R) * TauCeti.qPochhammer q q (N + R))
        else 0 := by
  rw [isConjugateBaileyPair_def]; refine forall_congr' fun R ↦ ?_
  have hinj : Function.Injective (fun k : ℕ ↦ R + k) := fun _ _ h ↦ Nat.add_left_cancel h
  have htsum := hinj.tsum_eq
    (f := fun N : ℕ ↦ if R ≤ N then
      δ N / (TauCeti.qPochhammer q q (N - R) * TauCeti.qPochhammer q q (N + R)) else 0)
    fun N hN ↦ by
      by_cases hRN : R ≤ N
      · exact ⟨N - R, Nat.add_sub_of_le hRN⟩
      · simp [hRN] at hN
  have hrw : (∑' k : ℕ, δ (R + k) /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * R + k))) =
      ∑' N : ℕ, if R ≤ N then
        δ N / (TauCeti.qPochhammer q q (N - R) * TauCeti.qPochhammer q q (N + R)) else 0 := by
    rw [← htsum]; refine tsum_congr fun k ↦ ?_
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [show R + k + R = 2 * R + k by omega]
  rw [hrw]

/-- Analytic Bailey transform: given a Bailey pair `(α, β)` relative to `1` and base `q` and a
conjugate Bailey pair `(γ, δ)` with base `q`, absolute/double-series summability yields
summability of both sides and the identity $\sum_{N = 0}^\infty \beta_N \delta_N =
\sum_{R = 0}^\infty \alpha_R \gamma_R$. -/
theorem bailey_transform {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    {α β γ δ : ℕ → 𝕜} (hpair : QCalculus.IsBaileyPair (1 : 𝕜) q α β)
    (hconj : IsConjugateBaileyPair q γ δ)
    (hsum : Summable fun p : ℕ × ℕ ↦ α p.1 * δ (p.1 + p.2) /
      (TauCeti.qPochhammer q q (2 * p.1 + p.2) * TauCeti.qPochhammer q q p.2)) :
    Summable (fun N ↦ β N * δ N) ∧ Summable (fun R ↦ α R * γ R) ∧
      (∑' N : ℕ, β N * δ N) = ∑' R : ℕ, α R * γ R := by
  let F : ℕ → ℕ → 𝕜 := fun N R ↦
    α R * δ N / (TauCeti.qPochhammer q q (N + R) * TauCeti.qPochhammer q q (N - R))
  have hF : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1 :=
    hsum.congr fun ⟨R, k⟩ ↦ by
      dsimp only [F]; rw [Nat.add_sub_cancel_left, show R + k + R = 2 * R + k by omega]
  have hrow : ∀ N : ℕ, β N * δ N = ∑ R ∈ Finset.range (N + 1), F N R := fun N ↦ by
    rw [(QCalculus.isBaileyPair_iff (1 : 𝕜) q α β).mp hpair N, Finset.sum_mul]
    refine Finset.sum_congr rfl fun R _ ↦ ?_; dsimp only [F]; rw [one_mul]; ring
  have hcol : ∀ R : ℕ, (∑' k : ℕ, F (R + k) R) = α R * γ R := fun R ↦ by
    rw [(isConjugateBaileyPair_iff q γ δ).mp hconj R, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp only [F]
    rw [Nat.add_sub_cancel_left, show R + k + R = 2 * R + k by omega,
      mul_comm (TauCeti.qPochhammer q q (2 * R + k))]; ring
  exact ⟨(QCalculus.summable_range_triangular hF).congr fun N ↦ (hrow N).symm,
    ((hF.hasSum.prod_fiberwise fun R ↦ (hF.prod_factor R).hasSum).summable).congr hcol,
    by rw [tsum_congr hrow, QCalculus.tsum_range_triangular hF, tsum_congr hcol]⟩

end ConjugateBaileyAndTransform

end Papers.arxiv_2605_15107
