module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19427.CMIdentification
public import Papers.arxiv_2607_19427.DyadicContraction
public import Papers.arxiv_2607_19427.WeightFour

import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Data.Rat.NumDenDvd

/-!
# Integral Magneticity of the Level-Two K3 Packet (Main Theorem and Initial Data)

Final assembly of Section 1 (`thm:main`) and Section 8 of Alex Shvets, *Integral magneticity of
the level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`),
proved under standard Lean axioms:

1. Combination of odd-prime magneticity (`c₆ₐ(n)/n², c₆_b(n)/n² ∈ ℤ[1/2]`) and dyadic contraction
   (`2^{5r} ∣ c₆ₐ(2^r m), c₆_b(2^r m)` for `r, m ≥ 1`) via `ℤ[1/2] ∩ ℤ₂ = ℤ` to prove
   `n² ∣ c₆ₐ(n)` and `n² ∣ c₆_b(n)` for all `n ≥ 1`.
2. Construction of the integral primitives `PcalC6aSeriesInt = D⁻² C₆ₐ` and
   `PcalC6bSeriesInt = D⁻² C₆_b` in `q ℤ⟦q⟧`, complementing `PcalC4SeriesInt = D⁻¹ C₄ ∈ q ℤ⟦q⟧`.
3. Bundled statement `integral_magneticity_level_two_k3_packet` (`thm:main`, `eq:main`).
4. Independent Section 8 verification of the initial `q`-expansions of `C₄, C₆ₐ, C₆_b` and their
   integral primitives `D⁻¹ C₄, D⁻² C₆ₐ, D⁻² C₆_b` through `q⁵`.

## Source correspondence

* Section 1, Theorem 1.1 (`\label{thm:main}`, `\label{eq:main}`): `dvd_C4SeriesInt_coeff`,
  `dvd_C6aSeriesInt_coeff`, `dvd_C6bSeriesInt_coeff`, `exists_int_c6aCoeff_eq_mul_sq`,
  `exists_int_c6bCoeff_eq_mul_sq`, `PcalC6aSeriesInt`, `PcalC6bSeriesInt`,
  `DSeries_sq_PcalC6aSeriesInt`, `DSeries_sq_PcalC6bSeriesInt`,
  `integral_magneticity_level_two_k3_packet`.
* Section 8 (completion & initial data through `q⁵`):
  `C4SeriesInt_coeffs_le_five`, `C6aSeriesInt_coeffs_le_five`, `C6bSeriesInt_coeffs_le_five`,
  `PcalC4SeriesInt_coeffs_le_five`, `PcalC6aSeriesInt_coeffs_le_five`,
  `PcalC6bSeriesInt_coeffs_le_five`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2607_19427

open UpperHalfPlane
open scoped ArithmeticFunction.sigma

public section

/-! ### 1. Synthesis of Odd-Prime and Dyadic Bounds (`Z[1/2] ∩ Z₂ = Z`) -/

private lemma exists_eq_two_pow_mul_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ r m : ℕ, 1 ≤ m ∧ Odd m ∧ n = 2 ^ r * m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : Even n
    · obtain ⟨k, hk⟩ := even_iff_two_dvd.mp h2
      have hk_pos : 1 ≤ k := by omega
      obtain ⟨r, m, hm1, hm_odd, hkm⟩ := ih k (by omega) hk_pos
      refine ⟨r + 1, m, hm1, hm_odd, ?_⟩
      rw [hk, hkm]; ring
    · exact ⟨0, n, hn, Nat.not_even_iff_odd.mp h2, by ring⟩

private lemma dvd_sq_of_two_and_odd {c : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ ((c : ℚ) / (n : ℚ) ^ 2).den)
    (h2 : ∀ r m : ℕ, 1 ≤ m → Odd m → n = 2 ^ r * m → (2 : ℤ) ^ (2 * r) ∣ c) :
    (n : ℤ) ^ 2 ∣ c := by
  obtain ⟨r, m, hm1, hm_odd, hn_eq⟩ := exists_eq_two_pow_mul_odd hn
  obtain ⟨k, hk⟩ := h2 r m hm1 hm_odd hn_eq
  let q : ℚ := (c : ℚ) / (n : ℚ) ^ 2
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : q = (k : ℚ) / ((m ^ 2 : ℕ) : ℚ) := by
    have h2r : (2 : ℚ) ^ (2 * r) ≠ 0 := by positivity
    dsimp [q]
    have hcQ : (c : ℚ) = (2 : ℚ) ^ (2 * r) * (k : ℚ) := by exact_mod_cast hk
    have hnQ : (n : ℚ) ^ 2 = (2 : ℚ) ^ (2 * r) * ((m ^ 2 : ℕ) : ℚ) := by
      have hn' : (n : ℚ) = (2 : ℚ) ^ r * (m : ℚ) := by exact_mod_cast hn_eq
      rw [hn', mul_pow, ← pow_mul, mul_comm r 2]; push_cast; rfl
    rw [hcQ, hnQ, mul_div_mul_left _ _ h2r]
  have hden_dvd : q.den ∣ m ^ 2 :=
    (Rat.den_dvd_iff_exists_eq_intCast_div (by positivity : m ^ 2 ≠ 0)).mpr ⟨k, hq⟩
  have hden_one : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hp_den⟩ := Nat.exists_prime_and_dvd hne
    have hp_m : p ∣ m := hp.dvd_of_dvd_pow (hp_den.trans hden_dvd)
    have hp2 : p ≠ 2 := fun h2p ↦ by
      subst h2p
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hp_m)) hm_odd
    exact hodd p hp hp2 hp_den
  have hq_int : (q.num : ℚ) = (c : ℚ) / (n : ℚ) ^ 2 := (Rat.den_eq_one_iff q).mp hden_one
  have hnQ2 : ((n : ℚ) ^ 2) ≠ 0 := by positivity
  have hc_int : c = (n : ℤ) ^ 2 * q.num := Int.cast_injective (α := ℚ) <| by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hq_int]; field_simp [hnQ2]
  exact ⟨q.num, hc_int⟩

/-- **Main Divisibility for `C₆ₐ` (`\label{thm:main}`)**: `n² ∣ c₆ₐ(n)` in `ℤ` for all `n`. -/
theorem dvd_C6aSeriesInt_coeff (n : ℕ) : (n : ℤ) ^ 2 ∣ C6aSeriesInt.coeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeff_zero_C6aSeriesInt]
  · refine dvd_sq_of_two_and_odd hn (fun p hp hp2 ↦ not_odd_prime_dvd_den_c6a hn hp hp2)
      fun r m hm1 _ hm_eq ↦ ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · subst hm_eq
      exact (pow_dvd_pow (2 : ℤ) (by omega : 2 * r ≤ 5 * r)).trans
        (two_pow_dvd_coeff_C6aSeriesInt hm1 hr)

/-- **Main Divisibility for `C₆_b` (`\label{thm:main}`)**: `n² ∣ c₆_b(n)` in `ℤ` for all `n`. -/
theorem dvd_C6bSeriesInt_coeff (n : ℕ) : (n : ℤ) ^ 2 ∣ C6bSeriesInt.coeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeff_zero_C6bSeriesInt]
  · refine dvd_sq_of_two_and_odd hn (fun p hp hp2 ↦ not_odd_prime_dvd_den_c6b hn hp hp2)
      fun r m hm1 _ hm_eq ↦ ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · subst hm_eq
      exact (pow_dvd_pow (2 : ℤ) (by omega : 2 * r ≤ 5 * r)).trans
        (two_pow_dvd_coeff_C6bSeriesInt hm1 hr)

/-- Every Fourier coefficient `c₆ₐ(n)` of `C₆ₐ` is an integer multiple of `n²`. -/
theorem exists_int_c6aCoeff_eq_mul_sq (n : ℕ) : ∃ k : ℤ, c6aCoeff n = (n : ℂ) ^ 2 * (k : ℂ) :=
  let ⟨k, hk⟩ := dvd_C6aSeriesInt_coeff n
  ⟨k, by rw [c6aCoeff_eq_intCast, hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]⟩

/-- For every `n ≥ 1`, there is a unique integer `k` with `c₆ₐ(n) = n² k`. -/
theorem existsUnique_int_c6aCoeff_eq_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    ∃! k : ℤ, c6aCoeff n = (n : ℂ) ^ 2 * (k : ℂ) := by
  obtain ⟨k, hk⟩ := exists_int_c6aCoeff_eq_mul_sq n
  exact ⟨k, hk, fun k' hk' ↦ Int.cast_injective <|
    mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (hk'.symm.trans hk)⟩

/-- Every Fourier coefficient `c₆_b(n)` of `C₆_b` is an integer multiple of `n²`. -/
theorem exists_int_c6bCoeff_eq_mul_sq (n : ℕ) : ∃ k : ℤ, c6bCoeff n = (n : ℂ) ^ 2 * (k : ℂ) :=
  let ⟨k, hk⟩ := dvd_C6bSeriesInt_coeff n
  ⟨k, by rw [c6bCoeff_eq_intCast, hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]⟩

/-- For every `n ≥ 1`, there is a unique integer `k` with `c₆_b(n) = n² k`. -/
theorem existsUnique_int_c6bCoeff_eq_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    ∃! k : ℤ, c6bCoeff n = (n : ℂ) ^ 2 * (k : ℂ) := by
  obtain ⟨k, hk⟩ := exists_int_c6bCoeff_eq_mul_sq n
  exact ⟨k, hk, fun k' hk' ↦ Int.cast_injective <|
    mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (hk'.symm.trans hk)⟩

/-! ### 2. Integral Primitives in `q ℤ⟦q⟧` and Theorem 1.1 -/

/-- Integral `q`-series primitive `D⁻² C₆ₐ ∈ q ℤ⟦q⟧`. -/
@[expose] noncomputable def PcalC6aSeriesInt : PowerSeries ℤ := PowerSeries.mk fun n ↦
  if n = 0 then 0 else C6aSeriesInt.coeff n / ((n : ℤ) ^ 2)

theorem PcalC6aSeriesInt_def : PcalC6aSeriesInt = PowerSeries.mk fun n ↦
    if n = 0 then 0 else C6aSeriesInt.coeff n / ((n : ℤ) ^ 2) := rfl

@[simp] theorem coeff_PcalC6aSeriesInt (n : ℕ) : PcalC6aSeriesInt.coeff n =
    if n = 0 then 0 else C6aSeriesInt.coeff n / ((n : ℤ) ^ 2) := by
  rw [PcalC6aSeriesInt_def, PowerSeries.coeff_mk]

theorem coeff_zero_PcalC6aSeriesInt : PcalC6aSeriesInt.coeff 0 = 0 := by
  simp [-PowerSeries.coeff_zero_eq_constantCoeff]

/-- Exact differential equation `D² PcalC6aSeriesInt = C6aSeriesInt` in `ℤ⟦q⟧`. -/
theorem DSeries_sq_PcalC6aSeriesInt : DSeries (DSeries PcalC6aSeriesInt) = C6aSeriesInt := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_C6aSeriesInt]
  · rw [coeff_DSeries, coeff_DSeries, coeff_PcalC6aSeriesInt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn, ← mul_assoc, ← sq,
      Int.mul_ediv_cancel' (dvd_C6aSeriesInt_coeff n)]

/-- Integral `q`-series primitive `D⁻² C₆_b ∈ q ℤ⟦q⟧`. -/
@[expose] noncomputable def PcalC6bSeriesInt : PowerSeries ℤ := PowerSeries.mk fun n ↦
  if n = 0 then 0 else C6bSeriesInt.coeff n / ((n : ℤ) ^ 2)

theorem PcalC6bSeriesInt_def : PcalC6bSeriesInt = PowerSeries.mk fun n ↦
    if n = 0 then 0 else C6bSeriesInt.coeff n / ((n : ℤ) ^ 2) := rfl

@[simp] theorem coeff_PcalC6bSeriesInt (n : ℕ) : PcalC6bSeriesInt.coeff n =
    if n = 0 then 0 else C6bSeriesInt.coeff n / ((n : ℤ) ^ 2) := by
  rw [PcalC6bSeriesInt_def, PowerSeries.coeff_mk]

theorem coeff_zero_PcalC6bSeriesInt : PcalC6bSeriesInt.coeff 0 = 0 := by
  simp [-PowerSeries.coeff_zero_eq_constantCoeff]

/-- Exact differential equation `D² PcalC6bSeriesInt = C6bSeriesInt` in `ℤ⟦q⟧`. -/
theorem DSeries_sq_PcalC6bSeriesInt : DSeries (DSeries PcalC6bSeriesInt) = C6bSeriesInt := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_C6bSeriesInt]
  · rw [coeff_DSeries, coeff_DSeries, coeff_PcalC6bSeriesInt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn, ← mul_assoc, ← sq,
      Int.mul_ediv_cancel' (dvd_C6bSeriesInt_coeff n)]

/-- **Theorem 1.1 (Integral magneticity of the level-two K3 packet, `\label{thm:main}`,
`\label{eq:main}`)**:
1. Analytic Fourier coefficients: for all `n ≥ 1`, `c₄(n) ∈ n ℤ`, `c₆ₐ(n) ∈ n² ℤ`, and
   `c₆_b(n) ∈ n² ℤ`.
2. Formal power-series coefficients: `n ∣ c₄(n)`, `n² ∣ c₆ₐ(n)`, and `n² ∣ c₆_b(n)` in `ℤ` for
   all `n`.
3. Equivalent primitive formulation: `D⁻¹ C₄`, `D⁻² C₆ₐ`, `D⁻² C₆_b ∈ q ℤ⟦q⟧`. -/
theorem integral_magneticity_level_two_k3_packet :
    (∀ n : ℕ, 1 ≤ n →
      (∃ k₄ : ℤ, c4Coeff n = (n : ℂ) * (k₄ : ℂ)) ∧
      (∃ k₆ₐ : ℤ, c6aCoeff n = (n : ℂ) ^ 2 * (k₆ₐ : ℂ)) ∧
      (∃ k₆b : ℤ, c6bCoeff n = (n : ℂ) ^ 2 * (k₆b : ℂ))) ∧
    (∀ n : ℕ,
      (n : ℤ) ∣ C4SeriesInt.coeff n ∧
      (n : ℤ) ^ 2 ∣ C6aSeriesInt.coeff n ∧
      (n : ℤ) ^ 2 ∣ C6bSeriesInt.coeff n) ∧
    ((PcalC4SeriesInt.coeff 0 = 0 ∧ DSeries PcalC4SeriesInt = C4SeriesInt) ∧
     (PcalC6aSeriesInt.coeff 0 = 0 ∧ DSeries (DSeries PcalC6aSeriesInt) = C6aSeriesInt) ∧
     (PcalC6bSeriesInt.coeff 0 = 0 ∧ DSeries (DSeries PcalC6bSeriesInt) = C6bSeriesInt)) :=
  ⟨fun n _ ↦ ⟨exists_int_c4Coeff_eq_mul n, exists_int_c6aCoeff_eq_mul_sq n,
     exists_int_c6bCoeff_eq_mul_sq n⟩,
   fun n ↦ ⟨dvd_C4SeriesInt_coeff n, dvd_C6aSeriesInt_coeff n, dvd_C6bSeriesInt_coeff n⟩,
   ⟨⟨coeff_zero_PcalC4SeriesInt, DSeries_PcalC4SeriesInt⟩,
    ⟨coeff_zero_PcalC6aSeriesInt, DSeries_sq_PcalC6aSeriesInt⟩,
    ⟨coeff_zero_PcalC6bSeriesInt, DSeries_sq_PcalC6bSeriesInt⟩⟩⟩

/-! ### 3. Section 8 Initial Expansions Through `q⁵` -/

private abbrev Coeff5 := ℤ × ℤ × ℤ × ℤ × ℤ

private def Series5 (f : PowerSeries ℤ) (a : Coeff5) : Prop :=
  f.coeff 0 = a.1 ∧ f.coeff 1 = a.2.1 ∧ f.coeff 2 = a.2.2.1 ∧
  f.coeff 3 = a.2.2.2.1 ∧ f.coeff 4 = a.2.2.2.2

private def mul5 (a b : Coeff5) : Coeff5 :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2.1 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2.1 * b.1,
   a.1 * b.2.2.2.2 + a.2.1 * b.2.2.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2.1 * b.2.1 +
     a.2.2.2.2 * b.1)

private def add5 (a b : Coeff5) : Coeff5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def sub5 (a b : Coeff5) : Coeff5 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2.1 - b.2.2.2.1, a.2.2.2.2 - b.2.2.2.2)

private def scale5 (c : ℤ) (a : Coeff5) : Coeff5 :=
  (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2.1, c * a.2.2.2.2)

private def inv5 (u : Coeff5) : Coeff5 :=
  let v0 : ℤ := 1
  let v1 : ℤ := -(u.2.1 * v0)
  let v2 : ℤ := -(u.2.1 * v1 + u.2.2.1 * v0)
  let v3 : ℤ := -(u.2.1 * v2 + u.2.2.1 * v1 + u.2.2.2.1 * v0)
  let v4 : ℤ := -(u.2.1 * v3 + u.2.2.1 * v2 + u.2.2.2.1 * v1 + u.2.2.2.2 * v0)
  (v0, v1, v2, v3, v4)

private lemma coeff_mul_le_four {R : Type*} [CommRing R] (f g : PowerSeries R) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 ∧
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 ∧
    (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 ∧
    (f * g).coeff 3 = f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
      f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 ∧
    (f * g).coeff 4 = f.coeff 0 * g.coeff 4 + f.coeff 1 * g.coeff 3 +
      f.coeff 2 * g.coeff 2 + f.coeff 3 * g.coeff 1 + f.coeff 4 * g.coeff 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
      -PowerSeries.coeff_zero_eq_constantCoeff] <;> ring

private lemma coeff_mul_zero_le_five {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf0 : f.coeff 0 = 0) :
    (f * g).coeff 0 = 0 ∧
    (f * g).coeff 1 = f.coeff 1 * g.coeff 0 ∧
    (f * g).coeff 2 = f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 ∧
    (f * g).coeff 3 = f.coeff 1 * g.coeff 2 + f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 ∧
    (f * g).coeff 4 = f.coeff 1 * g.coeff 3 + f.coeff 2 * g.coeff 2 +
      f.coeff 3 * g.coeff 1 + f.coeff 4 * g.coeff 0 ∧
    (f * g).coeff 5 = f.coeff 1 * g.coeff 4 + f.coeff 2 * g.coeff 3 +
      f.coeff 3 * g.coeff 2 + f.coeff 4 * g.coeff 1 + f.coeff 5 * g.coeff 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hf0,
      -PowerSeries.coeff_zero_eq_constantCoeff] <;> ring

private lemma series5_mul {f g : PowerSeries ℤ} {a b : Coeff5}
    (hf : Series5 f a) (hg : Series5 g b) : Series5 (f * g) (mul5 a b) := by
  have hm := coeff_mul_le_four f g
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2] at hm
  exact hm

private lemma series5_add {f g : PowerSeries ℤ} {a b : Coeff5}
    (hf : Series5 f a) (hg : Series5 g b) : Series5 (f + g) (add5 a b) :=
  ⟨by simp [add5, hf.1, hg.1, -PowerSeries.coeff_zero_eq_constantCoeff],
   by simp [add5, hf.2.1, hg.2.1], by simp [add5, hf.2.2.1, hg.2.2.1],
   by simp [add5, hf.2.2.2.1, hg.2.2.2.1], by simp [add5, hf.2.2.2.2, hg.2.2.2.2]⟩

private lemma series5_sub {f g : PowerSeries ℤ} {a b : Coeff5}
    (hf : Series5 f a) (hg : Series5 g b) : Series5 (f - g) (sub5 a b) :=
  ⟨by simp [sub5, hf.1, hg.1, -PowerSeries.coeff_zero_eq_constantCoeff],
   by simp [sub5, hf.2.1, hg.2.1], by simp [sub5, hf.2.2.1, hg.2.2.1],
   by simp [sub5, hf.2.2.2.1, hg.2.2.2.1], by simp [sub5, hf.2.2.2.2, hg.2.2.2.2]⟩

private lemma series5_C (c : ℤ) : Series5 (PowerSeries.C c) (c, 0, 0, 0, 0) :=
  ⟨PowerSeries.coeff_zero_C c, by rw [PowerSeries.coeff_C]; simp,
   by rw [PowerSeries.coeff_C]; simp, by rw [PowerSeries.coeff_C]; simp,
   by rw [PowerSeries.coeff_C]; simp⟩

private lemma series5_one : Series5 (1 : PowerSeries ℤ) (1, 0, 0, 0, 0) := by
  simpa only [map_one] using series5_C 1

private lemma series5_cmul (c : ℤ) {f : PowerSeries ℤ} {a : Coeff5} (hf : Series5 f a) :
    Series5 (PowerSeries.C c * f) (scale5 c a) :=
  ⟨by rw [PowerSeries.coeff_C_mul, hf.1]; rfl,
   by rw [PowerSeries.coeff_C_mul, hf.2.1]; rfl,
   by rw [PowerSeries.coeff_C_mul, hf.2.2.1]; rfl,
   by rw [PowerSeries.coeff_C_mul, hf.2.2.2.1]; rfl,
   by rw [PowerSeries.coeff_C_mul, hf.2.2.2.2]; rfl⟩

private lemma series5_inv {u v : PowerSeries ℤ} {a : Coeff5} (huv : u * v = 1)
    (hu : Series5 u a) (ha0 : a.1 = 1) : Series5 v (inv5 a) := by
  have hm := coeff_mul_le_four u v
  rw [huv, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2, ha0,
    series5_one.1, series5_one.2.1, series5_one.2.2.1, series5_one.2.2.2.1,
    series5_one.2.2.2.2] at hm
  rcases hm with ⟨h0, h1, h2, h3, h4⟩
  have hv0 : v.coeff 0 = 1 := by linarith
  rw [hv0, mul_one] at h1 h2 h3 h4
  have hv1 : v.coeff 1 = -(a.2.1 * 1) := by linarith
  have hv2 : v.coeff 2 = -(a.2.1 * v.coeff 1 + a.2.2.1 * 1) := by linarith
  have hv3 : v.coeff 3 = -(a.2.1 * v.coeff 2 + a.2.2.1 * v.coeff 1 + a.2.2.2.1 * 1) := by
    linarith
  have hv4 : v.coeff 4 = -(a.2.1 * v.coeff 3 + a.2.2.1 * v.coeff 2 + a.2.2.2.1 * v.coeff 1 +
      a.2.2.2.2 * 1) := by linarith
  exact ⟨hv0, hv1, by dsimp [inv5]; rw [← hv1]; exact hv2,
    by dsimp [inv5]; rw [← hv1, ← hv2]; exact hv3,
    by dsimp [inv5]; rw [← hv1, ← hv2, ← hv3]; exact hv4⟩

private lemma series6_zero_mul {f g : PowerSeries ℤ} {t b : Coeff5} (hf0 : f.coeff 0 = 0)
    (hf : f.coeff 1 = t.1 ∧ f.coeff 2 = t.2.1 ∧ f.coeff 3 = t.2.2.1 ∧
      f.coeff 4 = t.2.2.2.1 ∧ f.coeff 5 = t.2.2.2.2)
    (hg : Series5 g b) :
    let m := mul5 t b
    (f * g).coeff 0 = 0 ∧ (f * g).coeff 1 = m.1 ∧ (f * g).coeff 2 = m.2.1 ∧
    (f * g).coeff 3 = m.2.2.1 ∧ (f * g).coeff 4 = m.2.2.2.1 ∧ (f * g).coeff 5 = m.2.2.2.2 := by
  have hm := coeff_mul_zero_le_five hf0 (g := g)
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2] at hm
  exact hm

private lemma JSeriesInt_series5 : Series5 JSeriesInt (1, 24, 24, 96, 24) := by
  have hc : ∀ k : ℕ, (JSeriesInt.coeff k : ℂ) = (qExpansion 1 JMod).coeff k := fun k ↦ by
    rw [qExpansion_JMod_eq_map, PowerSeries.coeff_map]; rfl
  have h0 : JSeriesInt.coeff 0 = 1 := Int.cast_injective (α := ℂ) <| by
    rw [hc 0, qExpansion_JMod_coeff_zero]; norm_num
  have h1 : JSeriesInt.coeff 1 = 24 := Int.cast_injective (α := ℂ) <| by
    rw [hc 1, qExpansion_JMod_coeff_one]; norm_num
  have h2 : JSeriesInt.coeff 2 = 24 := Int.cast_injective (α := ℂ) <| by
    rw [hc 2, qExpansion_JMod_coeff_two]; norm_num
  have h3 : JSeriesInt.coeff 3 = 96 := Int.cast_injective (α := ℂ) <| by
    rw [hc 3, qExpansion_JMod_coeff_three]; norm_num
  have h4 : JSeriesInt.coeff 4 = 24 := by
    have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [coeff_JSeriesInt, ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide)]
    norm_num [ArithmeticFunction.sigma_apply, hdiv4, hdiv2]
  exact ⟨h0, h1, h2, h3, h4⟩

private def tTuple : Coeff5 := (1, 24, 300, 2624, 18126)
private def jTuple : Coeff5 := (1, 24, 24, 96, 24)
private def uTuple : Coeff5 := scale5 64 (0, 1, 24, 300, 2624)
private def invAddUTuple : Coeff5 := inv5 (add5 (1, 0, 0, 0, 0) uTuple)
private def invSubUTuple : Coeff5 := inv5 (sub5 (1, 0, 0, 0, 0) uTuple)
private def H4Tuple : Coeff5 := mul5 (mul5 jTuple jTuple) invAddUTuple
private def TTuple : Coeff5 := mul5 H4Tuple jTuple

private lemma tSeriesInt_coeffs_le_five :
    tSeriesInt.coeff 0 = 0 ∧ tSeriesInt.coeff 1 = tTuple.1 ∧ tSeriesInt.coeff 2 = tTuple.2.1 ∧
    tSeriesInt.coeff 3 = tTuple.2.2.1 ∧ tSeriesInt.coeff 4 = tTuple.2.2.2.1 ∧
    tSeriesInt.coeff 5 = tTuple.2.2.2.2 := by
  have hc : ∀ k : ℕ, (tSeriesInt.coeff k : ℂ) = (qExpansion 1 tFun).coeff k := fun k ↦ by
    rw [qExpansion_tFun_eq_map, PowerSeries.coeff_map]; rfl
  have h0 : tSeriesInt.coeff 0 = 0 := coeff_zero_tSeriesInt
  have h1 : tSeriesInt.coeff 1 = 1 := Int.cast_injective (α := ℂ) <| by
    rw [hc 1, qExpansion_tFun_coeff_one]; norm_num
  have h2 : tSeriesInt.coeff 2 = 24 := Int.cast_injective (α := ℂ) <| by
    rw [hc 2, qExpansion_tFun_coeff_two]; norm_num
  have h3 : tSeriesInt.coeff 3 = 300 := Int.cast_injective (α := ℂ) <| by
    rw [hc 3, qExpansion_tFun_coeff_three]; norm_num
  have h4 : tSeriesInt.coeff 4 = 2624 := Int.cast_injective (α := ℂ) <| by
    rw [hc 4, qExpansion_tFun_coeff_four]; norm_num
  have h5 : tSeriesInt.coeff 5 = 18126 := by
    have hDt := congrArg (PowerSeries.coeff 5) DSeries_tSeriesInt
    have hm := (coeff_mul_zero_le_five h0 (g := JSeriesInt)).2.2.2.2.2
    rw [coeff_DSeries] at hDt
    rw [← hDt] at hm
    obtain ⟨j0, j1, j2, j3, j4⟩ := JSeriesInt_series5
    rw [h1, h2, h3, h4, j0, j1, j2, j3, j4] at hm
    norm_num at hm; linarith
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma uSeriesInt_series5 : Series5 uSeriesInt uTuple := by
  obtain ⟨t0, t1, t2, t3, t4, -⟩ := tSeriesInt_coeffs_le_five
  have ht : Series5 tSeriesInt (0, 1, 24, 300, 2624) := ⟨t0, t1, t2, t3, t4⟩
  rw [uSeriesInt_def, show (64 : PowerSeries ℤ) = PowerSeries.C 64 from rfl]
  exact series5_cmul 64 ht

private lemma invAddU_series5 :
    Series5 ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      invAddUTuple :=
  series5_inv isUnit_one_add_uSeriesInt.mul_val_inv
    (series5_add series5_one uSeriesInt_series5) rfl

private lemma invSubU_series5 :
    Series5 ((isUnit_one_sub_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      invSubUTuple :=
  series5_inv isUnit_one_sub_uSeriesInt.mul_val_inv
    (series5_sub series5_one uSeriesInt_series5) rfl

private lemma HSeriesInt_pow4_series5 : Series5 (HSeriesInt ^ 4) H4Tuple := by
  let invAddU : PowerSeries ℤ :=
    ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hH4_eq : HSeriesInt ^ 4 = JSeriesInt * JSeriesInt * invAddU := by
    have hm := congrArg (· * invAddU) JSeriesInt_sq
    rw [← uSeriesInt_def] at hm
    dsimp [invAddU]; rw [← sq, hm, mul_assoc, isUnit_one_add_uSeriesInt.mul_val_inv, mul_one]
  rw [hH4_eq]
  exact series5_mul (series5_mul JSeriesInt_series5 JSeriesInt_series5) invAddU_series5

private lemma TcalSeriesInt_series5 : Series5 TcalSeriesInt TTuple := by
  rw [TcalSeriesInt_def]
  exact series5_mul HSeriesInt_pow4_series5 JSeriesInt_series5

/-- Section 8 initial `q`-expansion of `C₄` through `q⁵`:
`C₄ = q - 56 q² + 2076 q³ - 65984 q⁴ + 1941630 q⁵ + O(q⁶)`. -/
theorem C4SeriesInt_coeffs_le_five :
    C4SeriesInt.coeff 0 = 0 ∧ C4SeriesInt.coeff 1 = 1 ∧ C4SeriesInt.coeff 2 = -56 ∧
    C4SeriesInt.coeff 3 = 2076 ∧ C4SeriesInt.coeff 4 = -65984 ∧
    C4SeriesInt.coeff 5 = 1941630 := by
  have hHI := series5_mul HSeriesInt_pow4_series5 invAddU_series5
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tSeriesInt_coeffs_le_five
  have hm := series6_zero_mul t0 ⟨t1, t2, t3, t4, t5⟩ hHI
  rw [← mul_assoc, ← C4SeriesInt_def] at hm
  have hev : mul5 tTuple (mul5 H4Tuple invAddUTuple) = (1, -56, 2076, -65984, 1941630) := by
    decide
  dsimp at hm; rw [hev] at hm; exact hm

/-- Section 8 initial `q`-expansion of `D⁻¹ C₄` through `q⁵`:
`D⁻¹ C₄ = q - 28 q² + 692 q³ - 16496 q⁴ + 388326 q⁵ + O(q⁶)`. -/
theorem PcalC4SeriesInt_coeffs_le_five :
    PcalC4SeriesInt.coeff 0 = 0 ∧ PcalC4SeriesInt.coeff 1 = 1 ∧
    PcalC4SeriesInt.coeff 2 = -28 ∧ PcalC4SeriesInt.coeff 3 = 692 ∧
    PcalC4SeriesInt.coeff 4 = -16496 ∧ PcalC4SeriesInt.coeff 5 = 388326 := by
  obtain ⟨-, c1, c2, c3, c4, c5⟩ := C4SeriesInt_coeffs_le_five
  have hk : ∀ k : ℕ, (k : ℤ) * PcalC4SeriesInt.coeff k = C4SeriesInt.coeff k := fun k ↦ by
    simpa [coeff_DSeries] using congrArg (PowerSeries.coeff k) DSeries_PcalC4SeriesInt
  have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
  refine ⟨coeff_zero_PcalC4SeriesInt, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Section 8 initial `q`-expansion of `C₆ₐ` through `q⁵`:
`C₆ₐ = 5 q + 2528 q² + 547524 q³ + 87849984 q⁴ + 12091540750 q⁵ + O(q⁶)`. -/
theorem C6aSeriesInt_coeffs_le_five :
    C6aSeriesInt.coeff 0 = 0 ∧ C6aSeriesInt.coeff 1 = 5 ∧ C6aSeriesInt.coeff 2 = 2528 ∧
    C6aSeriesInt.coeff 3 = 547524 ∧ C6aSeriesInt.coeff 4 = 87849984 ∧
    C6aSeriesInt.coeff 5 = 12091540750 := by
  let invSubU : PowerSeries ℤ :=
    ((isUnit_one_sub_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hu := uSeriesInt_series5
  have hP : Series5 (PowerSeries.C 5 + PowerSeries.C 22 * uSeriesInt +
      PowerSeries.C 5 * (uSeriesInt * uSeriesInt))
      (add5 (add5 (5, 0, 0, 0, 0) (scale5 22 uTuple)) (scale5 5 (mul5 uTuple uTuple))) :=
    series5_add (series5_add (series5_C 5) (series5_cmul 22 hu))
      (series5_cmul 5 (series5_mul hu hu))
  have hInv3 : Series5 (invSubU * invSubU * invSubU)
      (mul5 (mul5 invSubUTuple invSubUTuple) invSubUTuple) :=
    series5_mul (series5_mul invSubU_series5 invSubU_series5) invSubU_series5
  have hTPI := series5_mul (series5_mul TcalSeriesInt_series5 hP) hInv3
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tSeriesInt_coeffs_le_five
  have hm := series6_zero_mul t0 ⟨t1, t2, t3, t4, t5⟩ hTPI
  have hC6a_eq : C6aSeriesInt = tSeriesInt * (TcalSeriesInt *
      (PowerSeries.C 5 + PowerSeries.C 22 * uSeriesInt +
        PowerSeries.C 5 * (uSeriesInt * uSeriesInt)) * (invSubU * invSubU * invSubU)) := by
    rw [C6aSeriesInt_def]; dsimp [invSubU]; simp only [map_ofNat]; ring
  rw [← hC6a_eq] at hm
  have hev : mul5 tTuple (mul5 (mul5 TTuple (add5 (add5 (5, 0, 0, 0, 0) (scale5 22 uTuple))
        (scale5 5 (mul5 uTuple uTuple))))
      (mul5 (mul5 invSubUTuple invSubUTuple) invSubUTuple)) =
      (5, 2528, 547524, 87849984, 12091540750) := by
    decide
  dsimp at hm; rw [hev] at hm; exact hm

/-- Section 8 initial `q`-expansion of `D⁻² C₆ₐ` through `q⁵`:
`D⁻² C₆ₐ = 5 q + 632 q² + 60836 q³ + 5490624 q⁴ + 483661630 q⁵ + O(q⁶)`. -/
theorem PcalC6aSeriesInt_coeffs_le_five :
    PcalC6aSeriesInt.coeff 0 = 0 ∧ PcalC6aSeriesInt.coeff 1 = 5 ∧
    PcalC6aSeriesInt.coeff 2 = 632 ∧ PcalC6aSeriesInt.coeff 3 = 60836 ∧
    PcalC6aSeriesInt.coeff 4 = 5490624 ∧ PcalC6aSeriesInt.coeff 5 = 483661630 := by
  obtain ⟨-, c1, c2, c3, c4, c5⟩ := C6aSeriesInt_coeffs_le_five
  refine ⟨coeff_zero_PcalC6aSeriesInt, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [coeff_PcalC6aSeriesInt, c1, c2, c3, c4, c5]

/-- Section 8 initial `q`-expansion of `C₆_b` through `q⁵`:
`C₆_b = q - 160 q² + 9972 q³ - 447488 q⁴ + 17028150 q⁵ + O(q⁶)`. -/
theorem C6bSeriesInt_coeffs_le_five :
    C6bSeriesInt.coeff 0 = 0 ∧ C6bSeriesInt.coeff 1 = 1 ∧ C6bSeriesInt.coeff 2 = -160 ∧
    C6bSeriesInt.coeff 3 = 9972 ∧ C6bSeriesInt.coeff 4 = -447488 ∧
    C6bSeriesInt.coeff 5 = 17028150 := by
  let invAddU : PowerSeries ℤ :=
    ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hQ := series5_sub series5_one uSeriesInt_series5
  have hInv2 := series5_mul invAddU_series5 invAddU_series5
  have hTQI := series5_mul (series5_mul TcalSeriesInt_series5 hQ) hInv2
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tSeriesInt_coeffs_le_five
  have hm := series6_zero_mul t0 ⟨t1, t2, t3, t4, t5⟩ hTQI
  have hC6b_eq : C6bSeriesInt = tSeriesInt *
      (TcalSeriesInt * (1 - uSeriesInt) * (invAddU * invAddU)) := by
    rw [C6bSeriesInt_def]; dsimp [invAddU]; ring
  rw [← hC6b_eq] at hm
  have hev : mul5 tTuple (mul5 (mul5 TTuple (sub5 (1, 0, 0, 0, 0) uTuple))
      (mul5 invAddUTuple invAddUTuple)) = (1, -160, 9972, -447488, 17028150) := by
    decide
  dsimp at hm; rw [hev] at hm; exact hm

/-- Section 8 initial `q`-expansion of `D⁻² C₆_b` through `q⁵`:
`D⁻² C₆_b = q - 40 q² + 1108 q³ - 27968 q⁴ + 681126 q⁵ + O(q⁶)`. -/
theorem PcalC6bSeriesInt_coeffs_le_five :
    PcalC6bSeriesInt.coeff 0 = 0 ∧ PcalC6bSeriesInt.coeff 1 = 1 ∧
    PcalC6bSeriesInt.coeff 2 = -40 ∧ PcalC6bSeriesInt.coeff 3 = 1108 ∧
    PcalC6bSeriesInt.coeff 4 = -27968 ∧ PcalC6bSeriesInt.coeff 5 = 681126 := by
  obtain ⟨-, c1, c2, c3, c4, c5⟩ := C6bSeriesInt_coeffs_le_five
  refine ⟨coeff_zero_PcalC6bSeriesInt, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [coeff_PcalC6bSeriesInt, c1, c2, c3, c4, c5]

/-- Analytic `q`-expansion coefficients of `C₄` through `q⁵`. -/
theorem c4Coeff_coeffs_le_five :
    c4Coeff 0 = 0 ∧ c4Coeff 1 = 1 ∧ c4Coeff 2 = -56 ∧ c4Coeff 3 = 2076 ∧
    c4Coeff 4 = -65984 ∧ c4Coeff 5 = 1941630 := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := C4SeriesInt_coeffs_le_five
  simp only [c4Coeff_eq_intCast, c0, c1, c2, c3, c4, c5]; norm_num

/-- Analytic `q`-expansion coefficients of `C₆ₐ` through `q⁵`. -/
theorem c6aCoeff_coeffs_le_five :
    c6aCoeff 0 = 0 ∧ c6aCoeff 1 = 5 ∧ c6aCoeff 2 = 2528 ∧ c6aCoeff 3 = 547524 ∧
    c6aCoeff 4 = 87849984 ∧ c6aCoeff 5 = 12091540750 := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := C6aSeriesInt_coeffs_le_five
  simp only [c6aCoeff_eq_intCast, c0, c1, c2, c3, c4, c5]; norm_num

/-- Analytic `q`-expansion coefficients of `C₆_b` through `q⁵`. -/
theorem c6bCoeff_coeffs_le_five :
    c6bCoeff 0 = 0 ∧ c6bCoeff 1 = 1 ∧ c6bCoeff 2 = -160 ∧ c6bCoeff 3 = 9972 ∧
    c6bCoeff 4 = -447488 ∧ c6bCoeff 5 = 17028150 := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := C6bSeriesInt_coeffs_le_five
  simp only [c6bCoeff_eq_intCast, c0, c1, c2, c3, c4, c5]; norm_num

end

end Papers.arxiv_2607_19427
