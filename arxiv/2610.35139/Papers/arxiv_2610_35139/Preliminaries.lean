module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Defs
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Papers.arxiv_2610_35139.PeriodicDensity

/-!
# Analytic Hypotheses, Multiplicative Weights, and Ideal-Arithmetic Preliminaries

This module supplies the analytic prime-ideal hypotheses, the prime-weighted sum `A_a(x)`, the
multiplicative ideal weights `μ_a`, and the Section 2 ideal-arithmetic bridges over a Dedekind
domain `D` (with `Ring.HasFiniteQuotients D` where norms are used).

## Main declarations

- **Analytic prime-ideal hypotheses**: `Papers.arxiv_2610_35139.HasMertensUpper`,
  `Papers.arxiv_2610_35139.hasMertensUpper_def`, `Papers.arxiv_2610_35139.hasMertensUpper_iff`,
  `Papers.arxiv_2610_35139.HasMertensUpper.exists_bound_ge_two`,
  `Papers.arxiv_2610_35139.HasPrimeIdealUpper`,
  `Papers.arxiv_2610_35139.hasPrimeIdealUpper_def`,
  `Papers.arxiv_2610_35139.hasPrimeIdealUpper_iff`,
  `Papers.arxiv_2610_35139.HasPrimeIdealUpper.exists_bound_ge_two`.
- **Prime-weighted sum `A_a(x)`**: `Papers.arxiv_2610_35139.primeWeightedSum`,
  `Papers.arxiv_2610_35139.primeWeightedSum_def`,
  `Papers.arxiv_2610_35139.primeWeightedSum_eq_zero_of_lt_two`,
  `Papers.arxiv_2610_35139.primeWeightedSum_nonneg`,
  `Papers.arxiv_2610_35139.primeWeightedSum_mono`,
  `Papers.arxiv_2610_35139.primeWeightedSum_le_of_le`,
  `Papers.arxiv_2610_35139.primeWeightedSum_le_tsum`.
- **Ideal prime support and multiplicative weights**: `Papers.arxiv_2610_35139.idealPrimeFactors`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_def`,
  `Papers.arxiv_2610_35139.mem_idealPrimeFactors_iff`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_one`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_primeIdealPow`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_pow`,
  `Papers.arxiv_2610_35139.disjoint_idealPrimeFactors_of_isRelPrime`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_mul`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_mul_of_isRelPrime`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_subset_of_dvd`,
  `Papers.arxiv_2610_35139.isRelPrime_coe_iff`,
  `Papers.arxiv_2610_35139.idealMultWeight`, `Papers.arxiv_2610_35139.idealMultWeight_def`,
  `Papers.arxiv_2610_35139.idealMultWeight_one`,
  `Papers.arxiv_2610_35139.idealMultWeight_primeIdealPow`,
  `Papers.arxiv_2610_35139.idealMultWeight_pow`,
  `Papers.arxiv_2610_35139.idealMultWeight_mul_of_isRelPrime`,
  `Papers.arxiv_2610_35139.idealMultWeight_prod`,
  `Papers.arxiv_2610_35139.idealMultWeight_nonneg`,
  `Papers.arxiv_2610_35139.one_le_idealMultWeight`,
  `Papers.arxiv_2610_35139.idealMultWeight_dvd_le`,
  `Papers.arxiv_2610_35139.idealWeightOfFun`, `Papers.arxiv_2610_35139.idealWeightOfFun_def`,
  `Papers.arxiv_2610_35139.idealWeightOfFun_one`,
  `Papers.arxiv_2610_35139.idealWeightOfFun_primeIdealPow`,
  `Papers.arxiv_2610_35139.idealWeightOfFun_pow`,
  `Papers.arxiv_2610_35139.idealWeightOfFun_mul_of_isRelPrime`,
  `Papers.arxiv_2610_35139.idealWeightOfFun_prod`,
  `Papers.arxiv_2610_35139.idealWeightOfFun_nonneg`,
  `Papers.arxiv_2610_35139.one_le_idealWeightOfFun`,
  `Papers.arxiv_2610_35139.idealWeightOfFun_dvd_le`.
- **Ideal-arithmetic divisibility bridges**: `Papers.arxiv_2610_35139.ideal_gcd_eq_sup`,
  `Papers.arxiv_2610_35139.ideal_lcm_eq_inf`, `Papers.arxiv_2610_35139.coveringLcm_dvd_iff`.

## Source correspondence

- `arXiv:2610.35139`:
  - Section 1 (`\eqref{eq:MertensUpper}`, `\eqref{eq:AaDef}`, `\eqref{eq:muaDefIntro}`,
    `\eqref{eq:primeIdealUpper}`): `HasMertensUpper`, `HasPrimeIdealUpper`, `primeWeightedSum`,
    `idealMultWeight`, `idealWeightOfFun`.
  - Section 2 (`\label{sec:prelim}` ideal gcd/lcm conventions): `ideal_gcd_eq_sup`,
    `ideal_lcm_eq_inf`, `coveringLcm_dvd_iff`.
  - Section 5 (`\label{sec:axiomA}` general prime-indexed weight `μ_a(p^r) = 1 + a_p`):
    `idealMultWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35139

open IsDedekindDomain PaperLib.IsDedekindDomain

open Filter
open scoped Asymptotics nonZeroDivisors

/-! ### Analytic prime-ideal hypotheses -/

section AnalyticHypotheses

section Defs

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The Mertens-type prime reciprocal upper bound for `D`: there exists a constant `C_D` such
that `∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C_D` for all
sufficiently large `x`. -/
def HasMertensUpper : Prop :=
  ∃ C_D : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
    ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C_D

/-- Definitional equality for `Papers.arxiv_2610_35139.HasMertensUpper`. -/
theorem hasMertensUpper_def :
    HasMertensUpper D =
      (∃ C_D : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
        ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C_D) :=
  rfl

/-- Characterization of `Papers.arxiv_2610_35139.HasMertensUpper`. -/
@[simp, grind =]
theorem hasMertensUpper_iff :
    HasMertensUpper D ↔
      ∃ C_D : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
        ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C_D :=
  Iff.rfl

/-- The Chebyshev-type prime-ideal upper bound for `D`: `primeCount D x = O(x / Real.log x)` as
`x → ∞`. -/
def HasPrimeIdealUpper : Prop :=
  (fun x : ℝ ↦ (primeCount D x : ℝ)) =O[Filter.atTop] fun x ↦ x / Real.log x

/-- Definitional equality for `Papers.arxiv_2610_35139.HasPrimeIdealUpper`. -/
theorem hasPrimeIdealUpper_def :
    HasPrimeIdealUpper D =
      ((fun x : ℝ ↦ (primeCount D x : ℝ)) =O[Filter.atTop] fun x ↦ x / Real.log x) :=
  rfl

/-- Characterization of `Papers.arxiv_2610_35139.HasPrimeIdealUpper`. -/
@[simp, grind =]
theorem hasPrimeIdealUpper_iff :
    HasPrimeIdealUpper D ↔
      (fun x : ℝ ↦ (primeCount D x : ℝ)) =O[Filter.atTop] fun x ↦ x / Real.log x :=
  Iff.rfl

end Defs

section Bounds

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Upgrading `HasMertensUpper D` from an asymptotic bound to a uniform bound valid for every
`x ≥ 2`. -/
theorem HasMertensUpper.exists_bound_ge_two (h : HasMertensUpper D) :
    ∃ C_D : ℝ, ∀ x : ℝ, 2 ≤ x →
      ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C_D := by
  obtain ⟨C₀, hC₀⟩ := (hasMertensUpper_iff D).mp h
  rw [eventually_atTop] at hC₀
  obtain ⟨X₀, hX₀⟩ := hC₀
  let Y : ℝ := max X₀ 2
  let S_Y : ℝ := ∑ P ∈ primesLE D Y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹
  refine ⟨max C₀ (S_Y - Real.log (Real.log 2)), fun x hx ↦ ?_⟩
  rcases le_or_gt Y x with hYx | hxY
  · exact (hX₀ x ((le_max_left X₀ 2).trans hYx)).trans (add_le_add_right (le_max_left _ _) _)
  · have hsum : ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ S_Y :=
      Finset.sum_le_sum_of_subset_of_nonneg (primesLE_mono D hxY.le) fun _ _ _ ↦ by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
    have hll : Real.log (Real.log 2) ≤ Real.log (Real.log x) := Real.log_le_log hlog2 hlogx
    have hconst : S_Y - Real.log (Real.log 2) ≤ max C₀ (S_Y - Real.log (Real.log 2)) :=
      le_max_right _ _
    linarith

/-- Upgrading `HasPrimeIdealUpper D` from an asymptotic big-`O` bound to an explicit positive
constant valid for every `x ≥ 2`. -/
theorem HasPrimeIdealUpper.exists_bound_ge_two (h : HasPrimeIdealUpper D) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → (primeCount D x : ℝ) ≤ C * (x / Real.log x) := by
  obtain ⟨c, hc0, hc⟩ := ((hasPrimeIdealUpper_iff D).mp h).exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hc
  obtain ⟨X₀, hX₀⟩ := hc
  let Y : ℝ := max X₀ 2
  have hY2 : 2 ≤ Y := le_max_right X₀ 2
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  let C₁ : ℝ := (primeCount D Y : ℝ) * (Real.log Y / 2)
  refine ⟨max c C₁, lt_max_of_lt_left hc0, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_div_pos : 0 < x / Real.log x := div_pos (by linarith) hlogx_pos
  rcases le_or_gt Y x with hYx | hxY
  · have hbound := hX₀ x ((le_max_left X₀ 2).trans hYx)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hx_div_pos.le] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left c C₁) hx_div_pos.le)
  · have hcnt : (primeCount D x : ℝ) ≤ (primeCount D Y : ℝ) := by
      exact_mod_cast primeCount_mono D hxY.le
    have hlog_le : Real.log x ≤ Real.log Y := Real.log_le_log (by linarith) hxY.le
    have hratio : 2 / Real.log Y ≤ x / Real.log x := by
      calc 2 / Real.log Y ≤ x / Real.log Y := by gcongr
        _ ≤ x / Real.log x := by gcongr
    have hmul : (1 : ℝ) ≤ (Real.log Y / 2) * (x / Real.log x) := by
      calc (1 : ℝ) = (Real.log Y / 2) * (2 / Real.log Y) := by
            have hne : Real.log Y ≠ 0 := hlogY.ne'
            field_simp
        _ ≤ (Real.log Y / 2) * (x / Real.log x) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
    calc (primeCount D x : ℝ)
        ≤ (primeCount D Y : ℝ) * 1 := by simpa using hcnt
      _ ≤ (primeCount D Y : ℝ) * ((Real.log Y / 2) * (x / Real.log x)) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = C₁ * (x / Real.log x) := by ring
      _ ≤ max c C₁ * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (le_max_right c C₁) hx_div_pos.le

end Bounds

end AnalyticHypotheses

/-! ### Prime-weighted sum `A_a(x)` -/

section PrimeWeightedSum

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The prime-weighted reciprocal sum `A_a(x) = ∑_{N(p) ≤ x} a(N(p)) / N(p)` over height-one
prime ideals of `D`. -/
noncomputable def primeWeightedSum (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ P ∈ primesLE D x, a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)

/-- Definitional equality for `Papers.arxiv_2610_35139.primeWeightedSum`. -/
theorem primeWeightedSum_def (a : ℝ → ℝ) (x : ℝ) :
    primeWeightedSum D a x =
      ∑ P ∈ primesLE D x, a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) :=
  rfl

/-- Below `2`, no height-one prime ideal has norm at most `x`, so `primeWeightedSum D a x = 0`. -/
theorem primeWeightedSum_eq_zero_of_lt_two (a : ℝ → ℝ) {x : ℝ} (hx : x < 2) :
    primeWeightedSum D a x = 0 := by
  rw [primeWeightedSum_def, primesLE_eq_empty_of_lt_two D hx, Finset.sum_empty]

/-- If `a` is nonnegative on `[2, ∞)`, then `primeWeightedSum D a x` is nonnegative. -/
theorem primeWeightedSum_nonneg {a : ℝ → ℝ} (ha : ∀ q ≥ (2 : ℝ), 0 ≤ a q) (x : ℝ) :
    0 ≤ primeWeightedSum D a x :=
  Finset.sum_nonneg fun P _ ↦
    div_nonneg (ha _ (two_le_absNorm_asIdeal_real P)) (Nat.cast_nonneg _)

/-- If `a` is nonnegative on `[2, ∞)`, then `primeWeightedSum D a` is monotone in the cutoff. -/
theorem primeWeightedSum_mono {a : ℝ → ℝ} (ha : ∀ q ≥ (2 : ℝ), 0 ≤ a q) :
    Monotone (primeWeightedSum D a) :=
  fun _ _ hxy ↦ Finset.sum_le_sum_of_subset_of_nonneg (primesLE_mono D hxy) fun P _ _ ↦
    div_nonneg (ha _ (two_le_absNorm_asIdeal_real P)) (Nat.cast_nonneg _)

/-- Pointwise comparison of weight functions on `[2, ∞)` yields the corresponding comparison of
`primeWeightedSum`. -/
theorem primeWeightedSum_le_of_le {a b : ℝ → ℝ} (hab : ∀ q ≥ (2 : ℝ), a q ≤ b q) (x : ℝ) :
    primeWeightedSum D a x ≤ primeWeightedSum D b x :=
  Finset.sum_le_sum fun P _ ↦
    div_le_div_of_nonneg_right (hab _ (two_le_absNorm_asIdeal_real P)) (Nat.cast_nonneg _)

/-- If `a` is nonnegative on `[2, ∞)` and `a(N(p)) / N(p)` is summable over all height-one
primes, then `primeWeightedSum D a x` is bounded above by the full `tsum`. -/
theorem primeWeightedSum_le_tsum {a : ℝ → ℝ} (ha : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (hsum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    (x : ℝ) :
    primeWeightedSum D a x ≤
      ∑' P : HeightOneSpectrum D,
        a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) :=
  hsum.sum_le_tsum (primesLE D x) fun P _ ↦
    div_nonneg (ha _ (two_le_absNorm_asIdeal_real P)) (Nat.cast_nonneg _)

end PrimeWeightedSum

/-! ### Prime support and multiplicative ideal weights -/

section IdealPrimeFactors

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- The finite set of distinct height-one prime ideals dividing a nonzero ideal `I`. -/
noncomputable def idealPrimeFactors (I : (Ideal D)⁰) : Finset (HeightOneSpectrum D) :=
  (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).toFinset

/-- Definitional equality for `Papers.arxiv_2610_35139.idealPrimeFactors`. -/
theorem idealPrimeFactors_def (I : (Ideal D)⁰) :
    idealPrimeFactors I = (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).toFinset :=
  rfl

/-- Membership characterization for `Papers.arxiv_2610_35139.idealPrimeFactors`. -/
@[simp, grind =]
theorem mem_idealPrimeFactors_iff {I : (Ideal D)⁰} {P : HeightOneSpectrum D} :
    P ∈ idealPrimeFactors I ↔ P.asIdeal ∣ (I : Ideal D) := by
  simp [idealPrimeFactors]

/-- The unit ideal has no prime factors. -/
@[simp]
theorem idealPrimeFactors_one : idealPrimeFactors (1 : (Ideal D)⁰) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_
  rw [mem_idealPrimeFactors_iff] at hP
  exact P.prime.not_isUnit (isUnit_of_dvd_one (by simpa using hP))

/-- Any positive power of a height-one prime `P` has prime support `{P}`. -/
theorem idealPrimeFactors_primeIdealPow (P : HeightOneSpectrum D) {k : ℕ} (hk : 0 < k) :
    idealPrimeFactors (P.primeIdealPow k) = {P} := by
  ext Q
  rw [mem_idealPrimeFactors_iff, Finset.mem_singleton, HeightOneSpectrum.coe_primeIdealPow]
  constructor
  · intro hdvd
    exact HeightOneSpectrum.ext
      ((prime_dvd_prime_iff_eq Q.prime P.prime).mp (Q.prime.dvd_of_dvd_pow hdvd))
  · rintro rfl
    exact dvd_pow_self Q.asIdeal hk.ne'

/-- Any positive power of a nonzero ideal has the same prime factors as the ideal itself. -/
theorem idealPrimeFactors_pow (I : (Ideal D)⁰) {k : ℕ} (hk : 0 < k) :
    idealPrimeFactors (I ^ k) = idealPrimeFactors I := by
  ext P
  simp only [mem_idealPrimeFactors_iff, SubmonoidClass.coe_pow]
  exact ⟨P.prime.dvd_of_dvd_pow, fun h ↦ h.trans (dvd_pow_self (I : Ideal D) hk.ne')⟩

/-- Relatively prime nonzero ideals have disjoint prime-factor sets. -/
theorem disjoint_idealPrimeFactors_of_isRelPrime {I J : (Ideal D)⁰}
    (hIJ : IsRelPrime (I : Ideal D) (J : Ideal D)) :
    Disjoint (idealPrimeFactors I) (idealPrimeFactors J) := by
  rw [Finset.disjoint_left]
  intro P hPI hPJ
  rw [mem_idealPrimeFactors_iff] at hPI hPJ
  exact P.prime.not_isUnit (hIJ hPI hPJ)

/-- The prime factors of a product of nonzero ideals are the union of their prime factors. -/
theorem idealPrimeFactors_mul [DecidableEq (HeightOneSpectrum D)] (I J : (Ideal D)⁰) :
    idealPrimeFactors (I * J) = idealPrimeFactors I ∪ idealPrimeFactors J := by
  ext P
  simp only [mem_idealPrimeFactors_iff, Finset.mem_union, Submonoid.coe_mul]
  exact P.prime.dvd_mul

/-- Relatively prime nonzero ideals have disjoint prime-factor sets whose union is the prime-factor
set of their product. -/
theorem idealPrimeFactors_mul_of_isRelPrime [DecidableEq (HeightOneSpectrum D)]
    {I J : (Ideal D)⁰} (hIJ : IsRelPrime (I : Ideal D) (J : Ideal D)) :
    Disjoint (idealPrimeFactors I) (idealPrimeFactors J) ∧
      idealPrimeFactors (I * J) = idealPrimeFactors I ∪ idealPrimeFactors J :=
  ⟨disjoint_idealPrimeFactors_of_isRelPrime hIJ, idealPrimeFactors_mul I J⟩

/-- Divisibility of nonzero ideals induces inclusion of their prime-factor sets. -/
theorem idealPrimeFactors_subset_of_dvd {I J : (Ideal D)⁰}
    (hIJ : (I : Ideal D) ∣ (J : Ideal D)) :
    idealPrimeFactors I ⊆ idealPrimeFactors J := by
  intro P hP
  rw [mem_idealPrimeFactors_iff] at hP ⊢
  exact hP.trans hIJ

/-- Relative primality in `(Ideal D)⁰` coincides with relative primality of the underlying
ideals in `Ideal D`. -/
theorem isRelPrime_coe_iff {I J : (Ideal D)⁰} :
    IsRelPrime (I : Ideal D) (J : Ideal D) ↔ IsRelPrime I J := by
  constructor
  · intro h d hdI hdJ
    obtain ⟨a, ha⟩ := hdI
    obtain ⟨b, hb⟩ := hdJ
    have hu : IsUnit (d : Ideal D) :=
      h ⟨(a : Ideal D), by simpa using congrArg Subtype.val ha⟩
        ⟨(b : Ideal D), by simpa using congrArg Subtype.val hb⟩
    rw [Ideal.isUnit_iff, ← Ideal.one_eq_top] at hu
    have hd1 : d = 1 := Subtype.ext hu
    simp [hd1]
  · intro h d hdI hdJ
    obtain ⟨a, ha⟩ := hdI
    obtain ⟨b, hb⟩ := hdJ
    have hd0 : d ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero I (by simp [ha, h0])
    have ha0 : a ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero I (by simp [ha, h0])
    have hb0 : b ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero J (by simp [hb, h0])
    let d₀ : (Ideal D)⁰ := ⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩
    let a₀ : (Ideal D)⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩
    let b₀ : (Ideal D)⁰ := ⟨b, mem_nonZeroDivisors_of_ne_zero hb0⟩
    have hu : IsUnit d₀ := h ⟨a₀, Subtype.ext ha⟩ ⟨b₀, Subtype.ext hb⟩
    exact hu.map (Ideal D)⁰.subtype

end IdealPrimeFactors

section IdealMultWeight

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- The multiplicative ideal weight `μ_w(I) = ∏_{p ∣ I} (1 + w(p))` determined by a prime-ideal
weight `w : HeightOneSpectrum D → ℝ`. -/
noncomputable def idealMultWeight (w : HeightOneSpectrum D → ℝ) (I : (Ideal D)⁰) : ℝ :=
  ∏ P ∈ idealPrimeFactors I, (1 + w P)

/-- Definitional equality for `Papers.arxiv_2610_35139.idealMultWeight`. -/
theorem idealMultWeight_def (w : HeightOneSpectrum D → ℝ) (I : (Ideal D)⁰) :
    idealMultWeight w I = ∏ P ∈ idealPrimeFactors I, (1 + w P) :=
  rfl

/-- At the unit ideal, `idealMultWeight` equals `1`. -/
@[simp]
theorem idealMultWeight_one (w : HeightOneSpectrum D → ℝ) :
    idealMultWeight w (1 : (Ideal D)⁰) = 1 := by
  rw [idealMultWeight_def, idealPrimeFactors_one, Finset.prod_empty]

/-- On a positive prime power `P ^ k` (`k ≥ 1`), `idealMultWeight w (P.primeIdealPow k) =
1 + w P`. -/
theorem idealMultWeight_primeIdealPow (w : HeightOneSpectrum D → ℝ) (P : HeightOneSpectrum D)
    {k : ℕ} (hk : 0 < k) :
    idealMultWeight w (P.primeIdealPow k) = 1 + w P := by
  rw [idealMultWeight_def, idealPrimeFactors_primeIdealPow P hk, Finset.prod_singleton]

/-- Raising a nonzero ideal to a positive power leaves `idealMultWeight` unchanged. -/
theorem idealMultWeight_pow (w : HeightOneSpectrum D → ℝ) (I : (Ideal D)⁰) {k : ℕ}
    (hk : 0 < k) :
    idealMultWeight w (I ^ k) = idealMultWeight w I := by
  rw [idealMultWeight_def, idealMultWeight_def, idealPrimeFactors_pow I hk]

/-- Multiplicativity of `idealMultWeight` on relatively prime nonzero ideals. -/
theorem idealMultWeight_mul_of_isRelPrime (w : HeightOneSpectrum D → ℝ) {I J : (Ideal D)⁰}
    (hIJ : IsRelPrime (I : Ideal D) (J : Ideal D)) :
    idealMultWeight w (I * J) = idealMultWeight w I * idealMultWeight w J := by
  classical
  obtain ⟨hdisj, hunion⟩ := idealPrimeFactors_mul_of_isRelPrime hIJ
  rw [idealMultWeight_def, idealMultWeight_def, idealMultWeight_def, hunion,
    Finset.prod_union hdisj]

/-- Multiplicativity of `idealMultWeight` over finite pairwise relatively prime products. -/
theorem idealMultWeight_prod (w : HeightOneSpectrum D → ℝ) {ι : Type*} (s : Finset ι)
    (g : ι → (Ideal D)⁰)
    (hs : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (g i : Ideal D) (g j : Ideal D)) :
    idealMultWeight w (∏ i ∈ s, g i) = ∏ i ∈ s, idealMultWeight w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hrel : IsRelPrime ((g i : Ideal D)) ((∏ j ∈ s, g j : (Ideal D)⁰) : Ideal D) := by
      rw [Submonoid.coe_finsetProd]
      exact IsRelPrime.prod_right fun j hj ↦
        hs (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hi (h ▸ hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      idealMultWeight_mul_of_isRelPrime w hrel,
      ih (hs.mono (by rw [Finset.coe_insert]; exact Set.subset_insert i s))]

/-- If `0 ≤ w P` for every height-one prime `P`, then `idealMultWeight w I ≥ 1`. -/
theorem one_le_idealMultWeight {w : HeightOneSpectrum D → ℝ} (hw : ∀ P, 0 ≤ w P)
    (I : (Ideal D)⁰) :
    1 ≤ idealMultWeight w I :=
  Finset.one_le_prod₀ fun P _ ↦ le_add_of_nonneg_right (hw P)

/-- If `0 ≤ w P` for every height-one prime `P`, then `idealMultWeight w I` is nonnegative. -/
theorem idealMultWeight_nonneg {w : HeightOneSpectrum D → ℝ} (hw : ∀ P, 0 ≤ w P)
    (I : (Ideal D)⁰) :
    0 ≤ idealMultWeight w I :=
  zero_le_one.trans (one_le_idealMultWeight hw I)

/-- Monotonicity of `idealMultWeight` under ideal divisibility for nonnegative prime weights. -/
theorem idealMultWeight_dvd_le {w : HeightOneSpectrum D → ℝ} (hw : ∀ P, 0 ≤ w P)
    {I J : (Ideal D)⁰} (hIJ : (I : Ideal D) ∣ (J : Ideal D)) :
    idealMultWeight w I ≤ idealMultWeight w J :=
  Finset.prod_le_prod_of_subset_of_one_le₀ (idealPrimeFactors_subset_of_dvd hIJ)
    (fun P _ ↦ add_nonneg zero_le_one (hw P))
    fun P _ _ ↦ le_add_of_nonneg_right (hw P)

end IdealMultWeight

section IdealWeightOfFun

section Base

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

variable (D) in
/-- The multiplicative ideal weight `μ_a` induced by a norm-dependent function `a : ℝ → ℝ`,
satisfying `μ_a(p^r) = 1 + a(N(p))` for every `r ≥ 1`. -/
noncomputable def idealWeightOfFun (a : ℝ → ℝ) (I : (Ideal D)⁰) : ℝ :=
  idealMultWeight (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) I

/-- Definitional equality for `Papers.arxiv_2610_35139.idealWeightOfFun`. -/
theorem idealWeightOfFun_def (a : ℝ → ℝ) (I : (Ideal D)⁰) :
    idealWeightOfFun D a I = idealMultWeight (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) I :=
  rfl

/-- At the unit ideal, `idealWeightOfFun` equals `1`. -/
@[simp]
theorem idealWeightOfFun_one (a : ℝ → ℝ) :
    idealWeightOfFun D a (1 : (Ideal D)⁰) = 1 :=
  idealMultWeight_one _

/-- On a positive prime power `P ^ k` (`k ≥ 1`), `idealWeightOfFun D a (P.primeIdealPow k) =
1 + a (Ideal.absNorm P.asIdeal : ℝ)`. -/
theorem idealWeightOfFun_primeIdealPow (a : ℝ → ℝ) (P : HeightOneSpectrum D) {k : ℕ}
    (hk : 0 < k) :
    idealWeightOfFun D a (P.primeIdealPow k) = 1 + a (Ideal.absNorm P.asIdeal : ℝ) :=
  idealMultWeight_primeIdealPow _ P hk

/-- Raising a nonzero ideal to a positive power leaves `idealWeightOfFun` unchanged. -/
theorem idealWeightOfFun_pow (a : ℝ → ℝ) (I : (Ideal D)⁰) {k : ℕ} (hk : 0 < k) :
    idealWeightOfFun D a (I ^ k) = idealWeightOfFun D a I :=
  idealMultWeight_pow _ I hk

/-- Multiplicativity of `idealWeightOfFun` on relatively prime nonzero ideals. -/
theorem idealWeightOfFun_mul_of_isRelPrime (a : ℝ → ℝ) {I J : (Ideal D)⁰}
    (hIJ : IsRelPrime (I : Ideal D) (J : Ideal D)) :
    idealWeightOfFun D a (I * J) = idealWeightOfFun D a I * idealWeightOfFun D a J :=
  idealMultWeight_mul_of_isRelPrime _ hIJ

/-- Multiplicativity of `idealWeightOfFun` over finite pairwise relatively prime products. -/
theorem idealWeightOfFun_prod (a : ℝ → ℝ) {ι : Type*} (s : Finset ι) (g : ι → (Ideal D)⁰)
    (hs : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (g i : Ideal D) (g j : Ideal D)) :
    idealWeightOfFun D a (∏ i ∈ s, g i) = ∏ i ∈ s, idealWeightOfFun D a (g i) :=
  idealMultWeight_prod _ s g hs

end Base

section FiniteQuotients

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- If `a` is nonnegative on `[2, ∞)`, then `1 ≤ idealWeightOfFun D a I`. -/
theorem one_le_idealWeightOfFun {a : ℝ → ℝ} (ha : ∀ q ≥ (2 : ℝ), 0 ≤ a q) (I : (Ideal D)⁰) :
    1 ≤ idealWeightOfFun D a I :=
  one_le_idealMultWeight (fun P ↦ ha _ (two_le_absNorm_asIdeal_real P)) I

/-- If `a` is nonnegative on `[2, ∞)`, then `idealWeightOfFun D a I` is nonnegative. -/
theorem idealWeightOfFun_nonneg {a : ℝ → ℝ} (ha : ∀ q ≥ (2 : ℝ), 0 ≤ a q) (I : (Ideal D)⁰) :
    0 ≤ idealWeightOfFun D a I :=
  idealMultWeight_nonneg (fun P ↦ ha _ (two_le_absNorm_asIdeal_real P)) I

/-- Monotonicity of `idealWeightOfFun` under ideal divisibility when `a` is nonnegative on
`[2, ∞)`. -/
theorem idealWeightOfFun_dvd_le {a : ℝ → ℝ} (ha : ∀ q ≥ (2 : ℝ), 0 ≤ a q) {I J : (Ideal D)⁰}
    (hIJ : (I : Ideal D) ∣ (J : Ideal D)) :
    idealWeightOfFun D a I ≤ idealWeightOfFun D a J :=
  idealMultWeight_dvd_le (fun P ↦ ha _ (two_le_absNorm_asIdeal_real P)) hIJ

end FiniteQuotients

end IdealWeightOfFun

/-! ### Ideal-arithmetic divisibility bridges -/

section IdealArithmeticBridges

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- In a Dedekind domain, the ideal sum `I ⊔ J` is the greatest common divisor of `I` and `J`
with respect to ideal divisibility (`I ∣ J ↔ J ≤ I`). -/
theorem ideal_gcd_eq_sup (I J : Ideal D) :
    I ⊔ J ∣ I ∧ I ⊔ J ∣ J ∧ ∀ K : Ideal D, K ∣ I → K ∣ J → K ∣ I ⊔ J := by
  refine ⟨Ideal.dvd_iff_le.mpr le_sup_left, Ideal.dvd_iff_le.mpr le_sup_right, ?_⟩
  intro K hKI hKJ
  exact Ideal.dvd_iff_le.mpr (sup_le (Ideal.dvd_iff_le.mp hKI) (Ideal.dvd_iff_le.mp hKJ))

/-- In a Dedekind domain, the ideal intersection `I ⊓ J` is the least common multiple of `I` and
`J` with respect to ideal divisibility (`I ∣ J ↔ J ≤ I`). -/
theorem ideal_lcm_eq_inf (I J : Ideal D) :
    I ∣ I ⊓ J ∧ J ∣ I ⊓ J ∧ ∀ K : Ideal D, I ∣ K → J ∣ K → I ⊓ J ∣ K := by
  refine ⟨Ideal.dvd_iff_le.mpr inf_le_left, Ideal.dvd_iff_le.mpr inf_le_right, ?_⟩
  intro K hIK hJK
  exact Ideal.dvd_iff_le.mpr (le_inf (Ideal.dvd_iff_le.mp hIK) (Ideal.dvd_iff_le.mp hJK))

/-- Divisibility characterization for the covering lcm `coveringLcm I`: `(coveringLcm I : Ideal D)`
divides `K` if and only if each `(I l : Ideal D)` divides `K`. -/
theorem coveringLcm_dvd_iff {Λ : Type*} [Finite Λ] (I : Λ → (Ideal D)⁰) (K : Ideal D) :
    (coveringLcm I : Ideal D) ∣ K ↔ ∀ l : Λ, (I l : Ideal D) ∣ K := by
  simp only [Ideal.dvd_iff_le, le_coveringLcm_iff]

end IdealArithmeticBridges

end Papers.arxiv_2610_35139
