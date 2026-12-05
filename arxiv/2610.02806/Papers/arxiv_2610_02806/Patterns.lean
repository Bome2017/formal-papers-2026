module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "The
   Wang--Sun Sum over Affine Derangements", arXiv:2610.02806, https://arxiv.org/abs/2610.02806.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.02806/README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2610_02806.CotangentEvaluation
public import Papers.arxiv_2610_02806.Defs
public import Papers.arxiv_2610_02806.SignsAndCounts
public import Papers.arxiv_2610_02806.SubgroupsAndReduction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Arithmetic and Sign Patterns of the Affine Wang--Sun Sum

This module formalizes Section 8 of Agustín-Aquino's paper on the Wang--Sun sum over affine
derangements: integrality of `S_{2^ℓ}` for `ℓ ≥ 1`, exact denominator `p` for `S_{2p}` when
`p > 3` is prime (via polynomial/power-series logarithm splitting and Newton--Girard), the
alternating sign lemma for `C_{2m}`, and the alternating sign theorem for `S_n` at even `n ≥ 6`.

## Main declarations

- `ckCoeff_two_pow_isInt`, `cotPowSumRat_two_pow_isInt`, `cotSumRat_two_pow_isInt`,
  `wangSunSumRat_two_pow_isInt`, `wangSunSumRat_two_pow_den_eq_one`, `wangSunSum_two_pow_isInt`:
  integrality of `ckCoeff (2 ^ k) j`, `cotPowSumRat m (2 ^ k)`, `cotSumRat (2 ^ ℓ)`, and
  `wangSunSum (2 ^ ℓ)` (`1 ≤ ℓ`).
- `cotPowSumRat_two_mul_sub_isInt`, `wangSunSumRat_two_mul_prime_den`,
  `wangSunSum_two_mul_prime_den`: integrality of `cotPowSumRat k (2 * p) - cotPowSumRat k p` and
  the exact prime denominator `(wangSunSumRat (2 * p)).den = p` for prime `p > 3`.
- `cotSumReal_two_eq_zero`, `cotSumReal_two_mul_pos_or_neg`, `cotSumReal_two_mul_sign`:
  vanishing `cotSumReal 2 = 0` and alternating sign `Real.sign (cotSumReal (2 * m)) = (-1)^(m+1)`
  for `2 ≤ m`.
- `wangSunSumRat_sign`, `wangSunSum_sign`: alternating sign
  `Real.sign (wangSunSum n).re = (-1) ^ (n / 2 + 1)` for every even `n ≥ 6`.

## Source correspondence

Formalizes Section 8 (lines 555--800) of Octavio A. Agustín-Aquino, *The Wang--Sun Sum over
Affine Derangements* (`arXiv:2610.02806`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2610_02806

open Polynomial
open scoped PowerSeries

/-! ### Shared arithmetic and integrality helpers -/

private lemma exists_intCast_sum {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩

private lemma localCount_self {n : ℕ} (hn : 0 < n) : localCount n n = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [localCount_eq_card]
  have hset : (Finset.univ.filter fun v : (ZMod n)ˣ ↦ sigmaParam n v = n) = {1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      rw [sigmaParam_def] at h
      have hdvd : n ∣ ((1 : ZMod n) - v).val := by
        calc n = Nat.gcd ((1 : ZMod n) - v).val n := h.symm
          _ ∣ ((1 : ZMod n) - v).val := Nat.gcd_dvd_left _ _
      have h0 : ((1 : ZMod n) - v).val = 0 := by
        rcases eq_or_ne ((1 : ZMod n) - v).val 0 with hv | hv
        · exact hv
        · exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv) (ZMod.val_lt _))
      exact Units.ext (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
    · rintro rfl; exact sigmaParam_one n
  rw [hset, Finset.card_singleton]

private theorem cotSumRat_two_eq_zero : cotSumRat 2 = 0 := by
  rw [cotSumRat_def]
  have h1 : cotPowSumRat 2 1 = 0 := by rw [cotPowSumRat_two_eq (by omega)]; norm_num
  have h2 : cotPowSumRat 2 2 = 0 := by rw [cotPowSumRat_two_eq (by omega)]; norm_num
  rw [show (2 : ℕ) / 2 = 1 by decide, h1, h2]
  norm_num

/-! ### Corollary: Integer values for powers of 2 -/

/-- For every `k j : ℕ`, `ckCoeff (2 ^ k) j` is an integer. -/
theorem ckCoeff_two_pow_isInt (k j : ℕ) : ∃ z : ℤ, ckCoeff (2 ^ k) j = z := by
  rw [ckCoeff_def]
  split_ifs with hj
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨(-1 : ℤ) ^ (j / 2) * ((1 : ℕ).choose (j + 1) : ℤ), by simp⟩
    · have hq_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hrec : 2 ^ k * (2 ^ k - 1).choose j = (2 ^ k).choose (j + 1) * (j + 1) := by
        have h := Nat.add_one_mul_choose_eq (2 ^ k - 1) j; rwa [Nat.sub_add_cancel hq_pos] at h
      have hcop : (2 ^ k).Coprime (j + 1) :=
        ((Nat.coprime_two_right.mpr hj.add_one).pow_right k).symm
      obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_right ⟨(2 ^ k - 1).choose j, hrec.symm⟩
      have hq_ne : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
      refine ⟨(-1 : ℤ) ^ (j / 2) * (m : ℤ), ?_⟩
      rw [hm, Nat.cast_mul, mul_div_cancel_left₀ _ hq_ne]; push_cast; rfl
  · exact ⟨0, by simp⟩

/-- For every `k m : ℕ`, `cotPowSumRat m (2 ^ k)` is an integer. -/
theorem cotPowSumRat_two_pow_isInt (k m : ℕ) : ∃ z : ℤ, cotPowSumRat m (2 ^ k) = z := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨((2 ^ k - 1 : ℕ) : ℤ), by simp⟩
    · by_cases hm : Even m
      · obtain ⟨r, hr⟩ := hm
        have hr1 : 1 ≤ r := by omega
        rw [show m = 2 * r by omega, cotPowSumRat_two_mul hr1 (2 ^ k)]
        obtain ⟨zc, hzc⟩ := ckCoeff_two_pow_isInt k (2 * r)
        obtain ⟨zs, hzs⟩ := exists_intCast_sum (Finset.Ico 1 r)
          (fun j ↦ ckCoeff (2 ^ k) (2 * r - 2 * j) * cotPowSumRat (2 * j) (2 ^ k))
          fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            obtain ⟨za, hza⟩ := ckCoeff_two_pow_isInt k (2 * r - 2 * j)
            obtain ⟨zb, hzb⟩ := ih (2 * j) (by omega)
            exact ⟨za * zb, by rw [hza, hzb, Int.cast_mul]⟩
        refine ⟨-((2 * r : ℕ) : ℤ) * zc - zs, ?_⟩
        rw [hzc, hzs]; push_cast; ring
      · exact ⟨0, by rw [cotPowSumRat_of_odd (Nat.not_even_iff_odd.mp hm), Int.cast_zero]⟩

/-- For every `ℓ : ℕ`, `cotSumRat (2 ^ ℓ)` is an integer. -/
theorem cotSumRat_two_pow_isInt (ℓ : ℕ) : ∃ z : ℤ, cotSumRat (2 ^ ℓ) = z := by
  rw [cotSumRat_def]
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · refine ⟨0, ?_⟩
    rw [pow_zero, show (1 : ℕ) / 2 = 0 by decide, cotPowSumRat_of_odd odd_one 0,
      cotPowSumRat_of_odd odd_one 1]
    norm_num
  · have hdiv : 2 ^ ℓ / 2 = 2 ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
      exact Nat.mul_div_right _ zero_lt_two
    obtain ⟨z1, hz1⟩ := cotPowSumRat_two_pow_isInt (ℓ - 1) (2 ^ ℓ)
    obtain ⟨z2, hz2⟩ := cotPowSumRat_two_pow_isInt ℓ (2 ^ ℓ)
    refine ⟨(-1 : ℤ) ^ (2 ^ ℓ / 2) * (2 * z1 - z2), ?_⟩
    rw [hdiv, hz1, hz2]; push_cast; rfl

/-- Corollary (Integer values, rational form): for every `ℓ : ℕ`, `wangSunSumRat (2 ^ ℓ)` is an
integer. -/
theorem wangSunSumRat_two_pow_isInt (ℓ : ℕ) : ∃ z : ℤ, wangSunSumRat (2 ^ ℓ) = z := by
  rw [wangSunSumRat_def]
  refine exists_intCast_sum (R := ℚ) ((2 ^ ℓ).divisors.filter Even) _ fun σ hσ ↦ ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hσ
  obtain ⟨a, ha_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hσ.1.1
  by_cases hev : Even (2 ^ ℓ / 2 ^ a)
  · refine ⟨epsSign (2 ^ ℓ) (2 ^ a) * (localCount (2 ^ ℓ) (2 ^ a) : ℤ) *
        ((2 ^ ℓ / 2 ^ a : ℕ) : ℤ) * (-1), ?_⟩
    rw [ite_eq_left hev]; push_cast; rfl
  · have ha_eq : a = ℓ := by
      by_contra hne
      have hdiv_pow : 2 ^ ℓ / 2 ^ a = 2 ^ (ℓ - a) := Nat.pow_div ha_le zero_lt_two
      exact hev (by rw [hdiv_pow]; exact even_two.pow_of_ne_zero (by omega))
    rw [ha_eq]
    obtain ⟨zc, hzc⟩ := cotSumRat_two_pow_isInt ℓ
    refine ⟨epsSign (2 ^ ℓ) (2 ^ ℓ) * (localCount (2 ^ ℓ) (2 ^ ℓ) : ℤ) *
        ((2 ^ ℓ / 2 ^ ℓ : ℕ) : ℤ) * zc, ?_⟩
    rw [ite_eq_right (by rwa [ha_eq] at hev), hzc]; push_cast; rfl

/-- Corollary (Integer values, denominator form): for every `ℓ : ℕ`,
`(wangSunSumRat (2 ^ ℓ)).den = 1`. -/
theorem wangSunSumRat_two_pow_den_eq_one (ℓ : ℕ) : (wangSunSumRat (2 ^ ℓ)).den = 1 := by
  obtain ⟨z, hz⟩ := wangSunSumRat_two_pow_isInt ℓ
  rw [hz, Rat.den_intCast]

/-- Corollary (Integer values, complex sum): for `ℓ ≥ 1`, `wangSunSum (2 ^ ℓ)` is an integer. -/
theorem wangSunSum_two_pow_isInt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ z : ℤ, wangSunSum (2 ^ ℓ) = (z : ℂ) := by
  have hev : Even (2 ^ ℓ) := even_two.pow_of_ne_zero (by omega)
  obtain ⟨z, hz⟩ := wangSunSumRat_two_pow_isInt ℓ
  exact ⟨z, by rw [wangSunSum_eq_wangSunSumRat (2 ^ ℓ) hev, hz]; norm_cast⟩

/-! ### Theorem: Prime denominators for `S_{2p}` (`p > 3` prime) -/

private noncomputable def gPolyZ (p : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (p / 2 + 1),
    Polynomial.monomial (p - 2 * k) ((-1 : ℤ) ^ k * (p.choose (2 * k) : ℤ))

private lemma gPolyZ_coeff_top (p : ℕ) : (gPolyZ p).coeff p = 1 := by
  rw [gPolyZ, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k hk hk0; rw [Finset.mem_range] at hk
    split_ifs with hdeg <;> [exact absurd hdeg (by omega); rfl]

private lemma gPolyZ_coeff_eq_zero_of_lt {p d : ℕ} (hd : p < d) : (gPolyZ p).coeff d = 0 := by
  rw [gPolyZ, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with h <;> [exact absurd h (by omega); rfl]

private lemma gPolyZ_natDegree (p : ℕ) : (gPolyZ p).natDegree = p :=
  le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦ gPolyZ_coeff_eq_zero_of_lt hd)
    (Polynomial.le_natDegree_of_ne_zero (by rw [gPolyZ_coeff_top]; exact one_ne_zero))

private lemma gPolyZ_monic (p : ℕ) : (gPolyZ p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, gPolyZ_natDegree, gPolyZ_coeff_top]

private lemma X_add_I_pow_add_X_sub_I_pow (p : ℕ) :
    (Polynomial.X + Polynomial.C Complex.I) ^ p +
        (Polynomial.X - Polynomial.C Complex.I) ^ p =
      Polynomial.C (2 : ℂ) * (gPolyZ p).map (Int.castRingHom ℂ) := by
  rw [show Polynomial.X + Polynomial.C Complex.I = Polynomial.C Complex.I + Polynomial.X from
      add_comm _ _,
    show Polynomial.X - Polynomial.C Complex.I = Polynomial.C (-Complex.I) + Polynomial.X by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, add_comm],
    add_pow, add_pow, ← Finset.sum_add_distrib]
  have hterm :
      (∑ k ∈ Finset.range (p + 1),
        ((Polynomial.C Complex.I) ^ k * Polynomial.X ^ (p - k) * (p.choose k : ℂ[X]) +
         (Polynomial.C (-Complex.I)) ^ k * Polynomial.X ^ (p - k) * (p.choose k : ℂ[X]))) =
      ∑ k ∈ Finset.range (p + 1),
        Polynomial.C (Complex.I ^ k + (-Complex.I) ^ k) *
          (Polynomial.C (p.choose k : ℂ) * Polynomial.X ^ (p - k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← add_mul, ← add_mul, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_add,
        ← Polynomial.C_eq_natCast]; ring
  rw [hterm, ← Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1)) Even]
  have hodd_zero :
      (∑ k ∈ (Finset.range (p + 1)).filter (fun k ↦ ¬ Even k),
        Polynomial.C (Complex.I ^ k + (-Complex.I) ^ k) *
          (Polynomial.C (p.choose k : ℂ) * Polynomial.X ^ (p - k))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [(Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2).neg_pow, add_neg_cancel,
        Polynomial.C_0, zero_mul]
  rw [hodd_zero, add_zero, gPolyZ, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun k ↦ k / 2) (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; obtain ⟨j, rfl⟩ := hk.2
    rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, even_two_mul j⟩
  · intro k hk; exact Nat.two_mul_div_two_of_even (Finset.mem_filter.mp hk).2
  · intro j _; exact Nat.mul_div_right j zero_lt_two
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hj2 : 2 * (j / 2) = j := Nat.two_mul_div_two_of_even hj.2
    have hpow : Complex.I ^ j + (-Complex.I) ^ j = 2 * (-1 : ℂ) ^ (j / 2) := by
      rw [hj.2.neg_pow]; conv_lhs => rw [← hj2, pow_mul, Complex.I_sq]
      ring
    rw [hpow, hj2, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Polynomial.C_mul]
    ring

private lemma gPolyZ_eval_cot_eq_zero {p r : ℕ} (hp : 1 ≤ p)
    (hr : r ∈ (Finset.Ico 1 (2 * p)).filter Odd) :
    (gPolyZ p).aeval (Real.cot (Real.pi * r / (2 * p))) = 0 := by
  rw [Finset.mem_filter, Finset.mem_Ico] at hr
  let θ : ℝ := Real.pi * r / (2 * p)
  have h2pR : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos (by exact_mod_cast hr.1.1)) h2pR
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ h2pR]
    have hr_lt : (r : ℝ) < 2 * p := by exact_mod_cast hr.1.2
    nlinarith [Real.pi_pos]
  have hsinC_ne : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo ⟨hθ_pos, hθ_lt⟩).ne'
  let x : ℝ := Real.cot θ
  have hx_add : (x : ℂ) + Complex.I = Complex.exp ((θ : ℂ) * Complex.I) / (Real.sin θ : ℂ) := by
    dsimp [x]; rw [Real.cot_eq_cos_div_sin, Complex.exp_ofReal_mul_I, Complex.ofReal_div]
    field_simp [hsinC_ne]
  have hx_sub : (x : ℂ) - Complex.I =
      Complex.exp (-((θ : ℂ) * Complex.I)) / (Real.sin θ : ℂ) := by
    dsimp [x]
    rw [Real.cot_eq_cos_div_sin,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hsinC_ne]; ring
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg_pos : (p : ℂ) * ((θ : ℂ) * Complex.I) = (r : ℂ) * (Real.pi / 2 * Complex.I) := by
    dsimp [θ]; push_cast; field_simp [hp_neC]
  have hexp_pos : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
    rw [show (Real.pi / 2 : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hexp_neg : Complex.exp (-(Real.pi / 2 * Complex.I)) = -Complex.I := by
    rw [show -(Real.pi / 2 * Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]; simp
  have hpows_eq : ((x : ℂ) + Complex.I) ^ p + ((x : ℂ) - Complex.I) ^ p = 0 := by
    rw [hx_add, hx_sub, div_pow, div_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      mul_neg, harg_pos, ← mul_neg, Complex.exp_nat_mul, Complex.exp_nat_mul,
      hexp_pos, hexp_neg, hr.2.neg_pow, neg_div, add_neg_cancel]
  have hevalC := congrArg (Polynomial.eval (x : ℂ)) (X_add_I_pow_add_X_sub_I_pow p)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul] at hevalC
  rw [hpows_eq] at hevalC
  have hmap_eval : ((gPolyZ p).map (algebraMap ℤ ℂ)).eval (x : ℂ) = 0 :=
    (mul_eq_zero.mp hevalC.symm).resolve_left two_ne_zero
  rw [Polynomial.eval_map_algebraMap] at hmap_eval
  have htower : ((gPolyZ p).aeval x : ℂ) = (gPolyZ p).aeval (x : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (gPolyZ p)).symm
  rwa [← htower, Complex.ofReal_eq_zero] at hmap_eval

private lemma injOn_cot_Ico_odd {p : ℕ} (hp : 1 ≤ p) :
    Set.InjOn (fun r : ℕ ↦ Real.cot (Real.pi * r / (2 * p)))
      ((Finset.Ico 1 (2 * p)).filter Odd : Set ℕ) := by
  have h2pR : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
  have hmem : ∀ r, (1 ≤ r ∧ r < 2 * p) → Real.pi * r / (2 * p) ∈ Set.Ioo 0 Real.pi := by
    intro r ⟨h1, h2⟩
    refine ⟨div_pos (mul_pos Real.pi_pos (by exact_mod_cast h1)) h2pR, ?_⟩
    rw [div_lt_iff₀ h2pR]
    have hlt : (r : ℝ) < 2 * p := by exact_mod_cast h2
    nlinarith [Real.pi_pos]
  have harg := strictAntiOn_cot_Ioo.injOn (hmem r₁ hr₁.1) (hmem r₂ hr₂.1) heq
  have hmul := congrArg (· * (2 * (p : ℝ))) harg
  rw [div_mul_cancel₀ _ h2pR.ne', div_mul_cancel₀ _ h2pR.ne'] at hmul
  exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero hmul

private lemma card_filter_odd_Ico (p : ℕ) :
    ((Finset.Ico 1 (2 * p)).filter Odd).card = p := by
  conv_rhs => rw [← Finset.card_range p]
  refine Finset.card_nbij' (fun r ↦ (r - 1) / 2) (fun j ↦ 2 * j + 1) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr
    rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]; dsimp only
    exact ⟨⟨by omega, by omega⟩, odd_two_mul_add_one j⟩
  · intro r hr; rw [Finset.mem_coe, Finset.mem_filter] at hr
    obtain ⟨k, rfl⟩ := hr.2; dsimp only; omega
  · intro j _; dsimp only; omega

private lemma cotPowSum_two_mul_sub_eq_odd_sum (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    cotPowSum k (2 * p) - cotPowSum k p =
      ∑ r ∈ (Finset.Ico 1 (2 * p)).filter Odd, (Real.cot (Real.pi * r / (2 * p))) ^ k := by
  rw [cotPowSum_def, cotPowSum_def]
  let f : ℕ → ℝ := fun r ↦ (Real.cot (Real.pi * r / (2 * p : ℕ))) ^ k
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (2 * p)) Even f
  have heven_bij : (∑ r ∈ Finset.Ico 1 p, (Real.cot (Real.pi * r / p)) ^ k) =
      ∑ r ∈ (Finset.Ico 1 (2 * p)).filter Even, f r := by
    refine Finset.sum_nbij' (fun s ↦ 2 * s) (fun r ↦ r / 2) ?_ ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, even_two_mul s⟩
    · intro r hr; rw [Finset.mem_filter, Finset.mem_Ico] at hr
      obtain ⟨s, rfl⟩ := hr.2; rw [Finset.mem_Ico]; omega
    · intro s _; exact Nat.mul_div_right s zero_lt_two
    · intro r hr; exact Nat.two_mul_div_two_of_even (Finset.mem_filter.mp hr).2
    · intro s _; dsimp [f]; congr 2; push_cast
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hp0]
  have hodd_filter :
      (Finset.Ico 1 (2 * p)).filter (fun r ↦ ¬ Even r) = (Finset.Ico 1 (2 * p)).filter Odd := by
    ext r; simp [Nat.not_even_iff_odd]
  have hsub : (∑ r ∈ Finset.Ico 1 (2 * p), f r) -
      (∑ r ∈ Finset.Ico 1 p, (Real.cot (Real.pi * r / p)) ^ k) =
      ∑ r ∈ (Finset.Ico 1 (2 * p)).filter Odd, f r := by
    rw [heven_bij, ← hodd_filter]; linarith [hsplit]
  simpa [f] using hsub

/-- For any `k : ℕ` and `1 ≤ p`, `cotPowSumRat k (2 * p) - cotPowSumRat k p` is an integer. -/
theorem cotPowSumRat_two_mul_sub_isInt (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ z : ℤ, cotPowSumRat k (2 * p) - cotPowSumRat k p = z := by
  let T : Finset ℕ := (Finset.Ico 1 (2 * p)).filter Odd
  let g : ℕ → ℝ := fun r ↦ Real.cot (Real.pi * r / (2 * p))
  let s : Multiset ℝ := T.val.map g
  have hs_card : s.card = p := by dsimp [s, T]; rw [Multiset.card_map]; exact card_filter_odd_Ico p
  have hfac : (gPolyZ p).map (Int.castRingHom ℝ) =
      ∏ r ∈ T, (Polynomial.X - Polynomial.C (g r)) := by
    let P : ℝ[X] := (gPolyZ p).map (Int.castRingHom ℝ)
    have hP_monic : P.Monic := (gPolyZ_monic p).map (Int.castRingHom ℝ)
    have hP_deg : P.natDegree = p := by
      dsimp [P]; rw [Polynomial.Monic.natDegree_map (gPolyZ_monic p), gPolyZ_natDegree]
    let S : Finset ℝ := T.image g
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injOn (injOn_cot_Ico_odd hp), card_filter_odd_Ico]
    have hS_roots : ∀ x ∈ S, P.eval x = 0 := by
      intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      change ((gPolyZ p).map (algebraMap ℤ ℝ)).eval (Real.cot (Real.pi * r / (2 * p))) = 0
      rw [Polynomial.eval_map_algebraMap]; exact gPolyZ_eval_cot_eq_zero hp hr
    have hP_roots : P.roots = S.val :=
      Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS_roots (by rw [hP_deg, hS_card])
        hP_monic.ne_zero
    have hmul := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (by rw [hP_roots, Finset.card_val, hS_card, hP_deg])
    rw [hP_monic.leadingCoeff, Polynomial.C_1, one_mul, hP_roots] at hmul
    have hprod_eq :
        (S.val.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
          ∏ r ∈ T, (Polynomial.X - Polynomial.C (g r)) := by
      rw [← Finset.prod_eq_multiset_prod, Finset.prod_image]
      exact fun r₁ hr₁ r₂ hr₂ h ↦ injOn_cot_Ico_odd hp hr₁ hr₂ h
    rw [← hprod_eq]; exact hmul.symm
  have hesymm_int : ∀ j : ℕ, ∃ c : ℤ, s.esymm j = c := by
    intro j
    rcases lt_or_ge p j with hpj | hjp
    · exact ⟨0, by rw [Multiset.esymm_of_card_lt (by omega : s.card < j), Int.cast_zero]⟩
    · have hprod_eq : (∏ r ∈ T, (Polynomial.X - Polynomial.C (g r))) =
          (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
        rw [Finset.prod_eq_multiset_prod]; dsimp [s]; rw [Multiset.map_map]; rfl
      have hsum_eq := hfac
      rw [hprod_eq, Multiset.prod_X_sub_X_eq_sum_esymm s, hs_card] at hsum_eq
      have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (p - j)) hsum_eq
      have hrhs :
          (∑ t ∈ Finset.range (p + 1),
            (-1 : ℝ[X]) ^ t * (Polynomial.C (s.esymm t) * Polynomial.X ^ (p - t))).coeff (p - j) =
            (-1 : ℝ) ^ j * s.esymm j := by
        rw [Polynomial.finsetSum_coeff,
          Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
        · rw [show (-1 : ℝ[X]) ^ j = Polynomial.C ((-1 : ℝ) ^ j) by simp, ← mul_assoc,
            ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro t ht htj
          rw [Finset.mem_range] at ht
          rw [show (-1 : ℝ[X]) ^ t = Polynomial.C ((-1 : ℝ) ^ t) by simp, ← mul_assoc,
            ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      rw [Polynomial.coeff_map, eq_intCast, hrhs] at hcoeff
      refine ⟨(-1 : ℤ) ^ j * (gPolyZ p).coeff (p - j), ?_⟩
      calc s.esymm j = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * s.esymm j) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul j).neg_one_pow, one_mul]
        _ = (-1 : ℝ) ^ j * ((gPolyZ p).coeff (p - j) : ℝ) := by rw [← hcoeff]
        _ = ((((-1 : ℤ) ^ j * (gPolyZ p).coeff (p - j) : ℤ) : ℝ)) := by push_cast; rfl
  have hodd_sum_int : ∀ m : ℕ, ∃ z : ℤ, ∑ r ∈ T, (g r) ^ m = z := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨T.card, by simp⟩
      · let f : ↥T → ℝ := fun r ↦ g r.1
        have hng := congrArg (MvPolynomial.aeval f)
          (MvPolynomial.psum_eq_mul_esymm_sub_sum ↥T ℝ m (Nat.pos_of_ne_zero hm0))
        have hpsum : ∀ t : ℕ, MvPolynomial.aeval f (MvPolynomial.psum ↥T ℝ t) =
            ∑ r ∈ T, (g r) ^ t := fun t ↦ by
          rw [MvPolynomial.psum, map_sum]; simp_rw [map_pow, MvPolynomial.aeval_X]
          exact Finset.sum_coe_sort T (fun r ↦ (g r) ^ t)
        have haeval_esymm : ∀ t : ℕ,
            MvPolynomial.aeval f (MvPolynomial.esymm ↥T ℝ t) = s.esymm t := fun t ↦ by
          rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
          have hval := congrArg Finset.val (show (Finset.univ : Finset ↥T).map
            ⟨Subtype.val, Subtype.val_injective⟩ = T by ext r; simp)
          rw [Finset.map_val, Function.Embedding.coeFn_mk] at hval
          congr 1; symm; dsimp [s, f]; nth_rw 1 [← hval]; rw [Multiset.map_map]; rfl
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hpsum,
          haeval_esymm] at hng
        obtain ⟨cm, hcm⟩ := hesymm_int m
        obtain ⟨cs, hcs⟩ := exists_intCast_sum
          ((Finset.antidiagonal m).filter (fun a ↦ a.1 ∈ Set.Ioo 0 m))
          (fun a ↦ (-1 : ℝ) ^ a.1 * s.esymm a.1 * ∑ r ∈ T, (g r) ^ a.2)
          fun a ha ↦ by
            rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
            obtain ⟨ca, hca⟩ := hesymm_int a.1
            obtain ⟨cp, hcp⟩ := ih a.2 (by omega)
            exact ⟨(-1 : ℤ) ^ a.1 * ca * cp, by rw [hca, hcp]; push_cast; rfl⟩
        refine ⟨(-1 : ℤ) ^ (m + 1) * (m : ℤ) * cm - cs, ?_⟩
        rw [hng, hcm, hcs]; push_cast; rfl
  obtain ⟨z, hz⟩ := hodd_sum_int k
  refine ⟨z, Rat.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← cotPowSum_eq_cotPowSumRat k (by omega : 1 ≤ 2 * p),
    ← cotPowSum_eq_cotPowSumRat k hp, cotPowSum_two_mul_sub_eq_odd_sum k hp]
  exact hz

private noncomputable def ePoly (p : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range p, Polynomial.monomial j (ckCoeff p j)

private def ckCoeffInt (p j : ℕ) : ℤ :=
  if Even j then (-1 : ℤ) ^ (j / 2) * ((p.choose (j + 1) / p : ℕ) : ℤ) else 0

private lemma ckCoeffInt_cast_eq {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    (ckCoeffInt p j : ℚ) = ckCoeff p j := by
  rw [ckCoeffInt, ckCoeff_def]
  split_ifs with hev
  · have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by omega)
    have hdiv : ((p.choose (j + 1) / p : ℕ) : ℚ) = (p.choose (j + 1) : ℚ) / p := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero)]; exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hdiv]
  · simp

private noncomputable def bPolyZ (p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (p - 1), Polynomial.monomial j (ckCoeffInt p j)

private lemma coeff_bPolyZ {p j : ℕ} (hj : j < p - 1) :
    (bPolyZ p).coeff j = ckCoeffInt p j := by
  rw [bPolyZ, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  · intro i _ hij; simp [hij]

private lemma coeff_bPolyZ_zero {p : ℕ} (hp3 : 3 < p) : (bPolyZ p).coeff 0 = 1 := by
  rw [coeff_bPolyZ (by omega), ckCoeffInt]
  simp only [show Even 0 from ⟨0, rfl⟩, ↓reduceIte, Nat.zero_div, pow_zero, one_mul, zero_add,
    Nat.choose_one_right]
  rw [Nat.div_self (by omega)]; rfl

private lemma coeff_bPolyZ_one {p : ℕ} (hp3 : 3 < p) : (bPolyZ p).coeff 1 = 0 := by
  rw [coeff_bPolyZ (by omega), ckCoeffInt]; simp

private lemma coeff_bPolyZ_two {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((bPolyZ p).coeff 2 : ℚ) = ckCoeff p 2 := by
  rw [coeff_bPolyZ (by omega), ckCoeffInt_cast_eq hp (by omega)]

private lemma constantCoeff_bPolyZ_coe {p : ℕ} (hp3 : 3 < p) :
    PowerSeries.constantCoeff ((bPolyZ p : ℤ⟦X⟧)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_bPolyZ_zero hp3]

private lemma ePoly_map_real_eq_prod {p : ℕ} (hp : 1 ≤ p) :
    PowerSeries.map (algebraMap ℚ ℝ) (ePoly p : ℚ⟦X⟧) =
      ∏ r ∈ Finset.Ico 1 p,
        (1 + PowerSeries.C (Real.cot (Real.pi * r / p)) * PowerSeries.X) := by
  ext j
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, eq_ratCast]
  have hrhs :
      PowerSeries.coeff j (∏ r ∈ Finset.Ico 1 p,
          (1 + PowerSeries.C (Real.cot (Real.pi * r / p)) * PowerSeries.X)) =
        ∑ t ∈ (Finset.Ico 1 p).powersetCard j, ∏ r ∈ t, Real.cot (Real.pi * r / p) := by
    rw [Finset.prod_one_add, map_sum]
    have hterm : ∀ t ∈ (Finset.Ico 1 p).powerset,
        PowerSeries.coeff j
            (∏ r ∈ t, (PowerSeries.C (Real.cot (Real.pi * r / p)) * PowerSeries.X)) =
          if t.card = j then ∏ r ∈ t, Real.cot (Real.pi * r / p) else 0 := fun t _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, PowerSeries.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
  rw [hrhs, finset_sum_powersetCard_cot_eq_ckCoeff hp j, ePoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hjp : j < p
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hjp)]
    · simp
    · intro i _ hij; simp [hij]
  · rw [Finset.sum_eq_zero]
    · simp [ckCoeff_eq_zero_of_le (by omega : p ≤ j)]
    · intro i hi; rw [Finset.mem_range] at hi; simp [show i ≠ j by omega]

private lemma logOf_finset_prod {A ι : Type*} [CommRing A] [Algebra ℚ A]
    (s : Finset ι) (f : ι → A⟦X⟧) (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.constantCoeff (∏ i ∈ s, f i) = 1 ∧
      PowerSeries.logOf (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.logOf (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hc_prod, hlog_prod⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul, hfa, hc_prod, one_mul,
      PowerSeries.logOf_mul hfa hc_prod, hlog_prod]
    exact ⟨rfl, rfl⟩

private lemma map_logOf_eq {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (h : A →+* B) (f : A⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map h (PowerSeries.logOf f) = PowerSeries.logOf (PowerSeries.map h f) := by
  have hconst_map : PowerSeries.constantCoeff (PowerSeries.map h f) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hf ⊢
    rw [PowerSeries.coeff_map, hf, map_one]
  have hsub : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hsub_map : PowerSeries.HasSubst (PowerSeries.map h f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hconst_map])
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.logOf_eq, PowerSeries.logOf_eq,
    PowerSeries.coeff_subst' hsub, PowerSeries.coeff_subst' hsub_map,
    map_finsum h (PowerSeries.coeff_subst_finite' hsub _ n)]
  refine finsum_congr fun d ↦ ?_
  have h1 : h (PowerSeries.coeff d (PowerSeries.log A)) =
      PowerSeries.coeff d (PowerSeries.log B) := by
    rw [← PowerSeries.coeff_map, PowerSeries.map_log]
  have h2 : h (PowerSeries.coeff n ((f - 1) ^ d)) =
      PowerSeries.coeff n ((PowerSeries.map h f - 1) ^ d) := by
    rw [← PowerSeries.coeff_map, map_pow, map_sub, map_one]
  simp only [smul_eq_mul, map_mul, h1, h2]

private lemma cotPowSumRat_two_mul_prime_eq_coeff_logOf {p : ℕ} (hp : 1 ≤ p) :
    cotPowSumRat (2 * p) p = -(2 * p : ℚ) * PowerSeries.coeff (2 * p)
      (PowerSeries.logOf (ePoly p : ℚ⟦X⟧)) := by
  have hconst_e : PowerSeries.constantCoeff (ePoly p : ℚ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, ePoly,
      Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)]
    · simp [ckCoeff_zero hp]
    · intro i _ hi0; simp [hi0]
  have hlhs : PowerSeries.coeff (2 * p)
      (PowerSeries.map (algebraMap ℚ ℝ) (PowerSeries.logOf (ePoly p : ℚ⟦X⟧))) =
      ((PowerSeries.coeff (2 * p) (PowerSeries.logOf (ePoly p : ℚ⟦X⟧)) : ℚ) : ℝ) := by
    rw [PowerSeries.coeff_map, eq_ratCast]
  have hlog_map := map_logOf_eq (algebraMap ℚ ℝ) (ePoly p : ℚ⟦X⟧) hconst_e
  rw [ePoly_map_real_eq_prod hp, (logOf_finset_prod (Finset.Ico 1 p)
    (fun r ↦ 1 + PowerSeries.C (Real.cot (Real.pi * r / p)) * PowerSeries.X)
    (fun r _ ↦ by simp)).2] at hlog_map
  have hcoeff_real :
      ((PowerSeries.coeff (2 * p) (PowerSeries.logOf (ePoly p : ℚ⟦X⟧)) : ℚ) : ℝ) =
        -((2 * p : ℚ)⁻¹ : ℝ) * cotPowSum (2 * p) p := by
    rw [← hlhs, hlog_map, map_sum, cotPowSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : (1 + PowerSeries.C (Real.cot (Real.pi * r / p)) * PowerSeries.X : ℝ⟦X⟧) =
        1 - PowerSeries.C (-Real.cot (Real.pi * r / p)) * PowerSeries.X := by
      rw [map_neg, neg_mul, sub_neg_eq_add]
    rw [h1, PowerSeries.logOf_one_sub_C_mul_X, PowerSeries.coeff_mk, Algebra.smul_def,
      eq_ratCast, (even_two_mul p).neg_pow]
    push_cast; ring
  rw [cotPowSum_eq_cotPowSumRat (2 * p) hp] at hcoeff_real
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [hcoeff_real]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hpR]

private lemma coeff_logDeriv_map_int {B : ℤ⟦X⟧} (hB : PowerSeries.constantCoeff B = 1) (n : ℕ) :
    ∃ z : ℤ,
      ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1)
          (PowerSeries.logOf (PowerSeries.map (Int.castRingHom ℚ) B)) = z := by
  let Bq : ℚ⟦X⟧ := PowerSeries.map (Int.castRingHom ℚ) B
  have hBq : PowerSeries.constantCoeff Bq = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hB
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [Bq]; rw [hB]; norm_num
  let BinvZ : ℤ⟦X⟧ := PowerSeries.invOfUnit B 1
  have hmulQ : Bq * PowerSeries.map (Int.castRingHom ℚ) BinvZ = 1 := by
    dsimp [Bq]; rw [← map_mul, PowerSeries.mul_invOfUnit B 1 (by simpa using hB), map_one]
  have hinv_eq : Bq⁻¹ = PowerSeries.map (Int.castRingHom ℚ) BinvZ :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (hBq ▸ isUnit_one)).mul_left_cancel
      (by rw [Bq.mul_inv_cancel (by simp [hBq]), hmulQ])
  have hderiv_map : PowerSeries.derivative Bq =
      PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.derivative B) := by
    ext k; simp [Bq, PowerSeries.coeff_derivative]
  have hlogDeriv : PowerSeries.logDeriv Bq =
      PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.derivative B * BinvZ) := by
    rw [PowerSeries.logDeriv_eq_derivative_mul_inv Bq hBq, hderiv_map, hinv_eq, ← map_mul]
  refine ⟨PowerSeries.coeff n (PowerSeries.derivative B * BinvZ), ?_⟩
  have hcoeff := PowerSeries.coeff_logDeriv Bq n
  rw [hlogDeriv, PowerSeries.coeff_map, eq_intCast] at hcoeff
  rw [mul_comm, show ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 by push_cast; ring, ← hcoeff]

private lemma coeff_two_inv_sq_bPolyZ {p : ℕ} (hp3 : 3 < p) :
    let Binv := PowerSeries.invOfUnit (bPolyZ p : ℤ⟦X⟧) 1
    PowerSeries.coeff 0 Binv = 1 ∧ PowerSeries.coeff 1 Binv = 0 ∧
      PowerSeries.coeff 2 Binv = -(bPolyZ p).coeff 2 ∧
      PowerSeries.coeff 2 (Binv * Binv) = -2 * (bPolyZ p).coeff 2 := by
  intro Binv
  let Bz : ℤ⟦X⟧ := (bPolyZ p : ℤ⟦X⟧)
  have hmul : Bz * Binv = 1 := PowerSeries.mul_invOfUnit Bz 1
    (by simpa only [Units.val_one] using constantCoeff_bPolyZ_coe hp3)
  have hb0 : PowerSeries.coeff 0 Bz = 1 := by rw [Polynomial.coeff_coe, coeff_bPolyZ_zero hp3]
  have hb1 : PowerSeries.coeff 1 Bz = 0 := by rw [Polynomial.coeff_coe, coeff_bPolyZ_one hp3]
  have hb2 : PowerSeries.coeff 2 Bz = (bPolyZ p).coeff 2 := @Polynomial.coeff_coe _ _ (bPolyZ p) 2
  have hc0 : PowerSeries.coeff 0 Binv = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hb0, one_mul,
      PowerSeries.coeff_one] at h0
    simpa using h0
  have hc1 : PowerSeries.coeff 1 Binv = 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_one] at h1
    simp only [one_ne_zero, hb0, hb1, hc0, one_mul, zero_mul, add_zero] at h1
    exact h1
  have hc2 : PowerSeries.coeff 2 Binv = -(bPolyZ p).coeff 2 := by
    have h2 := congrArg (PowerSeries.coeff 2) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_one] at h2
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hb0, hb1, hb2, hc0, hc1, one_mul, mul_one,
      mul_zero, zero_add] at h2
    linarith
  have hsq : PowerSeries.coeff 2 (Binv * Binv) = -2 * (bPolyZ p).coeff 2 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hc0, hc1, hc2]
    ring
  exact ⟨hc0, hc1, hc2, hsq⟩

private lemma coeff_logOf_one_add_of_X_pow_dvd {p : ℕ} (hp5 : 5 ≤ p) {g : ℚ⟦X⟧}
    (hg : PowerSeries.X ^ (p - 1) ∣ g) :
    PowerSeries.coeff (2 * p) (PowerSeries.logOf (1 + g)) =
      PowerSeries.coeff (2 * p) g - (1 / 2 : ℚ) * PowerSeries.coeff (2 * p) (g ^ 2) := by
  have hconst_g : PowerSeries.constantCoeff g = 0 := by
    obtain ⟨q, rfl⟩ := hg
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hconst_g
  have hvan : ∀ n : ℕ, 3 ≤ n → PowerSeries.coeff (2 * p) (g ^ n) = 0 := by
    intro n hn
    have hdvd : PowerSeries.X ^ ((p - 1) * n) ∣ g ^ n := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hg n
    refine (PowerSeries.X_pow_dvd_iff.mp hdvd) (2 * p) ?_
    have : 3 * (p - 1) ≤ (p - 1) * n := by nlinarith
    omega
  rw [PowerSeries.logOf_eq, add_sub_cancel_left, PowerSeries.coeff_subst' hsub,
    finsum_eq_sum_of_support_subset (s := Finset.range 3)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [PowerSeries.coeff_log, smul_eq_mul]; norm_num; ring
  · intro n hn; rw [Function.mem_support] at hn; rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; exact hn (by rw [hvan n (by omega), smul_zero])

private lemma cotPowSumRat_two_mul_prime_mod_int {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ z : ℤ, cotPowSumRat (2 * p) p = (z : ℚ) - (2 * ckCoeff p 2) / (p : ℚ) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : p = 4 := by omega
    rw [hp4] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  let s_p : ℤ := (-1 : ℤ) ^ ((p - 1) / 2)
  let Bz : ℤ⟦X⟧ := (bPolyZ p : ℤ⟦X⟧)
  let Bq : ℚ⟦X⟧ := PowerSeries.map (Int.castRingHom ℚ) Bz
  let BinvZ : ℤ⟦X⟧ := PowerSeries.invOfUnit Bz 1
  have hconst_Bz : PowerSeries.constantCoeff Bz = 1 := constantCoeff_bPolyZ_coe hp3
  have hconst_Bq : PowerSeries.constantCoeff Bq = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hconst_Bz
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [Bq]; rw [hconst_Bz]; norm_num
  have hmul_Q : Bq * PowerSeries.map (Int.castRingHom ℚ) BinvZ = 1 := by
    dsimp [Bq]; rw [← map_mul, PowerSeries.mul_invOfUnit Bz 1 (by simpa using hconst_Bz), map_one]
  have hinv_eq : Bq⁻¹ = PowerSeries.map (Int.castRingHom ℚ) BinvZ :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (hconst_Bq ▸ isUnit_one)).mul_left_cancel
      (by rw [Bq.mul_inv_cancel (by simp [hconst_Bq]), hmul_Q])
  have hePoly_split :
      (ePoly p : ℚ⟦X⟧) = Bq + PowerSeries.C ((s_p : ℚ) / p) * PowerSeries.X ^ (p - 1) := by
    ext j
    rw [Polynomial.coeff_coe, map_add, PowerSeries.coeff_map, Polynomial.coeff_coe,
      PowerSeries.coeff_C_mul_X_pow]
    rcases lt_trichotomy j (p - 1) with hlt | rfl | hgt
    · rw [ite_eq_right (by omega : j ≠ p - 1), add_zero, ePoly, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
      · simp only [↓reduceIte, eq_intCast, coeff_bPolyZ hlt, ckCoeffInt_cast_eq hp hlt]
      · intro i _ hij; simp [hij]
    · have hzero_B : (bPolyZ p).coeff (p - 1) = 0 := by
        rw [bPolyZ, Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; rw [Polynomial.coeff_monomial]; simp [show i ≠ p - 1 by omega]
      rw [ite_eq_left rfl, hzero_B, map_zero, zero_add, ePoly, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_eq_single_of_mem (p - 1) (Finset.mem_range.mpr (by omega))]
      · have hev_sub : Even (p - 1) := by obtain ⟨k, hk⟩ := hodd_p; exact ⟨k, by omega⟩
        simp only [↓reduceIte, ckCoeff_def, hev_sub, Nat.sub_add_cancel (by omega : 1 ≤ p),
          Nat.choose_self, Nat.cast_one]
        dsimp [s_p]; push_cast; ring
      · intro i _ hij; simp [hij]
    · have hzero_B : (bPolyZ p).coeff j = 0 := by
        rw [bPolyZ, Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; rw [Polynomial.coeff_monomial]; simp [show i ≠ j by omega]
      have hzero_E : (ePoly p).coeff j = 0 := by
        rw [ePoly, Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; rw [Polynomial.coeff_monomial]; simp [show i ≠ j by omega]
      rw [hzero_E, hzero_B, map_zero, ite_eq_right (by omega : j ≠ p - 1), add_zero]
  let g : ℚ⟦X⟧ := PowerSeries.C ((s_p : ℚ) / p) * PowerSeries.X ^ (p - 1) * Bq⁻¹
  have hg_dvd : PowerSeries.X ^ (p - 1) ∣ g :=
    ⟨PowerSeries.C ((s_p : ℚ) / p) * Bq⁻¹, by dsimp [g]; ring⟩
  have hconst_1g : PowerSeries.constantCoeff (1 + g) = 1 := by
    obtain ⟨q, hq⟩ := hg_dvd
    rw [map_add, map_one, hq, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul, add_zero]
  have hePoly_prod : (ePoly p : ℚ⟦X⟧) = Bq * (1 + g) := by
    rw [hePoly_split, mul_add, mul_one]; congr 1; dsimp [g]
    have hmul : Bq * (PowerSeries.C ((s_p : ℚ) / p) * PowerSeries.X ^ (p - 1) * Bq⁻¹) =
        PowerSeries.C ((s_p : ℚ) / p) * PowerSeries.X ^ (p - 1) * (Bq * Bq⁻¹) := by ring
    rw [hmul, hinv_eq, hmul_Q, mul_one]
  obtain ⟨zB, hzB⟩ := coeff_logDeriv_map_int hconst_Bz (2 * p - 1)
  have hzB' : (2 * p : ℚ) * PowerSeries.coeff (2 * p) (PowerSeries.logOf Bq) = zB := by
    have h := hzB; dsimp only [Bq] at h ⊢
    rw [show 2 * p - 1 + 1 = 2 * p by omega] at h; exact_mod_cast h
  have hcoeff_g :
      -(2 * p : ℚ) * PowerSeries.coeff (2 * p) g =
        ((-2 * s_p * PowerSeries.coeff (p + 1) BinvZ : ℤ) : ℚ) := by
    have hg_eq : g = PowerSeries.X ^ (p - 1) * (PowerSeries.C ((s_p : ℚ) / p) * Bq⁻¹) := by
      dsimp [g]; ring
    rw [hg_eq, PowerSeries.coeff_X_pow_mul' _ (p - 1) (2 * p),
      ite_eq_left (by omega : p - 1 ≤ 2 * p), show 2 * p - (p - 1) = p + 1 by omega,
      PowerSeries.coeff_C_mul, hinv_eq, PowerSeries.coeff_map, eq_intCast]
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast; field_simp [hpQ]
  have hsq_info := coeff_two_inv_sq_bPolyZ hp3
  have hs_sq : (s_p : ℚ) ^ 2 = 1 := by
    dsimp [s_p]
    rw [← Int.cast_pow, ← pow_mul, mul_comm _ 2, (even_two_mul ((p - 1) / 2)).neg_one_pow]
    norm_num
  have hcoeff_g2 :
      -(2 * p : ℚ) * (-(1 / 2 : ℚ) * PowerSeries.coeff (2 * p) (g ^ 2)) =
        -(2 * ckCoeff p 2) / (p : ℚ) := by
    have hg2_eq : g ^ 2 =
        PowerSeries.X ^ (2 * (p - 1)) * (PowerSeries.C (((s_p : ℚ) / p) ^ 2) * (Bq⁻¹ * Bq⁻¹)) := by
      dsimp [g]; rw [mul_pow, mul_pow, ← map_pow, ← pow_mul]; ring
    rw [hg2_eq, PowerSeries.coeff_X_pow_mul' _ (2 * (p - 1)) (2 * p),
      ite_eq_left (by omega : 2 * (p - 1) ≤ 2 * p), show 2 * p - 2 * (p - 1) = 2 by omega,
      PowerSeries.coeff_C_mul, hinv_eq, ← map_mul, PowerSeries.coeff_map, eq_intCast,
      hsq_info.2.2.2, div_pow, hs_sq]
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast; rw [coeff_bPolyZ_two hp hp3]; field_simp [hpQ]
  refine ⟨-zB - 2 * s_p * PowerSeries.coeff (p + 1) BinvZ, ?_⟩
  rw [cotPowSumRat_two_mul_prime_eq_coeff_logOf hp.one_lt.le, hePoly_prod,
    PowerSeries.logOf_mul hconst_Bq hconst_1g, map_add, coeff_logOf_one_add_of_X_pow_dvd hp5 hg_dvd]
  calc
    -(2 * p : ℚ) * (PowerSeries.coeff (2 * p) (PowerSeries.logOf Bq) +
        (PowerSeries.coeff (2 * p) g - (1 / 2 : ℚ) * PowerSeries.coeff (2 * p) (g ^ 2)))
        = -((2 * p : ℚ) * PowerSeries.coeff (2 * p) (PowerSeries.logOf Bq)) +
            (-(2 * p : ℚ) * PowerSeries.coeff (2 * p) g) +
            (-(2 * p : ℚ) * (-(1 / 2 : ℚ) * PowerSeries.coeff (2 * p) (g ^ 2))) := by ring
    _ = -(zB : ℚ) + ((-2 * s_p * PowerSeries.coeff (p + 1) BinvZ : ℤ) : ℚ) +
          (-(2 * ckCoeff p 2) / (p : ℚ)) := by rw [hzB', hcoeff_g, hcoeff_g2]
    _ = ((-zB - 2 * s_p * PowerSeries.coeff (p + 1) BinvZ : ℤ) : ℚ) -
          (2 * ckCoeff p 2) / (p : ℚ) := by push_cast; ring

private lemma wangSunSumRat_two_mul_prime_eq_cotSumRat {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    wangSunSumRat (2 * p) = cotSumRat (2 * p) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hset : (2 * p).divisors.filter Even = {2, 2 * p} := by
    ext σ; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hev⟩; obtain ⟨d, rfl⟩ := hev.two_dvd
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left zero_lt_two hdvd) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨dvd_mul_right 2 p, by omega⟩, even_two⟩
      · exact ⟨⟨dvd_refl (2 * p), by omega⟩, even_two_mul p⟩
  rw [wangSunSumRat_def, hset, Finset.sum_pair (by omega : 2 ≠ 2 * p)]
  have hnot_even_p : ¬ Even ((2 * p) / 2) := by
    rw [Nat.mul_div_right p zero_lt_two]; exact Nat.not_even_iff_odd.mpr hodd_p
  have hnot_even_1 : ¬ Even ((2 * p) / (2 * p)) := by rw [Nat.div_self (by omega)]; decide
  rw [ite_eq_right hnot_even_p, cotSumRat_two_eq_zero, mul_zero, zero_add,
    ite_eq_right hnot_even_1,
    epsSign_eq_one_of_not_even_div (even_two_mul p) (by omega) (dvd_refl _) hnot_even_1,
    localCount_self (by omega), Nat.div_self (by omega)]
  norm_num

/-- Theorem (Prime denominators, rational form): if `p > 3` is prime, then
`(wangSunSumRat (2 * p)).den = p`. -/
theorem wangSunSumRat_two_mul_prime_den {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (wangSunSumRat (2 * p)).den = p := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hcot : cotSumRat (2 * p) =
      (cotPowSumRat (2 * p) (2 * p) - cotPowSumRat (2 * p) p) - cotPowSumRat (2 * p) p := by
    rw [cotSumRat_def, Nat.mul_div_right p zero_lt_two, hodd_p.neg_one_pow]; ring
  obtain ⟨z1, hz1⟩ := cotPowSumRat_two_mul_sub_isInt (2 * p) hp.one_lt.le
  obtain ⟨z2, hz2⟩ := cotPowSumRat_two_mul_prime_mod_int hp hp3
  let e2int : ℤ := 2 * (bPolyZ p).coeff 2
  have he2_eq : (e2int : ℚ) = 2 * ckCoeff p 2 := by
    dsimp [e2int]; rw [Int.cast_mul, Int.cast_ofNat, coeff_bPolyZ_two hp hp3]
  have he2_mul3 : 3 * e2int = -(((p : ℤ) - 1) * ((p : ℤ) - 2)) := by
    apply Int.cast_injective (α := ℚ); push_cast; rw [he2_eq, ckCoeff_two hp.one_lt.le]; ring
  let z : ℤ := z1 - z2
  have hws_eq : wangSunSumRat (2 * p) = ((z * (p : ℤ) + e2int : ℤ) : ℚ) / ((p : ℤ) : ℚ) := by
    rw [wangSunSumRat_two_mul_prime_eq_cotSumRat hp hp3, hcot, hz1, hz2, ← he2_eq]
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast [z]; field_simp [hpQ]; ring
  have hnot_dvd : ¬ p ∣ (z * (p : ℤ) + e2int).natAbs := by
    intro hdvd
    have hdvd_e2 : (p : ℤ) ∣ e2int := by
      simpa using dvd_sub (Int.natCast_dvd.mpr hdvd) (dvd_mul_left (p : ℤ) z)
    have hdvd_3e2 : (p : ℤ) ∣ 3 * e2int := dvd_mul_of_dvd_right hdvd_e2 3
    rw [he2_mul3, dvd_neg] at hdvd_3e2
    have hdvd_2 : (p : ℤ) ∣ 2 := by
      rw [show ((p : ℤ) - 1) * ((p : ℤ) - 2) = (p : ℤ) * ((p : ℤ) - 3) + 2 by ring] at hdvd_3e2
      simpa using dvd_sub hdvd_3e2 (dvd_mul_right (p : ℤ) ((p : ℤ) - 3))
    have hle : p ≤ 2 := Nat.le_of_dvd zero_lt_two (Int.natCast_dvd_natCast.mp hdvd_2)
    omega
  have hcop : Nat.Coprime (z * (p : ℤ) + e2int).natAbs (p : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm
  have hden := Rat.den_div_eq_of_coprime (by positivity : (0 : ℤ) < p) hcop
  rw [← hws_eq] at hden
  exact_mod_cast hden

/-- Theorem (Prime denominators, complex sum): if `p > 3` is prime, then `wangSunSum (2 * p)`
is a rational number with reduced denominator `p`. -/
theorem wangSunSum_two_mul_prime_den {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ q : ℚ,
      @wangSunSum (2 * p) ⟨Nat.mul_ne_zero two_ne_zero hp.ne_zero⟩ = (q : ℂ) ∧ q.den = p := by
  have : NeZero (2 * p) := ⟨Nat.mul_ne_zero two_ne_zero hp.ne_zero⟩
  exact ⟨wangSunSumRat (2 * p), wangSunSum_eq_wangSunSumRat (2 * p) (even_two_mul p),
    wangSunSumRat_two_mul_prime_den hp hp3⟩

/-! ### Lemma `L:Signo`: Sign of `cotSumReal (2 * m)` -/

/-- At `σ = 2`, the real alternating cotangent sum `cotSumReal 2` vanishes. -/
theorem cotSumReal_two_eq_zero : cotSumReal 2 = 0 := by
  rw [cotSumReal_eq_cotSumRat even_two, cotSumRat_two_eq_zero, Rat.cast_zero]

private lemma cotSumReal_two_mul_paired {m : ℕ} (hm : 2 ≤ m) :
    cotSumReal (2 * m) =
      (-1 : ℝ) ^ m *
        (2 * ∑ r ∈ Finset.Ico 1 m,
          (-1 : ℝ) ^ r * (Real.cot (Real.pi * r / (2 * m))) ^ (2 * m)) := by
  rw [cotSumReal_def, Nat.mul_div_right m zero_lt_two]
  congr 1
  let f : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * (Real.cot (Real.pi * r / (2 * m : ℕ))) ^ (2 * m)
  have hsplit1 : (∑ r ∈ Finset.Ico 1 (2 * m), f r) =
      (∑ r ∈ Finset.Ico 1 (m + 1), f r) + ∑ r ∈ Finset.Ico (m + 1) (2 * m), f r :=
    (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm
  have hsplit2 : (∑ r ∈ Finset.Ico 1 (m + 1), f r) = (∑ r ∈ Finset.Ico 1 m, f r) + f m :=
    Finset.sum_Ico_succ_top (by omega : 1 ≤ m) f
  have hm_zero : f m = 0 := by
    dsimp [f]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 := by
      push_cast; field_simp [hm_ne]
    rw [harg, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div,
      zero_pow (by omega : 2 * m ≠ 0), mul_zero]
  have hmirror : (∑ r ∈ Finset.Ico (m + 1) (2 * m), f r) = ∑ r ∈ Finset.Ico 1 m, f r := by
    refine Finset.sum_nbij' (fun r ↦ 2 * m - r) (fun s ↦ 2 * m - s) ?_ ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
    · intro s hs; rw [Finset.mem_Ico] at hs ⊢; omega
    · intro r hr; rw [Finset.mem_Ico] at hr; omega
    · intro s hs; rw [Finset.mem_Ico] at hs; omega
    · intro r hr
      rw [Finset.mem_Ico] at hr; dsimp [f]
      have hsign : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (2 * m - r) := by
        calc (-1 : ℝ) ^ r = (-1 : ℝ) ^ r * ((-1 : ℝ) ^ (2 * m - r) * (-1 : ℝ) ^ (2 * m - r)) := by
              rw [← pow_add, ← two_mul, (even_two_mul (2 * m - r)).neg_one_pow, mul_one]
          _ = (-1 : ℝ) ^ (r + (2 * m - r)) * (-1 : ℝ) ^ (2 * m - r) := by
              rw [← mul_assoc, ← pow_add]
          _ = (-1 : ℝ) ^ (2 * m - r) := by
              rw [show r + (2 * m - r) = 2 * m by omega, (even_two_mul m).neg_one_pow, one_mul]
      have h2mR : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : Real.pi * ((2 * m - r : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) =
          Real.pi - Real.pi * r / ((2 * m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : r ≤ 2 * m)]; field_simp [h2mR]
      have hcot : Real.cot (Real.pi - Real.pi * r / ((2 * m : ℕ) : ℝ)) =
          -Real.cot (Real.pi * r / ((2 * m : ℕ) : ℝ)) := by
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
          neg_div]
      rw [harg, hcot, (even_two_mul m).neg_pow, ← hsign]
  rw [hsplit1, hsplit2, hm_zero, add_zero, hmirror, ← two_mul]; simp [f]

private lemma alternating_sum_Ico_pos (a : ℕ → ℝ) :
    ∀ (len s : ℕ), 1 ≤ len →
      (∀ r ∈ Finset.Ico s (s + len), 0 < a r) →
      (∀ r r', r ∈ Finset.Ico s (s + len) → r' ∈ Finset.Ico s (s + len) → r < r' → a r' < a r) →
      0 < ∑ r ∈ Finset.Ico s (s + len), (-1 : ℝ) ^ (r - s) * a r
  | 0, _, hlen, _, _ => by omega
  | 1, s, _, hpos, _ => by
    simpa [Nat.Ico_succ_singleton] using hpos s (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  | 2, s, _, _, hanti => by
    rw [Finset.sum_Ico_succ_top (by omega : s ≤ s + 1), Nat.Ico_succ_singleton,
      Finset.sum_singleton, Nat.sub_self, show s + 1 - s = 1 by omega]
    simp only [pow_zero, one_mul, pow_one, neg_one_mul]
    exact sub_pos.mpr (hanti s (s + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega))
  | k + 3, s, _, hpos, hanti => by
    have hconsec :
        (∑ r ∈ Finset.Ico s (s + (k + 3)), (-1 : ℝ) ^ (r - s) * a r) =
          (∑ r ∈ Finset.Ico s (s + 2), (-1 : ℝ) ^ (r - s) * a r) +
            ∑ r ∈ Finset.Ico (s + 2) (s + (k + 3)), (-1 : ℝ) ^ (r - s) * a r :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have hhead_eq : (∑ r ∈ Finset.Ico s (s + 2), (-1 : ℝ) ^ (r - s) * a r) = a s - a (s + 1) := by
      rw [Finset.sum_Ico_succ_top (by omega : s ≤ s + 1), Nat.Ico_succ_singleton,
        Finset.sum_singleton, Nat.sub_self, show s + 1 - s = 1 by omega]; ring
    have htail_eq :
        (∑ r ∈ Finset.Ico (s + 2) (s + (k + 3)), (-1 : ℝ) ^ (r - s) * a r) =
          ∑ r ∈ Finset.Ico (s + 2) ((s + 2) + (k + 1)), (-1 : ℝ) ^ (r - (s + 2)) * a r := by
      rw [show s + (k + 3) = (s + 2) + (k + 1) by omega]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      rw [show r - s = (r - (s + 2)) + 2 by omega, pow_add,
        show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    have hhead_pos : 0 < a s - a (s + 1) :=
      sub_pos.mpr (hanti s (s + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega))
    have htail_pos :
        0 < ∑ r ∈ Finset.Ico (s + 2) ((s + 2) + (k + 1)), (-1 : ℝ) ^ (r - (s + 2)) * a r :=
      alternating_sum_Ico_pos a (k + 1) (s + 2) (by omega)
        (fun r hr ↦ hpos r (by grind)) (fun r r' hr hr' hlt ↦ hanti r r' (by grind) (by grind) hlt)
    linarith [hconsec, hhead_eq, htail_eq]

private lemma cot_pow_pos_and_strictAnti {m : ℕ} (hm : 2 ≤ m) :
    (∀ r ∈ Finset.Ico 1 m, 0 < (Real.cot (Real.pi * r / (2 * m))) ^ (2 * m)) ∧
      (∀ r s, r ∈ Finset.Ico 1 m → s ∈ Finset.Ico 1 m → r < s →
        (Real.cot (Real.pi * s / (2 * m))) ^ (2 * m) <
          (Real.cot (Real.pi * r / (2 * m))) ^ (2 * m)) := by
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hmem_half : ∀ r ∈ Finset.Ico 1 m, Real.pi * r / (2 * m) ∈ Set.Ioo 0 (Real.pi / 2) := by
    intro r hr; rw [Finset.mem_Ico] at hr
    refine ⟨div_pos (mul_pos Real.pi_pos (by exact_mod_cast hr.1)) h2m_pos, ?_⟩
    rw [div_lt_div_iff₀ h2m_pos zero_lt_two]
    have hlt : (r : ℝ) < m := by exact_mod_cast hr.2
    nlinarith [Real.pi_pos]
  have hcot_pos : ∀ r ∈ Finset.Ico 1 m, 0 < Real.cot (Real.pi * r / (2 * m)) := by
    intro r hr; have hmem := hmem_half r hr; rw [Real.cot_eq_cos_div_sin]
    exact div_pos
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩)
      (Real.sin_pos_of_mem_Ioo ⟨hmem.1, by linarith [Real.pi_pos, hmem.2]⟩)
  refine ⟨fun r hr ↦ pow_pos (hcot_pos r hr) (2 * m), fun r s hr hs hrs ↦ ?_⟩
  have hrm := hmem_half r hr; have hsm := hmem_half s hs
  have harg_lt : Real.pi * r / (2 * m) < Real.pi * s / (2 * m) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hrs) Real.pi_pos) h2m_pos
  have hcot_lt := strictAntiOn_cot_Ioo
    ⟨hrm.1, by linarith [Real.pi_pos, hrm.2]⟩ ⟨hsm.1, by linarith [Real.pi_pos, hsm.2]⟩ harg_lt
  exact pow_lt_pow_left₀ hcot_lt (hcot_pos s hs).le (by omega)

private lemma cotSumReal_two_mul_mul_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (-1 : ℝ) ^ (m + 1) * cotSumReal (2 * m) := by
  let a : ℕ → ℝ := fun r ↦ (Real.cot (Real.pi * r / (2 * m))) ^ (2 * m)
  obtain ⟨hpos, hanti⟩ := cot_pow_pos_and_strictAnti hm
  have hsum_pos : 0 < ∑ r ∈ Finset.Ico 1 (1 + (m - 1)), (-1 : ℝ) ^ (r - 1) * a r :=
    alternating_sum_Ico_pos a (m - 1) 1 (by omega)
      (fun r hr ↦ hpos r (by rwa [show 1 + (m - 1) = m by omega] at hr))
      (fun r s hr hs ↦ hanti r s (by rwa [show 1 + (m - 1) = m by omega] at hr)
        (by rwa [show 1 + (m - 1) = m by omega] at hs))
  rw [show 1 + (m - 1) = m by omega] at hsum_pos
  have hsum_neg : ∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * a r < 0 := by
    have hneg : (∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * a r) =
        -∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ (r - 1) * a r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hpow : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [pow_succ']; ring
      rw [hpow]; ring
    linarith
  rw [cotSumReal_two_mul_paired hm]
  have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, (odd_two_mul_add_one m).neg_one_pow]
  calc (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * (2 * ∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * a r))
      = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) *
          (2 * ∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * a r) := by ring
    _ = -2 * ∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * a r := by rw [hpow]; ring
    _ > 0 := by linarith

/-- Sign trichotomy for `cotSumReal (2 * m)` when `2 ≤ m`: positive for odd `m`, negative for
even `m`. -/
theorem cotSumReal_two_mul_pos_or_neg {m : ℕ} (hm : 2 ≤ m) :
    (Odd m → 0 < cotSumReal (2 * m)) ∧ (Even m → cotSumReal (2 * m) < 0) := by
  have h := cotSumReal_two_mul_mul_pos hm
  constructor
  · intro hm_odd; rwa [(hm_odd.add_one).neg_one_pow, one_mul] at h
  · intro hm_even; rw [(hm_even.add_one).neg_one_pow, neg_one_mul] at h; linarith

/-- Sign of `cotSumReal (2 * m)` for `2 ≤ m`: `Real.sign (cotSumReal (2 * m)) = (-1) ^ (m + 1)`.
-/
theorem cotSumReal_two_mul_sign {m : ℕ} (hm : 2 ≤ m) :
    Real.sign (cotSumReal (2 * m)) = (-1 : ℝ) ^ (m + 1) := by
  obtain ⟨hpos, hneg⟩ := cotSumReal_two_mul_pos_or_neg hm
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rw [Real.sign_of_neg (hneg hm_even), (hm_even.add_one).neg_one_pow]
  · rw [Real.sign_of_pos (hpos hm_odd), (hm_odd.add_one).neg_one_pow]

/-! ### Theorem: Alternating signs for `S_n` (`n ≥ 6` even) -/

private lemma geom_two_pow_sum_eq (a : ℕ) (ha : 2 ≤ a) :
    (3 : ℝ) * ((2 : ℝ) ^ (2 * a - 3) - ∑ e ∈ Finset.Ico 2 a, (2 : ℝ) ^ (2 * a - 2 * e - 1)) =
      (2 : ℝ) ^ (2 * a - 2) + 2 := by
  induction a, ha using Nat.le_induction with
  | base => simp; norm_num
  | succ a ha ih =>
    have hsum :
        ∑ e ∈ Finset.Ico 2 (a + 1), (2 : ℝ) ^ (2 * (a + 1) - 2 * e - 1) =
          4 * (∑ e ∈ Finset.Ico 2 a, (2 : ℝ) ^ (2 * a - 2 * e - 1)) + 2 := by
      rw [Finset.sum_Ico_succ_top ha,
        show 2 * (a + 1) - 2 * a - 1 = 1 by omega, pow_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_Ico] at he
      rw [show 2 * (a + 1) - 2 * e - 1 = (2 * a - 2 * e - 1) + 2 by omega, pow_add]; ring
    have hpow1 : (2 : ℝ) ^ (2 * (a + 1) - 3) = 4 * (2 : ℝ) ^ (2 * a - 3) := by
      rw [show 2 * (a + 1) - 3 = (2 * a - 3) + 2 by omega, pow_add]; ring
    have hpow2 : (2 : ℝ) ^ (2 * (a + 1) - 2) = 4 * (2 : ℝ) ^ (2 * a - 2) := by
      rw [show 2 * (a + 1) - 2 = (2 * a - 2) + 2 by omega, pow_add]; ring
    rw [hsum, hpow1, hpow2]; linarith

private lemma cot_two_mul_lt_half_cot {x : ℝ} (hx0 : 0 < x) (hx4 : x < Real.pi / 4) :
    Real.cot (2 * x) < Real.cot x / 2 := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx0, by linarith [Real.pi_pos]⟩
  have hcx : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin2 : Real.sin (2 * x) ≠ 0 := by rw [Real.sin_two_mul]; positivity
  have hid : Real.cot (2 * x) = Real.cot x / 2 - Real.sin x / (2 * Real.cos x) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_two_mul', Real.sin_two_mul]
    field_simp [hsx.ne', hcx.ne', hsin2]
  have hpos : 0 < Real.sin x / (2 * Real.cos x) := by positivity
  linarith

private lemma two_lt_cot_pi_div_eight : 2 < Real.cot (Real.pi / 8) := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_eight, Real.sin_pi_div_eight]
  have hsqrt2_lt : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : 0 < √(2 - √2) := Real.sqrt_pos.mpr (by linarith)
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), lt_div_iff₀ hden_pos]
  have hsq : (2 * √(2 - √2)) ^ 2 < (√(2 + √2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    have h6 : (6 : ℝ) < 5 * √2 :=
      (sq_lt_sq₀ (by norm_num) (by positivity)).mp
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    linarith
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq

private lemma nat_sq_add_eight_lt_pow {n : ℕ} (hn : 8 ≤ n) : n ^ 2 + 8 < 2 ^ (n + 3) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2n : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    have hpow : 2 ^ (n + 1 + 3) = 2 ^ (n + 3) + 2 ^ (n + 3) := by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]; ring
    nlinarith

private lemma abs_cotSumReal_lower_bound {n : ℕ} (h4 : 4 ∣ n) (hn8 : 8 ≤ n) :
    (n : ℝ) ^ 2 / 4 < -cotSumReal n := by
  let m : ℕ := n / 2
  have hm4 : 4 ≤ m := by omega
  have hn_eq : n = 2 * m := by omega
  have hm_even : Even m := by obtain ⟨k, hk⟩ := h4; exact ⟨k, by omega⟩
  let a : ℕ → ℝ := fun r ↦ (Real.cot (Real.pi * r / (2 * m))) ^ (2 * m)
  obtain ⟨hpos, hanti⟩ := cot_pow_pos_and_strictAnti (by omega : 2 ≤ m)
  have hpaired : cotSumReal n = 2 * ∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * a r := by
    have h := cotSumReal_two_mul_paired (by omega : 2 ≤ m)
    rw [← hn_eq, hm_even.neg_one_pow, one_mul] at h; simpa [a, hn_eq] using h
  have hsplit1 :
      (∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * a r) =
        (-a 1 + a 2) + ∑ r ∈ Finset.Ico 3 m, (-1 : ℝ) ^ r * a r := by
    have hIco : Finset.Ico 1 m = insert 1 (insert 2 (Finset.Ico 3 m)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_one, neg_one_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul]; ring
  have htail_neg : ∑ r ∈ Finset.Ico 3 m, (-1 : ℝ) ^ r * a r < 0 := by
    have hpos_tail : 0 < ∑ r ∈ Finset.Ico 3 (3 + (m - 3)), (-1 : ℝ) ^ (r - 3) * a r :=
      alternating_sum_Ico_pos a (m - 3) 3 (by omega)
        (fun r hr ↦ hpos r (by grind)) (fun r s hr hs ↦ hanti r s (by grind) (by grind))
    rw [show 3 + (m - 3) = m by omega] at hpos_tail
    have hneg : (∑ r ∈ Finset.Ico 3 m, (-1 : ℝ) ^ r * a r) =
        -∑ r ∈ Finset.Ico 3 m, (-1 : ℝ) ^ (r - 3) * a r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hpow : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 3)) := by
        conv_lhs => rw [show r = (r - 3) + 3 by omega]
        rw [pow_add, show (-1 : ℝ) ^ 3 = -1 by norm_num]; ring
      rw [hpow]; ring
    linarith
  have hlower_a : 2 * (a 1 - a 2) < -cotSumReal n := by rw [hpaired, hsplit1]; linarith
  have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have ha1_gt : (2 : ℝ) ^ n < a 1 := by
    have hle_arg : Real.pi / n ≤ Real.pi / 8 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hnR
    have hcot_ge : Real.cot (Real.pi / 8) ≤ Real.cot (Real.pi / n) := by
      rcases lt_or_eq_of_le hle_arg with hlt | heq
      · exact (strictAntiOn_cot_Ioo
          ⟨div_pos Real.pi_pos (by linarith), div_lt_self Real.pi_pos (by linarith)⟩
          ⟨div_pos Real.pi_pos (by norm_num), div_lt_self Real.pi_pos (by norm_num)⟩ hlt).le
      · rw [heq]
    have h2_lt : (2 : ℝ) < Real.cot (Real.pi * (1 : ℕ) / (2 * m)) := by
      rw [Nat.cast_one, mul_one, show (2 * m : ℝ) = (n : ℝ) by exact_mod_cast hn_eq.symm]
      exact lt_of_lt_of_le two_lt_cot_pi_div_eight hcot_ge
    simpa [a, hn_eq] using pow_lt_pow_left₀ h2_lt (by norm_num) (by omega)
  have ha2_lt : a 2 < a 1 / (2 : ℝ) ^ n := by
    have hx0 : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
    have hx4 : Real.pi / n < Real.pi / 4 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) < n)
    have hdouble := cot_two_mul_lt_half_cot hx0 hx4
    have h2n_eq : Real.pi * 2 / (2 * m) = 2 * (Real.pi / n) := by
      rw [show (2 * m : ℝ) = (n : ℝ) by exact_mod_cast hn_eq.symm]; ring
    have h1n_eq : Real.pi * 1 / (2 * m) = Real.pi / n := by
      rw [show (2 * m : ℝ) = (n : ℝ) by exact_mod_cast hn_eq.symm]; ring
    have hcot2_pos : 0 < Real.cot (2 * (Real.pi / n)) := by
      rw [Real.cot_eq_cos_div_sin]
      exact div_pos
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
        (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩)
    dsimp [a]; rw [Nat.cast_one, h2n_eq, h1n_eq, ← hn_eq, ← div_pow]
    exact pow_lt_pow_left₀ hdouble hcot2_pos.le (by omega)
  have h1_sub_pos : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ n := by
    rw [sub_pos, div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)
  have hbound_pow : (2 : ℝ) ^ (n + 1) - 2 < 2 * (a 1 - a 2) := by
    have h1 : 2 * (1 - 1 / (2 : ℝ) ^ n) * a 1 < 2 * (a 1 - a 2) := by
      have : 2 * (1 - 1 / (2 : ℝ) ^ n) * a 1 = 2 * (a 1 - a 1 / (2 : ℝ) ^ n) := by ring
      linarith
    have h3 : 2 * (1 - 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n < 2 * (1 - 1 / (2 : ℝ) ^ n) * a 1 :=
      mul_lt_mul_of_pos_left ha1_gt (by positivity)
    have h4eq : 2 * (1 - 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) - 2 := by
      have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [pow_succ']; field_simp [hpow_ne]
    linarith
  have hpoly_lt : (n : ℝ) ^ 2 / 4 < (2 : ℝ) ^ (n + 1) - 2 := by
    have hnat : ((n ^ 2 + 8 : ℕ) : ℝ) < ((2 ^ (n + 3) : ℕ) : ℝ) := by
      exact_mod_cast nat_sq_add_eight_lt_pow hn8
    push_cast at hnat
    have hpow3 : (2 : ℝ) ^ (n + 3) = 4 * (2 : ℝ) ^ (n + 1) := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add]; ring
    linarith
  linarith

private noncomputable def wsTermReal (n σ : ℕ) : ℝ :=
  (epsSign n σ : ℝ) * (localCount n σ : ℝ) * ((n / σ : ℕ) : ℝ) *
    if Even (n / σ) then -1 else cotSumReal σ

private lemma wangSunSumRat_cast_eq_sum (n : ℕ) :
    (wangSunSumRat n : ℝ) = ∑ σ ∈ n.divisors.filter Even, wsTermReal n σ := by
  rw [wangSunSumRat_def]; push_cast
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ_even := (Finset.mem_filter.mp hσ).2
  dsimp [wsTermReal]
  split_ifs <;> [ (push_cast; rfl); exact congrArg _ (cotSumReal_eq_cotSumRat hσ_even).symm ]

private lemma wsTermReal_self {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    wsTermReal n n = cotSumReal n := by
  have hnot1 : ¬ Even (n / n) := by rw [Nat.div_self (by omega)]; decide
  dsimp [wsTermReal]
  rw [ite_eq_right hnot1, epsSign_eq_one_of_not_even_div hn_even (by omega) (dvd_refl n) hnot1,
    localCount_self (by omega), Nat.div_self (by omega)]
  simp

private lemma wangSunSumRat_four_dvd_neg {n : ℕ} (h4 : 4 ∣ n) (hn6 : 6 ≤ n) :
    (wangSunSumRat n : ℝ) < 0 := by
  have hn8 : 8 ≤ n := by obtain ⟨k, hk⟩ := h4; omega
  have hn0 : n ≠ 0 := by omega
  have hdiv_even : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  let a : ℕ := n.factorization 2
  have ha2 : 2 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by simpa using h4)
  let q : ℕ := ordCompl[2] n
  have h2a_q : 2 ^ a * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hq_pos : 0 < q := Nat.ordCompl_pos 2 hn0
  have hq_odd : Odd q := Nat.not_even_iff_odd.mp fun hq_ev ↦
    Nat.not_dvd_ordCompl Nat.prime_two hn0 hq_ev.two_dvd
  have hcop : (2 ^ a).Coprime q := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left a
  let S_even : Finset ℕ := (n.divisors.filter Even).filter (fun σ ↦ Even (n / σ))
  let S_odd : Finset ℕ := (n.divisors.filter Even).filter (fun σ ↦ ¬ Even (n / σ))
  have hsplit : (wangSunSumRat n : ℝ) =
      (∑ σ ∈ S_even, wsTermReal n σ) + ∑ σ ∈ S_odd, wsTermReal n σ := by
    rw [wangSunSumRat_cast_eq_sum]
    exact (Finset.sum_filter_add_sum_filter_not (n.divisors.filter Even) (fun σ ↦ Even (n / σ))
      (wsTermReal n)).symm
  have hS_odd_le : ∑ σ ∈ S_odd, wsTermReal n σ ≤ cotSumReal n := by
    have hn_mem : n ∈ S_odd := by
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨dvd_refl n, hn0⟩, hdiv_even⟩, by rw [Nat.div_self (by omega)]; decide⟩
    have hnonpos : ∀ σ ∈ S_odd, wsTermReal n σ ≤ 0 := by
      intro σ hσ
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hσ
      obtain ⟨⟨⟨hσ_dvd, _⟩, hσ_even⟩, hnot_ev⟩ := hσ
      obtain ⟨hfac, _⟩ := factorization_two_eq_of_not_even_div hdiv_even hn0 hσ_dvd hnot_ev
      have heps : epsSign n σ = 1 := epsSign_eq_one_of_not_even_div hdiv_even hn0 hσ_dvd hnot_ev
      have hσ_ne : σ ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hσ_dvd))
      have h4σ : 4 ∣ σ := by
        simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hσ_ne).mpr
          (by omega : 2 ≤ σ.factorization 2)
      have hm_even : Even (σ / 2) := by obtain ⟨t, ht⟩ := h4σ; exact ⟨t, by omega⟩
      have hm2 : 2 ≤ σ / 2 := by obtain ⟨t, ht⟩ := h4σ; omega
      have hcot_neg : cotSumReal σ < 0 := by
        rw [← Nat.two_mul_div_two_of_even hσ_even]
        exact (cotSumReal_two_mul_pos_or_neg hm2).2 hm_even
      dsimp [wsTermReal]; rw [ite_eq_right hnot_ev, heps, Int.cast_one, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcot_neg.le
    rw [← Finset.add_sum_erase S_odd (wsTermReal n) hn_mem, wsTermReal_self hdiv_even (by omega)]
    linarith [Finset.sum_nonpos fun σ hσ ↦ hnonpos σ (Finset.erase_subset n S_odd hσ)]
  have hS_even_eq :
      ∑ σ ∈ S_even, wsTermReal n σ =
        ((2 : ℝ) ^ (2 * a - 2) + 2) / 3 *
          ∑ f ∈ q.divisors, (localCount q f : ℝ) * ((q / f : ℕ) : ℝ) := by
    have hdiv_formula : ∀ e f, 1 ≤ e → e < a → f ∣ q →
        n / (2 ^ e * f) = 2 ^ (a - e) * (q / f) := fun e f _ hea hf_dvd ↦ by
      have ⟨u, hu⟩ := hf_dvd
      have hf0 : f ≠ 0 := fun h0 ↦ hq_pos.ne' (zero_dvd_iff.mp (h0 ▸ hf_dvd))
      have hqdiv : q / f = u := by rw [hu, Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hf0)]
      have hpos_m : 0 < 2 ^ e * f :=
        Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hf0)
      apply Nat.eq_of_mul_eq_mul_left hpos_m
      have hmul_dvd : 2 ^ e * f ∣ n := by
        rw [← h2a_q]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 hea.le) hf_dvd
      rw [Nat.mul_div_cancel' hmul_dvd, ← h2a_q, hqdiv, hu,
        show 2 ^ a = 2 ^ e * 2 ^ (a - e) by rw [← pow_add, Nat.add_sub_cancel' hea.le]]
      ring
    have hbij :
        ∑ σ ∈ S_even, wsTermReal n σ =
          ∑ p ∈ (Finset.Ico 1 a) ×ˢ q.divisors, wsTermReal n (2 ^ p.1 * p.2) := by
      symm
      refine Finset.sum_nbij' (fun p ↦ 2 ^ p.1 * p.2) (fun σ ↦ (σ.factorization 2, ordCompl[2] σ))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_product, Finset.mem_Ico, Nat.mem_divisors] at hp
        rcases hp with ⟨⟨he1, hea⟩, hf_dvd, _⟩
        rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨by rw [← h2a_q]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 hea.le) hf_dvd, hn0⟩,
          (even_two.pow_of_ne_zero (by omega)).mul_right p.2⟩, ?_⟩
        rw [hdiv_formula p.1 p.2 he1 hea hf_dvd]
        exact (even_two.pow_of_ne_zero (by omega)).mul_right (q / p.2)
      · intro σ hσ; rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hσ
        obtain ⟨⟨⟨hσ_dvd, _⟩, hσ_even⟩, hdiv_even⟩ := hσ
        have hσ0 : σ ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hσ_dvd))
        have he1 : 1 ≤ σ.factorization 2 :=
          (Nat.prime_two.dvd_iff_one_le_factorization hσ0).mp hσ_even.two_dvd
        have hea : σ.factorization 2 < a := by
          by_contra hge
          have hle := (Nat.factorization_le_iff_dvd hσ0 hn0).mpr hσ_dvd 2
          have heq : σ.factorization 2 = a := by omega
          have hq0 : n / σ ≠ 0 := fun hq0 ↦ by
            have hm := Nat.mul_div_cancel' hσ_dvd; rw [hq0, mul_zero] at hm; exact hn0 hm.symm
          have hmul_fac : n.factorization 2 = (σ * (n / σ)).factorization 2 := by
            rw [Nat.mul_div_cancel' hσ_dvd]
          rw [Nat.factorization_mul hσ0 hq0, Finsupp.add_apply, heq] at hmul_fac
          have hzero : (n / σ).factorization 2 = 0 := by change a = a + _ at hmul_fac; omega
          have h1 : 1 ≤ (n / σ).factorization 2 :=
            (Nat.prime_two.dvd_iff_one_le_factorization hq0).mp hdiv_even.two_dvd
          omega
        have hf_dvd : ordCompl[2] σ ∣ q := by
          have hord_dvd : ordCompl[2] σ ∣ n :=
            dvd_trans ⟨2 ^ σ.factorization 2, by
              rw [mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self σ 2).symm⟩ hσ_dvd
          rw [← h2a_q] at hord_dvd
          exact ((Nat.coprime_ordCompl Nat.prime_two hσ0).symm.pow_right a).dvd_of_dvd_mul_left
            hord_dvd
        rw [Finset.mem_product, Finset.mem_Ico, Nat.mem_divisors]
        exact ⟨⟨he1, hea⟩, hf_dvd, hq_pos.ne'⟩
      · intro p hp; rw [Finset.mem_product, Finset.mem_Ico, Nat.mem_divisors] at hp
        rcases hp with ⟨⟨he1, hea⟩, hf_dvd, _⟩
        have hf0 : p.2 ≠ 0 := fun h0 ↦ hq_pos.ne' (zero_dvd_iff.mp (h0 ▸ hf_dvd))
        have hf_odd : Odd p.2 := Nat.not_even_iff_odd.mp fun hf_ev ↦
          Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr (dvd_trans hf_ev.two_dvd hf_dvd))
        have hfac_f : p.2.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
          (Nat.not_even_iff_odd.mpr hf_odd ∘ even_iff_two_dvd.mpr)
        have hfac : (2 ^ p.1 * p.2).factorization 2 = p.1 := by
          rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hf0, Finsupp.add_apply,
            Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hfac_f, add_zero]
        have hord : ordCompl[2] (2 ^ p.1 * p.2) = p.2 := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos zero_lt_two p.1)
          nth_rw 1 [← hfac]; exact Nat.ordProj_mul_ordCompl_eq_self (2 ^ p.1 * p.2) 2
        exact Prod.ext hfac hord
      · intro σ _; exact Nat.ordProj_mul_ordCompl_eq_self σ 2
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hterm_eq : ∀ e ∈ Finset.Ico 1 a, ∀ f ∈ q.divisors,
        wsTermReal n (2 ^ e * f) =
          ((if e = 1 then (1 : ℝ) else -1) * (2 : ℝ) ^ (2 * a - 2 * e - 1)) *
            ((localCount q f : ℝ) * ((q / f : ℕ) : ℝ)) := by
      intro e he f hf; rw [Finset.mem_Ico] at he; rw [Nat.mem_divisors] at hf
      have hf_dvd : f ∣ q := hf.1
      have hf_odd : Odd f := Nat.not_even_iff_odd.mp fun hf_ev ↦
        Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr (dvd_trans hf_ev.two_dvd hf_dvd))
      have hdiv_eq := hdiv_formula e f he.1 he.2 hf_dvd
      have hdiv_even : Even (n / (2 ^ e * f)) := by
        rw [hdiv_eq]; exact (even_two.pow_of_ne_zero (by omega)).mul_right (q / f)
      have hloc_mul : localCount n (2 ^ e * f) = localCount (2 ^ a) (2 ^ e) * localCount q f := by
        rw [← h2a_q]; exact localCount_mul_of_coprime hcop (pow_pos zero_lt_two a) hq_pos
          (Nat.pow_dvd_pow 2 he.2.le) hf_dvd
      have hloc_2 : localCount (2 ^ a) (2 ^ e) = 2 ^ (a - e - 1) := by
        rw [localCount_prime_pow Nat.prime_two (by omega) he.2.le]; simp [show e ≠ 0 by omega, he.2]
      have hn_half_odd : Odd (n / 2 - 1) := by
        have hn_half : n / 2 = 2 ^ (a - 1) * q := by
          rw [← h2a_q, show 2 ^ a = 2 * 2 ^ (a - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)],
            mul_assoc, Nat.mul_div_right _ zero_lt_two]
        have hn_half_even : Even (n / 2) := by
          rw [hn_half]; exact (even_two.pow_of_ne_zero (by omega)).mul_right q
        obtain ⟨t, ht⟩ := hn_half_even.two_dvd; exact ⟨t - 1, by omega⟩
      have heps_eq : (epsSign n (2 ^ e * f) : ℝ) = if e = 1 then -1 else 1 := by
        rw [epsSign_def]
        have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he.1]
        have hmul_div : (2 ^ e * f) * (n / 2 - 1) / 2 = 2 ^ (e - 1) * f * (n / 2 - 1) := by
          rw [h2e, show 2 * 2 ^ (e - 1) * f * (n / 2 - 1) = 2 * (2 ^ (e - 1) * f * (n / 2 - 1)) by
            ring, Nat.mul_div_right _ zero_lt_two]
        rw [hmul_div]
        split_ifs with he1
        · subst he1
          have hodd_e : Odd (2 ^ (1 - 1) * f * (n / 2 - 1)) := by
            simpa using hf_odd.mul hn_half_odd
          rw [hodd_e.neg_one_pow]; norm_num
        · have hev_e : Even (2 ^ (e - 1) * f * (n / 2 - 1)) :=
            ((even_two.pow_of_ne_zero (by omega)).mul_right f).mul_right (n / 2 - 1)
          rw [hev_e.neg_one_pow]; norm_num
      have hpow_R : (2 : ℝ) ^ (a - e - 1) * (2 : ℝ) ^ (a - e) = (2 : ℝ) ^ (2 * a - 2 * e - 1) := by
        rw [← pow_add]; congr 1; omega
      dsimp [wsTermReal]
      rw [ite_eq_left hdiv_even, heps_eq, hloc_mul, hloc_2, hdiv_eq]
      push_cast
      have hre : ((if e = 1 then (-1 : ℝ) else 1) *
          ((2 : ℝ) ^ (a - e - 1) * (localCount q f : ℝ)) *
          ((2 : ℝ) ^ (a - e) * ((q / f : ℕ) : ℝ)) * -1) =
          ((if e = 1 then (1 : ℝ) else -1) * ((2 : ℝ) ^ (a - e - 1) * (2 : ℝ) ^ (a - e))) *
            ((localCount q f : ℝ) * ((q / f : ℕ) : ℝ)) := by split_ifs <;> ring
      rw [hre, hpow_R]
    calc
      ∑ e ∈ Finset.Ico 1 a, ∑ f ∈ q.divisors, wsTermReal n (2 ^ e * f)
          = ∑ e ∈ Finset.Ico 1 a, ∑ f ∈ q.divisors,
              ((if e = 1 then (1 : ℝ) else -1) * (2 : ℝ) ^ (2 * a - 2 * e - 1)) *
                ((localCount q f : ℝ) * ((q / f : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun f hf ↦ hterm_eq e he f hf
      _ = (∑ e ∈ Finset.Ico 1 a, (if e = 1 then (1 : ℝ) else -1) * (2 : ℝ) ^ (2 * a - 2 * e - 1)) *
            ∑ f ∈ q.divisors, (localCount q f : ℝ) * ((q / f : ℕ) : ℝ) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ((2 : ℝ) ^ (2 * a - 3) - ∑ e ∈ Finset.Ico 2 a, (2 : ℝ) ^ (2 * a - 2 * e - 1)) *
            ∑ f ∈ q.divisors, (localCount q f : ℝ) * ((q / f : ℕ) : ℝ) := by
            congr 1
            rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) ha2,
              show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
            simp only [↓reduceIte, one_mul, mul_one]
            rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
            refine Finset.sum_congr rfl fun e he ↦ ?_
            rw [Finset.mem_Ico] at he; simp [show e ≠ 1 by omega]
      _ = ((2 : ℝ) ^ (2 * a - 2) + 2) / 3 *
            ∑ f ∈ q.divisors, (localCount q f : ℝ) * ((q / f : ℕ) : ℝ) := by
            congr 1; linarith [geom_two_pow_sum_eq a ha2]
  have hAq_bound : ∑ f ∈ q.divisors, (localCount q f : ℝ) * ((q / f : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hsum_le : ∑ f ∈ q.divisors, localCount q f * (q / f) ≤ q ^ 2 := by
      calc ∑ f ∈ q.divisors, localCount q f * (q / f)
          ≤ ∑ f ∈ q.divisors, localCount q f * q :=
            Finset.sum_le_sum fun f _ ↦ Nat.mul_le_mul_left _ (Nat.div_le_self q f)
        _ = (∑ f ∈ q.divisors, localCount q f) * q := (Finset.sum_mul _ _ _).symm
        _ = q.totient * q := by rw [sum_divisors_localCount hq_pos.ne']
        _ ≤ q * q := Nat.mul_le_mul_right q (Nat.totient_le q)
        _ = q ^ 2 := (sq q).symm
    exact_mod_cast hsum_le
  have hpow_le : ((2 : ℝ) ^ (2 * a - 2) + 2) / 3 ≤ (2 : ℝ) ^ (2 * a - 2) := by
    have h2ge : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * a - 2) := by
      exact_mod_cast (by calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * a - 2) := Nat.pow_le_pow_right (by omega) (by omega))
    linarith
  have hS_even_bound : ∑ σ ∈ S_even, wsTermReal n σ ≤ (n : ℝ) ^ 2 / 4 := by
    have hAq_nonneg : 0 ≤ ∑ f ∈ q.divisors, (localCount q f : ℝ) * ((q / f : ℕ) : ℝ) :=
      Finset.sum_nonneg fun f _ ↦ by positivity
    have h1 := mul_le_mul hpow_le hAq_bound hAq_nonneg (by positivity)
    have hn_sq : (2 : ℝ) ^ (2 * a - 2) * (q : ℝ) ^ 2 = (n : ℝ) ^ 2 / 4 := by
      have hn_eqR : (n : ℝ) = (2 : ℝ) ^ a * (q : ℝ) := by exact_mod_cast h2a_q.symm
      have h2a_eq : (2 : ℝ) ^ (a * 2) = 4 * (2 : ℝ) ^ (2 * a - 2) := by
        rw [show a * 2 = (2 * a - 2) + 2 by omega, pow_add]; ring
      rw [hn_eqR, mul_pow, ← pow_mul, h2a_eq]; ring
    linarith [hS_even_eq, h1, hn_sq]
  linarith [hsplit, hS_even_bound, hS_odd_le, abs_cotSumReal_lower_bound h4 hn8]

/-- Theorem (Alternating signs, rational form): for every even `n ≥ 6`,
`Real.sign (wangSunSumRat n : ℝ) = (-1) ^ (n / 2 + 1)`. -/
theorem wangSunSumRat_sign (n : ℕ) (hn_even : Even n) (hn6 : 6 ≤ n) :
    Real.sign (wangSunSumRat n : ℝ) = (-1 : ℝ) ^ (n / 2 + 1) := by
  by_cases h4 : 4 ∣ n
  · have hneg : (wangSunSumRat n : ℝ) < 0 := wangSunSumRat_four_dvd_neg h4 hn6
    have hn2_even : Even (n / 2) := by obtain ⟨k, hk⟩ := h4; exact ⟨k, by omega⟩
    rw [Real.sign_of_neg hneg, (hn2_even.add_one).neg_one_pow]
  · have hn2_odd : Odd (n / 2) := by
      obtain ⟨q, hq⟩ := hn_even.two_dvd
      rw [show n / 2 = q by omega, ← Nat.not_even_iff_odd]
      intro hq_ev; apply h4; obtain ⟨k, hk⟩ := hq_ev.two_dvd; exact ⟨k, by omega⟩
    have hn0 : n ≠ 0 := by omega
    have hterm_nonneg : ∀ σ ∈ n.divisors.filter Even, 0 ≤ wsTermReal n σ := by
      intro σ hσ; rw [Finset.mem_filter, Nat.mem_divisors] at hσ
      obtain ⟨⟨hσ_dvd, _⟩, hσ_even⟩ := hσ
      have hnot_even : ¬ Even (n / σ) := by
        intro hev; obtain ⟨u, hu⟩ := hσ_even.two_dvd; obtain ⟨v, hv⟩ := hev.two_dvd
        have hmul := Nat.mul_div_cancel' hσ_dvd; rw [hv, hu] at hmul; exact h4 ⟨u * v, by linarith⟩
      have heps : epsSign n σ = 1 := epsSign_eq_one_of_not_even_div hn_even hn0 hσ_dvd hnot_even
      dsimp [wsTermReal]; rw [ite_eq_right hnot_even, heps, Int.cast_one, one_mul]
      obtain ⟨f, hf⟩ := hσ_even.two_dvd
      have hσ_pos : 0 < σ := Nat.pos_of_dvd_of_pos hσ_dvd (by omega)
      rcases eq_or_ne f 1 with rfl | hf1
      · rw [hf, mul_one, cotSumReal_two_eq_zero, mul_zero]
      · have hf_odd : Odd f := by
          rw [← Nat.not_even_iff_odd]; intro hf_ev
          obtain ⟨t, ht⟩ := hf_ev.two_dvd; exact h4 (dvd_trans ⟨t, by omega⟩ hσ_dvd)
        have hcot_pos : 0 < cotSumReal σ := by
          rw [hf]; exact (cotSumReal_two_mul_pos_or_neg (by omega : 2 ≤ f)).1 hf_odd
        positivity
    have hn_mem : n ∈ n.divisors.filter Even :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩, hn_even⟩
    have hn_pos : 0 < wsTermReal n n := by
      rw [wsTermReal_self hn_even (by omega)]
      obtain ⟨q, hq⟩ := hn_even.two_dvd; rw [hq, show q = n / 2 by omega]
      exact (cotSumReal_two_mul_pos_or_neg (by omega : 2 ≤ n / 2)).1 hn2_odd
    have hsum_pos : 0 < (wangSunSumRat n : ℝ) := by
      rw [wangSunSumRat_cast_eq_sum, ← Finset.add_sum_erase _ _ hn_mem]
      have hrest : 0 ≤ ∑ σ ∈ (n.divisors.filter Even).erase n, wsTermReal n σ :=
        Finset.sum_nonneg fun σ hσ ↦ hterm_nonneg σ (Finset.erase_subset n _ hσ)
      linarith
    rw [Real.sign_of_pos hsum_pos, (hn2_odd.add_one).neg_one_pow]

/-- Theorem (Alternating signs, complex sum): for every even `n ≥ 6`,
`Real.sign (wangSunSum n).re = (-1) ^ (n / 2 + 1)`. -/
theorem wangSunSum_sign (n : ℕ) [NeZero n] (hn_even : Even n) (hn6 : 6 ≤ n) :
    Real.sign (wangSunSum n).re = (-1 : ℝ) ^ (n / 2 + 1) := by
  rw [wangSunSum_eq_wangSunSumRat n hn_even, Complex.ratCast_re]
  exact wangSunSumRat_sign n hn_even hn6

end Papers.arxiv_2610_02806
