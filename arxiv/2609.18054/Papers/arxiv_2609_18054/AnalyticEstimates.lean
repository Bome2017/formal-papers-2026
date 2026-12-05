module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Radical.NatInt

/-!
# Analytic Estimates for the Enots–Wolley Sequence

This module formalizes the classical analytic number theory estimates, coprime-counting formulas,
weighted prime-interval asymptotics, and target reciprocal-mass inequalities used in the proof of
surjectivity of the Enots–Wolley sequence (`arXiv:2609.18054`).

## Main declarations

- `Papers.arxiv_2609_18054.rho`, `rho_def`, `rho_eq_prod_one_sub_inv`, `rho_pos`
- `Papers.arxiv_2609_18054.coprimeCount`, `coprimeCount_def`, `mem_Ico_one_ceil_iff`,
  `abs_coprimeCount_sub_mul_rho_le`
- `Papers.arxiv_2609_18054.exists_two_pow_omega_le_rpow`,
  `exists_const_div_log_log_le_rho`,
  `exists_const_prime_le_mul_log_of_primeCounting_le`
- `Papers.arxiv_2609_18054.primeCountOpen`, `primeCountOpen_def`, `primeCountOpen_eq_card`,
  `exists_primeCountOpen_interval_bound`
- `Papers.arxiv_2609_18054.weightedPrimeIntervalSum`, `weightedPrimeIntervalSum_def`,
  `tendsto_weightedPrimeIntervalSum`
- `Papers.arxiv_2609_18054.targetRecipMass`, `targetRecipMass_def`, `fullTargetParts`,
  `fullTargetParts_def`, `sum_inv_fullTargetParts_le`, `alphaConst`, `alphaConst_def`,
  `betaConst`, `betaConst_def`, `betaConst_lt_alphaConst`

## Source correspondence

- `02-basic-dynamics.tex`, Subsection 2.3:
  - `\label{eq:coprime-count}`: `rho`, `coprimeCount`, `abs_coprimeCount_sub_mul_rho_le`
  - `\label{lem:polynomial-modulus}`: `exists_two_pow_omega_le_rpow`,
    `exists_const_div_log_log_le_rho`
  - `\label{eq:prime-asymptotics}` (used in `\label{eq:frontier-from-U}`):
    `exists_const_prime_le_mul_log_of_primeCounting_le`
- `06-weighted-counts.tex`:
  - `\label{eq:target-reciprocal-mass}`: `targetRecipMass`, `fullTargetParts`,
    `sum_inv_fullTargetParts_le`
  - `\label{eq:transport-constants}`: `alphaConst`, `betaConst`
  - `\label{eq:forward-prime-count}`: `primeCountOpen`, `exists_primeCountOpen_interval_bound`
  - `\label{lem:weighted-primes}`:
    `weightedPrimeIntervalSum`, `tendsto_weightedPrimeIntervalSum`
  - `\label{lem:constant-margin}`: `betaConst_lt_alphaConst`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2609_18054

/-! ### Euler Density Ratio and Coprime Counting -/

section CoprimeCounting

/-- Euler's totient density ratio $\rho(D) = \varphi(D) / D$ for a natural number $D$. -/
noncomputable def rho (D : ℕ) : ℝ :=
  (D.totient : ℝ) / (D : ℝ)

/-- Defining equation for `rho`. -/
lemma rho_def (D : ℕ) : rho D = (D.totient : ℝ) / (D : ℝ) := rfl

/-- For every positive integer $D$, $\rho(D) = \prod_{r \mid D,\, r \text{ prime}} (1 - 1/r)$. -/
theorem rho_eq_prod_one_sub_inv {D : ℕ} (hD : 1 ≤ D) :
    rho D = ∏ r ∈ D.primeFactors, (1 - 1 / (r : ℝ)) := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : ((D.totient : ℚ) : ℝ) = ((D : ℚ) * ∏ r ∈ D.primeFactors, (1 - (r : ℚ)⁻¹) : ℚ) := by
    exact_mod_cast Nat.totient_eq_mul_prod_factors D
  push_cast at hq
  rw [rho_def, hq, mul_div_cancel_left₀ _ hD0]
  refine prod_congr rfl fun r _ ↦ ?_
  rw [one_div]

/-- For every positive integer $D$, $\rho(D) > 0$. -/
theorem rho_pos {D : ℕ} (hD : 1 ≤ D) : 0 < rho D := by
  rw [rho_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)) (Nat.cast_pos.mpr hD)

/-- Count of positive integers $1 \le u < z$ coprime to $D$. -/
noncomputable def coprimeCount (z : ℝ) (D : ℕ) : ℕ :=
  ((Finset.Ico 1 ⌈z⌉₊).filter (fun u ↦ Nat.Coprime u D)).card

/-- Defining equation for `coprimeCount`. -/
lemma coprimeCount_def (z : ℝ) (D : ℕ) :
    coprimeCount z D = ((Finset.Ico 1 ⌈z⌉₊).filter (fun u ↦ Nat.Coprime u D)).card := rfl

/-- Characterization of membership in `Finset.Ico 1 ⌈z⌉₊`:
`u ∈ [1, ⌈z⌉₊)` if and only if `1 ≤ u` and `(u : ℝ) < z`. -/
lemma mem_Ico_one_ceil_iff {z : ℝ} {u : ℕ} :
    u ∈ Finset.Ico 1 ⌈z⌉₊ ↔ 1 ≤ u ∧ (u : ℝ) < z := by
  rw [Finset.mem_Ico, Nat.lt_ceil]

private lemma card_Ico_one_ceil_dvd {N d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Ico 1 (N + 1)).filter (fun u ↦ d ∣ u)).card = N / d := by
  have hsub : (Finset.Ico 1 (N + 1)).filter (fun u ↦ d ∣ u) =
      (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hu1, huN⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra! hk0
        have hk : k = 0 := by omega
        subst hk; omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
    · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hk1, ?_⟩, k, rfl⟩
      have hmul : d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hkdiv
      have hdiv : d * (N / d) ≤ N := Nat.mul_div_le N d
      omega
  rw [hsub, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc, add_tsub_cancel_right]

private lemma sum_squarefree_divisors_abs_moebius (D : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ D.divisors with Squarefree d, (1 : ℝ)) =
      (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors D := by
  have hD0 : D ≠ 0 := by omega
  have hcard : (D.divisors.filter Squarefree).card = 2 ^ D.primeFactors.card := by
    have hbij : D.divisors.filter Squarefree =
        D.primeFactors.powerset.image (fun S ↦ ∏ p ∈ S, p) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hdD, _⟩, hsq⟩
        refine ⟨d.primeFactors, ?_, ?_⟩
        · exact Nat.primeFactors_mono hdD hD0
        · exact Nat.prod_primeFactors_of_squarefree hsq
      · rintro ⟨S, hSD, rfl⟩
        have hSpr : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hSD hp)
        refine ⟨⟨(Finset.prod_dvd_prod_of_subset _ _ _ hSD).trans (Nat.prod_primeFactors_dvd D),
          hD0⟩, ?_⟩
        refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp ↦ (hSpr p hp).squarefree)
        intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hSpr p hp) (hSpr q hq)).mpr hpq)
    rw [hbij, Finset.card_image_of_injOn, Finset.card_powerset]
    intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    have h1 : (∏ p ∈ S₁, p).primeFactors = S₁ := by
      rw [Nat.primeFactors_prod (fun p hp ↦ Nat.prime_of_mem_primeFactors (hS₁ hp))]
    have h2 : (∏ p ∈ S₂, p).primeFactors = S₂ := by
      rw [Nat.primeFactors_prod (fun p hp ↦ Nat.prime_of_mem_primeFactors (hS₂ hp))]
    change ∏ p ∈ S₁, p = ∏ p ∈ S₂, p at heq
    rw [← h1, ← h2, heq]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_ofNat, ← Nat.cast_pow]
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact_mod_cast hcard

/-- Quantitative inclusion–exclusion estimate: for every real $z > 0$ and integer $D \ge 1$,
$\bigl|\#\{1 \le u < z : (u, D) = 1\} - z \rho(D)\bigr| \le 2 \cdot 2^{\omega(D)}$. -/
theorem abs_coprimeCount_sub_mul_rho_le {z : ℝ} (hz : 0 < z) {D : ℕ} (hD : 1 ≤ D) :
    |(coprimeCount z D : ℝ) - z * rho D| ≤
      2 * (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors D := by
  have hD0 : D ≠ 0 := by omega
  set N : ℕ := ⌈z⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈z⌉₊ := Nat.ceil_pos.mpr hz
  have hIco_eq : Finset.Ico 1 ⌈z⌉₊ = Finset.Ico 1 (N + 1) := by
    congr 1; omega
  have hNz_lo : z - 1 ≤ (N : ℝ) := by
    have h1 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have h2 : (⌈z⌉₊ : ℝ) = (N : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hceil_pos).symm
    linarith
  have hNz_hi : (N : ℝ) < z := by
    have hlt : N < ⌈z⌉₊ := by omega
    exact (Nat.lt_ceil).mp hlt
  have hcop_sum : (coprimeCount z D : ℝ) =
      ∑ u ∈ Finset.Ico 1 (N + 1),
        ∑ d ∈ (u.gcd D).divisors, (ArithmeticFunction.moebius d : ℝ) := by
    rw [coprimeCount_def, hIco_eq, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hmz : ∑ d ∈ (u.gcd D).divisors, (ArithmeticFunction.moebius d : ℤ) =
        if u.gcd D = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f (u.gcd D))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      exact h
    have hmzR : ∑ d ∈ (u.gcd D).divisors, (ArithmeticFunction.moebius d : ℝ) =
        if u.gcd D = 1 then 1 else 0 := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) hmz
      push_cast at hcast
      exact hcast
    rw [hmzR]
  have hswap : (∑ u ∈ Finset.Ico 1 (N + 1),
        ∑ d ∈ (u.gcd D).divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) := by
    have hfilt : ∀ u ∈ Finset.Ico 1 (N + 1),
        (∑ d ∈ (u.gcd D).divisors, (ArithmeticFunction.moebius d : ℝ)) =
          ∑ d ∈ D.divisors, if d ∣ u then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      intro u hu
      have hu0 : u ≠ 0 := by rw [Finset.mem_Ico] at hu; omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      refine ⟨fun ⟨⟨hdu, hdD⟩, _⟩ ↦ ⟨⟨hdD, hD0⟩, hdu⟩, fun ⟨⟨hdD, _⟩, hdu⟩ ↦ ?_⟩
      exact ⟨⟨hdu, hdD⟩, fun h0 ↦ hD0 (Nat.gcd_eq_zero_iff.mp h0).2⟩
    rw [Finset.sum_congr rfl hfilt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      card_Ico_one_ceil_dvd hd1]
  have hrho_sum : z * rho D =
      ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℝ) * (z / (d : ℝ)) := by
    let invId : ArithmeticFunction ℝ :=
      ⟨fun n ↦ if n = 0 then 0 else (n : ℝ)⁻¹, ite_eq_left rfl⟩
    have hinvId_mult : invId.IsMultiplicative := by
      rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
      refine ⟨by simp [invId], fun {a b} ha hb _ ↦ ?_⟩
      simp only [invId, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ↓reduceIte,
        Nat.cast_mul, mul_inv]
    have hprod := hinvId_mult.prodPrimeFactors_one_sub invId hD0
    have hprod_eq : ∏ p ∈ D.primeFactors, (1 - invId p) = rho D := by
      rw [rho_eq_prod_one_sub_inv hD]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      simp [invId, hp0, one_div]
    rw [hprod_eq] at hprod
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [invId, hd0, div_eq_mul_inv]
    ring
  rw [hcop_sum, hswap, hrho_sum, ← Finset.sum_sub_distrib]
  have htri : |∑ d ∈ D.divisors,
        ((ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) -
          (ArithmeticFunction.moebius d : ℝ) * (z / (d : ℝ)))| ≤
      ∑ d ∈ D.divisors with Squarefree d, (2 : ℝ) := by
    calc |∑ d ∈ D.divisors,
            ((ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * (z / (d : ℝ)))|
        ≤ ∑ d ∈ D.divisors,
            |(ArithmeticFunction.moebius d : ℝ) * (((N / d : ℕ) : ℝ) - z / (d : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun d _ ↦ by ring_nf
      _ = ∑ d ∈ D.divisors with Squarefree d,
            |(ArithmeticFunction.moebius d : ℝ) * (((N / d : ℕ) : ℝ) - z / (d : ℝ))| := by
          rw [← Finset.sum_filter_add_sum_filter_not D.divisors Squarefree]
          have hnsq : (∑ d ∈ D.divisors with ¬ Squarefree d,
              |(ArithmeticFunction.moebius d : ℝ) * (((N / d : ℕ) : ℝ) - z / (d : ℝ))|) = 0 :=
            Finset.sum_eq_zero fun d hd ↦ by
              have hnot : ¬ Squarefree d := (Finset.mem_filter.mp hd).2
              simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot]
          rw [hnsq, add_zero]
      _ ≤ ∑ d ∈ D.divisors with Squarefree d, (2 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
          have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
          have hmob : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := d)
            exact_mod_cast this
          have hdiv_lo : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
            have hlt := Nat.lt_mul_div_succ N hd_pos
            have hltR : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
            linarith
          have hdiv_hi : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d :=
            (le_div_iff₀ hdR).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
          have hdiff : |((N / d : ℕ) : ℝ) - z / d| ≤ 2 := by
            rw [abs_le]
            constructor
            · have h1 : (z - 1) / d ≤ (N : ℝ) / d := div_le_div_of_nonneg_right hNz_lo hdR.le
              have h2 : 1 / (d : ℝ) ≤ 1 := div_le_self zero_le_one hd1
              have h3 : z / d - 1 / d = (z - 1) / d := by ring
              linarith
            · have h1 : (N : ℝ) / d ≤ z / d := div_le_div_of_nonneg_right hNz_hi.le hdR.le
              linarith
          calc |(ArithmeticFunction.moebius d : ℝ) * (((N / d : ℕ) : ℝ) - z / (d : ℝ))|
              = |(ArithmeticFunction.moebius d : ℝ)| * |((N / d : ℕ) : ℝ) - z / d| := abs_mul _ _
            _ ≤ 1 * 2 := mul_le_mul hmob hdiff (abs_nonneg _) zero_le_one
            _ = 2 := one_mul 2
  refine htri.trans_eq ?_
  have h2sum : (∑ d ∈ D.divisors with Squarefree d, (2 : ℝ)) =
      2 * ∑ d ∈ D.divisors with Squarefree d, (1 : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ (mul_one 2).symm
  rw [h2sum, sum_squarefree_divisors_abs_moebius D hD]

end CoprimeCounting

/-! ### Polynomial Modulus Bounds and Prime Frontier -/

section PolynomialModulus

private lemma prod_range_add_one_eq_factorial (k : ℕ) :
    (∏ i ∈ Finset.range k, (i + 1)) = Nat.factorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private lemma factorial_add_one_le_of_cardDistinctFactors {D : ℕ} (hD : 1 ≤ D) :
    Nat.factorial (ArithmeticFunction.cardDistinctFactors D + 1) ≤ D := by
  set k := ArithmeticFunction.cardDistinctFactors D
  have h1 : ∏ i ∈ Finset.range k, (i + 2) ≤
      ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
    Finset.prod_le_prod fun i _ ↦ Nat.add_two_le_nth_prime i
  have h2 : ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i ≤ UniqueFactorizationMonoid.radical D :=
    Nat.prod_nth_prime_le_radical le_rfl
  have h3 : UniqueFactorizationMonoid.radical D ≤ D :=
    Nat.radical_le_self_iff.mpr (by omega)
  have hprod : (∏ i ∈ Finset.range k, (i + 2)) = Nat.factorial (k + 1) := by
    have hshift : (∏ i ∈ Finset.range (k + 1), (i + 1)) =
        (0 + 1) * ∏ i ∈ Finset.range k, (i + 1 + 1) := by
      rw [Finset.prod_range_succ', mul_comm]
    rw [← prod_range_add_one_eq_factorial (k + 1), hshift, zero_add, one_mul]
  calc Nat.factorial (k + 1)
      = ∏ i ∈ Finset.range k, (i + 2) := hprod.symm
    _ ≤ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := h1
    _ ≤ UniqueFactorizationMonoid.radical D := h2
    _ ≤ D := h3

private lemma pow_div_two_le_factorial (k : ℕ) :
    ((k : ℝ) / 2) ^ (k / 2) ≤ (Nat.factorial k : ℝ) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have : k / 2 = 0 := Nat.div_eq_of_lt hk2
    rw [this, pow_zero]
    exact_mod_cast Nat.factorial_pos k
  have h_sub : Finset.Ico (k - k / 2) k ⊆ Finset.range k := by
    intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
  have hprod_le : ∏ i ∈ Finset.Ico (k - k / 2) k, (i + 1) ≤ Nat.factorial k := by
    rw [← prod_range_add_one_eq_factorial k]
    exact Finset.prod_le_prod_of_subset_of_one_le h_sub fun _ _ _ ↦ by omega
  have hfac_lb : ((k : ℝ) / 2) ^ (k / 2) ≤
      ∏ i ∈ Finset.Ico (k - k / 2) k, ((i + 1 : ℕ) : ℝ) := by
    have hcard : (Finset.Ico (k - k / 2) k).card = k / 2 := by
      rw [Nat.card_Ico]; omega
    calc ((k : ℝ) / 2) ^ (k / 2)
        = ∏ _i ∈ Finset.Ico (k - k / 2) k, ((k : ℝ) / 2) := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.Ico (k - k / 2) k, ((i + 1 : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          have : k ≤ 2 * (i + 1) := by omega
          have : (k : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
  exact hfac_lb.trans (by exact_mod_cast hprod_le)

private lemma log_two_lt_one_aux : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- For any $C > 0$ and $\varepsilon > 0$, uniformly over $1 \le D \le X^C$ for sufficiently large
$X \ge 2$, $2^{\omega(D)} \le X^\varepsilon$. -/
theorem exists_two_pow_omega_le_rpow {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ D : ℕ, 1 ≤ D → (D : ℝ) ≤ X ^ C →
      (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors D ≤ X ^ ε := by
  set M : ℝ := max 2 (4 * (C / ε))
  set K₀ : ℝ := 2 * Real.exp M
  set X₀ : ℝ := max 2 (Real.exp (K₀ / ε))
  have hX₀_ge2 : 2 ≤ X₀ := le_max_left _ _
  refine ⟨X₀, hX₀_ge2, fun X hX D hD hDX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set k : ℕ := ArithmeticFunction.cardDistinctFactors D
  have hk_log_le : (k : ℝ) * Real.log 2 ≤ ε * Real.log X := by
    rcases le_or_gt (k : ℝ) (ε * Real.log X) with hsmall | hlarge
    · calc (k : ℝ) * Real.log 2
          ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_lt_one_aux.le (Nat.cast_nonneg k)
        _ = k := mul_one _
        _ ≤ ε * Real.log X := hsmall
    · have hK₀_le_log : K₀ / ε ≤ Real.log X := by
        have h1 : Real.exp (K₀ / ε) ≤ X := (le_max_right _ _).trans hX
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
      have hK₀_le_k : K₀ ≤ (k : ℝ) := by
        have h2 : K₀ ≤ Real.log X * ε := (div_le_iff₀ hε).mp hK₀_le_log
        linarith
      have hK₀_ge2 : 2 ≤ K₀ := by
        have hM_nn : 0 ≤ M := by positivity
        linarith [Real.one_le_exp hM_nn]
      have hk_ge2 : 2 ≤ k := by
        have : (2 : ℝ) ≤ (k : ℝ) := hK₀_ge2.trans hK₀_le_k
        exact_mod_cast (by linarith : (2 : ℝ) ≤ k)
      have hk_div_pos : 0 < (k : ℝ) / 2 := by positivity
      have hlog_kd2 : M ≤ Real.log ((k : ℝ) / 2) := by
        have hdiv : Real.exp M ≤ (k : ℝ) / 2 := by dsimp only [K₀] at hK₀_le_k; linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv
      have hpow_fac : ((k : ℝ) / 2) ^ (k / 2) ≤ (D : ℝ) := by
        have h1 := pow_div_two_le_factorial k
        have h2 : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        have h3 : (Nat.factorial (k + 1) : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast factorial_add_one_le_of_cardDistinctFactors hD
        linarith
      have hpow_le_XC : ((k : ℝ) / 2) ^ (k / 2) ≤ X ^ C := hpow_fac.trans hDX
      have hlog_pow : ((k / 2 : ℕ) : ℝ) * Real.log ((k : ℝ) / 2) ≤ C * Real.log X := by
        have hpos_pow : 0 < ((k : ℝ) / 2) ^ (k / 2) := pow_pos hk_div_pos _
        have hle := Real.log_le_log hpos_pow hpow_le_XC
        rw [Real.log_pow, Real.log_rpow hX_pos] at hle
        linarith
      have hk_div_ge : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
        have : k ≤ 2 * (k / 2) + 1 := by omega
        have hle2 : 2 ≤ 2 * (k / 2) := by omega
        have : k ≤ 4 * (k / 2) := by omega
        have : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hM_ge : 4 * (C / ε) ≤ M := le_max_right _ _
      have hk_le_eps : (k : ℝ) ≤ ε * Real.log X := by
        have hprod1 : ((k : ℝ) / 4) * (4 * (C / ε)) ≤
            ((k / 2 : ℕ) : ℝ) * Real.log ((k : ℝ) / 2) :=
          mul_le_mul hk_div_ge (hM_ge.trans hlog_kd2) (by positivity) (by positivity)
        have hprod2 : (k : ℝ) * (C / ε) ≤ C * Real.log X := by linarith
        have hprod3 : (k : ℝ) * C ≤ (ε * Real.log X) * C := by
          have : (k : ℝ) * (C / ε) = ((k : ℝ) * C) / ε := by ring
          rw [this, div_le_iff₀ hε] at hprod2
          linarith
        exact le_of_mul_le_mul_right hprod3 hC
      calc (k : ℝ) * Real.log 2
          ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_lt_one_aux.le (Nat.cast_nonneg k)
        _ = k := mul_one _
        _ ≤ ε * Real.log X := hk_le_eps
  rw [← Real.exp_log (pow_pos zero_lt_two k), Real.rpow_def_of_pos hX_pos]
  apply Real.exp_le_exp.mpr
  rwa [Real.log_pow, mul_comm (Real.log X) ε]

private lemma one_sub_inv_ge_exp_neg_two_inv {p : ℕ} (hp : 2 ≤ p) :
    Real.exp (-2 / (p : ℝ)) ≤ 1 - 1 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1p : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hpR
    linarith
  have hlog : -2 / (p : ℝ) ≤ Real.log (1 - 1 / (p : ℝ)) := by
    have hinv : Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ (1 - 1 / (p : ℝ))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
    rw [Real.log_inv] at hinv
    have hdiff : (1 - 1 / (p : ℝ))⁻¹ - 1 ≤ 2 / (p : ℝ) := by
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h_alg : (1 - 1 / (p : ℝ))⁻¹ - 1 = 1 / ((p : ℝ) - 1) := by field_simp; ring
      rw [h_alg, div_le_div_iff₀ hp1_pos hp_pos]
      linarith
    have hneg : -2 / (p : ℝ) = -(2 / (p : ℝ)) := by ring
    linarith
  calc Real.exp (-2 / (p : ℝ))
      ≤ Real.exp (Real.log (1 - 1 / (p : ℝ))) := Real.exp_le_exp.mpr hlog
    _ = 1 - 1 / (p : ℝ) := Real.exp_log h1p

/-- For any $C > 0$, there exist $c > 0$ and $X_0 \ge 3$ such that uniformly over
$1 \le D \le X^C$ for $X \ge X_0$, $c / \log \log X \le \rho(D)$. -/
theorem exists_const_div_log_log_le_rho {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ D : ℕ, 1 ≤ D → (D : ℝ) ≤ X ^ C →
      c / Real.log (Real.log X) ≤ rho D := by
  have hlim := EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨Y₁, hY₁⟩ := hlim (Real.exp (-Real.eulerMascheroniConstant) / 2) (by positivity)
  set U₁ : ℝ := max (max 3 Y₁) (Real.exp 2)
  set X₀ : ℝ := Real.exp U₁
  have hU₁_ge3 : 3 ≤ U₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX₀_ge3 : 3 ≤ X₀ := by
    have : 3 ≤ U₁ + 1 := by linarith
    linarith [Real.add_one_le_exp U₁]
  set c : ℝ := (Real.exp (-Real.eulerMascheroniConstant) / 2) * Real.exp (-2 * C)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, X₀, hX₀_ge3, fun X hX D hD hDX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  set y : ℝ := Real.log X
  have hy_ge_U₁ : U₁ ≤ y := by
    have h1 := Real.log_le_log (Real.exp_pos U₁) hX
    rwa [Real.log_exp] at h1
  have hy_ge_Y₁ : Y₁ ≤ y := (le_max_right 3 Y₁).trans ((le_max_left _ _).trans hy_ge_U₁)
  have hy_pos : 0 < y := by linarith
  have hy_gt_e2 : Real.exp 2 ≤ y := (le_max_right _ _).trans hy_ge_U₁
  have hlogy_ge2 : 2 ≤ Real.log y := by
    have h1 := Real.log_le_log (Real.exp_pos 2) hy_gt_e2
    rwa [Real.log_exp] at h1
  have hlogy_pos : 0 < Real.log y := by linarith
  let S_le : Finset ℕ := D.primeFactors.filter (fun p ↦ (p : ℝ) ≤ y)
  let S_gt : Finset ℕ := D.primeFactors.filter (fun p ↦ y < (p : ℝ))
  have h_disj : Disjoint S_le S_gt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by linarith
  have h_union : S_le ∪ S_gt = D.primeFactors := by
    ext p; simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp; by_cases h : (p : ℝ) ≤ y <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, not_le.mp h⟩]
  rw [rho_eq_prod_one_sub_inv hD, ← h_union, Finset.prod_union h_disj]
  have h_fac_pos : ∀ p ∈ D.primeFactors, 0 < 1 - 1 / (p : ℝ) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
    linarith
  have h_le_bound : (Real.exp (-Real.eulerMascheroniConstant) / 2) / Real.log y ≤
      ∏ p ∈ S_le, (1 - 1 / (p : ℝ)) := by
    have h_mert := hY₁ y hy_ge_Y₁
    rw [Real.dist_eq, abs_lt] at h_mert
    have hprod_all_ge : (Real.exp (-Real.eulerMascheroniConstant) / 2) / Real.log y ≤
        ∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      rw [div_le_iff₀ hlogy_pos]
      linarith [h_mert.1]
    have hS_sub : S_le ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, Nat.le_floor hp.2⟩, hp_pr⟩
    have hsub_ge : ∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
        ∏ p ∈ S_le, (1 - 1 / (p : ℝ)) := by
      rw [← Finset.prod_sdiff hS_sub]
      have hsdiff_le1 : ∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime \ S_le,
          (1 - 1 / (p : ℝ)) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
        · have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
          linarith
        · have : 0 ≤ 1 / (p : ℝ) := by positivity
          linarith
      have hS_nn : 0 ≤ ∏ p ∈ S_le, (1 - 1 / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp ↦ (h_fac_pos p (Finset.mem_filter.mp hp).1).le
      calc (∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime \ S_le, (1 - 1 / (p : ℝ))) *
              (∏ p ∈ S_le, (1 - 1 / (p : ℝ)))
          ≤ 1 * ∏ p ∈ S_le, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hsdiff_le1 hS_nn
        _ = ∏ p ∈ S_le, (1 - 1 / (p : ℝ)) := one_mul _
    exact hprod_all_ge.trans hsub_ge
  have h_gt_bound : Real.exp (-2 * C) ≤ ∏ p ∈ S_gt, (1 - 1 / (p : ℝ)) := by
    have hy_Sgt_pow : y ^ S_gt.card ≤ (D : ℝ) := by
      have h_prod_gt : ∏ p ∈ S_gt, y ≤ ∏ p ∈ S_gt, (p : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hy_pos.le) fun p hp ↦ (Finset.mem_filter.mp hp).2.le
      rw [Finset.prod_const] at h_prod_gt
      have h_prod_D : (∏ p ∈ S_gt, p) ∣ D := by
        have hsub : S_gt ⊆ D.primeFactors := Finset.filter_subset _ _
        exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd D)
      have h_prod_D_R : (∏ p ∈ S_gt, (p : ℝ)) ≤ (D : ℝ) := by
        have hnat : (∏ p ∈ S_gt, p) ≤ D := Nat.le_of_dvd (by omega) h_prod_D
        have hcast : ((∏ p ∈ S_gt, p : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_prod] using hcast
      exact h_prod_gt.trans h_prod_D_R
    have h_card_logy : (S_gt.card : ℝ) * Real.log y ≤ C * y := by
      have h1 : y ^ S_gt.card ≤ X ^ C := hy_Sgt_pow.trans hDX
      have hpos_pow : 0 < y ^ S_gt.card := pow_pos hy_pos _
      have h2 := Real.log_le_log hpos_pow h1
      rw [Real.log_pow, Real.log_rpow hX_pos] at h2
      linarith
    have h_recip_sum : ∑ p ∈ S_gt, (2 : ℝ) / (p : ℝ) ≤ 2 * C := by
      have h_term : ∀ p ∈ S_gt, (2 : ℝ) / (p : ℝ) ≤ 2 / y := fun p hp ↦
        div_le_div_of_nonneg_left zero_le_two hy_pos (Finset.mem_filter.mp hp).2.le
      calc ∑ p ∈ S_gt, (2 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ S_gt, (2 / y) := Finset.sum_le_sum h_term
        _ = (S_gt.card : ℝ) * (2 / y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * C := by
            have hcard_le : (S_gt.card : ℝ) ≤ C * y / Real.log y :=
              (le_div_iff₀ hlogy_pos).mpr h_card_logy
            have h1 : (S_gt.card : ℝ) * (2 / y) ≤ (C * y / Real.log y) * (2 / y) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
            have h2 : (C * y / Real.log y) * (2 / y) = 2 * C / Real.log y := by
              field_simp [hy_pos.ne']
            have h3 : 2 * C / Real.log y ≤ 2 * C := by
              exact div_le_self (by positivity) (by linarith)
            linarith
    have h_exp_prod : Real.exp (-(∑ p ∈ S_gt, (2 : ℝ) / (p : ℝ))) ≤
        ∏ p ∈ S_gt, (1 - 1 / (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      simpa [neg_div] using one_sub_inv_ge_exp_neg_two_inv hp2
    have h_exp_mono : Real.exp (-2 * C) ≤ Real.exp (-(∑ p ∈ S_gt, (2 : ℝ) / (p : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    exact h_exp_mono.trans h_exp_prod
  have hS_le_nn : 0 ≤ ∏ p ∈ S_le, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp ↦ (h_fac_pos p (Finset.mem_filter.mp hp).1).le
  calc c / Real.log (Real.log X)
      = ((Real.exp (-Real.eulerMascheroniConstant) / 2) / Real.log y) * Real.exp (-2 * C) := by
        dsimp only [c, y]; ring
    _ ≤ (∏ p ∈ S_le, (1 - 1 / (p : ℝ))) * (∏ p ∈ S_gt, (1 - 1 / (p : ℝ))) :=
        mul_le_mul h_le_bound h_gt_bound (Real.exp_pos _).le hS_le_nn

/-- Prime frontier bound: there exists $C > 0$ such that for every prime $q$ and real $B \ge 2$
with $\pi(q) \le B$, we have $q \le C B \log B$. -/
theorem exists_const_prime_le_mul_log_of_primeCounting_le :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q.Prime → ∀ B : ℝ, 2 ≤ B → (q.primeCounting : ℝ) ≤ B →
      (q : ℝ) ≤ C * B * Real.log B := by
  obtain ⟨C₀, hC₀_pos, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  set Q₀ : ℝ := max (Real.exp 2) (Real.exp (2 * C₀))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := max 4 ((max Q₀ 4096) / (2 * Real.log 2))
  refine ⟨C, by positivity, fun q hq B hB hqB ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  rcases le_or_gt (q : ℝ) Q₀ with hq_small | hq_large
  · calc (q : ℝ)
        ≤ Q₀ := hq_small
      _ ≤ max Q₀ 4096 := le_max_left _ _
      _ = ((max Q₀ 4096) / (2 * Real.log 2)) * 2 * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ C * B * Real.log B := by
          have hC_ge : (max Q₀ 4096) / (2 * Real.log 2) ≤ C := le_max_right _ _
          have hlog_le : Real.log 2 ≤ Real.log B := Real.log_le_log zero_lt_two hB
          gcongr
  · have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := hq2
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
    have h_2C₀ : Real.exp (2 * C₀) < (q : ℝ) := (le_max_right _ _).trans_lt hq_large
    have h2C₀_le : 2 * C₀ ≤ Real.log (q : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos (2 * C₀)) h_2C₀.le
      rwa [Real.log_exp] at h1
    have hpi_q := hpi (q : ℝ) hq_ge2
    rw [Nat.floor_natCast, abs_le] at hpi_q
    have hC₀_div : C₀ * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 ≤ (q : ℝ) / (2 * Real.log (q : ℝ)) := by
      have heq1 : C₀ * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 =
          ((2 * C₀) / Real.log (q : ℝ)) * ((q : ℝ) / (2 * Real.log (q : ℝ))) := by
        field_simp [hlogq_pos.ne']
      rw [heq1]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hlogq_pos).mpr h2C₀_le)
    have hq_div_le_B : (q : ℝ) / (2 * Real.log (q : ℝ)) ≤ B := by
      have h1 : (q : ℝ) / Real.log (q : ℝ) - C₀ * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 ≤
          (q.primeCounting : ℝ) := by linarith [hpi_q.1]
      have h2 : (q : ℝ) / (2 * Real.log (q : ℝ)) =
          (q : ℝ) / Real.log (q : ℝ) - (q : ℝ) / (2 * Real.log (q : ℝ)) := by ring
      linarith
    have hq_le_2Blogq : (q : ℝ) ≤ 2 * B * Real.log (q : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (q : ℝ))).mp hq_div_le_B
      linarith
    rcases le_or_gt (q : ℝ) (B ^ 2) with hq_le_B2 | hB2_lt_q
    · have hlogq_le : Real.log (q : ℝ) ≤ 2 * Real.log B := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < q) hq_le_B2
        simpa [Real.log_pow] using h1
      calc (q : ℝ)
          ≤ 2 * B * Real.log (q : ℝ) := hq_le_2Blogq
        _ ≤ 2 * B * (2 * Real.log B) := by gcongr
        _ = 4 * B * Real.log B := by ring
        _ ≤ C * B * Real.log B := by gcongr; exact le_max_left _ _
    · have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hlog_rpow4 : Real.log ((q : ℝ) ^ (1 / 4 : ℝ)) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
        have hpos : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq_pos _
        exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      have hlogq_rpow : Real.log (q : ℝ) ≤ 4 * (q : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_rpow hq_pos] at hlog_rpow4
        linarith
      have hq34_le : (q : ℝ) ^ (3 / 4 : ℝ) ≤ 8 * B := by
        have hpos14 : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq_pos _
        have hq_eq : (q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) = (q : ℝ) := by
          rw [← Real.rpow_add hq_pos]; norm_num
        have hdiv_eq : (q : ℝ) ^ (3 / 4 : ℝ) = (q : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ) :=
          eq_div_of_mul_eq hpos14.ne' hq_eq
        calc (q : ℝ) ^ (3 / 4 : ℝ)
            = (q : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ) := hdiv_eq
          _ ≤ (q : ℝ) / (Real.log (q : ℝ) / 4) := by
              gcongr; linarith
          _ = 8 * ((q : ℝ) / (2 * Real.log (q : ℝ))) := by ring
          _ ≤ 8 * B := by gcongr
      have hB_pos : 0 < B := by linarith
      have hB_lt_q34 : B ^ (3 / 2 : ℝ) < (q : ℝ) ^ (3 / 4 : ℝ) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hB2_lt_q (by norm_num : (0 : ℝ) < 3 / 4)
        rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le] at h1
        norm_num at h1
        exact h1
      have hB12_lt8 : B ^ (1 / 2 : ℝ) < 8 := by
        have h1 : B * B ^ (1 / 2 : ℝ) = B ^ (3 / 2 : ℝ) := by
          calc B * B ^ (1 / 2 : ℝ) = B ^ (1 : ℝ) * B ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = B ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hB_pos 1 (1 / 2)).symm
            _ = B ^ (3 / 2 : ℝ) := by norm_num
        have h2 : B * B ^ (1 / 2 : ℝ) < B * 8 := by linarith
        exact lt_of_mul_lt_mul_left h2 hB_pos.le
      have hB_lt_64 : B < 64 := by
        have h1 : B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) = B := by
          rw [← Real.rpow_add hB_pos]; norm_num
        nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 2 : ℝ)]
      have hq34_lt : (q : ℝ) ^ (3 / 4 : ℝ) < 512 := by linarith
      have hq_lt : (q : ℝ) < 4096 := by
        have h1 := Real.rpow_lt_rpow (by positivity) hq34_lt (by norm_num : (0 : ℝ) < 4 / 3)
        rw [← Real.rpow_mul hq_pos.le] at h1
        have h34_43 : ((3 / 4 : ℝ) * (4 / 3 : ℝ)) = 1 := by norm_num
        rw [h34_43, Real.rpow_one] at h1
        have h512 : (512 : ℝ) ^ (4 / 3 : ℝ) = 4096 := by
          rw [show (512 : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      calc (q : ℝ)
          ≤ 4096 := hq_lt.le
        _ ≤ max Q₀ 4096 := le_max_right _ _
        _ = ((max Q₀ 4096) / (2 * Real.log 2)) * 2 * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ C * B * Real.log B := by
            have hC_ge : (max Q₀ 4096) / (2 * Real.log 2) ≤ C := le_max_right _ _
            have hlog_le : Real.log 2 ≤ Real.log B := Real.log_le_log zero_lt_two hB
            gcongr

end PolynomialModulus

/-! ### Uniform Prime Count in Exchange Intervals -/

section ForwardPrimeCount

/-- Number of primes strictly in `(a, b)`, computed via `Finset.Ioc ⌊a⌋₊ ⌊b⌋₊`. -/
noncomputable def primeCountOpen (a b : ℝ) : ℕ :=
  ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ (ℓ : ℝ) < b)).card

/-- Defining equation for `primeCountOpen`. -/
lemma primeCountOpen_def (a b : ℝ) :
    primeCountOpen a b =
      ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ (ℓ : ℝ) < b)).card := rfl

/-- For `0 ≤ a`, `primeCountOpen a b` counts primes `ℓ ∈ Icc 1 ⌊b⌋₊` with `a < ℓ < b`. -/
lemma primeCountOpen_eq_card {a b : ℝ} (ha : 0 ≤ a) :
    primeCountOpen a b =
      ((Finset.Icc 1 ⌊b⌋₊).filter
        (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ a < (ℓ : ℝ) ∧ (ℓ : ℝ) < b)).card := by
  rw [primeCountOpen_def]
  congr 1
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨ha_lt, hb_le⟩, hℓ_pr, hℓ_lt⟩
    exact ⟨⟨hℓ_pr.one_le, hb_le⟩, hℓ_pr, (Nat.floor_lt ha).mp ha_lt, hℓ_lt⟩
  · rintro ⟨⟨_, hb_le⟩, hℓ_pr, ha_lt, hℓ_lt⟩
    exact ⟨⟨(Nat.floor_lt ha).mpr ha_lt, hb_le⟩, hℓ_pr, hℓ_lt⟩

private lemma primeCountOpen_eq_sub_pi_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |(primeCountOpen a b : ℝ) - ((⌊b⌋₊.primeCounting : ℝ) - (⌊a⌋₊.primeCounting : ℝ))| ≤ 1 := by
  have hfl_ab : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hsub_set : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime =
      Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
    ext ℓ
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨h2, hp⟩, fun ⟨h3, _⟩ ↦ by omega⟩
    · rintro ⟨⟨h2, hp⟩, hnot⟩
      refine ⟨⟨?_, h2⟩, hp⟩
      by_contra! hle
      exact hnot ⟨hle, hp⟩
  have hsub_le : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := Nat.primesLE_mono hfl_ab
  have hcard_full : (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) =
      (⌊b⌋₊.primeCounting : ℝ) - (⌊a⌋₊.primeCounting : ℝ) := by
    rw [hsub_set, Finset.card_sdiff_of_subset hsub_le, Nat.cast_sub (Finset.card_le_card hsub_le),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hset_diff : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime \
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ (ℓ : ℝ) < b) ⊆ {⌊b⌋₊} := by
    intro ℓ hℓ
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hℓ
    rw [Finset.mem_singleton]
    have hnot : ¬ (ℓ : ℝ) < b := fun hlt ↦ hℓ.2 ⟨hℓ.1.1, hℓ.1.2, hlt⟩
    have h1 : b ≤ (ℓ : ℝ) := not_lt.mp hnot
    have h2 : ℓ ≤ ⌊b⌋₊ := hℓ.1.1.2
    have h3 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
    have h4 : (ℓ : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast h2
    have h5 : (ℓ : ℝ) = (⌊b⌋₊ : ℝ) := by linarith
    exact_mod_cast h5
  have hsub_open : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ (ℓ : ℝ) < b) ⊆
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ ⊢
    exact ⟨hℓ.1, hℓ.2.1⟩
  have hcard_le : primeCountOpen a b ≤ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card :=
    Finset.card_le_card hsub_open
  have hcard_ge : ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card ≤ primeCountOpen a b + 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub_open
    have hs1 : (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) \
        (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ (ℓ : ℝ) < b)).card ≤ 1 :=
      (Finset.card_le_card hset_diff).trans (Finset.card_singleton _).le
    rw [primeCountOpen_def]
    omega
  rw [← hcard_full, abs_le]
  have hle_R : (primeCountOpen a b : ℝ) ≤
      (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcard_le
  have hge_R : (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤
      (primeCountOpen a b : ℝ) + 1 := by
    exact_mod_cast hcard_ge
  exact ⟨by linarith, by linarith⟩

/-- Uniform prime-count estimate in exchange intervals: for any $\delta > 0$, there exist
$Y_0 \ge 4$ and $M_0 > 0$ such that whenever $Y \ge Y_0$, $K \ge 1$,
$\log K / \log Y \le M_0$, $1 \le c \le K$, $2 \le t$, $2 t \le c$, $r$ prime, $Y < r$, the count
`primeCountOpen (3 c r / (4 t)) (c r / t)` approximates $c r / (4 t \log r)$ within relative
error $\delta$. -/
theorem exists_primeCountOpen_interval_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ Y K : ℝ, Y₀ ≤ Y → 1 ≤ K → Real.log K / Real.log Y ≤ M₀ →
      ∀ c t r : ℕ, 1 ≤ c → (c : ℝ) ≤ K → 2 ≤ t → 2 * t ≤ c → r.Prime → Y < (r : ℝ) →
        |(primeCountOpen (3 * (c : ℝ) * r / (4 * t)) ((c : ℝ) * r / t) : ℝ) -
            (c : ℝ) * r / (4 * t * Real.log r)| ≤
          δ * ((c : ℝ) * r / (4 * t * Real.log r)) := by
  obtain ⟨C₀, hC₀_pos, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  set M₀ : ℝ := min 1 (δ / 32)
  have hM₀_pos : 0 < M₀ := lt_min zero_lt_one (by positivity)
  have hM₀_le_d : M₀ ≤ δ / 32 := min_le_right _ _
  set U₁ : ℝ := max (Real.exp 2) (max (Real.exp (32 * C₀ / δ)) ((96 / δ) ^ 2))
  set Y₀ : ℝ := max 4 U₁
  have hY₀_ge4 : 4 ≤ Y₀ := le_max_left _ _
  refine ⟨Y₀, hY₀_ge4, M₀, hM₀_pos, fun Y K hY _hK hKY c t r hc hcK ht h2tc hr hrY ↦ ?_⟩
  have hY_ge4 : 4 ≤ Y := hY₀_ge4.trans hY
  have hY_ge_U₁ : U₁ ≤ Y := (le_max_right _ _).trans hY
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hct_ge2 : (2 : ℝ) ≤ (c : ℝ) / t := by
    rw [le_div_iff₀ ht_pos]
    exact_mod_cast h2tc
  have hr_gt_Y : Y < (r : ℝ) := hrY
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
  have hlogY_le_logr : Real.log Y ≤ Real.log (r : ℝ) := Real.log_le_log hY_pos hr_gt_Y.le
  set A : ℝ := 3 * (c : ℝ) * r / (4 * t)
  set B : ℝ := (c : ℝ) * r / t
  have hA_ge : 3 / 2 * (r : ℝ) ≤ A := by
    have h1 : A = (3 / 4 : ℝ) * ((c : ℝ) / t) * r := by dsimp only [A]; ring
    rw [h1]
    nlinarith
  have hB_ge : 2 * (r : ℝ) ≤ B := by
    have h1 : B = ((c : ℝ) / t) * r := by dsimp only [B]; ring
    rw [h1]
    nlinarith
  have hAB : A ≤ B := by
    have h1 : A = (3 / 4 : ℝ) * B := by dsimp only [A, B]; ring
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    linarith
  have hB_sub_A : B - A = B / 4 := by dsimp only [A, B]; ring
  have hA_gt_r : (r : ℝ) < A := by linarith
  have hB_gt_r : (r : ℝ) < B := by linarith
  have hlogA_ge_logr : Real.log (r : ℝ) ≤ Real.log A := Real.log_le_log hr_pos hA_gt_r.le
  have hlogB_ge_logr : Real.log (r : ℝ) ≤ Real.log B := Real.log_le_log hr_pos hB_gt_r.le
  have hlogA_pos : 0 < Real.log A := by linarith
  have hlogB_pos : 0 < Real.log B := by linarith
  have h_e2_le_Y : Real.exp 2 ≤ Y := (le_max_left _ _).trans hY_ge_U₁
  have hlogY_ge2 : 2 ≤ Real.log Y := by
    have h1 := Real.log_le_log (Real.exp_pos 2) h_e2_le_Y
    rwa [Real.log_exp] at h1
  have hlog_32C₀ : 32 * C₀ / δ ≤ Real.log Y := by
    have h1 : Real.exp (32 * C₀ / δ) ≤ Y :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hY_ge_U₁)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have h_sq_le_Y : (96 / δ) ^ 2 ≤ Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hY_ge_U₁)
  have hlogK_le : Real.log K ≤ M₀ * Real.log (r : ℝ) := by
    have h1 : Real.log K ≤ M₀ * Real.log Y := (div_le_iff₀ hlogY_pos).mp hKY
    exact h1.trans (mul_le_mul_of_nonneg_left hlogY_le_logr hM₀_pos.le)
  have h_ct_le_K : (c : ℝ) / t ≤ K := by
    have : (c : ℝ) / t ≤ c := div_le_self hc_pos.le (by exact_mod_cast (by omega : 1 ≤ t))
    exact this.trans hcK
  have hlog_B_sub_r : Real.log B - Real.log (r : ℝ) ≤ M₀ * Real.log (r : ℝ) := by
    have hBr : B / (r : ℝ) = (c : ℝ) / t := by dsimp only [B]; field_simp [hr_pos.ne']
    rw [← Real.log_div (by linarith : B ≠ 0) hr_pos.ne', hBr]
    exact (Real.log_le_log (by positivity) h_ct_le_K).trans hlogK_le
  have hlog_A_sub_r : Real.log A - Real.log (r : ℝ) ≤ M₀ * Real.log (r : ℝ) := by
    have h1 : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hAB
    linarith
  have h_inv_logA : |(Real.log A)⁻¹ - (Real.log (r : ℝ))⁻¹| ≤ M₀ / Real.log (r : ℝ) := by
    have heq : (Real.log A)⁻¹ - (Real.log (r : ℝ))⁻¹ =
        -(Real.log A - Real.log (r : ℝ)) / (Real.log A * Real.log (r : ℝ)) := by
      field_simp [hlogA_pos.ne', hlogr_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ Real.log A - Real.log (r : ℝ)),
      abs_of_pos (mul_pos hlogA_pos hlogr_pos)]
    calc (Real.log A - Real.log (r : ℝ)) / (Real.log A * Real.log (r : ℝ))
        ≤ (M₀ * Real.log (r : ℝ)) / (Real.log (r : ℝ) * Real.log (r : ℝ)) := by gcongr
      _ = M₀ / Real.log (r : ℝ) := by field_simp [hlogr_pos.ne']
  have h_inv_logB : |(Real.log B)⁻¹ - (Real.log (r : ℝ))⁻¹| ≤ M₀ / Real.log (r : ℝ) := by
    have heq : (Real.log B)⁻¹ - (Real.log (r : ℝ))⁻¹ =
        -(Real.log B - Real.log (r : ℝ)) / (Real.log B * Real.log (r : ℝ)) := by
      field_simp [hlogB_pos.ne', hlogr_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ Real.log B - Real.log (r : ℝ)),
      abs_of_pos (mul_pos hlogB_pos hlogr_pos)]
    calc (Real.log B - Real.log (r : ℝ)) / (Real.log B * Real.log (r : ℝ))
        ≤ (M₀ * Real.log (r : ℝ)) / (Real.log (r : ℝ) * Real.log (r : ℝ)) := by gcongr
      _ = M₀ / Real.log (r : ℝ) := by field_simp [hlogr_pos.ne']
  have hpi_A := hpi A (by linarith)
  have hpi_B := hpi B (by linarith)
  have h_endpt := primeCountOpen_eq_sub_pi_diff (by linarith : 1 ≤ A) hAB
  have h_errA : |A / Real.log A - A / Real.log (r : ℝ)| ≤ M₀ * (B / Real.log (r : ℝ)) := by
    have hfact : A / Real.log A - A / Real.log (r : ℝ) =
        A * ((Real.log A)⁻¹ - (Real.log (r : ℝ))⁻¹) := by ring
    rw [hfact, abs_mul, abs_of_pos (by linarith : 0 < A)]
    calc A * |(Real.log A)⁻¹ - (Real.log (r : ℝ))⁻¹|
        ≤ B * (M₀ / Real.log (r : ℝ)) := mul_le_mul hAB h_inv_logA (abs_nonneg _) (by linarith)
      _ = M₀ * (B / Real.log (r : ℝ)) := by ring
  have h_errB : |B / Real.log B - B / Real.log (r : ℝ)| ≤ M₀ * (B / Real.log (r : ℝ)) := by
    have hfact : B / Real.log B - B / Real.log (r : ℝ) =
        B * ((Real.log B)⁻¹ - (Real.log (r : ℝ))⁻¹) := by ring
    rw [hfact, abs_mul, abs_of_pos (by linarith : 0 < B)]
    calc B * |(Real.log B)⁻¹ - (Real.log (r : ℝ))⁻¹|
        ≤ B * (M₀ / Real.log (r : ℝ)) := mul_le_mul_of_nonneg_left h_inv_logB (by linarith)
      _ = M₀ * (B / Real.log (r : ℝ)) := by ring
  have h_C₀A : C₀ * A / (Real.log A) ^ 2 ≤ (δ / 32) * (B / Real.log (r : ℝ)) := by
    have hC₀_le : C₀ / Real.log (r : ℝ) ≤ δ / 32 := by
      rw [div_le_iff₀ hlogr_pos]
      have h1 : 32 * C₀ / δ ≤ Real.log (r : ℝ) := hlog_32C₀.trans hlogY_le_logr
      have h2 := (div_le_iff₀ hδ).mp h1
      linarith
    calc C₀ * A / (Real.log A) ^ 2
        ≤ C₀ * B / (Real.log (r : ℝ)) ^ 2 := by gcongr
      _ = (C₀ / Real.log (r : ℝ)) * (B / Real.log (r : ℝ)) := by ring
      _ ≤ (δ / 32) * (B / Real.log (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hC₀_le (by positivity)
  have h_C₀B : C₀ * B / (Real.log B) ^ 2 ≤ (δ / 32) * (B / Real.log (r : ℝ)) := by
    have hC₀_le : C₀ / Real.log (r : ℝ) ≤ δ / 32 := by
      rw [div_le_iff₀ hlogr_pos]
      have h1 : 32 * C₀ / δ ≤ Real.log (r : ℝ) := hlog_32C₀.trans hlogY_le_logr
      have h2 := (div_le_iff₀ hδ).mp h1
      linarith
    calc C₀ * B / (Real.log B) ^ 2
        ≤ C₀ * B / (Real.log (r : ℝ)) ^ 2 := by gcongr
      _ = (C₀ / Real.log (r : ℝ)) * (B / Real.log (r : ℝ)) := by ring
      _ ≤ (δ / 32) * (B / Real.log (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hC₀_le (by positivity)
  have h_one_le : (1 : ℝ) ≤ (δ / 16) * (B / Real.log (r : ℝ)) := by
    have hsqr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    have hlog_sqr : Real.log (r : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
      have h1 : Real.log (Real.sqrt (r : ℝ)) ≤ Real.sqrt (r : ℝ) :=
        (Real.log_le_sub_one_of_pos hsqr_pos).trans (by linarith)
      rw [Real.log_sqrt hr_pos.le] at h1
      linarith
    have hsqr_ge : 96 / δ ≤ Real.sqrt (r : ℝ) := by
      have hsq : (96 / δ) ^ 2 ≤ (Real.sqrt (r : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hr_pos.le]
        exact h_sq_le_Y.trans hr_gt_Y.le
      exact le_of_sq_le_sq hsq hsqr_pos.le
    have hmul_sqr : (96 / δ) * Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
      calc (96 / δ) * Real.sqrt (r : ℝ)
          ≤ Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) := mul_le_mul_of_nonneg_right hsqr_ge hsqr_pos.le
        _ = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    have h48 : (48 / δ) * Real.log (r : ℝ) ≤ (r : ℝ) := by
      calc (48 / δ) * Real.log (r : ℝ)
          ≤ (48 / δ) * (2 * Real.sqrt (r : ℝ)) := mul_le_mul_of_nonneg_left hlog_sqr (by positivity)
        _ = (96 / δ) * Real.sqrt (r : ℝ) := by ring
        _ ≤ (r : ℝ) := hmul_sqr
    have hr_ge_logr : (16 / δ) * Real.log (r : ℝ) ≤ B := by
      have h16 : (16 / δ) * Real.log (r : ℝ) ≤ 2 * ((48 / δ) * Real.log (r : ℝ)) := by
        have h_num : (16 : ℝ) / δ ≤ 2 * (48 / δ) := by
          have : (16 : ℝ) / δ ≤ 96 / δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
          have h2 : 2 * (48 / δ) = 96 / δ := by ring
          linarith
        calc (16 / δ) * Real.log (r : ℝ)
            ≤ (2 * (48 / δ)) * Real.log (r : ℝ) := mul_le_mul_of_nonneg_right h_num hlogr_pos.le
          _ = 2 * ((48 / δ) * Real.log (r : ℝ)) := by ring
      calc (16 / δ) * Real.log (r : ℝ)
          ≤ 2 * ((48 / δ) * Real.log (r : ℝ)) := h16
        _ ≤ 2 * (r : ℝ) := mul_le_mul_of_nonneg_left h48 zero_le_two
        _ ≤ B := hB_ge
    rw [show (δ / 16) * (B / Real.log (r : ℝ)) = B / ((16 / δ) * Real.log (r : ℝ)) by
      field_simp [hδ.ne', hlogr_pos.ne']]
    exact (one_le_div (by positivity)).mpr hr_ge_logr
  have h_target_eq : (c : ℝ) * r / (4 * t * Real.log r) = (B - A) / Real.log (r : ℝ) := by
    dsimp only [A, B]; ring
  rw [h_target_eq]
  have hid : (primeCountOpen A B : ℝ) - (B - A) / Real.log (r : ℝ) =
      ((primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ))) +
        ((⌊B⌋₊.primeCounting : ℝ) - B / Real.log B) -
        ((⌊A⌋₊.primeCounting : ℝ) - A / Real.log A) +
        (B / Real.log B - B / Real.log (r : ℝ)) -
        (A / Real.log A - A / Real.log (r : ℝ)) := by ring
  rw [hid]
  have htri : |((primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ))) +
        ((⌊B⌋₊.primeCounting : ℝ) - B / Real.log B) -
        ((⌊A⌋₊.primeCounting : ℝ) - A / Real.log A) +
        (B / Real.log B - B / Real.log (r : ℝ)) -
        (A / Real.log A - A / Real.log (r : ℝ))| ≤
      |(primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ))| +
        |(⌊B⌋₊.primeCounting : ℝ) - B / Real.log B| +
        |(⌊A⌋₊.primeCounting : ℝ) - A / Real.log A| +
        |B / Real.log B - B / Real.log (r : ℝ)| +
        |A / Real.log A - A / Real.log (r : ℝ)| := by
    have h1 := abs_sub
      ((primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ)) +
        ((⌊B⌋₊.primeCounting : ℝ) - B / Real.log B) -
        ((⌊A⌋₊.primeCounting : ℝ) - A / Real.log A) +
        (B / Real.log B - B / Real.log (r : ℝ)))
      (A / Real.log A - A / Real.log (r : ℝ))
    have h2 := abs_add_le
      ((primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ)) +
        ((⌊B⌋₊.primeCounting : ℝ) - B / Real.log B) -
        ((⌊A⌋₊.primeCounting : ℝ) - A / Real.log A))
      (B / Real.log B - B / Real.log (r : ℝ))
    have h3 := abs_sub
      ((primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ)) +
        ((⌊B⌋₊.primeCounting : ℝ) - B / Real.log B))
      ((⌊A⌋₊.primeCounting : ℝ) - A / Real.log A)
    have h4 := abs_add_le
      ((primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ)))
      ((⌊B⌋₊.primeCounting : ℝ) - B / Real.log B)
    linarith
  have hsum_bd : (1 : ℝ) + C₀ * B / (Real.log B) ^ 2 + C₀ * A / (Real.log A) ^ 2 +
      M₀ * (B / Real.log (r : ℝ)) + M₀ * (B / Real.log (r : ℝ)) ≤
      δ * ((B - A) / Real.log (r : ℝ)) := by
    have hBr_nn : 0 ≤ B / Real.log (r : ℝ) := by positivity
    have hM_mul : M₀ * (B / Real.log (r : ℝ)) ≤ (δ / 32) * (B / Real.log (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hM₀_le_d hBr_nn
    rw [hB_sub_A]
    have h1 : (1 : ℝ) + C₀ * B / (Real.log B) ^ 2 + C₀ * A / (Real.log A) ^ 2 +
        M₀ * (B / Real.log (r : ℝ)) + M₀ * (B / Real.log (r : ℝ)) ≤
        (δ / 16) * (B / Real.log (r : ℝ)) + (δ / 32) * (B / Real.log (r : ℝ)) +
          (δ / 32) * (B / Real.log (r : ℝ)) + (δ / 32) * (B / Real.log (r : ℝ)) +
          (δ / 32) * (B / Real.log (r : ℝ)) := by
      linarith [h_one_le, h_C₀B, h_C₀A, hM_mul]
    have h2 : (δ / 16) * (B / Real.log (r : ℝ)) + (δ / 32) * (B / Real.log (r : ℝ)) +
        (δ / 32) * (B / Real.log (r : ℝ)) + (δ / 32) * (B / Real.log (r : ℝ)) +
        (δ / 32) * (B / Real.log (r : ℝ)) = (3 / 16 : ℝ) * (δ * (B / Real.log (r : ℝ))) := by ring
    have h3 : (3 / 16 : ℝ) * (δ * (B / Real.log (r : ℝ))) ≤
        (1 / 4 : ℝ) * (δ * (B / Real.log (r : ℝ))) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h4 : (1 / 4 : ℝ) * (δ * (B / Real.log (r : ℝ))) = δ * (B / 4 / Real.log (r : ℝ)) := by
      ring
    linarith
  have h5 : |(primeCountOpen A B : ℝ) - ((⌊B⌋₊.primeCounting : ℝ) - (⌊A⌋₊.primeCounting : ℝ))| +
        |(⌊B⌋₊.primeCounting : ℝ) - B / Real.log B| +
        |(⌊A⌋₊.primeCounting : ℝ) - A / Real.log A| +
        |B / Real.log B - B / Real.log (r : ℝ)| +
        |A / Real.log A - A / Real.log (r : ℝ)| ≤
      1 + C₀ * B / (Real.log B) ^ 2 + C₀ * A / (Real.log A) ^ 2 +
        M₀ * (B / Real.log (r : ℝ)) + M₀ * (B / Real.log (r : ℝ)) := by
    linarith [h_endpt, hpi_B, hpi_A, h_errB, h_errA]
  exact (htri.trans h5).trans hsum_bd

end ForwardPrimeCount

/-! ### Weighted Prime Sum -/

section WeightedPrimeSum

/-- Sum $\sum_{a < r < 4a/3,\, r\text{ prime}} (\log r) / r$. -/
noncomputable def weightedPrimeIntervalSum (a : ℝ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 ⌈(4 / 3 : ℝ) * a⌉₊).filter
      (fun (r : ℕ) ↦ r.Prime ∧ a < (r : ℝ) ∧ (r : ℝ) < (4 / 3 : ℝ) * a),
    Real.log (r : ℝ) / (r : ℝ)

/-- Defining equation for `weightedPrimeIntervalSum`. -/
lemma weightedPrimeIntervalSum_def (a : ℝ) :
    weightedPrimeIntervalSum a =
      ∑ r ∈ (Finset.Icc 1 ⌈(4 / 3 : ℝ) * a⌉₊).filter
          (fun (r : ℕ) ↦ r.Prime ∧ a < (r : ℝ) ∧ (r : ℝ) < (4 / 3 : ℝ) * a),
        Real.log (r : ℝ) / (r : ℝ) := rfl

private lemma intervalIntegral_inv_eq_log_div {a : ℝ} (ha : 0 < a) :
    ∫ t in a..((4 / 3 : ℝ) * a), t⁻¹ = Real.log (4 / 3 : ℝ) := by
  have ha_ne : a ≠ 0 := ha.ne'
  rw [integral_inv_of_pos ha (by positivity)]
  congr 1
  field_simp [ha_ne]

private lemma weightedPrimeIntervalSum_eq_Ioc_sub {a : ℝ} (ha : 1 ≤ a) :
    |(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊(4 / 3 : ℝ) * a⌋₊,
          (k : ℝ)⁻¹ * (if k.Prime then Real.log (k : ℝ) else 0)) -
        weightedPrimeIntervalSum a| ≤
      Real.log ((4 / 3 : ℝ) * a) / ((4 / 3 : ℝ) * a) := by
  classical
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ (4 / 3 : ℝ) * a := by linarith
  have h_sum_filt : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊(4 / 3 : ℝ) * a⌋₊,
      (k : ℝ)⁻¹ * (if k.Prime then Real.log (k : ℝ) else 0)) =
      ∑ r ∈ (Finset.Ioc ⌊a⌋₊ ⌊(4 / 3 : ℝ) * a⌋₊).filter Nat.Prime,
        Real.log (r : ℝ) / (r : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [h_sum_filt, weightedPrimeIntervalSum_def]
  by_cases hex : ∃ r : ℕ, r.Prime ∧ (r : ℝ) = (4 / 3 : ℝ) * a
  · obtain ⟨r₀, hr₀_pr, hr₀_eq⟩ := hex
    have hr₀_mem : r₀ ∈ (Finset.Ioc ⌊a⌋₊ ⌊(4 / 3 : ℝ) * a⌋₊).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨(Nat.floor_lt ha0).mpr (by linarith), Nat.le_floor hr₀_eq.le⟩, hr₀_pr⟩
    have hset_eq : (Finset.Icc 1 ⌈(4 / 3 : ℝ) * a⌉₊).filter
          (fun (r : ℕ) ↦ r.Prime ∧ a < (r : ℝ) ∧ (r : ℝ) < (4 / 3 : ℝ) * a) =
        ((Finset.Ioc ⌊a⌋₊ ⌊(4 / 3 : ℝ) * a⌋₊).filter Nat.Prime).erase r₀ := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro ⟨_, hr_pr, har, hr43⟩
        refine ⟨fun h ↦ by subst h; linarith,
          ⟨(Nat.floor_lt ha0).mpr har, Nat.le_floor hr43.le⟩, hr_pr⟩
      · rintro ⟨hr_ne, ⟨har_fl, hr43_fl⟩, hr_pr⟩
        have har : a < (r : ℝ) := (Nat.floor_lt ha0).mp har_fl
        have hr43_le : (r : ℝ) ≤ (4 / 3 : ℝ) * a :=
          (Nat.cast_le.mpr hr43_fl).trans (Nat.floor_le hb0)
        have hr43 : (r : ℝ) < (4 / 3 : ℝ) * a := by
          rcases lt_or_eq_of_le hr43_le with hlt | heq
          · exact hlt
          · exfalso; apply hr_ne; exact_mod_cast (by linarith : (r : ℝ) = (r₀ : ℝ))
        have hr_ceil : r ≤ ⌈(4 / 3 : ℝ) * a⌉₊ :=
          Nat.le_of_lt_succ (by
            have hlt : (r : ℝ) < (⌈(4 / 3 : ℝ) * a⌉₊ : ℝ) + 1 :=
              hr43_le.trans_lt (by linarith [Nat.le_ceil ((4 / 3 : ℝ) * a)])
            exact_mod_cast hlt)
        exact ⟨⟨hr_pr.one_le, hr_ceil⟩, hr_pr, har, hr43⟩
    rw [hset_eq, Finset.sum_erase_eq_sub hr₀_mem, sub_sub_cancel, hr₀_eq, abs_of_nonneg]
    have : 0 ≤ Real.log ((4 / 3 : ℝ) * a) := Real.log_nonneg (by linarith)
    positivity
  · have hset_eq : (Finset.Icc 1 ⌈(4 / 3 : ℝ) * a⌉₊).filter
          (fun (r : ℕ) ↦ r.Prime ∧ a < (r : ℝ) ∧ (r : ℝ) < (4 / 3 : ℝ) * a) =
        (Finset.Ioc ⌊a⌋₊ ⌊(4 / 3 : ℝ) * a⌋₊).filter Nat.Prime := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro ⟨_, hr_pr, har, hr43⟩
        exact ⟨⟨(Nat.floor_lt ha0).mpr har, Nat.le_floor hr43.le⟩, hr_pr⟩
      · rintro ⟨⟨har_fl, hr43_fl⟩, hr_pr⟩
        have har : a < (r : ℝ) := (Nat.floor_lt ha0).mp har_fl
        have hr43_le : (r : ℝ) ≤ (4 / 3 : ℝ) * a :=
          (Nat.cast_le.mpr hr43_fl).trans (Nat.floor_le hb0)
        have hr43 : (r : ℝ) < (4 / 3 : ℝ) * a := by
          rcases lt_or_eq_of_le hr43_le with hlt | heq
          · exact hlt
          · exfalso; exact hex ⟨r, hr_pr, heq⟩
        have hr_ceil : r ≤ ⌈(4 / 3 : ℝ) * a⌉₊ :=
          Nat.le_of_lt_succ (by
            have hlt : (r : ℝ) < (⌈(4 / 3 : ℝ) * a⌉₊ : ℝ) + 1 :=
              hr43_le.trans_lt (by linarith [Nat.le_ceil ((4 / 3 : ℝ) * a)])
            exact_mod_cast hlt)
        exact ⟨⟨hr_pr.one_le, hr_ceil⟩, hr_pr, har, hr43⟩
    rw [hset_eq, sub_self, abs_zero]
    have : 0 ≤ Real.log ((4 / 3 : ℝ) * a) := Real.log_nonneg (by linarith)
    positivity

/-- Fixed-ratio weighted prime sum: as $a \to \infty$,
$\sum_{a < r < 4a/3,\, r\text{ prime}} \frac{\log r}{r} \to \log(4/3)$. -/
theorem tendsto_weightedPrimeIntervalSum :
    Tendsto weightedPrimeIntervalSum atTop (𝓝 (Real.log (4 / 3 : ℝ))) := by
  classical
  have htheta := Chebyshev.tendsto_theta_div_self_atTop
  let g_closed : ℝ → ℝ := fun a ↦
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊(4 / 3 : ℝ) * a⌋₊,
      (k : ℝ)⁻¹ * (if k.Prime then Real.log (k : ℝ) else 0)
  have h_closed_eq : ∀ᶠ a : ℝ in atTop,
      g_closed a =
        Chebyshev.theta ((4 / 3 : ℝ) * a) / ((4 / 3 : ℝ) * a) - Chebyshev.theta a / a +
          ∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), Chebyshev.theta t / t ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    have ha_pos : 0 < a := by linarith
    have h43 : a ≤ (4 / 3 : ℝ) * a := by linarith
    let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) else 0
    have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
      rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    have hf_deriv : ∀ t ∈ Set.Icc a ((4 / 3 : ℝ) * a),
        HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t := fun t ht ↦
      hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)
    have hf_cont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc a ((4 / 3 : ℝ) * a)) := by
      have hne : ∀ t ∈ Set.Icc a ((4 / 3 : ℝ) * a), (t ^ 2 : ℝ) ≠ 0 :=
        fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
      exact ((continuousOn_id.pow 2).inv₀ hne).neg
    have hf_int : MeasureTheory.IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹))
        (Set.Icc a ((4 / 3 : ℝ) * a)) :=
      hf_cont.integrableOn_Icc.congr_fun
        (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
    have habel := sum_mul_eq_sub_sub_integral_mul c ha_pos.le h43
      (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
    have hint : ∫ t in Set.Ioc a ((4 / 3 : ℝ) * a),
          deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        -∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), Chebyshev.theta t / t ^ 2 := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
      ring
    rw [hc_sum, hc_sum, hint] at habel
    dsimp only [g_closed]
    rw [habel]
    ring
  have h_theta_diff : Tendsto (fun a : ℝ ↦
      Chebyshev.theta ((4 / 3 : ℝ) * a) / ((4 / 3 : ℝ) * a) - Chebyshev.theta a / a)
      atTop (𝓝 (1 - 1)) := by
    have h1 : Tendsto (fun a : ℝ ↦ Chebyshev.theta ((4 / 3 : ℝ) * a) / ((4 / 3 : ℝ) * a))
        atTop (𝓝 1) :=
      htheta.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 3))
    exact h1.sub htheta
  rw [sub_self] at h_theta_diff
  have h_int_tend : Tendsto (fun a : ℝ ↦
      ∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), Chebyshev.theta t / t ^ 2)
      atTop (𝓝 (Real.log (4 / 3 : ℝ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hlim := Metric.tendsto_atTop.mp htheta (ε / (2 * Real.log (4 / 3 : ℝ))) (by positivity)
    obtain ⟨A₀, hA₀⟩ := hlim
    refine ⟨max 1 A₀, fun a ha ↦ ?_⟩
    have ha_pos : 0 < a := by linarith [le_max_left (1 : ℝ) A₀]
    have ha_A₀ : A₀ ≤ a := (le_max_right _ _).trans ha
    have h43 : a ≤ (4 / 3 : ℝ) * a := by linarith
    have h_const_int : ∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), t⁻¹ = Real.log (4 / 3 : ℝ) := by
      rw [← intervalIntegral.integral_of_le h43]
      exact intervalIntegral_inv_eq_log_div ha_pos
    have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Chebyshev.theta t / t ^ 2)
        (Set.Ioc a ((4 / 3 : ℝ) * a)) := by
      have hid_mul : (fun t : ℝ ↦ Chebyshev.theta t / t ^ 2) =
          (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
            if k.Prime then Real.log (k : ℝ) else 0) := by
        ext t
        rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, div_eq_mul_inv, mul_comm]
      rw [hid_mul]
      refine (integrableOn_mul_sum_Icc _ ha_pos.le ?_).mono_set Set.Ioc_subset_Icc_self
      have hne : ∀ t ∈ Set.Icc a ((4 / 3 : ℝ) * a), (t ^ 2 : ℝ) ≠ 0 :=
        fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
      exact ((continuousOn_id.pow 2).inv₀ hne).integrableOn_Icc
    have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc a ((4 / 3 : ℝ) * a)) :=
      ((continuousOn_id.inv₀ (fun t (ht : t ∈ Set.Icc a ((4 / 3 : ℝ) * a)) ↦
        (by linarith [ht.1] : t ≠ 0))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have h_sub_int : (∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), Chebyshev.theta t / t ^ 2) -
        Real.log (4 / 3 : ℝ) =
        ∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), (Chebyshev.theta t / t - 1) * t⁻¹ := by
      rw [← h_const_int, ← MeasureTheory.integral_sub hint1 hint2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : t ≠ 0 := (by linarith [ht.1] : 0 < t).ne'
      field_simp
    rw [Real.dist_eq, h_sub_int]
    have h_pt : ∀ t ∈ Set.Ioc a ((4 / 3 : ℝ) * a),
        ‖(Chebyshev.theta t / t - 1) * t⁻¹‖ ≤ (ε / (2 * Real.log (4 / 3 : ℝ))) * t⁻¹ := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h_dist := hA₀ t (ha_A₀.trans ht.1.le)
      rw [Real.dist_eq] at h_dist
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      exact mul_le_mul_of_nonneg_right h_dist.le (inv_pos.mpr ht_pos).le
    have h_int_bd : ‖∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), (Chebyshev.theta t / t - 1) * t⁻¹‖ ≤
        ∫ t in Set.Ioc a ((4 / 3 : ℝ) * a), (ε / (2 * Real.log (4 / 3 : ℝ))) * t⁻¹ :=
      MeasureTheory.norm_integral_le_of_norm_le (hint2.const_mul _)
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono h_pt)
    rw [MeasureTheory.integral_const_mul, h_const_int, Real.norm_eq_abs] at h_int_bd
    have h_val : (ε / (2 * Real.log (4 / 3 : ℝ))) * Real.log (4 / 3 : ℝ) = ε / 2 := by
      field_simp [hlog43_pos.ne']
    linarith
  have h_closed_tend : Tendsto g_closed atTop (𝓝 (Real.log (4 / 3 : ℝ))) := by
    have h_sum := h_theta_diff.add h_int_tend
    rw [zero_add] at h_sum
    exact h_sum.congr' (h_closed_eq.mono fun _ h ↦ h.symm)
  have h_diff_tend : Tendsto (fun a : ℝ ↦ g_closed a - weightedPrimeIntervalSum a) atTop (𝓝 0) := by
    have h_log_tend : Tendsto (fun a : ℝ ↦ Real.log ((4 / 3 : ℝ) * a) / ((4 / 3 : ℝ) * a))
        atTop (𝓝 0) := by
      have h_lo := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact h_lo.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 3))
    refine squeeze_zero_norm' ?_ h_log_tend
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    rw [Real.norm_eq_abs]
    exact weightedPrimeIntervalSum_eq_Ioc_sub ha
  simpa using h_closed_tend.sub h_diff_tend

end WeightedPrimeSum

/-! ### Target Reciprocal Mass and Constant Margin -/

section ConstantMargin

/-- Target reciprocal mass $\Sigma_T = \prod_{t \in T} \frac{1}{t - 1}$. -/
noncomputable def targetRecipMass (T : Finset ℕ) : ℝ :=
  ∏ t ∈ T, (1 : ℝ) / ((t : ℝ) - 1)

/-- Defining equation for `targetRecipMass`. -/
lemma targetRecipMass_def (T : Finset ℕ) :
    targetRecipMass T = ∏ t ∈ T, (1 : ℝ) / ((t : ℝ) - 1) := rfl

/-- Set $\mathcal{C}_T = \{c \ge 1 : P(c) = T\}$ of full target parts. -/
def fullTargetParts (T : Finset ℕ) : Set ℕ :=
  {c : ℕ | 1 ≤ c ∧ c.primeFactors = T}

/-- Defining equation for `fullTargetParts`. -/
lemma fullTargetParts_def (T : Finset ℕ) :
    fullTargetParts T = {c : ℕ | 1 ≤ c ∧ c.primeFactors = T} := rfl

private lemma geom_partial_sum_inv_le {t : ℕ} (ht : t.Prime) (M : ℕ) :
    ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / ((t : ℝ) ^ e) ≤ (1 : ℝ) / ((t : ℝ) - 1) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.two_le
  have ht_pos : (0 : ℝ) < t := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    positivity
  · have h_step : ∀ k : ℕ, 1 ≤ k →
        (∑ e ∈ Finset.Icc 1 k, (1 : ℝ) / ((t : ℝ) ^ e)) ≤
          1 / ((t : ℝ) - 1) - 1 / ((t : ℝ) ^ k * ((t : ℝ) - 1)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
        have : (t : ℝ) ≠ 0 := ht_pos.ne'
        have : (t : ℝ) - 1 ≠ 0 := ht1_pos.ne'
        have heq : (1 / (t : ℝ) + 1 / ((t : ℝ) * ((t : ℝ) - 1))) = 1 / ((t : ℝ) - 1) := by
          field_simp; ring
        linarith
      | succ m hm ihm =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have : (t : ℝ) ≠ 0 := ht_pos.ne'
        have : (t : ℝ) - 1 ≠ 0 := ht1_pos.ne'
        have heq : (1 / ((t : ℝ) - 1) - 1 / ((t : ℝ) ^ m * ((t : ℝ) - 1))) +
            1 / (t : ℝ) ^ (m + 1) =
            1 / ((t : ℝ) - 1) - 1 / ((t : ℝ) ^ (m + 1) * ((t : ℝ) - 1)) := by
          rw [pow_succ]; field_simp; ring
        linarith
    have h_m := h_step M hM
    have h_rem : 0 ≤ 1 / ((t : ℝ) ^ M * ((t : ℝ) - 1)) := by positivity
    linarith

/-- Partial reciprocal sum bound for full target parts:
for any finite set $S \subseteq \mathcal{C}_T$ (where $T$ consists of primes),
$\sum_{c \in S} 1/c \le \Sigma_T$. -/
theorem sum_inv_fullTargetParts_le {T S : Finset ℕ}
    (hS : ∀ c ∈ S, c ∈ fullTargetParts T) (hT : ∀ t ∈ T, t.Prime) :
    ∑ c ∈ S, (1 : ℝ) / (c : ℝ) ≤ targetRecipMass T := by
  classical
  set M : ℕ := (S.sup id) + 1
  let E : Finset (∀ t ∈ T, ℕ) := T.pi (fun _ ↦ Finset.Icc 1 M)
  let val : (∀ t ∈ T, ℕ) → ℕ := fun f ↦ ∏ t ∈ T.attach, (t.1 : ℕ) ^ f t.1 t.2
  have hS_sub_img : S ⊆ E.image val := by
    intro c hc
    obtain ⟨hc1, hcp⟩ := hS c hc
    have hc0 : c ≠ 0 := by omega
    refine Finset.mem_image.mpr ⟨fun t _ ↦ c.factorization t, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro t ht
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have ht_mem : t ∈ c.primeFactors := by rw [hcp]; exact ht
        exact (Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hc0 |>.mp
          (Nat.dvd_of_mem_primeFactors ht_mem)
      · have ht_ge2 : 2 ≤ t := (hT t ht).two_le
        have hpow : t ^ c.factorization t ≤ c :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd c t)
        have hle_sup : c ≤ S.sup id := Finset.le_sup (f := id) hc
        have he_le : c.factorization t ≤ t ^ c.factorization t := by
          calc c.factorization t
              ≤ 2 ^ c.factorization t := Nat.lt_two_pow_self.le
            _ ≤ t ^ c.factorization t := Nat.pow_le_pow_left ht_ge2 _
        omega
    · dsimp only [val]
      have hprod_eq : ∏ t ∈ T, t ^ c.factorization t = c := by
        rw [← hcp, ← Nat.prod_factorization_eq_prod_primeFactors]
        exact Nat.prod_factorization_pow_eq_self hc0
      rw [Finset.prod_attach T (fun t ↦ t ^ c.factorization t)]
      exact hprod_eq
  have h_sum_le_E : ∑ c ∈ S, (1 : ℝ) / (c : ℝ) ≤
      ∑ f ∈ E, (1 : ℝ) / (val f : ℝ) := by
    calc ∑ c ∈ S, (1 : ℝ) / (c : ℝ)
        ≤ ∑ c ∈ E.image val, (1 : ℝ) / (c : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub_img fun _ _ _ ↦ by positivity
      _ ≤ ∑ f ∈ E, (1 : ℝ) / (val f : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
  have h_E_eq : ∑ f ∈ E, (1 : ℝ) / (val f : ℝ) =
      ∏ t ∈ T, ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / ((t : ℝ) ^ e) := by
    have h_prod_inv : ∀ f ∈ E, (1 : ℝ) / (val f : ℝ) =
        ∏ t ∈ T.attach, (1 : ℝ) / ((t.1 : ℝ) ^ f t.1 t.2) := by
      intro f _
      dsimp only [val]
      push_cast
      rw [one_div]
      have h_inv := Finset.prod_inv_distrib (s := T.attach)
        (f := fun (t : {x // x ∈ T}) ↦ (t.1 : ℝ) ^ f t.1 t.2)
      calc (∏ x ∈ T.attach, (x.1 : ℝ) ^ f x.1 x.2)⁻¹
          = ∏ x ∈ T.attach, ((x.1 : ℝ) ^ f x.1 x.2)⁻¹ := h_inv.symm
        _ = ∏ t ∈ T.attach, (1 : ℝ) / ((t.1 : ℝ) ^ f t.1 t.2) :=
            Finset.prod_congr rfl fun _ _ ↦ (one_div _).symm
    rw [Finset.sum_congr rfl h_prod_inv]
    exact (Finset.prod_sum T (fun _ ↦ Finset.Icc 1 M) (fun t e ↦ (1 : ℝ) / ((t : ℝ) ^ e))).symm
  have h_prod_le : ∏ t ∈ T, ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / ((t : ℝ) ^ e) ≤ targetRecipMass T := by
    rw [targetRecipMass_def]
    refine Finset.prod_le_prod₀ (fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
    exact fun t ht ↦ geom_partial_sum_inv_le (hT t ht) M
  exact h_sum_le_E.trans (h_E_eq.le.trans h_prod_le)

/-- Outgoing constant $\alpha_{p, q} = \frac{3}{16}\left(\frac{1}{p} + \frac{1}{q}\right)$. -/
noncomputable def alphaConst (p q : ℕ) : ℝ :=
  (3 / 16 : ℝ) * ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / (q : ℝ))

/-- Defining equation for `alphaConst`. -/
lemma alphaConst_def (p q : ℕ) :
    alphaConst p q = (3 / 16 : ℝ) * ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / (q : ℝ)) := rfl

/-- Incoming constant $\beta_T = \Sigma_T \log(4/3)$. -/
noncomputable def betaConst (T : Finset ℕ) : ℝ :=
  targetRecipMass T * Real.log (4 / 3 : ℝ)

/-- Defining equation for `betaConst`. -/
lemma betaConst_def (T : Finset ℕ) :
    betaConst T = targetRecipMass T * Real.log (4 / 3 : ℝ) := rfl

/-- The outgoing constant strictly exceeds the incoming constant: if $T$ is a finite set of
primes containing $p < q$, then $\beta_T < \alpha_{p, q}$. -/
theorem betaConst_lt_alphaConst {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {p q : ℕ}
    (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) :
    betaConst T < alphaConst p q := by
  have hp_pr : p.Prime := hT p hpT
  have hq_pr : q.Prime := hT q hqT
  have hp_two : 2 ≤ p := hp_pr.two_le
  have hq_three : 3 ≤ q := by omega
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_two
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_three
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hSigma_le : targetRecipMass T ≤ 1 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
    rw [targetRecipMass_def]
    have hsub : {p, q} ⊆ T := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpT
      · rw [Finset.mem_singleton.mp hx']; exact hqT
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_le1 : ∏ t ∈ T \ {p, q}, (1 : ℝ) / ((t : ℝ) - 1) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast (hT t (Finset.mem_sdiff.mp ht).1).two_le
        have : 0 < (t : ℝ) - 1 := by linarith
        positivity
      · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast (hT t (Finset.mem_sdiff.mp ht).1).two_le
        exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hpq_prod : ∏ t ∈ ({p, q} : Finset ℕ), (1 : ℝ) / ((t : ℝ) - 1) =
        1 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
      rw [Finset.prod_pair hpq.ne]
      field_simp
    rw [hpq_prod]
    calc (∏ t ∈ T \ {p, q}, (1 : ℝ) / ((t : ℝ) - 1)) * (1 / (((p : ℝ) - 1) * ((q : ℝ) - 1)))
        ≤ 1 * (1 / (((p : ℝ) - 1) * ((q : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right hsdiff_le1 (by positivity)
      _ = 1 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) := one_mul _
  have h_prod_sum_ge :
      (5 / 3 : ℝ) ≤ ((p : ℝ) - 1) * ((q : ℝ) - 1) * (1 / (p : ℝ) + 1 / (q : ℝ)) := by
    have heq : ((p : ℝ) - 1) * ((q : ℝ) - 1) * (1 / (p : ℝ) + 1 / (q : ℝ)) =
        (1 - 1 / (p : ℝ)) * ((q : ℝ) - 1) + (1 - 1 / (q : ℝ)) * ((p : ℝ) - 1) := by
      field_simp
    rw [heq]
    have h1 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ)) * ((q : ℝ) - 1) := by
      have hp_half : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
        linarith
      nlinarith
    have h2 : (2 / 3 : ℝ) ≤ (1 - 1 / (q : ℝ)) * ((p : ℝ) - 1) := by
      have hq_23 : (2 / 3 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        have : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
        linarith
      nlinarith
    linarith
  have hlog43_lt : Real.log (4 / 3 : ℝ) < 5 / 16 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp_ge : 1 + (5 / 16 : ℝ) + (5 / 16 : ℝ) ^ 2 / 2 ≤ Real.exp (5 / 16) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 16) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    linarith
  have h_frac_le : targetRecipMass T * (5 / 16 : ℝ) ≤ alphaConst p q := by
    have h1 : 1 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) * (5 / 16 : ℝ) ≤ alphaConst p q := by
      have hdiv : (5 / 3 : ℝ) / (((p : ℝ) - 1) * ((q : ℝ) - 1)) ≤ 1 / (p : ℝ) + 1 / (q : ℝ) := by
        rw [div_le_iff₀ (mul_pos hp1_pos hq1_pos)]
        linarith
      calc 1 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) * (5 / 16 : ℝ)
          = (3 / 16 : ℝ) * ((5 / 3 : ℝ) / (((p : ℝ) - 1) * ((q : ℝ) - 1))) := by ring
        _ ≤ (3 / 16 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) := by gcongr
        _ = alphaConst p q := rfl
    calc targetRecipMass T * (5 / 16 : ℝ)
        ≤ 1 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) * (5 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hSigma_le (by norm_num)
      _ ≤ alphaConst p q := h1
  have hSigma_pos : 0 < targetRecipMass T := by
    rw [targetRecipMass_def]
    refine Finset.prod_pos fun t ht ↦ ?_
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hT t ht).two_le
    have : 0 < (t : ℝ) - 1 := by linarith
    positivity
  calc betaConst T
      = targetRecipMass T * Real.log (4 / 3 : ℝ) := rfl
    _ < targetRecipMass T * (5 / 16 : ℝ) := mul_lt_mul_of_pos_left hlog43_lt hSigma_pos
    _ ≤ alphaConst p q := h_frac_le

end ConstantMargin

end Papers.arxiv_2609_18054
